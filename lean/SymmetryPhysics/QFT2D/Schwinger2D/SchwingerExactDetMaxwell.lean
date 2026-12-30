/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerExactDet
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerMasslessMeasure

/-!
# 2D Schwinger Model (`QED₂`): Free 2D Euclidean Maxwell Measure & Fermion Determinant Tilt

Establishes the Hodge Parseval link from the exact all-orders Berezin determinant (`SchwingerExactDet`)
to the real Fourier-mode determinant weight `qed2DetWeightCutoff`, constructs the free 2D Euclidean
Maxwell Gaussian measure `maxwellGaugeMeasure`, and computes exact 1D and finite-box Gaussian tilts:

1. **Real-to-Complex Hodge Parseval Bridge (`realToComplexMode`,
   `hodge_grad_energy_real_eq_complex`, `tendsto_exactRegBerezinDet_realMode`):**
   Converts real orthonormal Fourier modes `ω : GFFSample` truncated to `(box2D N).erase (0, 0)`
   into real-valued complex Fourier modes `φ̂` satisfying `∑ ‖qC k‖² ‖φ̂ k‖² = ∑ λ_k ω_k²`, proving
   that the exact all-orders counterterm-renormalized Berezin determinant ratio converges as
   `K → ∞` to `qed2DetWeightCutoff e N ω = exp(-(e²/(2π)) ∑_{k ∈ box2D N} λ_k ω_k²)`.
2. **Free 2D Euclidean Maxwell Measure (`maxwellHodgeVar`, `maxwellGaugeMeasure`):**
   Constructs the free 2D Maxwell Gaussian probability measure on zero-flux non-constant Hodge
   modes `φ` with variance `λ_k⁻²` for `k ≠ (0, 0)` (and `0` at `k = (0, 0)`), proving that the
   pure Maxwell field strength `F_{01} = -Δφ` is exact 2D white noise (`E[(λ_k φ_k)²] = 1`).
3. **1D & Finite-Box Fermion Determinant Tilt (`qed2ModeTilt`, `qed2PartitionCutoff`,
   `qed2DensityCutoff`, `integral_qed2DensityCutoff_pi`):**
   Computes the exact 1D quadratic Gaussian tilt and proves that for every finite box `s ⊆ box2D N`,
   integrating `qed2DensityCutoff e N` over `Set.pi s t` under `maxwellGaugeMeasure` yields
   `∏_{k ∈ s} (gaussianReal 0 (schwingerHodgeVar e he k)).real (t k)`.

**Scope & Wick Renormalization:** Flat connections (`k = (0, 0)` harmonic modes) and nonzero
topological flux / Dirac zero-mode sectors on `T²` are excluded. Because `∑_{k ≠ 0} λ_k ω_k²`
has logarithmically divergent expectation `∑_{k ≠ 0} λ_k · λ_k⁻² = ∑ λ_k⁻¹ = ∞` under
`maxwellGaugeMeasure`, the un-renormalized infinite-mode exponential does not define a density;
the finite-box normalization `(qed2PartitionCutoff e N)⁻¹ = ∏_{k ≠ 0} (1 + m_γ² / λ_k)^{1/2}`
supplies the exact Wick / vacuum-energy subtraction enabling the `N → ∞` `L²` Radon–Nikodym limit.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.YangMills2D.WhiteNoise
open SymmetryPhysics.LatticeGauge.Grassmann

noncomputable section

/-! ### 1. Real-to-Complex Hodge Parseval Identity & Exact Fermion Determinant Weight -/

/-- Exact all-orders fermion determinant weight on `box2D N` in real Hodge modes `ω : GFFSample`:
`det_reg(D(A_N)) = exp(-(e² / (2π)) ∑_{k ∈ box2D N} λ_k ω_k²)`. -/
def qed2DetWeightCutoff (e : ℝ) (N : ℕ) (ω : GFFSample) : ℝ :=
  Real.exp (-(e ^ 2 / (2 * Real.pi)) * ∑ k ∈ box2D N, lapEig k * (ω k) ^ 2)

/-- Complex Fourier coefficients `φ̂_k` corresponding to real orthonormal Fourier modes `ω : GFFSample`
truncated to `(box2D N).erase (0, 0)`. -/
def realToComplexMode (N : ℕ) (ω : GFFSample) (k : ℤ × ℤ) : ℂ :=
  if k ∈ (box2D N).erase (0, 0) then
    if isPosMode2D k then
      (((ω k : ℝ) : ℂ) - Complex.I * ((ω (-k) : ℝ) : ℂ)) / ((Real.sqrt 2 : ℝ) : ℂ)
    else
      (((ω (-k) : ℝ) : ℂ) + Complex.I * ((ω k : ℝ) : ℂ)) / ((Real.sqrt 2 : ℝ) : ℂ)
  else 0

theorem norm_qC_sq_eq_lapEig (k : ℤ × ℤ) : ‖qC k‖ ^ 2 = lapEig k := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  unfold qC lapEig
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem realToComplexMode_real (N : ℕ) (ω : GFFSample) (k : ℤ × ℤ) :
    conj (realToComplexMode N ω k) = realToComplexMode N ω (-k) := by
  have hmem : k ∈ (box2D N).erase (0, 0) ↔ -k ∈ (box2D N).erase (0, 0) := by
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hk0, hkb⟩; exact ⟨fun h => hk0 (neg_eq_zero.mp h), neg_mem_box2D hkb⟩
    · rintro ⟨hk0, hkb⟩
      exact ⟨fun h => hk0 (by rw [h]; rfl), by simpa using neg_mem_box2D hkb⟩
  unfold realToComplexMode
  by_cases hk : k ∈ (box2D N).erase (0, 0)
  · have hnk : -k ∈ (box2D N).erase (0, 0) := hmem.mp hk
    have hk0 : k ≠ (0, 0) := (Finset.mem_erase.mp hk).1
    rw [if_pos hk, if_pos hnk]
    by_cases hpos : isPosMode2D k
    · have hnot : ¬isPosMode2D (-k) := by
        unfold isPosMode2D at hpos ⊢; simp only [Prod.fst_neg, Prod.snd_neg]; omega
      rw [if_pos hpos, if_neg hnot]
      simp only [map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_neg]; ring
    · have hneg : isPosMode2D (-k) := by
        unfold isPosMode2D at hpos ⊢
        rcases k with ⟨k1, k2⟩
        have hne : k1 ≠ 0 ∨ k2 ≠ 0 := by by_contra h; push Not at h; exact hk0 (Prod.ext h.1 h.2)
        dsimp only [Prod.fst_neg, Prod.snd_neg] at hpos ⊢
        omega
      rw [if_neg hpos, if_pos hneg]
      simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_neg]; ring
  · have hnk : -k ∉ (box2D N).erase (0, 0) := mt hmem.mpr hk
    rw [if_neg hk, if_neg hnk, map_zero]

/-- Exact Parseval identity: `∑_{k ∈ box2D N \ {0}} ‖qC k‖² ‖φ̂_k‖² = ∑_{k ∈ box2D N} λ_k ω_k²`. -/
theorem hodge_grad_energy_real_eq_complex (N : ℕ) (ω : GFFSample) :
    ∑ k ∈ (box2D N).erase (0, 0), ‖qC k‖ ^ 2 * ‖realToComplexMode N ω k‖ ^ 2 =
      ∑ k ∈ box2D N, lapEig k * (ω k) ^ 2 := by
  have hzero : ∑ k ∈ box2D N, lapEig k * (ω k) ^ 2 =
      ∑ k ∈ (box2D N).erase (0, 0), lapEig k * (ω k) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (zero_mem_box2D N), lapEig_zero, zero_mul, zero_add]
  rw [hzero]
  have hpair_norm : ∀ k ∈ (box2D N).erase (0, 0),
      ‖realToComplexMode N ω k‖ ^ 2 = ((ω k) ^ 2 + (ω (-k)) ^ 2) / 2 := fun k hk => by
    unfold realToComplexMode
    rw [if_pos hk]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    split_ifs
    · rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
        hsq2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
        hsq2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
  have hneg_sum : ∑ k ∈ (box2D N).erase (0, 0), lapEig k * (ω (-k)) ^ 2 =
      ∑ k ∈ (box2D N).erase (0, 0), lapEig k * (ω k) ^ 2 := by
    refine Finset.sum_nbij' (fun k => -k) (fun k => -k)
      (fun k hk => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hk).1 (neg_eq_zero.mp h),
        neg_mem_box2D (Finset.mem_erase.mp hk).2⟩)
      (fun k hk => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hk).1 (neg_eq_zero.mp h),
        neg_mem_box2D (Finset.mem_erase.mp hk).2⟩)
      (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
      (fun k _ => by simp [lapEig])
  have hrew : ∑ k ∈ (box2D N).erase (0, 0), ‖qC k‖ ^ 2 * ‖realToComplexMode N ω k‖ ^ 2 =
      (1 / 2) * ∑ k ∈ (box2D N).erase (0, 0), lapEig k * (ω k) ^ 2 +
      (1 / 2) * ∑ k ∈ (box2D N).erase (0, 0), lapEig k * (ω (-k)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [norm_qC_sq_eq_lapEig, hpair_norm k hk]; ring
  rw [hrew, hneg_sum]; ring

/-- **End-to-End Berezin Determinant-to-Weight Theorem:**
for every coupling `e : ℝ`, mode cutoff `N : ℕ`, Hodge mode sample `ω : GFFSample`, and pure-gauge
potential `χhat` supported on `(box2D N).erase (0, 0)`, the counterterm-renormalized exact
finite-mode Berezin determinant ratio converges as `K → ∞` to `qed2DetWeightCutoff e N ω`. -/
theorem tendsto_exactRegBerezinDet_realMode (e : ℝ) (N : ℕ) (ω : GFFSample)
    (χhat : (ℤ × ℤ) → ℂ) (hχ_supp : ∀ m ∉ (box2D N).erase (0, 0), χhat m = 0)
    (hχ_real : ∀ m, conj (χhat m) = χhat (-m)) :
    let F := (box2D N).erase (0, 0)
    let Ahat := hodgeFourierGauge χhat (realToComplexMode N ω)
    Tendsto (fun K : ℕ =>
      (berezinInt (gExp (fermionAction (diracFinMat (box2D K) antiperiodicTwist e Ahat))) /
        berezinInt (gExp (fermionAction (diracFinMat (box2D K) antiperiodicTwist e (fun _ _ => 0))))) *
      Complex.exp (-(((e ^ 2 / (4 * Real.pi)) *
        ∑ m ∈ F, (‖Ahat 0 m‖ ^ 2 + ‖Ahat 1 m‖ ^ 2) : ℝ) : ℂ)))
      atTop (nhds ((qed2DetWeightCutoff e N ω : ℝ) : ℂ)) := by
  intro F Ahat
  have hF0 : (0, 0) ∉ F := Finset.notMem_erase (0, 0) (box2D N)
  have hφ_supp : ∀ m ∉ F, realToComplexMode N ω m = 0 := fun m hm => by
    unfold realToComplexMode; rw [if_neg hm]
  have hlim := tendsto_exactRegBerezinDet_hodge e F hF0 χhat (realToComplexMode N ω)
    hχ_supp hφ_supp hχ_real (realToComplexMode_real N ω)
  rw [hodge_grad_energy_real_eq_complex N ω, ← Complex.ofReal_exp] at hlim
  exact hlim

/-! ### 2. Free 2D Euclidean Maxwell Gaussian Measure on `T²` -/

/-- Free 2D Euclidean Maxwell Hodge-scalar mode variance `λ_k⁻²` for `k ≠ (0, 0)` (and `0` at `k = 0`),
corresponding to the Maxwell action `(1/2) ∫ F_{01}² = (1/2) ∑_{k ≠ 0} λ_k² ω_k²`. -/
def maxwellHodgeVar (k : ℤ × ℤ) : ℝ≥0 :=
  if k = (0, 0) then 0 else ⟨((lapEig k) ^ 2)⁻¹, inv_nonneg.mpr (sq_nonneg _)⟩

theorem maxwellHodgeVar_coe (k : ℤ × ℤ) :
    (maxwellHodgeVar k : ℝ) = if k = (0, 0) then 0 else ((lapEig k) ^ 2)⁻¹ := by
  by_cases hk : k = (0, 0) <;> simp [maxwellHodgeVar, hk]
  rfl

theorem maxwellHodgeVar_pos {k : ℤ × ℤ} (hk : k ≠ (0, 0)) : 0 < (maxwellHodgeVar k : ℝ) := by
  rw [maxwellHodgeVar_coe, if_neg hk]; exact inv_pos.mpr (sq_pos_of_pos (lapEig_pos hk))

/-- Free 2D Euclidean Maxwell probability measure on zero-flux non-constant Hodge modes `GFFSample`. -/
def maxwellGaugeMeasure : Measure GFFSample :=
  Measure.infinitePi (fun k : ℤ × ℤ => gaussianReal 0 (maxwellHodgeVar k))

instance instIsProbabilityMeasure_maxwellGaugeMeasure :
    IsProbabilityMeasure maxwellGaugeMeasure := by
  unfold maxwellGaugeMeasure; infer_instance

theorem maxwellGaugeMeasure_map_eval (k : ℤ × ℤ) :
    maxwellGaugeMeasure.map (fun ω => ω k) = gaussianReal 0 (maxwellHodgeVar k) :=
  Measure.infinitePi_map_eval (fun j => gaussianReal 0 (maxwellHodgeVar j)) k

theorem maxwellGauge_iIndepFun :
    iIndepFun (fun (k : ℤ × ℤ) (ω : GFFSample) => ω k) maxwellGaugeMeasure :=
  iIndepFun_infinitePi (P := fun k => gaussianReal 0 (maxwellHodgeVar k))
    (X := fun _ x => x) (fun _ => measurable_id)

/-- Exact pure 2D Maxwell white-noise variance: `E_{Maxwell}[(λ_k φ_k)²] = 1` for every `k ≠ (0, 0)`. -/
theorem maxwell_fieldStrength_mode_var {k : ℤ × ℤ} (hk : k ≠ (0, 0)) :
    ∫ ω, (lapEig k * ω k) ^ 2 ∂maxwellGaugeMeasure = 1 := by
  have hvar : variance (fun ω : GFFSample => ω k) maxwellGaugeMeasure = (maxwellHodgeVar k : ℝ) := by
    rw [← variance_id_map (measurable_pi_apply k).aemeasurable, maxwellGaugeMeasure_map_eval,
      variance_id_gaussianReal]
  have hmean : ∫ ω, ω k ∂maxwellGaugeMeasure = 0 := by
    have h := integral_map (μ := maxwellGaugeMeasure) (φ := fun ω : GFFSample => ω k)
      (measurable_pi_apply k).aemeasurable
      (aestronglyMeasurable_id (μ := maxwellGaugeMeasure.map _))
    rw [maxwellGaugeMeasure_map_eval] at h; simpa using h.symm.trans integral_id_gaussianReal
  rw [variance_eq_integral (measurable_pi_apply k).aemeasurable, hmean] at hvar
  have hsq : ∫ ω, (ω k) ^ 2 ∂maxwellGaugeMeasure = ((lapEig k) ^ 2)⁻¹ := by
    simpa [maxwellHodgeVar_coe, hk] using hvar
  have hrew : (fun ω : GFFSample => (lapEig k * ω k) ^ 2) = fun ω => (lapEig k) ^ 2 * (ω k) ^ 2 :=
    funext fun _ => by ring
  rw [hrew, integral_const_mul, hsq, mul_inv_cancel₀ (pow_ne_zero 2 (lapEig_pos hk).ne')]

/-! ### 3. Exact 1D Gaussian Quadratic Tilt & Finite-Box Cylinder Identities -/

private lemma gaussianPDFReal_quad_tilt {v : ℝ≥0} (hv : 0 < (v : ℝ)) {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    let v' : ℝ≥0 := ⟨(v : ℝ) / (1 + a * (v : ℝ)), by positivity⟩
    gaussianPDFReal 0 v x * (Real.sqrt (1 + a * (v : ℝ)) * Real.exp (-(1 / 2) * a * x ^ 2)) =
      gaussianPDFReal 0 v' x := by
  intro v'
  have hden : 0 < 1 + a * (v : ℝ) := by positivity
  have hv'coe : (v' : ℝ) = (v : ℝ) / (1 + a * (v : ℝ)) := rfl
  unfold gaussianPDFReal
  rw [hv'coe, sub_zero]
  have hsqrt : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.sqrt (1 + a * (v : ℝ)) =
      (Real.sqrt (2 * Real.pi * ((v : ℝ) / (1 + a * (v : ℝ)))))⁻¹ := by
    rw [show 2 * Real.pi * ((v : ℝ) / (1 + a * (v : ℝ))) = (2 * Real.pi * (v : ℝ)) / (1 + a * (v : ℝ)) by ring,
      Real.sqrt_div (by positivity), inv_div, div_eq_inv_mul, mul_comm]
  have hexp : Real.exp (-x ^ 2 / (2 * (v : ℝ))) * Real.exp (-(1 / 2) * a * x ^ 2) =
      Real.exp (-x ^ 2 / (2 * ((v : ℝ) / (1 + a * (v : ℝ))))) := by
    rw [← Real.exp_add]; congr 1
    field_simp [hv.ne', hden.ne']; ring
  calc (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (v : ℝ))) *
        (Real.sqrt (1 + a * (v : ℝ)) * Real.exp (-(1 / 2) * a * x ^ 2))
      = ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.sqrt (1 + a * (v : ℝ))) *
        (Real.exp (-x ^ 2 / (2 * (v : ℝ))) * Real.exp (-(1 / 2) * a * x ^ 2)) := by ring
    _ = _ := by rw [hsqrt, hexp]

theorem integral_gaussianReal_quad_tilt_indicator {v : ℝ≥0} (hv : 0 < (v : ℝ))
    {a : ℝ} (ha : 0 ≤ a) {s : Set ℝ} (hs : MeasurableSet s) :
    let v' : ℝ≥0 := ⟨(v : ℝ) / (1 + a * (v : ℝ)), by positivity⟩
    ∫ x, s.indicator (fun _ => (1 : ℝ)) x *
        (Real.sqrt (1 + a * (v : ℝ)) * Real.exp (-(1 / 2) * a * x ^ 2))
      ∂(gaussianReal 0 v) = (gaussianReal 0 v').real s := by
  intro v'
  have hv_ne : v ≠ 0 := by intro h; rw [h] at hv; simp at hv
  have hv'_pos : 0 < (v' : ℝ) := div_pos hv (by positivity)
  have hv'_ne : v' ≠ 0 := by intro h; rw [h] at hv'_pos; simp at hv'_pos
  rw [gaussianReal_of_var_ne_zero 0 hv_ne,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 v)
      (ae_of_all _ fun x => gaussianPDF_lt_top),
    Measure.real_def, gaussianReal_of_var_ne_zero 0 hv'_ne, withDensity_apply _ hs]
  have hpt : ∀ x : ℝ, (gaussianPDF 0 v x).toReal •
      (s.indicator (fun _ => (1 : ℝ)) x * (Real.sqrt (1 + a * (v : ℝ)) * Real.exp (-(1 / 2) * a * x ^ 2))) =
      s.indicator (fun x => gaussianPDFReal 0 v' x) x := fun x => by
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v x), smul_eq_mul]
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem hx, one_mul, gaussianPDFReal_quad_tilt hv ha x]; rfl
    · simp [Set.indicator_of_notMem hx]
  simp_rw [hpt]
  rw [integral_indicator hs, ← ENNReal.toReal_ofReal (setIntegral_nonneg hs fun _ _ => gaussianPDFReal_nonneg 0 v' _),
    ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 v').integrableOn
      (ae_of_all _ fun _ => gaussianPDFReal_nonneg 0 v' _)]
  rfl

theorem integral_gaussianReal_quad_tilt_sq {v : ℝ≥0} (hv : 0 < (v : ℝ))
    {a : ℝ} (ha : 0 ≤ a) :
    ∫ x, (Real.sqrt (1 + a * (v : ℝ)) * Real.exp (-(1 / 2) * a * x ^ 2)) ^ 2 ∂(gaussianReal 0 v) =
      (1 + a * (v : ℝ)) / Real.sqrt (1 + 2 * a * (v : ℝ)) ∧
    (1 + a * (v : ℝ)) / Real.sqrt (1 + 2 * a * (v : ℝ)) ≤ Real.exp ((a * (v : ℝ)) ^ 2 / 2) := by
  have h1 : 0 < 1 + a * (v : ℝ) := by positivity
  have h2 : 0 < 1 + 2 * a * (v : ℝ) := by positivity
  have hrew : (fun x : ℝ => (Real.sqrt (1 + a * (v : ℝ)) * Real.exp (-(1 / 2) * a * x ^ 2)) ^ 2) =
      fun x => ((1 + a * (v : ℝ)) / Real.sqrt (1 + 2 * a * (v : ℝ))) *
        (Real.sqrt (1 + (2 * a) * (v : ℝ)) * Real.exp (-(1 / 2) * (2 * a) * x ^ 2)) := funext fun x => by
    rw [mul_pow, Real.sq_sqrt h1.le, ← Real.exp_nat_mul]
    have hsne : Real.sqrt (1 + 2 * a * (v : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
    have hmul : 1 + 2 * a * (v : ℝ) = 1 + (2 * a) * (v : ℝ) := by ring
    have hexp : (2 : ℕ) * (-(1 / 2) * a * x ^ 2) = -(1 / 2) * (2 * a) * x ^ 2 := by push_cast; ring
    rw [hexp, ← hmul]; field_simp [hsne]
  have hint1 : ∫ x, (Real.sqrt (1 + (2 * a) * (v : ℝ)) * Real.exp (-(1 / 2) * (2 * a) * x ^ 2))
      ∂(gaussianReal 0 v) = 1 := by
    let v₂ : ℝ≥0 := ⟨(v : ℝ) / (1 + (2 * a) * (v : ℝ)), by positivity⟩
    have h := integral_gaussianReal_quad_tilt_indicator hv (show 0 ≤ 2 * a by linarith) MeasurableSet.univ
    change ∫ x, Set.univ.indicator (fun _ => (1 : ℝ)) x *
        (Real.sqrt (1 + (2 * a) * (v : ℝ)) * Real.exp (-(1 / 2) * (2 * a) * x ^ 2))
        ∂(gaussianReal 0 v) = (gaussianReal 0 v₂).real Set.univ at h
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one] at h
    simpa [Set.indicator_univ] using h
  refine ⟨?_, ?_⟩
  · rw [hrew, integral_const_mul, hint1, mul_one]
  · set u : ℝ := a * (v : ℝ)
    have hu : 0 ≤ u := by positivity
    have h2u : 2 * a * (v : ℝ) = 2 * u := by dsimp [u]; ring
    rw [h2u]
    have hsq_le : ((1 + u) / Real.sqrt (1 + 2 * u)) ^ 2 ≤ (Real.exp (u ^ 2 / 2)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + 2 * u), ← Real.exp_nat_mul,
        show (2 : ℕ) * (u ^ 2 / 2) = u ^ 2 by push_cast; ring]
      have hfrac : (1 + u) ^ 2 / (1 + 2 * u) ≤ 1 + u ^ 2 := by
        rw [div_le_iff₀ (by positivity : 0 < 1 + 2 * u)]
        nlinarith [sq_nonneg u]
      exact hfrac.trans (by linarith [Real.add_one_le_exp (u ^ 2)])
    nlinarith [div_nonneg (by positivity : 0 ≤ 1 + u) (Real.sqrt_nonneg (1 + 2 * u)),
      Real.exp_pos (u ^ 2 / 2)]

/-- Single-mode normalized fermion determinant tilt factor on mode `k`. -/
def qed2ModeTilt (e : ℝ) (k : ℤ × ℤ) (x : ℝ) : ℝ :=
  if k = (0, 0) then 1
  else Real.sqrt (1 + schwingerMass e ^ 2 / lapEig k) *
    Real.exp (-(1 / 2) * (schwingerMass e ^ 2 * lapEig k) * x ^ 2)

/-- Exact UV-cutoff fermion-determinant partition function under `maxwellGaugeMeasure`:
`Z_N = ∏_{k ∈ box2D N \ {0}} (1 + m_γ² / λ_k)^{-1/2}`. -/
def qed2PartitionCutoff (e : ℝ) (N : ℕ) : ℝ :=
  ∏ k ∈ (box2D N).erase (0, 0), (Real.sqrt (1 + schwingerMass e ^ 2 / lapEig k))⁻¹

theorem qed2PartitionCutoff_pos (e : ℝ) (N : ℕ) : 0 < qed2PartitionCutoff e N :=
  Finset.prod_pos fun k _ => inv_pos.mpr (Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg _) (lapEig_nonneg k))))

/-- Normalized UV-cutoff Radon–Nikodym density `ρ_N(ω) = Z_N⁻¹ * det_reg(D(A_N))`. -/
def qed2DensityCutoff (e : ℝ) (N : ℕ) (ω : GFFSample) : ℝ :=
  (qed2PartitionCutoff e N)⁻¹ * qed2DetWeightCutoff e N ω

theorem qed2DensityCutoff_eq_prod (e : ℝ) (N : ℕ) (ω : GFFSample) :
    qed2DensityCutoff e N ω = ∏ k ∈ box2D N, qed2ModeTilt e k (ω k) := by
  unfold qed2DensityCutoff qed2PartitionCutoff qed2DetWeightCutoff
  rw [← Finset.mul_prod_erase _ _ (zero_mem_box2D N),
    show qed2ModeTilt e (0, 0) (ω (0, 0)) = 1 by simp [qed2ModeTilt], one_mul,
    ← Finset.add_sum_erase _ _ (zero_mem_box2D N), lapEig_zero, zero_mul, zero_add,
    Finset.mul_sum, Real.exp_sum, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk0 : k ≠ (0, 0) := (Finset.mem_erase.mp hk).1
  unfold qed2ModeTilt; rw [if_neg hk0, inv_inv]
  congr 2; rw [schwingerMass_sq]; ring

theorem qed2ModeTilt_nonneg (e : ℝ) (k : ℤ × ℤ) (x : ℝ) : 0 ≤ qed2ModeTilt e k x := by
  unfold qed2ModeTilt; split_ifs
  · exact zero_le_one
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

theorem qed2ModeTilt_le (e : ℝ) (k : ℤ × ℤ) (x : ℝ) :
    qed2ModeTilt e k x ≤ Real.sqrt (1 + schwingerMass e ^ 2 / lapEig k) := by
  unfold qed2ModeTilt; split_ifs with hk
  · subst hk; simp [lapEig_zero]
  · have hnonpos : -(1 / 2) * (schwingerMass e ^ 2 * lapEig k) * x ^ 2 ≤ 0 := by
      have hnn := mul_nonneg (mul_nonneg (sq_nonneg (schwingerMass e)) (lapEig_nonneg k)) (sq_nonneg x)
      linarith
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr hnonpos)

theorem qed2DensityCutoff_nonneg (e : ℝ) (N : ℕ) (ω : GFFSample) :
    0 ≤ qed2DensityCutoff e N ω := by
  rw [qed2DensityCutoff_eq_prod]
  exact Finset.prod_nonneg fun k _ => qed2ModeTilt_nonneg e k (ω k)

theorem measurable_qed2DensityCutoff (e : ℝ) (N : ℕ) : Measurable (qed2DensityCutoff e N) := by
  have heq : qed2DensityCutoff e N = fun ω => ∏ k ∈ box2D N, qed2ModeTilt e k (ω k) :=
    funext (qed2DensityCutoff_eq_prod e N)
  rw [heq]
  refine Finset.measurable_prod _ fun k _ => ?_
  have hc : Continuous (qed2ModeTilt e k) := by unfold qed2ModeTilt; split_ifs <;> fun_prop
  exact hc.measurable.comp (measurable_pi_apply k)

theorem memLp_qed2DensityCutoff (e : ℝ) (N : ℕ) :
    MemLp (qed2DensityCutoff e N) 2 maxwellGaugeMeasure := by
  let B : ℝ := ∏ k ∈ box2D N, Real.sqrt (1 + schwingerMass e ^ 2 / lapEig k)
  refine MemLp.of_bound (measurable_qed2DensityCutoff e N).aestronglyMeasurable B
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (qed2DensityCutoff_nonneg e N ω), qed2DensityCutoff_eq_prod]
  exact Finset.prod_le_prod (fun k _ => qed2ModeTilt_nonneg e k (ω k)) fun k _ => qed2ModeTilt_le e k (ω k)

theorem integral_modeTilt_indicator (e : ℝ) (he : e ≠ 0) (k : ℤ × ℤ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x, s.indicator (fun _ => (1 : ℝ)) x * qed2ModeTilt e k x
      ∂(gaussianReal 0 (maxwellHodgeVar k)) =
    (gaussianReal 0 (schwingerHodgeVar e he k)).real s := by
  by_cases hk : k = (0, 0)
  · subst hk
    simp only [qed2ModeTilt, ↓reduceIte, mul_one, maxwellHodgeVar, schwingerHodgeVar,
      gaussianReal_zero_var]
    rw [integral_dirac, Measure.real_def, Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : ℝ) ∈ s <;> simp [h0]
  · have hv : 0 < (maxwellHodgeVar k : ℝ) := maxwellHodgeVar_pos hk
    have ha : 0 ≤ schwingerMass e ^ 2 * lapEig k := mul_nonneg (sq_nonneg _) (lapEig_nonneg k)
    have hprod_eq : (schwingerMass e ^ 2 * lapEig k) * (maxwellHodgeVar k : ℝ) =
        schwingerMass e ^ 2 / lapEig k := by
      rw [maxwellHodgeVar_coe, if_neg hk]; field_simp [(lapEig_pos hk).ne']
    have hv'_eq : (⟨(maxwellHodgeVar k : ℝ) / (1 + (schwingerMass e ^ 2 * lapEig k) * (maxwellHodgeVar k : ℝ)),
        by positivity⟩ : ℝ≥0) = schwingerHodgeVar e he k := by
      apply NNReal.eq
      change (maxwellHodgeVar k : ℝ) / (1 + (schwingerMass e ^ 2 * lapEig k) * (maxwellHodgeVar k : ℝ)) =
        (schwingerHodgeVar e he k : ℝ)
      rw [schwingerHodgeVar_coe, if_neg hk, hprod_eq, maxwellHodgeVar_coe, if_neg hk, gffEig_eq_lapEig_add]
      have hl : lapEig k ≠ 0 := (lapEig_pos hk).ne'
      have hg : lapEig k + schwingerMass e ^ 2 ≠ 0 := (add_pos (lapEig_pos hk)
        (sq_pos_of_pos (schwingerMass_pos he))).ne'
      field_simp [hl, hg]
    have hres := integral_gaussianReal_quad_tilt_indicator hv ha hs
    dsimp only at hres
    rw [hv'_eq] at hres
    rw [← hres]
    congr 1; ext x; simp [qed2ModeTilt, hk, hprod_eq]

theorem integral_modeTilt_one (e : ℝ) (he : e ≠ 0) (k : ℤ × ℤ) :
    ∫ x, qed2ModeTilt e k x ∂(gaussianReal 0 (maxwellHodgeVar k)) = 1 := by
  have h := integral_modeTilt_indicator e he k MeasurableSet.univ
  simpa [Measure.real_def] using h

theorem integral_modeTilt_sq (e : ℝ) (k : ℤ × ℤ) :
    1 ≤ ∫ x, (qed2ModeTilt e k x) ^ 2 ∂(gaussianReal 0 (maxwellHodgeVar k)) ∧
    ∫ x, (qed2ModeTilt e k x) ^ 2 ∂(gaussianReal 0 (maxwellHodgeVar k)) ≤
      Real.exp ((if k = (0, 0) then 0 else schwingerMass e ^ 2 / lapEig k) ^ 2 / 2) := by
  by_cases hk : k = (0, 0)
  · subst hk; simp [qed2ModeTilt]
  · have hv : 0 < (maxwellHodgeVar k : ℝ) := maxwellHodgeVar_pos hk
    have ha : 0 ≤ schwingerMass e ^ 2 * lapEig k := mul_nonneg (sq_nonneg _) (lapEig_nonneg k)
    have hprod_eq : (schwingerMass e ^ 2 * lapEig k) * (maxwellHodgeVar k : ℝ) =
        schwingerMass e ^ 2 / lapEig k := by
      rw [maxwellHodgeVar_coe, if_neg hk]; field_simp [(lapEig_pos hk).ne']
    obtain ⟨heq, hle⟩ := integral_gaussianReal_quad_tilt_sq hv ha
    have hmul : 2 * (schwingerMass e ^ 2 * lapEig k) * (maxwellHodgeVar k : ℝ) =
        2 * (schwingerMass e ^ 2 / lapEig k) := by linarith
    rw [hprod_eq, hmul] at heq hle
    have hrew : ∫ x, (qed2ModeTilt e k x) ^ 2 ∂(gaussianReal 0 (maxwellHodgeVar k)) =
        (1 + schwingerMass e ^ 2 / lapEig k) / Real.sqrt (1 + 2 * (schwingerMass e ^ 2 / lapEig k)) := by
      rw [show qed2ModeTilt e k = fun x => Real.sqrt (1 + schwingerMass e ^ 2 / lapEig k) *
        Real.exp (-(1 / 2) * (schwingerMass e ^ 2 * lapEig k) * x ^ 2) from funext fun x => by
          simp [qed2ModeTilt, hk]]
      exact heq
    rw [hrew, if_neg hk]
    refine ⟨?_, hle⟩
    set u := schwingerMass e ^ 2 / lapEig k
    have hu : 0 ≤ u := div_nonneg (sq_nonneg _) (lapEig_nonneg k)
    rw [one_le_div (Real.sqrt_pos.mpr (by linarith))]
    have hsq : (Real.sqrt (1 + 2 * u)) ^ 2 ≤ (1 + u) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; nlinarith [sq_nonneg u]
    nlinarith [Real.sqrt_nonneg (1 + 2 * u)]

/-- Exact box-cylinder integral of `qed2DensityCutoff e N` for all `N` covering `s`. -/
theorem integral_qed2DensityCutoff_pi (e : ℝ) (he : e ≠ 0) {s : Finset (ℤ × ℤ)}
    {t : (ℤ × ℤ) → Set ℝ} (ht : ∀ k, MeasurableSet (t k)) {N : ℕ} (hsN : s ⊆ box2D N) :
    ∫ ω in Set.pi (s : Set (ℤ × ℤ)) t, qed2DensityCutoff e N ω ∂maxwellGaugeMeasure =
      ∏ k ∈ s, (gaussianReal 0 (schwingerHodgeVar e he k)).real (t k) := by
  have hpi_meas : MeasurableSet (Set.pi (s : Set (ℤ × ℤ)) t) :=
    MeasurableSet.pi s.countable_toSet fun k _ => ht k
  rw [← integral_indicator hpi_meas]
  have hfac : ∀ ω : GFFSample,
      (Set.pi (s : Set (ℤ × ℤ)) t).indicator (qed2DensityCutoff e N) ω =
      ∏ k : box2D N,
        ((if k.1 ∈ s then (t k.1).indicator (fun _ => (1 : ℝ)) (ω k.1) else 1) *
          qed2ModeTilt e k.1 (ω k.1)) := fun ω => by
    rw [Finset.prod_mul_distrib,
      show ∏ k : box2D N, qed2ModeTilt e k.1 (ω k.1) = qed2DensityCutoff e N ω by
        rw [Finset.univ_eq_attach, Finset.prod_attach (box2D N) (fun k => qed2ModeTilt e k (ω k)),
          ← qed2DensityCutoff_eq_prod]]
    by_cases hmem : ω ∈ Set.pi (s : Set (ℤ × ℤ)) t
    · rw [Set.indicator_of_mem hmem]
      have h1 : ∏ k : box2D N, (if k.1 ∈ s then (t k.1).indicator (fun _ => (1 : ℝ)) (ω k.1) else 1) = 1 :=
        Finset.prod_eq_one fun k _ => by
          split_ifs with hks
          · exact Set.indicator_of_mem (hmem k.1 hks) _
          · rfl
      rw [h1, one_mul]
    · rw [Set.indicator_of_notMem hmem]
      simp only [Set.mem_pi, Finset.mem_coe, not_forall] at hmem
      rcases hmem with ⟨k, hks, hkt⟩
      have h0 : ∏ j : box2D N, (if j.1 ∈ s then (t j.1).indicator (fun _ => (1 : ℝ)) (ω j.1) else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨k, hsN hks⟩ : box2D N)) (by
          simp [hks, Set.indicator_of_notMem hkt])
      rw [h0, zero_mul]
  simp_rw [hfac]
  rw [(maxwellGauge_iIndepFun.precomp Subtype.val_injective).integral_fun_prod_comp
      (f := fun (k : box2D N) (x : ℝ) =>
        (if k.1 ∈ s then (t k.1).indicator (fun _ => (1 : ℝ)) x else 1) * qed2ModeTilt e k.1 x)
      (fun k => (measurable_pi_apply k.1).aemeasurable)
      (fun k => by
        have hm1 : Measurable (fun x : ℝ => if k.1 ∈ s then (t k.1).indicator (fun _ => (1 : ℝ)) x else 1) := by
          split_ifs
          · exact measurable_const.indicator (ht k.1)
          · exact measurable_const
        have hm2 : Measurable (qed2ModeTilt e k.1) := by
          unfold qed2ModeTilt; split_ifs <;> fun_prop
        exact (hm1.mul hm2).aestronglyMeasurable)]
  have h1d : ∀ k : box2D N,
      ∫ ω, ((if k.1 ∈ s then (t k.1).indicator (fun _ => (1 : ℝ)) (ω k.1) else 1) *
        qed2ModeTilt e k.1 (ω k.1)) ∂maxwellGaugeMeasure =
      if k.1 ∈ s then (gaussianReal 0 (schwingerHodgeVar e he k.1)).real (t k.1) else 1 := fun k => by
    have hmap := integral_map (μ := maxwellGaugeMeasure) (φ := fun ω : GFFSample => ω k.1)
      (measurable_pi_apply k.1).aemeasurable
      (by
        have hm1 : Measurable (fun x : ℝ => if k.1 ∈ s then (t k.1).indicator (fun _ => (1 : ℝ)) x else 1) := by
          split_ifs
          · exact measurable_const.indicator (ht k.1)
          · exact measurable_const
        have hm2 : Measurable (qed2ModeTilt e k.1) := by unfold qed2ModeTilt; split_ifs <;> fun_prop
        exact (hm1.mul hm2).aestronglyMeasurable)
    rw [maxwellGaugeMeasure_map_eval] at hmap
    dsimp only [Pi.mul_apply] at hmap
    rw [← hmap]
    split_ifs with hks
    · exact integral_modeTilt_indicator e he k.1 (ht k.1)
    · simpa using integral_modeTilt_one e he k.1
  simp_rw [h1d]
  rw [Finset.univ_eq_attach,
    Finset.prod_attach (box2D N) (fun k => if k ∈ s then (gaussianReal 0 (schwingerHodgeVar e he k)).real (t k) else 1),
    Finset.prod_ite_mem, Finset.inter_eq_right.mpr hsN]

end

end SymmetryPhysics.QFT2D.Schwinger2D
