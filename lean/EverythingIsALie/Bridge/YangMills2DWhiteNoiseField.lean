/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.YangMills2DWhiteNoiseBase
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 2D Continuum Abelian Yang–Mills Gauge Field, Axial-Gauge Stokes Theorem, and Wilson-Loop Area Law

Connects the 2D Gaussian white-noise curvature distribution `F` constructed in
`YangMills2DWhiteNoiseBase` to continuum `L²(T²)` test functions, axis-aligned rectangles in
`[0, 1]²`, the axial-gauge distributional 1-form `A = (0, A_y)`, and exact continuum Wilson-loop
expectations:

1. **Real `L²(T²)` Fourier isometry (`realFourierCoeffs`):** converts `UnitAddTorus.mFourierBasis`
   on `T² = UnitAddTorus (Fin 2)` into an `ℝ`-linear isometry
   `realFourierCoeffs : Lp ℝ 2 torusMeasure →ₗᵢ[ℝ] lp (fun _ : ℤ × ℤ => ℝ) 2`, preserving norms
   and inner products (Parseval identity).
2. **Continuum rectangles and Parseval area:** defines axis-aligned rectangles `UnitRect` inside
   `[0, 1]²`, embeds their indicator functions into `L²(T²)` and `ℓ²(ℤ × ℤ, ℝ)` (`rectCoeffs`),
   and proves `‖rectCoeffs R‖² = rectArea R` and exact orthogonality
   `inner ℝ (rectCoeffs R₁) (rectCoeffs R₂) = 0` for interior-disjoint rectangles.
3. **Axial-gauge 1-form `A = (0, A_y)` and exact Stokes theorems:** defines vertical edge line
   integrals `axialLineIntegral`, boundary circulation `axialCirculation R = wnPairing (rectCoeffs R)`,
   and the Volterra-adjoint distributional pairing `axialPotentialPairing`, proving both the exact
   stochastic Stokes theorem on rectangles `∮_{∂R} A = ⟨F, 1_R⟩` (`axial_stokes_rect`) and the
   distributional exterior-derivative identity `⟨d(0, A_y), ψ⟩ = ⟨F, ψ⟩`
   (`axial_distributional_exterior_deriv`), together with a concrete `C¹` test-function check.
4. **Exact continuum Wilson-loop area law and disjoint independence:** proves
   `whiteNoise_wilsonLoop_area_law` (`E[exp(i q ∮_{∂R} A)] = exp(-q² Area(R) / 2)`),
   `whiteNoise_disjoint_wilsonLoops_factorize`, and packages the full theory in
   `yang_mills_2d_white_noise_field_master`.
-/

namespace EverythingIsALie.Bridge.YangMills2DWhiteNoise

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Real `L²(T²)` Fourier Isometry from `UnitAddTorus.mFourierBasis` -/

/-- The 2-torus `T² = (ℝ / ℤ)²` realized as `UnitAddTorus (Fin 2)`. -/
abbrev Torus2D := UnitAddTorus (Fin 2)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Normalized Haar probability measure on `T² = UnitAddTorus (Fin 2)`. -/
abbrev torusMeasure : Measure Torus2D := volume

/-- Equivalence identifying `ℤ × ℤ` with `Fin 2 → ℤ`. -/
def modeIndex : (ℤ × ℤ) ≃ (Fin 2 → ℤ) where
  toFun k := ![k.1, k.2]
  invFun n := (n 0, n 1)
  left_inv k := by simp
  right_inv n := by ext i; fin_cases i <;> simp

private lemma modeIndex_neg (k : ℤ × ℤ) : modeIndex (-k) = -modeIndex k := by
  ext i; fin_cases i <;> simp [modeIndex]

/-- Strict lexicographic positive half-lattice in `ℤ × ℤ`, partitioning `(ℤ × ℤ) \ {(0, 0)}` into
opposite pairs `{k, -k}`. -/
def isPosMode (k : ℤ × ℤ) : Prop := 0 < k.1 ∨ (k.1 = 0 ∧ 0 < k.2)

instance : DecidablePred isPosMode := fun _ => inferInstanceAs (Decidable (_ ∨ _))

private lemma isPosMode_trichotomy (k : ℤ × ℤ) :
    (k = (0, 0) ∧ ¬ isPosMode k ∧ ¬ isPosMode (-k)) ∨
    (isPosMode k ∧ ¬ isPosMode (-k)) ∨
    (¬ isPosMode k ∧ isPosMode (-k)) := by
  rcases k with ⟨a, b⟩
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · right; right; exact ⟨by simp [isPosMode]; omega, by simp [isPosMode]; omega⟩
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · right; right; exact ⟨by simp [isPosMode]; omega, by simp [isPosMode]; omega⟩
    · left; simp [isPosMode]
    · right; left; exact ⟨by simp [isPosMode, hb], by simp [isPosMode]; omega⟩
  · right; left; exact ⟨by simp [isPosMode, ha], by simp [isPosMode]; omega⟩

/-- Real-to-complex isometric embedding `L²(T², ℝ) →ₗᵢ[ℝ] L²(T², ℂ)`. -/
def complexifyL2 : Lp ℝ 2 torusMeasure →ₗᵢ[ℝ] Lp ℂ 2 torusMeasure where
  toLinearMap := Complex.ofRealCLM.compLpₗ (p := 2) (μ := torusMeasure)
  norm_map' f := by
    simp only [ContinuousLinearMap.compLpₗ_apply, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with t ht
    rw [ht, Complex.ofRealCLM_apply, Complex.norm_real]

/-- Complex Fourier coefficient of a real `L²(T²)` function at mode `k ∈ ℤ × ℤ`. -/
def complexFourierCoeff (f : Lp ℝ 2 torusMeasure) (k : ℤ × ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff (complexifyL2 f) (modeIndex k)

private lemma complexFourierCoeff_eq_repr (f : Lp ℝ 2 torusMeasure) (k : ℤ × ℤ) :
    complexFourierCoeff f k = UnitAddTorus.mFourierBasis.repr (complexifyL2 f) (modeIndex k) :=
  (UnitAddTorus.mFourierBasis_repr (complexifyL2 f) (modeIndex k)).symm

private lemma complexFourierCoeff_neg (f : Lp ℝ 2 torusMeasure) (k : ℤ × ℤ) :
    complexFourierCoeff f (-k) = conj (complexFourierCoeff f k) := by
  unfold complexFourierCoeff
  rw [modeIndex_neg, UnitAddTorus.mFourierCoeff, UnitAddTorus.mFourierCoeff, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with t ht
  change (UnitAddTorus.mFourier (- -modeIndex k) t) * ((complexifyL2 f) t) =
    conj ((UnitAddTorus.mFourier (-modeIndex k) t) * ((complexifyL2 f) t))
  have hct : (complexifyL2 f) t = (f t : ℂ) := ht
  rw [hct, neg_neg, map_mul, ← UnitAddTorus.mFourier_neg, neg_neg, Complex.conj_ofReal]

private lemma complexFourierCoeff_zero_im (f : Lp ℝ 2 torusMeasure) :
    (complexFourierCoeff f (0, 0)).im = 0 := by
  have h := complexFourierCoeff_neg f (0, 0)
  have h0 : -((0, 0) : ℤ × ℤ) = (0, 0) := rfl
  rw [h0] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

/-- Real trigonometric Fourier coefficients of `f ∈ L²(T², ℝ)` indexed by `ℤ × ℤ`. -/
def realFourierCoeffFun (f : Lp ℝ 2 torusMeasure) (k : ℤ × ℤ) : ℝ :=
  if isPosMode k then Real.sqrt 2 * (complexFourierCoeff f k).re
  else if isPosMode (-k) then Real.sqrt 2 * (complexFourierCoeff f (-k)).im
  else (complexFourierCoeff f (0, 0)).re

private lemma realFourierCoeffFun_sq_pair (f : Lp ℝ 2 torusMeasure) (k : ℤ × ℤ) :
    (realFourierCoeffFun f k) ^ 2 + (realFourierCoeffFun f (-k)) ^ 2 =
      ‖complexFourierCoeff f k‖ ^ 2 + ‖complexFourierCoeff f (-k)‖ ^ 2 := by
  have hnorm_neg : ‖complexFourierCoeff f (-k)‖ = ‖complexFourierCoeff f k‖ := by
    rw [complexFourierCoeff_neg, RCLike.norm_conj]
  have hnsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h0 : -((0, 0) : ℤ × ℤ) = (0, 0) := rfl
  rcases isPosMode_trichotomy k with ⟨rfl, h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [realFourierCoeffFun, h1, h0, ↓reduceIte, hnsq, complexFourierCoeff_zero_im]
    ring
  · have hneg : - -k = k := neg_neg k
    simp only [realFourierCoeffFun, h1, h2, hneg, ↓reduceIte, hnorm_neg, hnsq]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    ring
  · simp only [realFourierCoeffFun, h1, h2, ↓reduceIte, hnorm_neg, hnsq]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), complexFourierCoeff_neg]
    simp only [Complex.conj_re, Complex.conj_im, neg_sq]
    ring

private lemma summable_complexFourierCoeff_sq (f : Lp ℝ 2 torusMeasure) :
    Summable (fun k : ℤ × ℤ => ‖complexFourierCoeff f k‖ ^ 2) :=
  modeIndex.summable_iff.mpr (UnitAddTorus.hasSum_sq_mFourierCoeff (complexifyL2 f)).summable

private lemma summable_realFourierCoeffFun_sq (f : Lp ℝ 2 torusMeasure) :
    Summable (fun k : ℤ × ℤ => (realFourierCoeffFun f k) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_)
    ((summable_complexFourierCoeff_sq f).mul_left 2)
  have hpair := realFourierCoeffFun_sq_pair f k
  have hnorm_neg : ‖complexFourierCoeff f (-k)‖ = ‖complexFourierCoeff f k‖ := by
    rw [complexFourierCoeff_neg, RCLike.norm_conj]
  rw [hnorm_neg] at hpair
  nlinarith [sq_nonneg (realFourierCoeffFun f (-k))]

private lemma memℓp_realFourierCoeffFun (f : Lp ℝ 2 torusMeasure) :
    Memℓp (realFourierCoeffFun f) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa [Real.norm_eq_abs, sq_abs] using summable_realFourierCoeffFun_sq f

private lemma tsum_sq_complexFourierCoeff (f : Lp ℝ 2 torusMeasure) :
    ∑' k : ℤ × ℤ, ‖complexFourierCoeff f k‖ ^ 2 = ‖f‖ ^ 2 := by
  have hparseval := (UnitAddTorus.hasSum_sq_mFourierCoeff (complexifyL2 f)).tsum_eq
  rw [show (∑' k : ℤ × ℤ, ‖complexFourierCoeff f k‖ ^ 2) =
      ∑' n : Fin 2 → ℤ, ‖UnitAddTorus.mFourierCoeff (complexifyL2 f) n‖ ^ 2 from
    modeIndex.tsum_eq (fun n => ‖UnitAddTorus.mFourierCoeff (complexifyL2 f) n‖ ^ 2),
    hparseval, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with t ht
  have hct : (complexifyL2 f) t = (f t : ℂ) := ht
  rw [hct, Complex.norm_real, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, pow_two]

private lemma tsum_eq_of_pair_sum_eq {α : Type*} [InvolutiveNeg α] (u v : α → ℝ)
    (hu : Summable u) (hv : Summable v) (hpair : ∀ k, u k + u (-k) = v k + v (-k)) :
    ∑' k, u k = ∑' k, v k := by
  have hu_neg : Summable (fun k => u (-k)) := (Equiv.neg α).summable_iff.mpr hu
  have hv_neg : Summable (fun k => v (-k)) := (Equiv.neg α).summable_iff.mpr hv
  have h1 : (∑' k, u k) + (∑' k, u (-k)) = (∑' k, v k) + (∑' k, v (-k)) := by
    rw [← hu.tsum_add hu_neg, ← hv.tsum_add hv_neg]
    exact tsum_congr hpair
  have hu_eq : (∑' k, u (-k)) = ∑' k, u k := (Equiv.neg α).tsum_eq u
  have hv_eq : (∑' k, v (-k)) = ∑' k, v k := (Equiv.neg α).tsum_eq v
  rw [hu_eq, hv_eq, ← two_mul, ← two_mul] at h1
  exact mul_left_cancel₀ two_ne_zero h1

/-- Exact real Parseval identity: `∑' k, (realFourierCoeffFun f k)² = ‖f‖²_{L²(T²)}`. -/
theorem tsum_sq_realFourierCoeffFun (f : Lp ℝ 2 torusMeasure) :
    ∑' k : ℤ × ℤ, (realFourierCoeffFun f k) ^ 2 = ‖f‖ ^ 2 :=
  (tsum_eq_of_pair_sum_eq
    (fun k => (realFourierCoeffFun f k) ^ 2)
    (fun k => ‖complexFourierCoeff f k‖ ^ 2)
    (summable_realFourierCoeffFun_sq f)
    (summable_complexFourierCoeff_sq f)
    (realFourierCoeffFun_sq_pair f)).trans (tsum_sq_complexFourierCoeff f)

/-- Real `L²(T²)` Fourier-coefficient linear isometry `L²(T², ℝ) →ₗᵢ[ℝ] ℓ²(ℤ × ℤ, ℝ)`. -/
def realFourierCoeffs : Lp ℝ 2 torusMeasure →ₗᵢ[ℝ] WhiteNoiseCoeff where
  toFun f := ⟨realFourierCoeffFun f, memℓp_realFourierCoeffFun f⟩
  map_add' f g := by
    ext k
    simp only [lp.coeFn_add, Pi.add_apply, realFourierCoeffFun, complexFourierCoeff_eq_repr,
      map_add, Complex.add_re, Complex.add_im]
    split_ifs <;> ring
  map_smul' r f := by
    ext k
    have hsm : ∀ m : ℤ × ℤ, complexFourierCoeff (r • f) m = (r : ℂ) * complexFourierCoeff f m := by
      intro m
      rw [complexFourierCoeff_eq_repr, complexFourierCoeff_eq_repr]
      have hcf : complexifyL2 (r • f) = (r : ℂ) • complexifyL2 f := by
        rw [map_smul]
        exact (Complex.coe_smul r (complexifyL2 f)).symm
      rw [hcf, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, realFourierCoeffFun,
      hsm, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero]
    split_ifs <;> ring
  norm_map' f := by
    let v : WhiteNoiseCoeff := ⟨realFourierCoeffFun f, memℓp_realFourierCoeffFun f⟩
    change ‖v‖ = ‖f‖
    have hsq : ‖v‖ ^ 2 = ‖f‖ ^ 2 := by
      have hs := lp.hasSum_inner (𝕜 := ℝ) v v
      have hts := hs.tsum_eq
      simp only [RCLike.inner_apply, conj_trivial, ← pow_two, real_inner_self_eq_norm_sq] at hts
      exact hts.symm.trans (tsum_sq_realFourierCoeffFun f)
    nlinarith [norm_nonneg v, norm_nonneg f]

/-! ### 2. Axis-Aligned Rectangles in `[0, 1]²`, Parseval Area, and Disjoint Orthogonality -/

/-- Axis-aligned rectangle `[x₁, x₂] × [y₁, y₂] ⊆ [0, 1]²`. -/
structure UnitRect where
  x₁ : ℝ
  x₂ : ℝ
  y₁ : ℝ
  y₂ : ℝ
  hx₁ : 0 ≤ x₁
  hx : x₁ ≤ x₂
  hx₂ : x₂ ≤ 1
  hy₁ : 0 ≤ y₁
  hy : y₁ ≤ y₂
  hy₂ : y₂ ≤ 1

/-- Continuum Euclidean area `(x₂ - x₁) * (y₂ - y₁)` of a rectangle `R ⊆ [0, 1]²`. -/
def rectArea (R : UnitRect) : ℝ := (R.x₂ - R.x₁) * (R.y₂ - R.y₁)

theorem rectArea_nonneg (R : UnitRect) : 0 ≤ rectArea R :=
  mul_nonneg (sub_nonneg.mpr R.hx) (sub_nonneg.mpr R.hy)

/-- Two rectangles in `[0, 1]²` are interior-disjoint if they are separated along either axis. -/
def UnitRect.Disjoint (R₁ R₂ : UnitRect) : Prop :=
  R₁.x₂ ≤ R₂.x₁ ∨ R₂.x₂ ≤ R₁.x₁ ∨ R₁.y₂ ≤ R₂.y₁ ∨ R₂.y₂ ≤ R₁.y₁

/-- Canonical `(0, 1]`-valued coordinates on `T² = UnitAddTorus (Fin 2)`. -/
def torusCoord (t : Torus2D) (i : Fin 2) : ℝ :=
  (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ) t).1 i

theorem torusCoord_mem_Ioc (t : Torus2D) (i : Fin 2) : torusCoord t i ∈ Set.Ioc (0 : ℝ) 1 := by
  simpa [torusCoord] using (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ) t).2 i

theorem measurable_torusCoord (i : Fin 2) : Measurable (fun t : Torus2D => torusCoord t i) :=
  (measurable_pi_apply i).comp
    (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ)).measurable)

private lemma torusCoord_mk_of_mem_Ioc {x : Fin 2 → ℝ} (hx : ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1)
    (i : Fin 2) : torusCoord (fun j => (x j : UnitAddCircle)) i = x i := by
  have hx' : ∀ j : Fin 2, x j ∈ Set.Ioc ((0 : Fin 2 → ℝ) j) ((0 : Fin 2 → ℝ) j + 1) := by
    simpa using hx
  have h := (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ)).apply_symm_apply ⟨x, hx'⟩
  exact congrFun (congrArg Subtype.val h) i

/-- Measurable rectangle subset `(x₁, x₂] × (y₁, y₂]` inside `T²` via `torusCoord`. -/
def rectSet (R : UnitRect) : Set Torus2D :=
  {t : Torus2D | torusCoord t 0 ∈ Set.Ioc R.x₁ R.x₂ ∧ torusCoord t 1 ∈ Set.Ioc R.y₁ R.y₂}

theorem measurableSet_rectSet (R : UnitRect) : MeasurableSet (rectSet R) :=
  (measurableSet_Ioc.preimage (measurable_torusCoord 0)).inter
    (measurableSet_Ioc.preimage (measurable_torusCoord 1))

theorem disjoint_rectSet_of_disjoint {R₁ R₂ : UnitRect} (h : R₁.Disjoint R₂) :
    Disjoint (rectSet R₁) (rectSet R₂) := by
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  rcases h with h | h | h | h
  · linarith [ht₁.1.2, ht₂.1.1]
  · linarith [ht₂.1.2, ht₁.1.1]
  · linarith [ht₁.2.2, ht₂.2.1]
  · linarith [ht₂.2.2, ht₁.2.1]

/-- Exact torus Haar measure of a rectangle equals its continuum Euclidean area:
`torusMeasure (rectSet R) = ENNReal.ofReal (rectArea R)`. -/
theorem torusMeasure_rectSet (R : UnitRect) :
    torusMeasure (rectSet R) = ENNReal.ofReal (rectArea R) := by
  have hbox : Set.univ.pi ![Set.Ioc R.x₁ R.x₂, Set.Ioc R.y₁ R.y₂] ⊆
      Set.univ.pi (fun _ : Fin 2 => Set.Ioc (0 : ℝ) 1) := by
    intro x hx i _
    have hi := hx i (Set.mem_univ i)
    fin_cases i
    · exact ⟨lt_of_le_of_lt R.hx₁ hi.1, le_trans hi.2 R.hx₂⟩
    · exact ⟨lt_of_le_of_lt R.hy₁ hi.1, le_trans hi.2 R.hy₂⟩
  rw [← lintegral_indicator_one (measurableSet_rectSet R),
    UnitAddTorus.lintegral_preimage _ (0 : Fin 2 → ℝ)]
  simp only [Pi.zero_apply, zero_add]
  have hdom : {x : Fin 2 → ℝ | ∀ i : Fin 2, x i ∈ Set.Ioc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin 2 => Set.Ioc (0 : ℝ) 1) := by
    ext x; simp
  have heq : Set.EqOn
      (fun x : Fin 2 → ℝ => (rectSet R).indicator (1 : Torus2D → ℝ≥0∞) (fun i => x i))
      ((Set.univ.pi ![Set.Ioc R.x₁ R.x₂, Set.Ioc R.y₁ R.y₂]).indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞))
      (Set.univ.pi (fun _ : Fin 2 => Set.Ioc (0 : ℝ) 1)) := by
    intro x hx
    have hx' : ∀ i : Fin 2, x i ∈ Set.Ioc (0 : ℝ) 1 := fun i => hx i (Set.mem_univ i)
    have hmem : (fun i => (x i : UnitAddCircle)) ∈ rectSet R ↔
        x ∈ Set.univ.pi ![Set.Ioc R.x₁ R.x₂, Set.Ioc R.y₁ R.y₂] := by
      simp only [rectSet, Set.mem_ofPred_eq, torusCoord_mk_of_mem_Ioc hx', Set.mem_univ_pi,
        Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only
    by_cases hmx : x ∈ Set.univ.pi ![Set.Ioc R.x₁ R.x₂, Set.Ioc R.y₁ R.y₂]
    · rw [Set.indicator_of_mem (hmem.mpr hmx), Set.indicator_of_mem hmx]; rfl
    · rw [Set.indicator_of_notMem (mt hmem.mp hmx), Set.indicator_of_notMem hmx]
  rw [hdom, setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) heq]
  have hmeas_box : MeasurableSet (Set.univ.pi ![Set.Ioc R.x₁ R.x₂, Set.Ioc R.y₁ R.y₂]) :=
    MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Ioc
  rw [lintegral_indicator_one hmeas_box, Measure.restrict_apply hmeas_box,
    Set.inter_eq_left.mpr hbox,
    show (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) from rfl,
    Measure.pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Ioc]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr R.hx)]
  rfl

/-- `L²(T², ℝ)` indicator function of a rectangle `R ⊆ [0, 1]²`. -/
def rectIndicatorLp (R : UnitRect) : Lp ℝ 2 torusMeasure :=
  indicatorConstLp 2 (measurableSet_rectSet R) (measure_ne_top torusMeasure _) (1 : ℝ)

theorem rectIndicatorLp_coeFn (R : UnitRect) :
    (rectIndicatorLp R : Torus2D → ℝ) =ᵐ[torusMeasure] (rectSet R).indicator (1 : Torus2D → ℝ) :=
  indicatorConstLp_coeFn

/-- Real `ℓ²(ℤ × ℤ, ℝ)` Fourier coefficients of the indicator `1_R` of a rectangle `R ⊆ [0, 1]²`. -/
def rectCoeffs (R : UnitRect) : WhiteNoiseCoeff :=
  realFourierCoeffs (rectIndicatorLp R)

/-- **Exact Parseval area identity for rectangles:** `‖rectCoeffs R‖² = rectArea R`. -/
theorem norm_sq_rectCoeffs (R : UnitRect) : ‖rectCoeffs R‖ ^ 2 = rectArea R := by
  rw [rectCoeffs, realFourierCoeffs.norm_map, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun t : Torus2D => inner ℝ (rectIndicatorLp R t) (rectIndicatorLp R t))
      =ᵐ[torusMeasure] (rectSet R).indicator (1 : Torus2D → ℝ) := by
    filter_upwards [rectIndicatorLp_coeFn R] with t ht
    rw [ht]
    by_cases hmem : t ∈ rectSet R
    · simp [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem hmem]
  rw [integral_congr_ae hae, integral_indicator_one (measurableSet_rectSet R),
    Measure.real_def, torusMeasure_rectSet, ENNReal.toReal_ofReal (rectArea_nonneg R)]

/-- **Exact orthogonality for interior-disjoint rectangles:**
`inner ℝ (rectCoeffs R₁) (rectCoeffs R₂) = 0`. -/
theorem inner_rectCoeffs_eq_zero_of_disjoint {R₁ R₂ : UnitRect} (hdisj : R₁.Disjoint R₂) :
    inner ℝ (rectCoeffs R₁) (rectCoeffs R₂) = 0 := by
  rw [rectCoeffs, rectCoeffs, realFourierCoeffs.inner_map_map, L2.inner_def]
  have hd := disjoint_rectSet_of_disjoint hdisj
  have hae : (fun t : Torus2D => inner ℝ (rectIndicatorLp R₁ t) (rectIndicatorLp R₂ t))
      =ᵐ[torusMeasure] fun _ => (0 : ℝ) := by
    filter_upwards [rectIndicatorLp_coeFn R₁, rectIndicatorLp_coeFn R₂] with t ht₁ ht₂
    rw [ht₁, ht₂]
    by_cases h1 : t ∈ rectSet R₁
    · simp [Set.indicator_of_mem h1, Set.indicator_of_notMem (Set.disjoint_left.mp hd h1)]
    · simp [Set.indicator_of_notMem h1]
  rw [integral_congr_ae hae, integral_zero]

/-! ### 3. Axial-Gauge 1-Form `A = (0, A_y)` and Exact Stochastic & Distributional Stokes Theorems -/

/-- Base rectangle `[0, x] × [y₁, y₂]` supporting the axial-gauge vertical line integral
`∫_{y₁}^{y₂} A_y(x, y) dy = ∫_0^x ∫_{y₁}^{y₂} F(u, y) du dy`. -/
def baseRect (x y₁ y₂ : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (hy₀ : 0 ≤ y₁) (hy : y₁ ≤ y₂) (hy₁ : y₂ ≤ 1) : UnitRect :=
  ⟨0, x, y₁, y₂, le_rfl, hx₀, hx₁, hy₀, hy, hy₁⟩

/-- Axial-gauge vertical line integral `∫_{y₁}^{y₂} A_y(x, y) dy` for the distributional 1-form
`A = (0, A_y)` with `A_y(x, y) = ∫_0^x F(u, y) du`. -/
def axialLineIntegral (x y₁ y₂ : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (hy₀ : 0 ≤ y₁) (hy : y₁ ≤ y₂) (hy₁ : y₂ ≤ 1) : Lp ℝ 2 whiteNoiseMeasure :=
  wnPairing (rectCoeffs (baseRect x y₁ y₂ hx₀ hx₁ hy₀ hy hy₁))

/-- Axial-gauge boundary circulation `∮_{∂R} A = ⟨F, 1_R⟩` around a rectangle `R ⊆ [0, 1]²`. -/
def axialCirculation (R : UnitRect) : Lp ℝ 2 whiteNoiseMeasure :=
  wnPairing (rectCoeffs R)

/-- **Exact stochastic Stokes theorem on rectangles (`∮_{∂R} A = ∫_R F`):**
with `A = (0, A_y)` in axial gauge, the horizontal edges contribute `0` and the difference of the
two vertical edge line integrals equals the curvature flux `axialCirculation R`. -/
theorem axial_stokes_rect (R : UnitRect) :
    axialLineIntegral R.x₂ R.y₁ R.y₂ (R.hx₁.trans R.hx) R.hx₂ R.hy₁ R.hy R.hy₂ -
      axialLineIntegral R.x₁ R.y₁ R.y₂ R.hx₁ (R.hx.trans R.hx₂) R.hy₁ R.hy R.hy₂ =
        axialCirculation R := by
  let R₂ := baseRect R.x₂ R.y₁ R.y₂ (R.hx₁.trans R.hx) R.hx₂ R.hy₁ R.hy R.hy₂
  let R₁ := baseRect R.x₁ R.y₁ R.y₂ R.hx₁ (R.hx.trans R.hx₂) R.hy₁ R.hy R.hy₂
  have hsub_lp : rectIndicatorLp R₂ - rectIndicatorLp R₁ = rectIndicatorLp R := by
    apply Lp.ext
    filter_upwards [
      Lp.coeFn_sub (rectIndicatorLp R₂) (rectIndicatorLp R₁),
      rectIndicatorLp_coeFn R₂, rectIndicatorLp_coeFn R₁, rectIndicatorLp_coeFn R] with t hsub h2 h1 hR
    rw [hsub, Pi.sub_apply, h2, h1, hR]
    set u := torusCoord t 0
    set v := torusCoord t 1
    by_cases hv : v ∈ Set.Ioc R.y₁ R.y₂
    · by_cases hu1 : u ≤ R.x₁
      · have hnotR : t ∉ rectSet R := fun ht => not_lt.mpr hu1 ht.1.1
        by_cases hu0 : 0 < u
        · have hm1 : t ∈ rectSet R₁ := ⟨⟨hu0, hu1⟩, hv⟩
          have hm2 : t ∈ rectSet R₂ := ⟨⟨hu0, hu1.trans R.hx⟩, hv⟩
          simp [Set.indicator_of_mem hm2, Set.indicator_of_mem hm1, Set.indicator_of_notMem hnotR]
        · simp [Set.indicator_of_notMem (fun ht : t ∈ rectSet R₂ => hu0 ht.1.1),
            Set.indicator_of_notMem (fun ht : t ∈ rectSet R₁ => hu0 ht.1.1),
            Set.indicator_of_notMem hnotR]
      · have hu1' : R.x₁ < u := lt_of_not_ge hu1
        have hm1 : t ∉ rectSet R₁ := fun ht => not_lt.mpr ht.1.2 hu1'
        by_cases hu2 : u ≤ R.x₂
        · have hm2 : t ∈ rectSet R₂ := ⟨⟨lt_of_le_of_lt R.hx₁ hu1', hu2⟩, hv⟩
          have hmR : t ∈ rectSet R := ⟨⟨hu1', hu2⟩, hv⟩
          simp [Set.indicator_of_mem hm2, Set.indicator_of_notMem hm1, Set.indicator_of_mem hmR]
        · simp [Set.indicator_of_notMem (fun ht : t ∈ rectSet R₂ => hu2 ht.1.2),
            Set.indicator_of_notMem hm1,
            Set.indicator_of_notMem (fun ht : t ∈ rectSet R => hu2 ht.1.2)]
    · simp [Set.indicator_of_notMem (fun ht : t ∈ rectSet R₂ => hv ht.2),
        Set.indicator_of_notMem (fun ht : t ∈ rectSet R₁ => hv ht.2),
        Set.indicator_of_notMem (fun ht : t ∈ rectSet R => hv ht.2)]
  unfold axialLineIntegral axialCirculation rectCoeffs
  rw [← map_sub, ← map_sub, hsub_lp]

/-- Adjoint Volterra `x`-tail integral `(T^* φ)(u, y) = ∫_u^1 φ(x, y) dx` on `T²`, dual to the
axial-gauge primitive `A_y(x, y) = ∫_0^x F(u, y) du`. -/
def xTailIntegral (φ : ℝ → ℝ → ℝ) (t : Torus2D) : ℝ :=
  ∫ x in (torusCoord t 0)..1, φ x (torusCoord t 1)

/-- Distributional pairing `⟨A_y, φ⟩ = ⟨F, T^* φ⟩` of the axial-gauge 1-form component `A_y`
against a test function `φ` on `[0, 1]²`. -/
def axialPotentialPairing (φ : ℝ → ℝ → ℝ) (hφ : MemLp (xTailIntegral φ) 2 torusMeasure) :
    Lp ℝ 2 whiteNoiseMeasure :=
  wnPairing (realFourierCoeffs (hφ.toLp (xTailIntegral φ)))

/-- **Exact distributional exterior-derivative identity `d(0, A_y) = F`:**
for any test function `ψ(x, y)` on `[0, 1]²` with continuous `x`-derivative `dxψ` vanishing at
`x = 1`, the distributional derivative `⟨∂_x A_y, ψ⟩ := -⟨A_y, ∂_x ψ⟩` equals the curvature pairing
`⟨F, ψ⟩`. -/
theorem axial_distributional_exterior_deriv (ψ dxψ : ℝ → ℝ → ℝ)
    (hderiv : ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => ψ s y) (dxψ x y) x)
    (hcont : ∀ y ∈ Set.Ioc (0 : ℝ) 1, ContinuousOn (fun x => dxψ x y) (Set.Icc (0 : ℝ) 1))
    (hbdry : ∀ y ∈ Set.Ioc (0 : ℝ) 1, ψ 1 y = 0)
    (hψ : MemLp (fun t : Torus2D => ψ (torusCoord t 0) (torusCoord t 1)) 2 torusMeasure)
    (hd : MemLp (xTailIntegral dxψ) 2 torusMeasure) :
    - axialPotentialPairing dxψ hd =
      wnPairing (realFourierCoeffs
        (hψ.toLp (fun t : Torus2D => ψ (torusCoord t 0) (torusCoord t 1)))) := by
  have hpoint : ∀ t : Torus2D, - xTailIntegral dxψ t = ψ (torusCoord t 0) (torusCoord t 1) := by
    intro t
    have hu : torusCoord t 0 ∈ Set.Ioc (0 : ℝ) 1 := torusCoord_mem_Ioc t 0
    have hv : torusCoord t 1 ∈ Set.Ioc (0 : ℝ) 1 := torusCoord_mem_Ioc t 1
    have hsub : Set.uIcc (torusCoord t 0) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hu.2]; exact Set.Icc_subset_Icc hu.1.le le_rfl
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hderiv (torusCoord t 1) hv x (hsub hx))
      (((hcont (torusCoord t 1) hv).mono hsub).intervalIntegrable)
    unfold xTailIntegral; rw [hftc, hbdry _ hv]; ring
  have hlp : - hd.toLp (xTailIntegral dxψ) =
      hψ.toLp (fun t : Torus2D => ψ (torusCoord t 0) (torusCoord t 1)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_neg (hd.toLp (xTailIntegral dxψ)),
      MemLp.coeFn_toLp hd, MemLp.coeFn_toLp hψ] with t hneg hdt hψt
    rw [hneg, Pi.neg_apply, hdt, hψt, hpoint t]
  unfold axialPotentialPairing
  rw [← map_neg, ← map_neg, hlp]

/-- Concrete sanity check for `axial_distributional_exterior_deriv` on the explicit test function
`ψ(x, y) = (1 - x) y` with `∂xψ(x, y) = -y`. -/
theorem axial_distributional_exterior_deriv_example :
    ∃ (hψ : MemLp (fun t : Torus2D => (1 - torusCoord t 0) * torusCoord t 1) 2 torusMeasure)
      (hd : MemLp (xTailIntegral (fun _ y => -y)) 2 torusMeasure),
      - axialPotentialPairing (fun _ y => -y) hd =
        wnPairing (realFourierCoeffs (hψ.toLp (fun t : Torus2D =>
          (1 - torusCoord t 0) * torusCoord t 1))) := by
  have hψ : MemLp (fun t : Torus2D => (1 - torusCoord t 0) * torusCoord t 1) 2 torusMeasure := by
    refine MemLp.of_bound
      ((measurable_const.sub (measurable_torusCoord 0)).mul (measurable_torusCoord 1)).aestronglyMeasurable
      1 (Eventually.of_forall fun t => ?_)
    have hu := torusCoord_mem_Ioc t 0
    have hv := torusCoord_mem_Ioc t 1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hu.2]) hv.1.le)]
    nlinarith [hu.1, hu.2, hv.1, hv.2]
  have htail_eq : xTailIntegral (fun _ y => -y) =
      fun t : Torus2D => -((1 - torusCoord t 0) * torusCoord t 1) := by
    ext t; unfold xTailIntegral; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hd : MemLp (xTailIntegral (fun _ y => -y)) 2 torusMeasure := htail_eq ▸ hψ.neg
  refine ⟨hψ, hd, axial_distributional_exterior_deriv (fun x y => (1 - x) * y) (fun _ y => -y)
    (fun y _ x _ => ?_) (fun _ _ => continuousOn_const) (fun _ _ => by ring) hψ hd⟩
  simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul_const y

/-! ### 4. Exact Continuum Wilson-Loop Area Law and Disjoint Wilson-Loop Factorization -/

/-- **Exact continuum Wilson-loop area law from the 2D white-noise gauge field:**
for every rectangle `R ⊆ [0, 1]²` and charge `q : ℝ`,
`E[exp(i q ∮_{∂R} A)] = exp(-q² Area(R) / 2)`. -/
theorem whiteNoise_wilsonLoop_area_law (R : UnitRect) (q : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (q : ℂ) * (axialCirculation R ω : ℂ)) ∂whiteNoiseMeasure =
      Complex.exp (-((q : ℂ) ^ 2 * (rectArea R : ℂ) / 2)) := by
  unfold axialCirculation; rw [integral_exp_wnPairing, norm_sq_rectCoeffs]; congr 1; ring

/-- **Exact disjoint Wilson-loop independence / factorization:**
for any two interior-disjoint rectangles `R₁, R₂ ⊆ [0, 1]²` and charges `q₁, q₂ : ℝ`,
`E[exp(i q₁ ∮_{∂R₁} A) * exp(i q₂ ∮_{∂R₂} A)] = exp(-q₁² Area(R₁) / 2) * exp(-q₂² Area(R₂) / 2)`. -/
theorem whiteNoise_disjoint_wilsonLoops_factorize {R₁ R₂ : UnitRect} (hdisj : R₁.Disjoint R₂)
    (q₁ q₂ : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (q₁ : ℂ) * (axialCirculation R₁ ω : ℂ)) *
        Complex.exp (Complex.I * (q₂ : ℂ) * (axialCirculation R₂ ω : ℂ)) ∂whiteNoiseMeasure =
      Complex.exp (-((q₁ : ℂ) ^ 2 * (rectArea R₁ : ℂ) / 2)) *
        Complex.exp (-((q₂ : ℂ) ^ 2 * (rectArea R₂ : ℂ) / 2)) := by
  let f : WhiteNoiseCoeff := q₁ • rectCoeffs R₁ + q₂ • rectCoeffs R₂
  have hlin : wnPairing f = q₁ • axialCirculation R₁ + q₂ • axialCirculation R₂ := by
    simp only [f, map_add, map_smul, axialCirculation]
  have hae : (fun ω : WhiteNoiseSample =>
      Complex.exp (Complex.I * (q₁ : ℂ) * (axialCirculation R₁ ω : ℂ)) *
        Complex.exp (Complex.I * (q₂ : ℂ) * (axialCirculation R₂ ω : ℂ))) =ᵐ[whiteNoiseMeasure]
      fun ω => Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (wnPairing f ω : ℂ)) := by
    filter_upwards [Lp.coeFn_add (q₁ • axialCirculation R₁) (q₂ • axialCirculation R₂),
      Lp.coeFn_smul q₁ (axialCirculation R₁), Lp.coeFn_smul q₂ (axialCirculation R₂)] with ω hadd h1 h2
    rw [hlin, hadd, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [integral_congr_ae hae, integral_exp_wnPairing f 1]
  have hnorm_sq : ‖f‖ ^ 2 = q₁ ^ 2 * rectArea R₁ + q₂ ^ 2 * rectArea R₂ := by
    rw [show f = q₁ • rectCoeffs R₁ + q₂ • rectCoeffs R₂ from rfl, norm_add_sq_real,
      inner_smul_left, inner_smul_right, inner_rectCoeffs_eq_zero_of_disjoint hdisj,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      norm_sq_rectCoeffs, norm_sq_rectCoeffs]
    ring
  rw [hnorm_sq, ← Complex.exp_add]; congr 1; push_cast; ring

/-- **Master Theorem: 2D Continuum Abelian Yang–Mills White-Noise Gauge Field.**
Packages the Gaussian Fourier-mode laws, sharp `H^{-s}(T²)` Sobolev regularity threshold at
`s = 1`, `L²` white-noise pairing isometry and characteristic functional, continuum rectangle
Parseval area and disjoint orthogonality, axial-gauge stochastic Stokes theorem, Wilson-loop area
law, and disjoint Wilson-loop factorization. -/
theorem yang_mills_2d_white_noise_field_master :
    (∀ k : ℤ × ℤ, whiteNoiseMeasure.map (fun ω => ω k) = gaussianReal 0 1 ∧
        ∫ ω, ω k ∂whiteNoiseMeasure = 0 ∧
        ∫ ω, (ω k) ^ 2 ∂whiteNoiseMeasure = 1) ∧
    (∀ {k m : ℤ × ℤ}, k ≠ m → ∫ ω, ω k * ω m ∂whiteNoiseMeasure = 0) ∧
    (∀ s : ℝ, 1 < s → ∀ᵐ ω ∂whiteNoiseMeasure, sobolevNegNormSq s ω < ⊤) ∧
    (¬ Summable (fun k : ℤ × ℤ => (modeWeight k) ^ (-1 : ℝ)) ∧
      ∫⁻ ω, sobolevNegNormSq 1 ω ∂whiteNoiseMeasure = ⊤) ∧
    (∀ f g : WhiteNoiseCoeff,
      ∫ ω, (wnPairing f ω) * (wnPairing g ω) ∂whiteNoiseMeasure = inner ℝ f g) ∧
    (∀ (f : WhiteNoiseCoeff) (q : ℝ),
      ∫ ω, Complex.exp (Complex.I * (q : ℂ) * (wnPairing f ω : ℂ)) ∂whiteNoiseMeasure =
        Complex.exp (-((q : ℂ) ^ 2 / 2) * ((‖f‖ ^ 2 : ℝ) : ℂ))) ∧
    (∀ R : UnitRect, ‖rectCoeffs R‖ ^ 2 = rectArea R ∧
      axialLineIntegral R.x₂ R.y₁ R.y₂ (R.hx₁.trans R.hx) R.hx₂ R.hy₁ R.hy R.hy₂ -
        axialLineIntegral R.x₁ R.y₁ R.y₂ R.hx₁ (R.hx.trans R.hx₂) R.hy₁ R.hy R.hy₂ =
          axialCirculation R) ∧
    (∀ (R : UnitRect) (q : ℝ),
      ∫ ω, Complex.exp (Complex.I * (q : ℂ) * (axialCirculation R ω : ℂ)) ∂whiteNoiseMeasure =
        Complex.exp (-((q : ℂ) ^ 2 * (rectArea R : ℂ) / 2))) ∧
    (∀ {R₁ R₂ : UnitRect}, R₁.Disjoint R₂ → ∀ q₁ q₂ : ℝ,
      ∫ ω, Complex.exp (Complex.I * (q₁ : ℂ) * (axialCirculation R₁ ω : ℂ)) *
          Complex.exp (Complex.I * (q₂ : ℂ) * (axialCirculation R₂ ω : ℂ)) ∂whiteNoiseMeasure =
        Complex.exp (-((q₁ : ℂ) ^ 2 * (rectArea R₁ : ℂ) / 2)) *
          Complex.exp (-((q₂ : ℂ) ^ 2 * (rectArea R₂ : ℂ) / 2))) :=
  ⟨fun k => ⟨whiteNoiseMeasure_map_eval k, integral_whiteNoise_eval k, integral_whiteNoise_eval_sq k⟩,
   fun hkm => integral_whiteNoise_eval_mul hkm,
   fun _ hs => whiteNoise_in_sobolev_ae hs,
   ⟨not_summable_modeWeight_inv, lintegral_sobolevNegNormSq_one_eq_top⟩,
   integral_wnPairing_mul,
   integral_exp_wnPairing,
   fun R => ⟨norm_sq_rectCoeffs R, axial_stokes_rect R⟩,
   whiteNoise_wilsonLoop_area_law,
   fun hdisj q₁ q₂ => whiteNoise_disjoint_wilsonLoops_factorize hdisj q₁ q₂⟩

end

end EverythingIsALie.Bridge.YangMills2DWhiteNoise
