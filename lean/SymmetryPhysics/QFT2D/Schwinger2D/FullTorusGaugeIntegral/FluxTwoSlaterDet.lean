/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.OscillatingModeExpectation
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.SchwingerFullTorusMaster

/-!
# Flux `Q = +2` Fermionic Slater Determinant Density, Pauli Exclusion & Landau Zero-Mode Witness

Constructs the exact two-fermion Slater determinant density `|χ₁(x) χ₂(y) - χ₁(y) χ₂(x)|²`
and its flat-holonomy average over `α ∈ [0, 1]²` for the `Q = +2` same-chirality two-point
correlator `⟨(ψ̄_L ψ_R)(x) (ψ̄_L ψ_R)(y)⟩_θ` on `T²(L₁, L₂)`:

1. **Fermionic Slater Determinant & Flat-Holonomy Average (`slaterDet2`, `slaterDet2Avg`,
   `slaterDet2_self`, `slaterDet2Avg_self`, `slaterDet2_comm`, `slaterDet2_pos_iff`):**
   proves nonnegativity, exchange symmetry, and **exact Pauli exclusion at coincidence `x = y`**
   (`slaterDet2 χ₁ χ₂ x x = 0` and `slaterDet2Avg χ₁ χ₂ x x = 0`).
2. **Exact `L²(T²)` Double-Integral Normalization (`setIntegral_slaterDet2_orthonormal`,
   `setIntegral_slaterDet2Avg_orthonormal`):**
   proves that for any continuous `L²([0, L₁] × [0, L₂])`-orthonormal pair `(χ₁, χ₂)` (and any
   jointly continuous holonomy-indexed orthonormal family),
   `∫ x in torusRect L₁ L₂, ∫ y in torusRect L₁ L₂, |χ₁(x) χ₂(y) - χ₁(y) χ₂(x)|² = 2`,
   giving spatial average `2 / A²` (not `1 / A²`) and factorial-normalized `(1 / 2!) ∫∫ = 1`.
3. **Concrete `Q = +2` Continuum Landau Zero-Mode Witness on `T²(1, 1)` (`landauQ2Mode0`,
   `landauQ2Mode1`, `landauQ2HolMode0`, `landauQ2HolMode1`, `setIntegral_slaterDet2_landauQ2`,
   `setIntegral_slaterDet2Avg_landauQ2Hol`, `slaterDet2Avg_landauQ2Hol_separated_pos`):**
   instantiates the actual `Q = +2` continuum Dirac Landau zero modes `landauMode 2 0 0` and
   `landauMode 2 0 1` (and their flat-holonomy translations), proving `L²([0, 1]²)`-orthonormality
   for every holonomy `α`, double integral `= 2`, Pauli vanishing at `x = y`, and strict positivity
   at separated points `(0, 0)` and `(0, 1/2)`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

open scoped Real ENNReal BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

noncomputable section

/-- Fundamental rectangle `[0, L₁] × [0, L₂]` of the torus `T²(L₁, L₂)`. -/
def torusRect (L₁ L₂ : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) L₁ ×ˢ Set.Icc (0 : ℝ) L₂

/-- Two-fermion Slater determinant density `|χ₁(x) χ₂(y) - χ₁(y) χ₂(x)|²` for a pair of
zero-mode wavefunctions `(χ₁, χ₂)` on `T²(L₁, L₂)`. -/
def slaterDet2 (χ₁ χ₂ : ℝ × ℝ → ℂ) (x y : ℝ × ℝ) : ℝ :=
  ‖χ₁ x * χ₂ y - χ₁ y * χ₂ x‖ ^ 2

/-- Flat-holonomy average of the two-fermion Slater determinant density over `α ∈ [0, 1]²`. -/
def slaterDet2Avg (χ₁ χ₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (x y : ℝ × ℝ) : ℝ :=
  ∫ α in unitSquare, slaterDet2 (χ₁ α) (χ₂ α) x y

theorem slaterDet2_nonneg (χ₁ χ₂ : ℝ × ℝ → ℂ) (x y : ℝ × ℝ) :
    0 ≤ slaterDet2 χ₁ χ₂ x y :=
  sq_nonneg _

/-- **Exact Pauli Exclusion at Coincidence `x = y`:** `|χ₁(x) χ₂(x) - χ₁(x) χ₂(x)|² = 0`. -/
theorem slaterDet2_self (χ₁ χ₂ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    slaterDet2 χ₁ χ₂ x x = 0 := by
  simp [slaterDet2]

theorem slaterDet2_comm (χ₁ χ₂ : ℝ × ℝ → ℂ) (x y : ℝ × ℝ) :
    slaterDet2 χ₁ χ₂ x y = slaterDet2 χ₁ χ₂ y x := by
  unfold slaterDet2
  rw [← norm_neg (χ₁ x * χ₂ y - χ₁ y * χ₂ x), neg_sub]

theorem slaterDet2_pos_iff (χ₁ χ₂ : ℝ × ℝ → ℂ) (x y : ℝ × ℝ) :
    0 < slaterDet2 χ₁ χ₂ x y ↔ χ₁ x * χ₂ y ≠ χ₁ y * χ₂ x := by
  unfold slaterDet2
  rw [sq_pos_iff, norm_ne_zero_iff, sub_ne_zero]

theorem slaterDet2Avg_nonneg (χ₁ χ₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (x y : ℝ × ℝ) :
    0 ≤ slaterDet2Avg χ₁ χ₂ x y :=
  setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun α _ =>
    slaterDet2_nonneg (χ₁ α) (χ₂ α) x y

/-- **Exact Pauli Exclusion Survives Flat-Holonomy Averaging:** `slaterDet2Avg χ₁ χ₂ x x = 0`. -/
theorem slaterDet2Avg_self (χ₁ χ₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (x : ℝ × ℝ) :
    slaterDet2Avg χ₁ χ₂ x x = 0 := by
  simp [slaterDet2Avg, slaterDet2_self]

theorem slaterDet2Avg_comm (χ₁ χ₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ) (x y : ℝ × ℝ) :
    slaterDet2Avg χ₁ χ₂ x y = slaterDet2Avg χ₁ χ₂ y x := by
  unfold slaterDet2Avg
  exact setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun α _ =>
    slaterDet2_comm (χ₁ α) (χ₂ α) x y

lemma volume_unitSquare_real : volume.real unitSquare = 1 := by
  rw [unitSquare, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul, ENNReal.toReal_one]

theorem slaterDet2Avg_const (χ₁ χ₂ : ℝ × ℝ → ℂ) (x y : ℝ × ℝ) :
    slaterDet2Avg (fun _ => χ₁) (fun _ => χ₂) x y = slaterDet2 χ₁ χ₂ x y := by
  unfold slaterDet2Avg
  rw [setIntegral_const, smul_eq_mul, volume_unitSquare_real, one_mul]

private lemma norm_sub_sq_complex (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (conj a * b).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma setIntegral_slaterDet2_inner {L₁ L₂ : ℝ}
    {χ₁ χ₂ : ℝ × ℝ → ℂ} (hχ₁ : Continuous χ₁) (hχ₂ : Continuous χ₂)
    (h1 : ∫ y in torusRect L₁ L₂, ‖χ₁ y‖ ^ 2 = 1)
    (h2 : ∫ y in torusRect L₁ L₂, ‖χ₂ y‖ ^ 2 = 1)
    (h12 : ∫ y in torusRect L₁ L₂, conj (χ₁ y) * χ₂ y = 0)
    (x : ℝ × ℝ) :
    ∫ y in torusRect L₁ L₂, slaterDet2 χ₁ χ₂ x y = ‖χ₁ x‖ ^ 2 + ‖χ₂ x‖ ^ 2 := by
  have hcomp : IsCompact (torusRect L₁ L₂) := isCompact_Icc.prod isCompact_Icc
  have h21 : ∫ y in torusRect L₁ L₂, conj (χ₂ y) * χ₁ y = 0 := by
    have hconj : (fun y : ℝ × ℝ => conj (χ₂ y) * χ₁ y) = fun y => conj (conj (χ₁ y) * χ₂ y) :=
      funext fun y => by rw [map_mul, Complex.conj_conj, mul_comm]
    rw [hconj, integral_conj, h12, map_zero]
  have hpt : ∀ y : ℝ × ℝ, slaterDet2 χ₁ χ₂ x y =
      ‖χ₁ x‖ ^ 2 * ‖χ₂ y‖ ^ 2 + ‖χ₂ x‖ ^ 2 * ‖χ₁ y‖ ^ 2 -
        2 * ((conj (χ₁ x) * χ₂ x) * (conj (χ₂ y) * χ₁ y)).re := fun y => by
    unfold slaterDet2
    rw [norm_sub_sq_complex, norm_mul, norm_mul, mul_pow, mul_pow]
    have hcross : conj (χ₁ x * χ₂ y) * (χ₁ y * χ₂ x) =
        (conj (χ₁ x) * χ₂ x) * (conj (χ₂ y) * χ₁ y) := by rw [map_mul]; ring
    rw [hcross]; ring
  simp_rw [hpt]
  have hi12 : IntegrableOn (fun y => ‖χ₁ x‖ ^ 2 * ‖χ₂ y‖ ^ 2 + ‖χ₂ x‖ ^ 2 * ‖χ₁ y‖ ^ 2)
      (torusRect L₁ L₂) volume :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact hcomp
  have hi1 : IntegrableOn (fun y => ‖χ₁ x‖ ^ 2 * ‖χ₂ y‖ ^ 2) (torusRect L₁ L₂) volume :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact hcomp
  have hi2 : IntegrableOn (fun y => ‖χ₂ x‖ ^ 2 * ‖χ₁ y‖ ^ 2) (torusRect L₁ L₂) volume :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact hcomp
  have hi3 : IntegrableOn (fun y => 2 * ((conj (χ₁ x) * χ₂ x) * (conj (χ₂ y) * χ₁ y)).re)
      (torusRect L₁ L₂) volume :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact hcomp
  have hcross_int : ∫ y in torusRect L₁ L₂, ((conj (χ₁ x) * χ₂ x) * (conj (χ₂ y) * χ₁ y)).re = 0 := by
    have hc : IntegrableOn (fun y => (conj (χ₁ x) * χ₂ x) * (conj (χ₂ y) * χ₁ y))
        (torusRect L₁ L₂) volume :=
      (by fun_prop : Continuous _).continuousOn.integrableOn_compact hcomp
    rw [show (fun y => ((conj (χ₁ x) * χ₂ x) * (conj (χ₂ y) * χ₁ y)).re) =
          fun y => Complex.reCLM ((conj (χ₁ x) * χ₂ x) * (conj (χ₂ y) * χ₁ y)) from rfl,
      ContinuousLinearMap.integral_comp_comm Complex.reCLM hc, integral_const_mul, h21,
      mul_zero, map_zero]
  rw [integral_sub hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_const_mul, h1, h2, hcross_int]
  ring

/-- **Exact `L²(T²)` Double-Integral Normalization of the Fermionic Slater Determinant:**
for any continuous `L²([0, L₁] × [0, L₂])`-orthonormal zero-mode pair `(χ₁, χ₂)`,
`∫ x in torusRect L₁ L₂, ∫ y in torusRect L₁ L₂, slaterDet2 χ₁ χ₂ x y = 2`,
giving spatial average `2 / (L₁ L₂)²` and factorial-normalized `(1/2!) ∫∫ = 1`. -/
theorem setIntegral_slaterDet2_orthonormal {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {χ₁ χ₂ : ℝ × ℝ → ℂ} (hχ₁ : Continuous χ₁) (hχ₂ : Continuous χ₂)
    (h1 : ∫ x in torusRect L₁ L₂, ‖χ₁ x‖ ^ 2 = 1)
    (h2 : ∫ x in torusRect L₁ L₂, ‖χ₂ x‖ ^ 2 = 1)
    (h12 : ∫ x in torusRect L₁ L₂, conj (χ₁ x) * χ₂ x = 0) :
    (∫ x in torusRect L₁ L₂, ∫ y in torusRect L₁ L₂, slaterDet2 χ₁ χ₂ x y) = 2 ∧
    (1 / (L₁ * L₂) ^ 2) * (∫ x in torusRect L₁ L₂, ∫ y in torusRect L₁ L₂, slaterDet2 χ₁ χ₂ x y) =
      2 / (L₁ * L₂) ^ 2 ∧
    (1 / 2) * (∫ x in torusRect L₁ L₂, ∫ y in torusRect L₁ L₂, slaterDet2 χ₁ χ₂ x y) = 1 := by
  have hcomp : IsCompact (torusRect L₁ L₂) := isCompact_Icc.prod isCompact_Icc
  simp_rw [setIntegral_slaterDet2_inner hχ₁ hχ₂ h1 h2 h12]
  have hn1 : IntegrableOn (fun x => ‖χ₁ x‖ ^ 2) (torusRect L₁ L₂) volume :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact hcomp
  have hn2 : IntegrableOn (fun x => ‖χ₂ x‖ ^ 2) (torusRect L₁ L₂) volume :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact hcomp
  have htot : ∫ x in torusRect L₁ L₂, (‖χ₁ x‖ ^ 2 + ‖χ₂ x‖ ^ 2) = 2 := by
    rw [integral_add hn1 hn2, h1, h2]; norm_num
  refine ⟨htot, ?_, ?_⟩
  · rw [htot]; field_simp [(mul_pos hL₁ hL₂).ne']
  · rw [htot]; norm_num

/-- **Exact `L²(T²)` Double-Integral Normalization After Flat-Holonomy Averaging:**
if `(χ₁ α, χ₂ α)` is jointly continuous and `L²([0, L₁] × [0, L₂])`-orthonormal for every
`α ∈ [0, 1]²`, then `∫ x in torusRect L₁ L₂, ∫ y in torusRect L₁ L₂, slaterDet2Avg χ₁ χ₂ x y = 2`. -/
theorem setIntegral_slaterDet2Avg_orthonormal {L₁ L₂ : ℝ}
    {χ₁ χ₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℂ}
    (hχ₁ : Continuous (Function.uncurry χ₁)) (hχ₂ : Continuous (Function.uncurry χ₂))
    (h1 : ∀ α ∈ unitSquare, ∫ x in torusRect L₁ L₂, ‖χ₁ α x‖ ^ 2 = 1)
    (h2 : ∀ α ∈ unitSquare, ∫ x in torusRect L₁ L₂, ‖χ₂ α x‖ ^ 2 = 1)
    (h12 : ∀ α ∈ unitSquare, ∫ x in torusRect L₁ L₂, conj (χ₁ α x) * χ₂ α x = 0) :
    (∫ x in torusRect L₁ L₂, ∫ y in torusRect L₁ L₂, slaterDet2Avg χ₁ χ₂ x y) = 2 := by
  have hcompT : IsCompact (torusRect L₁ L₂) := isCompact_Icc.prod isCompact_Icc
  have hcompU : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have : IsFiniteMeasure (volume.restrict (torusRect L₁ L₂)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcompT.measure_lt_top⟩
  have : IsFiniteMeasure (volume.restrict unitSquare) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcompU.measure_lt_top⟩
  have hmeas_prod : MeasurableSet (torusRect L₁ L₂ ×ˢ unitSquare) :=
    (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc)
  have hint_prod_cont : ∀ (f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ), Continuous f →
      Integrable f ((volume.restrict (torusRect L₁ L₂)).prod (volume.restrict unitSquare)) := fun f hf => by
    obtain ⟨C, hC⟩ := (hcompT.prod hcompU).exists_bound_of_continuousOn hf.continuousOn
    refine Integrable.of_bound hf.aestronglyMeasurable C ?_
    rw [Measure.prod_restrict, ae_restrict_iff' hmeas_prod]
    exact Eventually.of_forall hC
  have hinner_avg : ∀ x : ℝ × ℝ,
      ∫ y in torusRect L₁ L₂, slaterDet2Avg χ₁ χ₂ x y =
        ∫ α in unitSquare, (‖χ₁ α x‖ ^ 2 + ‖χ₂ α x‖ ^ 2) := fun x => by
    unfold slaterDet2Avg
    let F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun y α => slaterDet2 (χ₁ α) (χ₂ α) x y
    have hFc : Continuous (Function.uncurry F) := by
      have h1x : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => χ₁ q.2 x) :=
        hχ₁.comp (continuous_snd.prodMk continuous_const)
      have h2y : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => χ₂ q.2 q.1) :=
        hχ₂.comp (continuous_snd.prodMk continuous_fst)
      have h1y : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => χ₁ q.2 q.1) :=
        hχ₁.comp (continuous_snd.prodMk continuous_fst)
      have h2x : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => χ₂ q.2 x) :=
        hχ₂.comp (continuous_snd.prodMk continuous_const)
      exact (((h1x.mul h2y).sub (h1y.mul h2x)).norm).pow 2
    have hswap : (∫ y in torusRect L₁ L₂, ∫ α in unitSquare, F y α) =
        ∫ α in unitSquare, ∫ y in torusRect L₁ L₂, F y α :=
      integral_integral_swap (hint_prod_cont (Function.uncurry F) hFc)
    rw [show (∫ y in torusRect L₁ L₂, ∫ α in unitSquare, slaterDet2 (χ₁ α) (χ₂ α) x y) =
          ∫ y in torusRect L₁ L₂, ∫ α in unitSquare, F y α from rfl, hswap]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun α hα => ?_
    exact setIntegral_slaterDet2_inner
      (hχ₁.comp (continuous_const.prodMk continuous_id))
      (hχ₂.comp (continuous_const.prodMk continuous_id))
      (h1 α hα) (h2 α hα) (h12 α hα) x
  simp_rw [hinner_avg]
  let G : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun x α => ‖χ₁ α x‖ ^ 2 + ‖χ₂ α x‖ ^ 2
  have hGc : Continuous (Function.uncurry G) :=
    ((hχ₁.comp (continuous_snd.prodMk continuous_fst)).norm.pow 2).add
      ((hχ₂.comp (continuous_snd.prodMk continuous_fst)).norm.pow 2)
  have hswap2 : (∫ x in torusRect L₁ L₂, ∫ α in unitSquare, G x α) =
      ∫ α in unitSquare, ∫ x in torusRect L₁ L₂, G x α :=
    integral_integral_swap (hint_prod_cont (Function.uncurry G) hGc)
  rw [show (∫ x in torusRect L₁ L₂, ∫ α in unitSquare, (‖χ₁ α x‖ ^ 2 + ‖χ₂ α x‖ ^ 2)) =
        ∫ x in torusRect L₁ L₂, ∫ α in unitSquare, G x α from rfl, hswap2]
  have hcongr : ∫ α in unitSquare, ∫ x in torusRect L₁ L₂, (‖χ₁ α x‖ ^ 2 + ‖χ₂ α x‖ ^ 2) =
      ∫ _ in unitSquare, (2 : ℝ) := by
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun α hα => ?_
    have hn1 : IntegrableOn (fun x => ‖χ₁ α x‖ ^ 2) (torusRect L₁ L₂) volume :=
      ((hχ₁.comp (continuous_const.prodMk continuous_id)).norm.pow 2).continuousOn.integrableOn_compact hcompT
    have hn2 : IntegrableOn (fun x => ‖χ₂ α x‖ ^ 2) (torusRect L₁ L₂) volume :=
      ((hχ₂.comp (continuous_const.prodMk continuous_id)).norm.pow 2).continuousOn.integrableOn_compact hcompT
    rw [integral_add hn1 hn2, h1 α hα, h2 α hα]; norm_num
  rw [hcongr, setIntegral_const, smul_eq_mul, volume_unitSquare_real, one_mul]

/-! ### 3. Concrete `Q = +2` Continuum Landau Zero-Mode Witness on `T²(1, 1)` -/

/-- First `Q = +2` continuum Dirac Landau zero mode `ψ_{2, 0, 0}` on the unit torus `T²(1, 1)`. -/
def landauQ2Mode0 (x : ℝ × ℝ) : ℂ :=
  landauMode 2 0 ⟨0, by decide⟩ ![x.1, x.2]

/-- Second `Q = +2` continuum Dirac Landau zero mode `ψ_{2, 0, 1}` on the unit torus `T²(1, 1)`. -/
def landauQ2Mode1 (x : ℝ × ℝ) : ℂ :=
  landauMode 2 0 ⟨1, by decide⟩ ![x.1, x.2]

/-- Flat-holonomy-shifted `Q = +2` Landau zero modes on `T²(1, 1)`. -/
def landauQ2HolMode0 (α x : ℝ × ℝ) : ℂ :=
  landauQ2Mode0 (x.1 + α.1 / 2, x.2 + α.2 / 2)

/-- Flat-holonomy-shifted second `Q = +2` Landau zero mode on `T²(1, 1)`. -/
def landauQ2HolMode1 (α x : ℝ × ℝ) : ℂ :=
  landauQ2Mode1 (x.1 + α.1 / 2, x.2 + α.2 / 2)

private lemma continuous_toFin2 : Continuous (fun x : ℝ × ℝ => (![x.1, x.2] : Fin 2 → ℝ)) := by
  rw [continuous_pi_iff]; intro i; fin_cases i
  · exact continuous_fst
  · exact continuous_snd

theorem continuous_landauQ2Mode0 : Continuous landauQ2Mode0 :=
  (continuous_iff_continuousAt.mpr fun z =>
    (differentiableAt_landauMode (by decide : (2 : ℤ) ≠ 0) 0 ⟨0, by decide⟩ z).continuousAt).comp
    continuous_toFin2

theorem continuous_landauQ2Mode1 : Continuous landauQ2Mode1 :=
  (continuous_iff_continuousAt.mpr fun z =>
    (differentiableAt_landauMode (by decide : (2 : ℤ) ≠ 0) 0 ⟨1, by decide⟩ z).continuousAt).comp
    continuous_toFin2

private lemma landauQ2_inner_periodic (j l : Fin (2 : ℤ).natAbs) :
    (∀ x₀ x₁ : ℝ, conj (landauMode 2 0 j ![x₀ + 1, x₁]) * landauMode 2 0 l ![x₀ + 1, x₁] =
      conj (landauMode 2 0 j ![x₀, x₁]) * landauMode 2 0 l ![x₀, x₁]) ∧
    (∀ x₀ x₁ : ℝ, conj (landauMode 2 0 j ![x₀, x₁ + 1]) * landauMode 2 0 l ![x₀, x₁ + 1] =
      conj (landauMode 2 0 j ![x₀, x₁]) * landauMode 2 0 l ![x₀, x₁]) := by
  constructor
  · intro x₀ x₁
    have hstep : ∀ m : Fin (2 : ℤ).natAbs,
        landauMode 2 0 m ![x₀ + 1, x₁] = fluxTransitionCocycle (2 : ℝ) x₁ * landauMode 2 0 m ![x₀, x₁] := fun m => by
      have h := landauMode_magnetic_x0 2 0 m ![x₀, x₁]
      have harg : (![x₀, x₁] : Fin 2 → ℝ) + eBasis2D 0 = ![x₀ + 1, x₁] := by
        ext i; fin_cases i <;> simp [eBasis2D]
      rw [harg] at h; simpa using h
    rw [hstep j, hstep l, map_mul]
    have hunit : conj (fluxTransitionCocycle (2 : ℝ) x₁) * fluxTransitionCocycle (2 : ℝ) x₁ = 1 := by
      unfold fluxTransitionCocycle
      rw [← Complex.exp_conj, ← Complex.exp_add]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
      rw [show 2 * (Real.pi : ℂ) * -Complex.I * ((2 : ℝ) : ℂ) * (x₁ : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((2 : ℝ) : ℂ) * (x₁ : ℂ) = 0 by ring, Complex.exp_zero]
    calc conj (fluxTransitionCocycle (2 : ℝ) x₁) * conj (landauMode 2 0 j ![x₀, x₁]) *
          (fluxTransitionCocycle (2 : ℝ) x₁ * landauMode 2 0 l ![x₀, x₁])
        = (conj (fluxTransitionCocycle (2 : ℝ) x₁) * fluxTransitionCocycle (2 : ℝ) x₁) *
          (conj (landauMode 2 0 j ![x₀, x₁]) * landauMode 2 0 l ![x₀, x₁]) := by ring
      _ = conj (landauMode 2 0 j ![x₀, x₁]) * landauMode 2 0 l ![x₀, x₁] := by rw [hunit, one_mul]
  · intro x₀ x₁
    have hstep : ∀ m : Fin (2 : ℤ).natAbs,
        landauMode 2 0 m ![x₀, x₁ + 1] = landauMode 2 0 m ![x₀, x₁] := fun m => by
      have h := landauMode_periodic_x1 2 0 m ![x₀, x₁]
      have harg : (![x₀, x₁] : Fin 2 → ℝ) + eBasis2D 1 = ![x₀, x₁ + 1] := by
        ext i; fin_cases i <;> simp [eBasis2D]
      rwa [harg] at h
    rw [hstep j, hstep l]

/-- Exact `L²([0, 1]²)`-orthonormality of the flat-holonomy-shifted `Q = +2` Landau zero modes
`(landauQ2HolMode0 α, landauQ2HolMode1 α)` for EVERY flat holonomy `α ∈ ℝ²`. -/
theorem landauQ2HolModes_orthonormal_L2 (α : ℝ × ℝ) :
    (∫ x in torusRect 1 1, ‖landauQ2HolMode0 α x‖ ^ 2 = 1) ∧
    (∫ x in torusRect 1 1, ‖landauQ2HolMode1 α x‖ ^ 2 = 1) ∧
    (∫ x in torusRect 1 1, conj (landauQ2HolMode0 α x) * landauQ2HolMode1 α x = 0) := by
  have hint_inner : ∀ (j l : Fin (2 : ℤ).natAbs),
      ∫ x in torusRect 1 1,
        conj (landauMode 2 0 j ![x.1 + α.1 / 2, x.2 + α.2 / 2]) *
          landauMode 2 0 l ![x.1 + α.1 / 2, x.2 + α.2 / 2] =
        if j = l then 1 else 0 := fun j l => by
    have hcont : Continuous (fun x : ℝ × ℝ =>
        conj (landauMode 2 0 j ![x.1 + α.1 / 2, x.2 + α.2 / 2]) *
          landauMode 2 0 l ![x.1 + α.1 / 2, x.2 + α.2 / 2]) := by
      have hj : Continuous (fun x : ℝ × ℝ => landauMode 2 0 j ![x.1 + α.1 / 2, x.2 + α.2 / 2]) :=
        (continuous_iff_continuousAt.mpr fun z =>
          (differentiableAt_landauMode (by decide : (2 : ℤ) ≠ 0) 0 j z).continuousAt).comp
          (continuous_toFin2.comp ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)))
      have hl : Continuous (fun x : ℝ × ℝ => landauMode 2 0 l ![x.1 + α.1 / 2, x.2 + α.2 / 2]) :=
        (continuous_iff_continuousAt.mpr fun z =>
          (differentiableAt_landauMode (by decide : (2 : ℤ) ≠ 0) 0 l z).continuousAt).comp
          (continuous_toFin2.comp ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)))
      exact (Complex.continuous_conj.comp hj).mul hl
    have hio : IntegrableOn _ (torusRect 1 1) (volume.prod volume) :=
      hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [torusRect, Measure.volume_eq_prod, setIntegral_prod _ hio]
    simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hper := landauQ2_inner_periodic j l
    have hshift1 : ∀ x₀ : ℝ,
        ∫ x₁ in (0 : ℝ)..1,
          conj (landauMode 2 0 j ![x₀ + α.1 / 2, x₁ + α.2 / 2]) *
            landauMode 2 0 l ![x₀ + α.1 / 2, x₁ + α.2 / 2] =
        ∫ x₁ in (0 : ℝ)..1,
          conj (landauMode 2 0 j ![x₀ + α.1 / 2, x₁]) * landauMode 2 0 l ![x₀ + α.1 / 2, x₁] := fun x₀ => by
      let g1 : ℝ → ℂ := fun t =>
        conj (landauMode 2 0 j ![x₀ + α.1 / 2, t]) * landauMode 2 0 l ![x₀ + α.1 / 2, t]
      have hp1 : Function.Periodic g1 1 := fun t => hper.2 (x₀ + α.1 / 2) t
      change ∫ x₁ in (0 : ℝ)..1, g1 (x₁ + α.2 / 2) = ∫ x₁ in (0 : ℝ)..1, g1 x₁
      rw [intervalIntegral.integral_comp_add_right g1 (α.2 / 2), zero_add]
      have h1 := hp1.intervalIntegral_add_eq (α.2 / 2) 0
      rw [show α.2 / 2 + 1 = 1 + α.2 / 2 by ring, zero_add] at h1
      exact h1
    simp_rw [hshift1]
    let g0 : ℝ → ℂ := fun t =>
      ∫ x₁ in (0 : ℝ)..1, conj (landauMode 2 0 j ![t, x₁]) * landauMode 2 0 l ![t, x₁]
    have hp0 : Function.Periodic g0 1 := fun t =>
      intervalIntegral.integral_congr fun x₁ _ => hper.1 t x₁
    change ∫ x₀ in (0 : ℝ)..1, g0 (x₀ + α.1 / 2) = if j = l then 1 else 0
    rw [intervalIntegral.integral_comp_add_right g0 (α.1 / 2), zero_add]
    have h0 := hp0.intervalIntegral_add_eq (α.1 / 2) 0
    rw [show α.1 / 2 + 1 = 1 + α.1 / 2 by ring, zero_add] at h0
    rw [h0]
    simpa [g0] using landauMode_orthonormal_L2 (by decide : (2 : ℤ) ≠ 0) 0 0 j l
  have hnorm : ∀ j : Fin (2 : ℤ).natAbs,
      ∫ x in torusRect 1 1, ‖landauMode 2 0 j ![x.1 + α.1 / 2, x.2 + α.2 / 2]‖ ^ 2 = 1 := fun j => by
    have hc := hint_inner j j
    rw [if_pos rfl] at hc
    have hpt : ∀ x : ℝ × ℝ,
        conj (landauMode 2 0 j ![x.1 + α.1 / 2, x.2 + α.2 / 2]) *
          landauMode 2 0 j ![x.1 + α.1 / 2, x.2 + α.2 / 2] =
        ((‖landauMode 2 0 j ![x.1 + α.1 / 2, x.2 + α.2 / 2]‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hpt] at hc
    have hioR : IntegrableOn (fun x : ℝ × ℝ => ‖landauMode 2 0 j ![x.1 + α.1 / 2, x.2 + α.2 / 2]‖ ^ 2)
        (torusRect 1 1) volume := by
      have hj : Continuous (fun x : ℝ × ℝ => landauMode 2 0 j ![x.1 + α.1 / 2, x.2 + α.2 / 2]) :=
        (continuous_iff_continuousAt.mpr fun z =>
          (differentiableAt_landauMode (by decide : (2 : ℤ) ≠ 0) 0 j z).continuousAt).comp
          (continuous_toFin2.comp ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)))
      exact (hj.norm.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hioR
    change ∫ x in torusRect 1 1, Complex.ofRealCLM (‖landauMode 2 0 j ![x.1 + α.1 / 2, x.2 + α.2 / 2]‖ ^ 2) =
      (1 : ℂ) at hc
    rw [hcomm] at hc
    exact Complex.ofReal_injective hc
  refine ⟨hnorm ⟨0, by decide⟩, hnorm ⟨1, by decide⟩, ?_⟩
  have h01 := hint_inner ⟨0, by decide⟩ ⟨1, by decide⟩
  rw [if_neg (by decide)] at h01
  exact h01

/-- Exact `L²([0, 1]²)` double-integral normalization `= 2` for the flat-holonomy-averaged
`Q = +2` continuum Landau zero-mode Slater determinant. -/
theorem setIntegral_slaterDet2Avg_landauQ2Hol :
    (∫ x in torusRect 1 1, ∫ y in torusRect 1 1,
      slaterDet2Avg landauQ2HolMode0 landauQ2HolMode1 x y) = 2 := by
  have hc0 : Continuous (Function.uncurry landauQ2HolMode0) :=
    continuous_landauQ2Mode0.comp
      (((continuous_snd.fst.add (continuous_fst.fst.div_const 2)).prodMk
        (continuous_snd.snd.add (continuous_fst.snd.div_const 2))))
  have hc1 : Continuous (Function.uncurry landauQ2HolMode1) :=
    continuous_landauQ2Mode1.comp
      (((continuous_snd.fst.add (continuous_fst.fst.div_const 2)).prodMk
        (continuous_snd.snd.add (continuous_fst.snd.div_const 2))))
  exact setIntegral_slaterDet2Avg_orthonormal hc0 hc1
    (fun α _ => (landauQ2HolModes_orthonormal_L2 α).1)
    (fun α _ => (landauQ2HolModes_orthonormal_L2 α).2.1)
    (fun α _ => (landauQ2HolModes_orthonormal_L2 α).2.2)

/-- Strict positivity of the `Q = +2` Landau Slater determinant at separated points `(0, 0)` and
`(0, 1/2)` (in contrast to exact Pauli exclusion `= 0` at coincidence `x = y`). -/
theorem slaterDet2_landauQ2_separated_pos :
    0 < slaterDet2 landauQ2Mode0 landauQ2Mode1 (0, 0) (0, 1 / 2) := by
  have hpos_at_0 : ∀ j : Fin (2 : ℤ).natAbs,
      0 < (landauMode 2 0 j ![0, 0]).re ∧ (landauMode 2 0 j ![0, 0]).im = 0 := fun j => by
    have hterm : ∀ k : ℤ, landauModeTerm 2 0 j k ![0, 0] =
        ((landauNormConst 2 0 * Real.exp (-2 * Real.pi * ((k : ℝ) + (j.1 : ℝ) / 2) ^ 2) : ℝ) : ℂ) := fun k => by
      unfold landauModeTerm
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, mul_zero, Complex.ofReal_zero,
        Complex.exp_zero, mul_one, physHermite_zero]
      congr 1
      have h2q : ((2 : ℤ).natAbs : ℝ) = 2 := by norm_num
      congr 1; congr 1; rw [h2q]; ring
    have hsum := summable_landauModeTerm (by decide : (2 : ℤ) ≠ 0) 0 j ![0, 0]
    have hsumR : Summable (fun k : ℤ => landauNormConst 2 0 * Real.exp (-2 * Real.pi * ((k : ℝ) + (j.1 : ℝ) / 2) ^ 2)) := by
      have h := hsum.norm
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (landauNormConst_pos (by decide) 0).le (Real.exp_pos _).le)
        (fun k => ?_) h
      rw [hterm k, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos (landauNormConst_pos (by decide) 0) (Real.exp_pos _))]
    have heq : landauMode 2 0 j ![0, 0] =
        ((∑' k : ℤ, landauNormConst 2 0 * Real.exp (-2 * Real.pi * ((k : ℝ) + (j.1 : ℝ) / 2) ^ 2) : ℝ) : ℂ) := by
      unfold landauMode; simp_rw [hterm]; exact (Complex.ofReal_tsum _).symm
    rw [heq, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, rfl⟩
    have h0 : 0 < landauNormConst 2 0 * Real.exp (-2 * Real.pi * (((0 : ℤ) : ℝ) + (j.1 : ℝ) / 2) ^ 2) :=
      mul_pos (landauNormConst_pos (by decide) 0) (Real.exp_pos _)
    exact lt_of_lt_of_le h0 (hsumR.le_tsum (0 : ℤ) fun k _ =>
      mul_nonneg (landauNormConst_pos (by decide) 0).le (Real.exp_pos _).le)
  have hhalf0 : landauQ2Mode0 (0, 1 / 2) = landauQ2Mode0 (0, 0) := by
    unfold landauQ2Mode0 landauMode
    refine tsum_congr fun k => ?_
    unfold landauModeTerm fluxSign
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show (0 : ℤ) < 2 by decide, ↓reduceIte,
      Nat.cast_zero, add_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    rw [show (2 : ℤ).natAbs = 2 by decide]; norm_num
    rw [show -(Complex.I * (2 * (Real.pi : ℂ) * (2 * (k : ℂ)) * (1 / 2))) =
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hhalf1 : landauQ2Mode1 (0, 1 / 2) = -landauQ2Mode1 (0, 0) := by
    unfold landauQ2Mode1 landauMode
    rw [← tsum_neg]
    refine tsum_congr fun k => ?_
    unfold landauModeTerm fluxSign
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show (0 : ℤ) < 2 by decide, ↓reduceIte,
      mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    rw [show (2 : ℤ).natAbs = 2 by decide]; norm_num
    rw [show -(Complex.I * (2 * (Real.pi : ℂ) * (2 * (k : ℂ) + 1) * (1 / 2))) =
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + -(Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.exp_neg (Real.pi * Complex.I), Complex.exp_pi_mul_I]; ring
  rw [slaterDet2_pos_iff, hhalf0, hhalf1]
  intro heq
  have hprod : landauQ2Mode0 (0, 0) * landauQ2Mode1 (0, 0) = 0 := by linear_combination -heq / 2
  rcases mul_eq_zero.mp hprod with h0 | h1
  · exact (hpos_at_0 ⟨0, by decide⟩).1.ne' (by simp [landauQ2Mode0] at h0; simp [h0])
  · exact (hpos_at_0 ⟨1, by decide⟩).1.ne' (by simp [landauQ2Mode1] at h1; simp [h1])

/-- Strict positivity of the **flat-holonomy-averaged** `Q = +2` Landau Slater determinant at
separated points `(0, 0)` and `(0, 1/2)`. -/
theorem slaterDet2Avg_landauQ2Hol_separated_pos :
    0 < slaterDet2Avg landauQ2HolMode0 landauQ2HolMode1 (0, 0) (0, 1 / 2) := by
  let g : ℝ × ℝ → ℝ := fun α => slaterDet2 (landauQ2HolMode0 α) (landauQ2HolMode1 α) (0, 0) (0, 1 / 2)
  have hg_cont : Continuous g := by
    unfold g slaterDet2 landauQ2HolMode0 landauQ2HolMode1
    have hc : ∀ x : ℝ × ℝ, Continuous (fun α : ℝ × ℝ => (x.1 + α.1 / 2, x.2 + α.2 / 2)) := fun x =>
      (continuous_const.add (continuous_fst.div_const 2)).prodMk (continuous_const.add (continuous_snd.div_const 2))
    exact ((((continuous_landauQ2Mode0.comp (hc (0, 0))).mul (continuous_landauQ2Mode1.comp (hc (0, 1 / 2)))).sub
      ((continuous_landauQ2Mode0.comp (hc (0, 1 / 2))).mul (continuous_landauQ2Mode1.comp (hc (0, 0))))).norm).pow 2
  have hg0 : 0 < g (0, 0) := by
    have h0eq : g (0, 0) = slaterDet2 landauQ2Mode0 landauQ2Mode1 (0, 0) (0, 1 / 2) := by
      unfold g slaterDet2 landauQ2HolMode0 landauQ2HolMode1; simp
    rw [h0eq]; exact slaterDet2_landauQ2_separated_pos
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := (0, 0))) (g (0, 0) / 2) (by linarith)
  set δ : ℝ := min 1 (r / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  let B : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) δ ×ˢ Set.Icc (0 : ℝ) δ
  have hB_sub : B ⊆ unitSquare := Set.prod_mono (Set.Icc_subset_Icc_right (min_le_left _ _))
    (Set.Icc_subset_Icc_right (min_le_left _ _))
  have hB_lb : ∀ α ∈ B, g (0, 0) / 2 ≤ g α := fun α hα => by
    have hd : dist α (0, 0) < r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_nonneg hα.1.1, abs_of_nonneg hα.2.1]
      exact max_lt (lt_of_le_of_lt (hα.1.2.trans (min_le_right _ _)) (by linarith))
        (lt_of_le_of_lt (hα.2.2.trans (min_le_right _ _)) (by linarith))
    have hval := hball hd
    rw [Real.dist_eq] at hval; linarith [(abs_lt.mp hval).1]
  have hintU : IntegrableOn g unitSquare volume :=
    hg_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hvolB : volume.real B = δ ^ 2 := by
    rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le, sq]
  have hposB : 0 < ∫ _ in B, g (0, 0) / 2 := by
    rw [setIntegral_const, smul_eq_mul, hvolB]; positivity
  have hle1 : (∫ _ in B, g (0, 0) / 2) ≤ ∫ α in B, g α :=
    setIntegral_mono_on (integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne))
      (hintU.mono_set hB_sub) (measurableSet_Icc.prod measurableSet_Icc) hB_lb
  have hle2 : (∫ α in B, g α) ≤ ∫ α in unitSquare, g α :=
    setIntegral_mono_set hintU (Eventually.of_forall fun α => slaterDet2_nonneg _ _ _ _)
      (Eventually.of_forall hB_sub)
  exact lt_of_lt_of_le hposB (hle1.trans hle2)

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
