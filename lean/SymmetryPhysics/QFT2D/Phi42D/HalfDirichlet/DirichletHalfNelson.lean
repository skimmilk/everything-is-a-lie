/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletWickL2

/-!
# Continuum Half-Dirichlet `φ⁴₂` Action and Nelson Exponential Integrability

Constructs the continuum Half-Dirichlet `φ⁴₂` quartic interaction `dirHDActionUnit` on `(0, 1)²`
and proves Nelson's exponential integrability theorem for every mass `m > 0` and every `α ≥ 0`:

1. **UV-cutoff & continuum Half-Dirichlet interaction (`dirHDActionCutoff`, `dirHDActionUnit`):**
   `V_D^{HD}(m) = :φ_D⁴:(1) - 6 :φ_D²:(δC) + 3 ∫ δC²`, where `δC = dirWickShiftUnit m ∈ L²([0, 1]²)`
   is the continuum free-minus-Dirichlet diagonal covariance shift.
2. **Pointwise algebraic lower bound (`dirHDActionCutoff_ge_log`):**
   uses the exact Wick-shift identity `W_4(v, t) - 6 c W_2(v, t) + 3 c² = (t² - 3(v + c))² - 6(v + c)²`
   to prove `dirHDActionCutoff m K ω ≥ -dirHDLogConst m * (1 + log (K + 1))²`.
3. **Fourth-chaos `L^{2p}` tail & Nelson Exponential Integrability
   (`dirHDActionCutoff_diff_moment_le`, `integrable_exp_neg_dirHDActionCutoff_uniform`,
   `integrable_exp_neg_dirHDActionUnit`):**
   proves `exp(-α V_D^{HD}) ∈ L¹(gffMeasure (2 * m))` with explicit bound `dirHDExpBound m α`,
   uniformly across all UV cutoffs `K : ℕ` and passing to the continuum limit via Fatou's lemma.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

private lemma integrableOn_one_unitSquare :
    IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) unitSquare volume :=
  integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)

private lemma integrableOn_one_sq_unitSquare :
    IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ) ^ 2) unitSquare volume :=
  integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)

/-- UV-cutoff Half-Dirichlet quartic interaction on `(0, 1)²`:
`V_{D, K}^{HD}(m) = :φ_{D,K}⁴:(1) - 6 :φ_{D,K}²:(δC) + 3 ∫ δC²`. -/
def dirHDActionCutoff (m : ℝ) (K : ℕ) (ω : GFFSample) : ℝ :=
  dirWick m K 4 (fun _ => 1) ω - 6 * dirWick m K 2 (dirWickShiftUnit m) ω +
    3 * ∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2

/-- Continuum Half-Dirichlet quartic interaction on `(0, 1)²`:
`V_D^{HD}(m) = :φ_D⁴:(1) - 6 :φ_D²:(δC) + 3 ∫ δC²`. -/
def dirHDActionUnit (m : ℝ) (hm : 0 < m) (ω : GFFSample) : ℝ :=
  dirWickLimitRep m hm (by omega : 1 ≤ 4) (g := fun _ => 1) measurable_const
      integrableOn_one_unitSquare integrableOn_one_sq_unitSquare ω -
    6 * dirWickLimitRep m hm (by omega : 1 ≤ 2) (dirWickShiftUnit_integrableOn_sq hm).1
      (dirWickShiftUnit_integrableOn_sq hm).2.1 (dirWickShiftUnit_integrableOn_sq hm).2.2 ω +
    3 * ∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2

theorem measurable_dirHDActionUnit (m : ℝ) (hm : 0 < m) : Measurable (dirHDActionUnit m hm) :=
  ((measurable_dirWickLimitRep m hm (by omega : 1 ≤ 4) measurable_const
      integrableOn_one_unitSquare integrableOn_one_sq_unitSquare).sub
    (measurable_const.mul (measurable_dirWickLimitRep m hm (by omega : 1 ≤ 2)
      (dirWickShiftUnit_integrableOn_sq hm).1 (dirWickShiftUnit_integrableOn_sq hm).2.1
      (dirWickShiftUnit_integrableOn_sq hm).2.2))).add measurable_const

theorem measurable_dirHDActionCutoff (m : ℝ) (hm : 0 < m) (K : ℕ) : Measurable (dirHDActionCutoff m K) := by
  have hm4 : Measurable (dirWick m K 4 (fun _ => 1)) := by
    obtain ⟨I, c, _, he⟩ := isModePoly_dirWick m K 4 integrableOn_one_unitSquare
    rw [show dirWick m K 4 (fun _ => 1) = fun ω => ∑ α ∈ I, c α * ∏ k : posBox2D K, (ω k.1) ^ (α k) from funext he]
    exact Finset.measurable_sum I fun _ _ => measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const _)
  have hm2 : Measurable (dirWick m K 2 (dirWickShiftUnit m)) := by
    obtain ⟨I, c, _, he⟩ := isModePoly_dirWick m K 2 (dirWickShiftUnit_integrableOn_sq hm).2.1
    rw [show dirWick m K 2 (dirWickShiftUnit m) = fun ω => ∑ α ∈ I, c α * ∏ k : posBox2D K, (ω k.1) ^ (α k) from funext he]
    exact Finset.measurable_sum I fun _ _ => measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const _)
  exact (hm4.sub (measurable_const.mul hm2)).add measurable_const

/-- Explicit logarithmic lower-bound constant for `dirHDActionCutoff m K`. -/
def dirHDLogConst (m : ℝ) : ℝ :=
  192 * (((2 * m) ^ 2)⁻¹ + 2 / Real.pi ^ 2) ^ 2 + 12 * ∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2

/-- Explicit fourth-chaos `L²` tail constant for `dirHDActionCutoff m K`. -/
def dirHDTailConst (m : ℝ) : ℝ :=
  max (2 * ((4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 +
    36 * (4 : ℝ) ^ 2 * wickConvConst (2 * m) 2 * ∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2)) 1

/-- Explicit uniform Nelson bound on `∫ exp(-α * dirHDAction) ∂gffMeasure (2 * m)`. -/
def dirHDExpBound (m α : ℝ) : ℝ :=
  nelsonExpBound (dirHDLogConst m) (dirHDTailConst m) α

theorem dirHDLogConst_pos {m : ℝ} (hm : 0 < m) : 0 < dirHDLogConst m := by
  unfold dirHDLogConst
  have h1 : 0 < 192 * (((2 * m) ^ 2)⁻¹ + 2 / Real.pi ^ 2) ^ 2 := by positivity
  have h2 : 0 ≤ 12 * ∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2 := mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  linarith

theorem dirHDExpBound_pos (m α : ℝ) : 0 < dirHDExpBound m α := by
  unfold dirHDExpBound nelsonExpBound
  exact add_pos_of_pos_of_nonneg (Real.exp_pos _) (tsum_nonneg fun _ => by positivity)

/-- Pointwise algebraic lower bound on `dirHDActionCutoff m K` via the exact Wick-shift identity
`W_4(v, t) - 6 c W_2(v, t) + 3 c² = W_4(v + c, t) ≥ -6 (v + c)² ≥ -12 (v² + c²)`. -/
theorem dirHDActionCutoff_ge_log (m : ℝ) (hm : 0 < m) (K : ℕ) (ω : GFFSample) :
    -(dirHDLogConst m * (1 + Real.log ((K : ℝ) + 1)) ^ 2) ≤ dirHDActionCutoff m K ω := by
  have h2m : 0 < 2 * m := by positivity
  have hδ := dirWickShiftUnit_integrableOn_sq hm
  have hphi_c : Continuous (phiDir K ω) :=
    continuous_finsetSum _ fun _ _ => (continuous_const.mul (continuous_sin2D _)).mul continuous_const
  have hvar_c : Continuous (dirVar m K) := continuous_dirVar m K
  have hw4_c : Continuous (fun x => wickPoly 4 (dirVar m K x) (phiDir K ω x)) := by
    have : (fun x => wickPoly 4 (dirVar m K x) (phiDir K ω x)) =
        fun x => (phiDir K ω x) ^ 4 - 6 * dirVar m K x * (phiDir K ω x) ^ 2 + 3 * (dirVar m K x) ^ 2 :=
      funext fun _ => wickPoly_four _ _
    rw [this]
    exact (((hphi_c.pow 4).sub ((continuous_const.mul hvar_c).mul (hphi_c.pow 2))).add (continuous_const.mul (hvar_c.pow 2)))
  have hw2_c : Continuous (fun x => wickPoly 2 (dirVar m K x) (phiDir K ω x)) := by
    have : (fun x => wickPoly 2 (dirVar m K x) (phiDir K ω x)) =
        fun x => (phiDir K ω x) ^ 2 - dirVar m K x := funext fun _ => wickPoly_two _ _
    rw [this]; exact (hphi_c.pow 2).sub hvar_c
  have hi4 : IntegrableOn (fun x => wickPoly 4 (dirVar m K x) (phiDir K ω x) * 1) unitSquare volume :=
    (hw4_c.mul continuous_const).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi2 : IntegrableOn (fun x => 6 * (wickPoly 2 (dirVar m K x) (phiDir K ω x) * dirWickShiftUnit m x)) unitSquare volume := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hw2_c.continuousOn
    exact (hδ.2.1.norm.const_mul (6 * max C 0)).mono'
      (measurable_const.mul (hw2_c.measurable.mul hδ.1)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), Real.norm_eq_abs]
        have hc : |wickPoly 2 (dirVar m K x) (phiDir K ω x)| ≤ max C 0 :=
          (by simpa [Real.norm_eq_abs] using hC x hx : |_| ≤ C).trans (le_max_left _ _)
        nlinarith [abs_nonneg (dirWickShiftUnit m x)])
  have hi3 : IntegrableOn (fun x => 3 * (dirWickShiftUnit m x) ^ 2) unitSquare volume := hδ.2.2.const_mul 3
  have hi42 : IntegrableOn (fun x => wickPoly 4 (dirVar m K x) (phiDir K ω x) * 1 -
      6 * (wickPoly 2 (dirVar m K x) (phiDir K ω x) * dirWickShiftUnit m x)) unitSquare volume := hi4.sub hi2
  have hrew : dirHDActionCutoff m K ω = ∫ x in unitSquare,
      (wickPoly 4 (dirVar m K x) (phiDir K ω x) * 1 -
        6 * (wickPoly 2 (dirVar m K x) (phiDir K ω x) * dirWickShiftUnit m x) +
        3 * (dirWickShiftUnit m x) ^ 2) := by
    unfold dirHDActionCutoff dirWick
    rw [integral_add hi42 hi3, integral_sub hi4 hi2, integral_const_mul, integral_const_mul]
  have hpt_lb : ∀ x : ℝ × ℝ,
      -12 * (16 * (gffVar (2 * m) K) ^ 2 + (dirWickShiftUnit m x) ^ 2) ≤
        wickPoly 4 (dirVar m K x) (phiDir K ω x) * 1 -
          6 * (wickPoly 2 (dirVar m K x) (phiDir K ω x) * dirWickShiftUnit m x) +
          3 * (dirWickShiftUnit m x) ^ 2 := fun x => by
    rw [mul_one, wickPoly_four, wickPoly_two]
    have hv : (dirVar m K x) ^ 2 ≤ 16 * (gffVar (2 * m) K) ^ 2 := by
      have h1 := dirVar_le_four_gffVar m hm K x
      have hsq := pow_le_pow_left₀ (dirVar_nonneg hm K x) h1 2
      linarith
    have hshift : (phiDir K ω x) ^ 4 - 6 * dirVar m K x * (phiDir K ω x) ^ 2 + 3 * (dirVar m K x) ^ 2 -
        6 * (((phiDir K ω x) ^ 2 - dirVar m K x) * dirWickShiftUnit m x) + 3 * (dirWickShiftUnit m x) ^ 2 =
        ((phiDir K ω x) ^ 2 - 3 * (dirVar m K x + dirWickShiftUnit m x)) ^ 2 -
          6 * (dirVar m K x + dirWickShiftUnit m x) ^ 2 := by ring
    rw [hshift]
    nlinarith [sq_nonneg ((phiDir K ω x) ^ 2 - 3 * (dirVar m K x + dirWickShiftUnit m x)),
      sq_nonneg (dirVar m K x - dirWickShiftUnit m x)]
  have hconst_int : IntegrableOn (fun _ : ℝ × ℝ => 16 * (gffVar (2 * m) K) ^ 2) unitSquare volume :=
    integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have hlb_int : IntegrableOn (fun x => -12 * (16 * (gffVar (2 * m) K) ^ 2 + (dirWickShiftUnit m x) ^ 2)) unitSquare volume :=
    (hconst_int.add hδ.2.2).const_mul (-12)
  have hI_ge : -12 * (16 * (gffVar (2 * m) K) ^ 2 + ∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2) ≤ dirHDActionCutoff m K ω := by
    rw [hrew]
    calc -12 * (16 * (gffVar (2 * m) K) ^ 2 + ∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2)
        = ∫ x in unitSquare, -12 * (16 * (gffVar (2 * m) K) ^ 2 + (dirWickShiftUnit m x) ^ 2) := by
          rw [integral_const_mul, integral_add hconst_int hδ.2.2]
          simp [Measure.real_def]
      _ ≤ _ := setIntegral_mono_on hlb_int (hi42.add hi3) measurableSet_unitSquare fun x _ => hpt_lb x
  have hlog_nn : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])
  have hlog_ge1 : (1 : ℝ) ≤ (1 + Real.log ((K : ℝ) + 1)) ^ 2 := by nlinarith
  have hv_le : gffVar (2 * m) K ≤ (((2 * m) ^ 2)⁻¹ + 2 / Real.pi ^ 2) * (1 + Real.log ((K : ℝ) + 1)) := by
    nlinarith [gffVar_le_log (2 * m) h2m K, inv_nonneg.mpr (sq_nonneg (2 * m)), div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg Real.pi)]
  have hv2 : (gffVar (2 * m) K) ^ 2 ≤ (((2 * m) ^ 2)⁻¹ + 2 / Real.pi ^ 2) ^ 2 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (gffVar_pos h2m K).le hv_le 2; rwa [mul_pow] at hsq
  have hδ_nn : 0 ≤ ∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  unfold dirHDLogConst; nlinarith

/-- Uniform-in-cutoff fourth-chaos `L^{2p}` tail estimate for `dirHDActionCutoff`. -/
theorem dirHDActionCutoff_diff_moment_le (m : ℝ) (hm : 0 < m) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {p : ℕ} (hp : 1 ≤ p) :
    Integrable (fun ω => (dirHDActionCutoff m K₂ ω - dirHDActionCutoff m K₁ ω) ^ (2 * p)) (gffMeasure (2 * m) (by positivity)) ∧
    ∫ ω, (dirHDActionCutoff m K₂ ω - dirHDActionCutoff m K₁ ω) ^ (2 * p) ∂gffMeasure (2 * m) (by positivity) ≤
      ((2 * p - 1 : ℝ) ^ 4 * (dirHDTailConst m * ((K₁ : ℝ) + 1)⁻¹)) ^ p := by
  have h2m : 0 < 2 * m := by positivity
  have hδ := dirWickShiftUnit_integrableOn_sq hm
  have hdiff_eq : (fun ω => dirHDActionCutoff m K₂ ω - dirHDActionCutoff m K₁ ω) =
      fun ω => (dirWick m K₂ 4 (fun _ => 1) ω - dirWick m K₁ 4 (fun _ => 1) ω) -
        6 * (dirWick m K₂ 2 (dirWickShiftUnit m) ω - dirWick m K₁ 2 (dirWickShiftUnit m) ω) :=
    funext fun ω => by unfold dirHDActionCutoff; ring
  have hdiff_mem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun ω => dirHDActionCutoff m K₂ ω - dirHDActionCutoff m K₁ ω) q (gffMeasure (2 * m) h2m) := fun q hq => by
    rw [hdiff_eq]
    exact ((memLp_dirWick m hm K₂ 4 integrableOn_one_unitSquare q hq).sub (memLp_dirWick m hm K₁ 4 integrableOn_one_unitSquare q hq)).sub
      (((memLp_dirWick m hm K₂ 2 hδ.2.1 q hq).sub (memLp_dirWick m hm K₁ 2 hδ.2.1 q hq)).const_mul 6)
  refine ⟨memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all hdiff_mem (2 * p) 1 (by simp)), ?_⟩
  have hpoly : IsModePoly (posBox2D K₂) 4 (fun ω => dirHDActionCutoff m K₂ ω - dirHDActionCutoff m K₁ ω) := by
    rw [hdiff_eq]
    have h4₂ := isModePoly_dirWick m K₂ 4 integrableOn_one_unitSquare
    have h4₁ := isModePoly_mono_set (posBox2D_mono hK) (isModePoly_dirWick m K₁ 4 integrableOn_one_unitSquare)
    have h2₂ : IsModePoly (posBox2D K₂) 4 (dirWick m K₂ 2 (dirWickShiftUnit m)) := by
      obtain ⟨I, c, hd, he⟩ := isModePoly_dirWick m K₂ 2 hδ.2.1; exact ⟨I, c, fun α hα => (hd α hα).trans (by omega), he⟩
    have h2₁ : IsModePoly (posBox2D K₂) 4 (dirWick m K₁ 2 (dirWickShiftUnit m)) := by
      obtain ⟨I, c, hd, he⟩ := isModePoly_mono_set (posBox2D_mono hK) (isModePoly_dirWick m K₁ 2 hδ.2.1)
      exact ⟨I, c, fun α hα => (hd α hα).trans (by omega), he⟩
    simpa [sub_eq_add_neg, neg_mul] using isModePoly_linear_comb 1 (-6)
      (isModePoly_linear_comb 1 (-1) h4₂ h4₁) (isModePoly_linear_comb 1 (-1) h2₂ h2₁)
  have hhc := gff_hypercontractivity_modePoly (2 * m) h2m (posBox2D K₂) 4 p hp hpoly
  have hL2_4 : ∫ ω, (dirWick m K₂ 4 (fun _ => 1) ω - dirWick m K₁ 4 (fun _ => 1) ω) ^ 2 ∂gffMeasure (2 * m) h2m ≤
      (4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 * ((K₁ : ℝ) + 1)⁻¹ := by
    simpa [Measure.real_def] using integral_dirWick_sub_sq_le m hm hK (by omega : 1 ≤ 4) measurable_const
      integrableOn_one_unitSquare integrableOn_one_sq_unitSquare
  have hL2_2 := integral_dirWick_sub_sq_le m hm hK (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2
  have hL2 : ∫ ω, (dirHDActionCutoff m K₂ ω - dirHDActionCutoff m K₁ ω) ^ 2 ∂gffMeasure (2 * m) h2m ≤
      dirHDTailConst m * ((K₁ : ℝ) + 1)⁻¹ := by
    have hi4 : Integrable (fun ω => (dirWick m K₂ 4 (fun _ => 1) ω - dirWick m K₁ 4 (fun _ => 1) ω) ^ 2) (gffMeasure (2 * m) h2m) :=
      ((memLp_dirWick m hm K₂ 4 integrableOn_one_unitSquare 2 (by simp)).sub
        (memLp_dirWick m hm K₁ 4 integrableOn_one_unitSquare 2 (by simp))).integrable_sq
    have hi2 : Integrable (fun ω => 36 * (dirWick m K₂ 2 (dirWickShiftUnit m) ω - dirWick m K₁ 2 (dirWickShiftUnit m) ω) ^ 2)
        (gffMeasure (2 * m) h2m) :=
      (((memLp_dirWick m hm K₂ 2 hδ.2.1 2 (by simp)).sub (memLp_dirWick m hm K₁ 2 hδ.2.1 2 (by simp))).integrable_sq).const_mul 36
    have hle1 : ∫ ω, (dirHDActionCutoff m K₂ ω - dirHDActionCutoff m K₁ ω) ^ 2 ∂gffMeasure (2 * m) h2m ≤
        2 * ((∫ ω, (dirWick m K₂ 4 (fun _ => 1) ω - dirWick m K₁ 4 (fun _ => 1) ω) ^ 2 ∂gffMeasure (2 * m) h2m) +
          36 * ∫ ω, (dirWick m K₂ 2 (dirWickShiftUnit m) ω - dirWick m K₁ 2 (dirWickShiftUnit m) ω) ^ 2 ∂gffMeasure (2 * m) h2m) := by
      rw [← integral_const_mul, ← integral_add hi4 hi2, ← integral_const_mul]
      exact integral_mono (hdiff_mem 2 (by simp)).integrable_sq ((hi4.add hi2).const_mul 2) fun ω => by
        rw [congrFun hdiff_eq ω]
        nlinarith [sq_nonneg ((dirWick m K₂ 4 (fun _ => 1) ω - dirWick m K₁ 4 (fun _ => 1) ω) +
          6 * (dirWick m K₂ 2 (dirWickShiftUnit m) ω - dirWick m K₁ 2 (dirWickShiftUnit m) ω))]
    have hmax := le_max_left (2 * ((4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 +
      36 * (4 : ℝ) ^ 2 * wickConvConst (2 * m) 2 * ∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2)) 1
    have hN1 : (0 : ℝ) ≤ ((K₁ : ℝ) + 1)⁻¹ := by positivity
    calc _ ≤ 2 * ((4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 * ((K₁ : ℝ) + 1)⁻¹ +
              36 * ((4 : ℝ) ^ 2 * wickConvConst (2 * m) 2 * (∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2) * ((K₁ : ℝ) + 1)⁻¹)) := by
            linarith
      _ = 2 * ((4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 +
            36 * (4 : ℝ) ^ 2 * wickConvConst (2 * m) 2 * ∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2) * ((K₁ : ℝ) + 1)⁻¹ := by ring
      _ ≤ dirHDTailConst m * ((K₁ : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_right hmax hN1
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h2p1_nn : (0 : ℝ) ≤ (2 * (p : ℝ) - 1) ^ 4 := pow_nonneg (by linarith) 4
  exact hhc.trans (pow_le_pow_left₀ (mul_nonneg h2p1_nn (integral_nonneg fun _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_left hL2 h2p1_nn) p)

/-- **Uniform UV-Cutoff Half-Dirichlet Nelson Exponential Integrability:**
for every `m > 0`, `K : ℕ`, and `α ≥ 0`, `exp (-α * dirHDActionCutoff m K)` is integrable under
`gffMeasure (2 * m)` with integral bounded by `dirHDExpBound m α`, uniformly in `K`. -/
theorem integrable_exp_neg_dirHDActionCutoff_uniform (m : ℝ) (hm : 0 < m) (K : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun ω => Real.exp (-α * dirHDActionCutoff m K ω)) (gffMeasure (2 * m) (by positivity)) ∧
      ∫ ω, Real.exp (-α * dirHDActionCutoff m K ω) ∂gffMeasure (2 * m) (by positivity) ≤ dirHDExpBound m α := by
  have h2m : 0 < 2 * m := by positivity
  refine nelson_exp_integrable_abstract (2 * m) h2m (dirHDLogConst_pos hm) (le_max_right _ _)
    (measurable_dirHDActionCutoff m hm K) (fun N => ?_) hα
  by_cases hNK : N ≤ K
  · exact ⟨dirHDActionCutoff m N, dirHDActionCutoff_ge_log m hm N, fun p hp => dirHDActionCutoff_diff_moment_le m hm hNK hp⟩
  · refine ⟨dirHDActionCutoff m K, fun ω => ?_, fun p hp => ?_⟩
    · have hlog_mono : 1 + Real.log ((K : ℝ) + 1) ≤ 1 + Real.log ((N : ℝ) + 1) := by
        linarith [Real.log_le_log (by positivity) (by exact_mod_cast (by omega : K + 1 ≤ N + 1) : (K : ℝ) + 1 ≤ (N : ℝ) + 1)]
      have hsq := pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K] : (1 : ℝ) ≤ (K : ℝ) + 1)]) hlog_mono 2
      exact (by nlinarith [dirHDLogConst_pos hm] : -(dirHDLogConst m * (1 + Real.log ((N : ℝ) + 1)) ^ 2) ≤
        -(dirHDLogConst m * (1 + Real.log ((K : ℝ) + 1)) ^ 2)).trans (dirHDActionCutoff_ge_log m hm K ω)
    · rw [show (fun ω => (dirHDActionCutoff m K ω - dirHDActionCutoff m K ω) ^ (2 * p)) = fun _ => 0 from
          funext fun _ => by rw [sub_self, zero_pow (by omega)], integral_zero]
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      exact ⟨integrable_zero _ _ _, pow_nonneg (mul_nonneg (pow_nonneg (by linarith) 4)
        (mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (by positivity))) p⟩

/-- **Continuum Half-Dirichlet `φ⁴₂` Nelson Exponential Integrability (`integrable_exp_neg_dirHDActionUnit`):**
for every mass `m > 0` and every `α ≥ 0`, `exp (-α * dirHDActionUnit m hm)` is integrable under
`gffMeasure (2 * m)` with integral bounded by `dirHDExpBound m α`. -/
theorem integrable_exp_neg_dirHDActionUnit (m : ℝ) (hm : 0 < m) {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun ω => Real.exp (-α * dirHDActionUnit m hm ω)) (gffMeasure (2 * m) (by positivity)) ∧
      ∫ ω, Real.exp (-α * dirHDActionUnit m hm ω) ∂gffMeasure (2 * m) (by positivity) ≤ dirHDExpBound m α := by
  have h2m : 0 < 2 * m := by positivity
  let μ := gffMeasure (2 * m) h2m
  have hδ := dirWickShiftUnit_integrableOn_sq hm
  have h4_lim := tendsto_dirWickLp m hm (by omega : 1 ≤ 4) (g := fun _ => 1) measurable_const
    integrableOn_one_unitSquare integrableOn_one_sq_unitSquare
  have h2_lim := tendsto_dirWickLp m hm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2
  obtain ⟨ns₁, hns₁_m, hns₁_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) h4_lim).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂_m, hns₂_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) (h2_lim.comp hns₁_m.tendsto_atTop)).exists_seq_tendsto_ae
  let φ : ℕ → ℕ := ns₁ ∘ ns₂
  have hae_lim : ∀ᵐ ω ∂μ, Tendsto (fun r => dirHDActionCutoff m (φ r) ω) atTop (𝓝 (dirHDActionUnit m hm ω)) := by
    have hc4 : ∀ r, (dirWickLp m hm (φ r) 4 integrableOn_one_unitSquare : GFFSample → ℝ) =ᵐ[μ] dirWick m (φ r) 4 (fun _ => 1) := fun r =>
      MemLp.coeFn_toLp (memLp_dirWick m hm (φ r) 4 integrableOn_one_unitSquare 2 (by simp))
    have hc2 : ∀ r, (dirWickLp m hm (φ r) 2 hδ.2.1 : GFFSample → ℝ) =ᵐ[μ] dirWick m (φ r) 2 (dirWickShiftUnit m) := fun r =>
      MemLp.coeFn_toLp (memLp_dirWick m hm (φ r) 2 hδ.2.1 2 (by simp))
    filter_upwards [hns₁_ae, hns₂_ae,
      dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 4) measurable_const integrableOn_one_unitSquare integrableOn_one_sq_unitSquare,
      dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2,
      ae_all_iff.mpr hc4, ae_all_iff.mpr hc2] with ω h1 h2 hr4 hr2 h4a h2a
    have h4' : Tendsto (fun r => dirWick m (φ r) 4 (fun _ => 1) ω) atTop
        (𝓝 (dirWickLimitRep m hm (by omega : 1 ≤ 4) measurable_const integrableOn_one_unitSquare integrableOn_one_sq_unitSquare ω)) := by
      rw [hr4]; exact (h1.comp hns₂_m.tendsto_atTop).congr fun r => h4a r
    have h2' : Tendsto (fun r => dirWick m (φ r) 2 (dirWickShiftUnit m) ω) atTop
        (𝓝 (dirWickLimitRep m hm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2 ω)) := by
      rw [hr2]; exact h2.congr fun r => h2a r
    exact (h4'.sub (h2'.const_mul 6)).add tendsto_const_nhds
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (-α * dirHDActionUnit m hm ω)) ∂μ ≤ ENNReal.ofReal (dirHDExpBound m α) := by
    have hlim_e : (fun ω => ENNReal.ofReal (Real.exp (-α * dirHDActionUnit m hm ω))) =ᵐ[μ]
        fun ω => liminf (fun r => ENNReal.ofReal (Real.exp (-α * dirHDActionCutoff m (φ r) ω))) atTop :=
      hae_lim.mono fun ω hω =>
        (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.tendsto.comp hω).liminf_eq).symm
    rw [lintegral_congr_ae hlim_e]
    refine (lintegral_liminf_le' fun r => (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionCutoff m hm (φ r))))).aemeasurable).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun r => ?_)
    have hu := integrable_exp_neg_dirHDActionCutoff_uniform m hm (φ r) hα
    change ∫⁻ ω, ENNReal.ofReal (Real.exp (-α * dirHDActionCutoff m (φ r) ω)) ∂gffMeasure (2 * m) h2m ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hu.1 (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hu.2
  have hint : Integrable (fun ω => Real.exp (-α * dirHDActionUnit m hm ω)) μ := by
    refine ⟨(Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionUnit m hm))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (∫⁻ ω, ‖Real.exp (-α * dirHDActionUnit m hm ω)‖ₑ ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-α * dirHDActionUnit m hm ω)) ∂μ from
      lintegral_congr fun _ => Real.enorm_eq_ofReal (Real.exp_pos _).le]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (dirHDExpBound_pos m α).le).mp hlint

end

end SymmetryPhysics.QFT2D.Phi42D
