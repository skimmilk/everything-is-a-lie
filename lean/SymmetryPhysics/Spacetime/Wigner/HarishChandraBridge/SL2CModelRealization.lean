/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SL2CModelRealizationDeriv
import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CIrreducibility
import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CComplementary
import SymmetryPhysics.Spacetime.Wigner.OtherOrbitsStrongContinuity

/-!
# Concrete Hilbert-Space Realization & Exact Bijection for `SL(2, ℂ)`

Matches every constructor `F : SL2CUnitaryFamily` (`trivial`, `principal n ρ hnρ`, and
`complementary σ hσ0 hσ1`) to its concrete strongly continuous topologically irreducible unitary
Hilbert-space representation in `SymmetryPhysics`:
1. `SL2CUnitaryFamily.trivial` ↔ `sl2cTrivialRep` (on `ℂ`).
2. `SL2CUnitaryFamily.principal n ρ hnρ` ↔ `sl2cPrincipalSeriesRep (-2 * ρ) (n : ℤ)` (on `L²(ℂ)`).
3. `SL2CUnitaryFamily.complementary σ hσ0 hσ1` ↔ `sl2cComplementarySeriesRep σ hσ0 hσ1` (on `ℋ_σ`).

Also proves the converse of global unitary rigidity (`sl2c_same_family_of_unitary_equiv` and
`sl2c_unitary_equiv_iff_same_family`), closing the exact proved bijection between global unitary
equivalence classes of strongly continuous irreducible unitary Hilbert-space representations of
`SL(2, ℂ)` (equivalently, zero-momentum `PoincareCover` representations) and `SL2CUnitaryFamily`.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory SchwartzMap Filter Topology
open scoped Matrix InnerProductSpace ContDiff ENNReal Real Classical
noncomputable section

section SL2CRealization

/-! ### Section 1: Smooth Test Bump & Shared Integral Bounds -/

private def sl2cBumpObj : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, by norm_num⟩

private def sl2cTestBump (z : ℂ) : ℂ := ((sl2cBumpObj z : ℝ) : ℂ)

private lemma contDiff_sl2cTestBump : ContDiff ℝ ∞ sl2cTestBump :=
  Complex.ofRealCLM.contDiff.comp sl2cBumpObj.contDiff

private lemma tsupport_sl2cTestBump_subset : tsupport sl2cTestBump ⊆ Metric.closedBall (0 : ℂ) 2 := by
  have h1 : Function.support sl2cTestBump ⊆ Function.support (sl2cBumpObj : ℂ → ℝ) := fun z hz => by
    simp only [Function.mem_support, sl2cTestBump, ne_eq, Complex.ofReal_eq_zero] at hz ⊢; exact hz
  exact (closure_mono h1).trans (le_of_eq sl2cBumpObj.tsupport_eq)

private lemma sl2cTestBump_zero : sl2cTestBump 0 = 1 := by
  have hb : sl2cBumpObj 0 = 1 := sl2cBumpObj.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  simp [sl2cTestBump, hb]

private lemma hasCompactSupport_of_tsupport_ball {f : ℂ → ℂ} {R : ℝ}
    (hs : tsupport f ⊆ Metric.closedBall (0 : ℂ) R) : HasCompactSupport f :=
  (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure hs

private lemma memLp_of_contDiff_ball {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Metric.closedBall (0 : ℂ) 2) :
    MemLp f 2 (volume : Measure ℂ) :=
  hf.continuous.memLp_of_hasCompactSupport (hasCompactSupport_of_tsupport_ball hs)

private lemma vol_closedBall4_lt_top : (volume : Measure ℂ) (Metric.closedBall (0 : ℂ) 4) < (⊤ : ℝ≥0∞) :=
  (isCompact_closedBall (0 : ℂ) 4).measure_lt_top

private lemma integral_norm_le_of_ball4 {g : ℂ → ℂ} (hg : Continuous g)
    (hout : ∀ z, z ∉ Metric.closedBall (0 : ℂ) 4 → g z = 0)
    {C : ℝ} (hbd : ∀ z ∈ Metric.closedBall (0 : ℂ) 4, ‖g z‖ ≤ C) :
    (∫ z : ℂ, ‖g z‖ ∂volume) ≤ C * ((volume : Measure ℂ) (Metric.closedBall (0 : ℂ) 4)).toReal ∧
    (∫ z : ℂ, ‖g z‖ ^ 2 ∂volume) ≤ C ^ 2 * ((volume : Measure ℂ) (Metric.closedBall (0 : ℂ) 4)).toReal := by
  have hint1 : Integrable (fun z : ℂ => ‖g z‖) volume :=
    hg.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℂ) 4) fun z hz => by
        by_contra hnot; exact hz (by simp [hout z hnot]))
  have hint2 : Integrable (fun z : ℂ => ‖g z‖ ^ 2) volume :=
    (hg.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℂ) 4) fun z hz => by
        by_contra hnot; exact hz (by simp [hout z hnot]))
  have hzero1 : ∫ z in (Metric.closedBall (0 : ℂ) 4)ᶜ, ‖g z‖ ∂volume = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz => by simp [hout z hz]
  have hzero2 : ∫ z in (Metric.closedBall (0 : ℂ) 4)ᶜ, ‖g z‖ ^ 2 ∂volume = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz => by simp [hout z hz]
  have heq1 : ∫ z : ℂ, ‖g z‖ ∂volume = ∫ z in Metric.closedBall (0 : ℂ) 4, ‖g z‖ ∂volume := by
    rw [← integral_add_compl measurableSet_closedBall hint1, hzero1, add_zero]
  have heq2 : ∫ z : ℂ, ‖g z‖ ^ 2 ∂volume = ∫ z in Metric.closedBall (0 : ℂ) 4, ‖g z‖ ^ 2 ∂volume := by
    rw [← integral_add_compl measurableSet_closedBall hint2, hzero2, add_zero]
  have hc1 : IntegrableOn (fun _ : ℂ => C) (Metric.closedBall (0 : ℂ) 4) volume :=
    integrableOn_const (hs := vol_closedBall4_lt_top.ne)
  have hc2 : IntegrableOn (fun _ : ℂ => C ^ 2) (Metric.closedBall (0 : ℂ) 4) volume :=
    integrableOn_const (hs := vol_closedBall4_lt_top.ne)
  refine ⟨?_, ?_⟩
  · rw [heq1]
    calc ∫ z in Metric.closedBall (0 : ℂ) 4, ‖g z‖ ∂volume
        ≤ ∫ _ in Metric.closedBall (0 : ℂ) 4, C ∂volume :=
          setIntegral_mono_on hint1.integrableOn hc1 measurableSet_closedBall hbd
      _ = C * ((volume : Measure ℂ) (Metric.closedBall (0 : ℂ) 4)).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
  · rw [heq2]
    calc ∫ z in Metric.closedBall (0 : ℂ) 4, ‖g z‖ ^ 2 ∂volume
        ≤ ∫ _ in Metric.closedBall (0 : ℂ) 4, C ^ 2 ∂volume :=
          setIntegral_mono_on hint2.integrableOn hc2 measurableSet_closedBall fun z hz =>
            pow_le_pow_left₀ (norm_nonneg _) (hbd z hz) 2
      _ = C ^ 2 * ((volume : Measure ℂ) (Metric.closedBall (0 : ℂ) 4)).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]

private lemma sl2c_mat_traces :
    sl2cMatJ1 0 0 + sl2cMatJ1 1 1 = 0 ∧ sl2cMatJ2 0 0 + sl2cMatJ2 1 1 = 0 ∧
    sl2cMatJ3 0 0 + sl2cMatJ3 1 1 = 0 ∧ sl2cMatK1 0 0 + sl2cMatK1 1 1 = 0 ∧
    sl2cMatK2 0 0 + sl2cMatK2 1 1 = 0 ∧ sl2cMatK3 0 0 + sl2cMatK3 1 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sl2cMatJ1, sl2cMatJ2, sl2cMatJ3, sl2cMatK1, sl2cMatK2, sl2cMatK3]

private lemma sl2c_mobius_ae_comp (A : SL2C) {f₁ f₂ : ℂ → ℂ} (h : f₁ =ᵐ[volume] f₂) :
    (fun z => f₁ (mobiusAct A z)) =ᵐ[volume] fun z => f₂ (mobiusAct A z) := by
  have hvol_compl (B : SL2C) : (volume : Measure ℂ) (mobiusDom B)ᶜ = 0 := by
    by_cases hc : B.1 1 0 = 0
    · have hd : B.1 1 1 ≠ 0 := by
        have hdet := B.2; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
        exact right_ne_zero_of_mul_eq_one hdet
      have hempty : (mobiusDom B)ᶜ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
        hz (by simp [mobiusDom, mobiusDenom, hc, hd])
      rw [hempty, measure_empty]
    · have hsing : (mobiusDom B)ᶜ = {-(B.1 1 1) / B.1 1 0} := by
        ext z; simp only [Set.mem_compl_iff, mobiusDom, Set.mem_ofPred_eq, not_not, mobiusDenom, Set.mem_singleton_iff]
        exact ⟨fun h0 => by field_simp [hc]; linear_combination h0, fun hz => by rw [hz, mul_div_cancel₀ _ hc]; ring⟩
      rw [hsing, measure_singleton]
  have hinv_cancel (B : SL2C) {z : ℂ} (hz : z ∈ mobiusDom B) :
      mobiusAct B z ∈ mobiusDom B⁻¹ ∧ mobiusAct B⁻¹ (mobiusAct B z) = z := by
    have hdet : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 := by have h := B.2; rwa [Matrix.det_fin_two] at h
    have hne : B.1 1 0 * z + B.1 1 1 ≠ 0 := hz
    have hden : mobiusDenom B⁻¹ (mobiusAct B z) = (mobiusDenom B z)⁻¹ := by
      simp only [mobiusDenom, mobiusAct, sl2c_inv_val, Matrix.adjugate_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hne]; linear_combination hdet
    refine ⟨by rw [mobiusDom, Set.mem_ofPred_eq, hden]; exact inv_ne_zero hz, ?_⟩
    rw [mobiusAct, hden, div_inv_eq_mul]
    simp only [mobiusAct, mobiusDenom, sl2c_inv_val, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hne' : z * B.1 1 0 + B.1 1 1 ≠ 0 := by rwa [mul_comm]
    field_simp [hne, hne']; linear_combination z * hdet
  obtain ⟨t, hsub_t, ht_meas, ht0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hdom_meas : MeasurableSet (mobiusDom A⁻¹) :=
    (isOpen_ne.preimage ((continuous_const.mul continuous_id).add continuous_const)).measurableSet
  have hderiv (w : ℂ) (hw : w ∈ mobiusDom A⁻¹) : HasFDerivWithinAt (mobiusAct A⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (((A⁻¹).1 0 0 * ((A⁻¹).1 1 0 * w + (A⁻¹).1 1 1) -
        ((A⁻¹).1 0 0 * w + (A⁻¹).1 0 1) * (A⁻¹).1 1 0) / ((A⁻¹).1 1 0 * w + (A⁻¹).1 1 1) ^ 2)).restrictScalars ℝ)
      (t ∩ mobiusDom A⁻¹) w := by
    have hnum : HasDerivAt (fun x : ℂ => (A⁻¹).1 0 0 * x + (A⁻¹).1 0 1) ((A⁻¹).1 0 0) w := by
      simpa using ((hasDerivAt_id w).const_mul ((A⁻¹).1 0 0)).add_const ((A⁻¹).1 0 1)
    have hden : HasDerivAt (fun x : ℂ => (A⁻¹).1 1 0 * x + (A⁻¹).1 1 1) ((A⁻¹).1 1 0) w := by
      simpa using ((hasDerivAt_id w).const_mul ((A⁻¹).1 1 0)).add_const ((A⁻¹).1 1 1)
    exact ((hnum.div hden hw).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have himg0 : (volume : Measure ℂ) (mobiusAct A⁻¹ '' (t ∩ mobiusDom A⁻¹)) = 0 := by
    rw [← setLIntegral_one, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (ht_meas.inter hdom_meas)
      (fun w hw => hderiv w hw.2)
      (fun x hx y hy heq => by rw [← (hinv_cancel A⁻¹ hx.2).2, ← (hinv_cancel A⁻¹ hy.2).2, heq])]
    exact setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_left ht0)
  refine ae_iff.mpr (measure_mono_null (fun z hz => ?_) (measure_union_null (hvol_compl A) himg0))
  by_cases hdom : z ∈ mobiusDom A
  · exact Or.inr ⟨mobiusAct A z, ⟨hsub_t hz, (hinv_cancel A hdom).1⟩, (hinv_cancel A hdom).2⟩
  · exact Or.inl hdom

/-! ### Section 2: Principal-Series Realization (`SL2CUnitaryFamily.principal n ρ hnρ`) -/

private def psEmbed (f : ℂ → ℂ) : SL2CPrincipalSeriesL2 :=
  if h : MemLp f 2 (volume : Measure ℂ) then h.toLp f else 0

private lemma psEmbed_coeFn {f : ℂ → ℂ} (hf : MemLp f 2 (volume : Measure ℂ)) :
    (psEmbed f : ℂ → ℂ) =ᵐ[volume] f := by
  simp only [psEmbed, dif_pos hf]; exact hf.coeFn_toLp

private lemma psEmbed_hasDerivAt (ν : ℝ) (m : ℤ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hsupp : tsupport f ⊆ Metric.closedBall (0 : ℂ) 2)
    {γ : ℝ → SL2C} {X : Mat2} (hγ0 : γ 0 = 1)
    (hγ_cd : ContDiff ℝ ∞ fun t => matOfSL2C (γ t))
    (hγ_d : HasDerivAt (fun t => matOfSL2C (γ t)) X 0)
    (hX_tr : X 0 0 + X 1 1 = 0) :
    let α : ℂ := (-2 + (m : ℂ) + I * (ν : ℂ)) / 2
    let β : ℂ := (-2 - (m : ℂ) + I * (ν : ℂ)) / 2
    HasDerivAt (fun t => sl2cPrincipalSeriesRep ν m (γ t) (psEmbed f))
      (psEmbed (sl2cDiffOp α β X f)) 0 := by
  intro α β
  let act : ℝ → ℂ → ℂ := fun t z => psChar ν m (mobiusDenom (γ t)⁻¹ z) * f (mobiusAct (γ t)⁻¹ z)
  obtain ⟨δ, hδ_pos, hden_ball, hout_zero, _, hunif⟩ := sl2c_action_unif_deriv α β hf hsupp hγ0 hγ_cd hγ_d hX_tr act
    (fun t z hdom _ => by simp only [act, psChar_eq_mulChar ν m hdom, α, β])
    (fun t z hdom => by
      have h0 : mobiusDenom (γ t)⁻¹ z = 0 := by simpa [mobiusDom] using hdom
      simp [act, psChar, h0])
    (fun t z _ hf0 => by simp [act, hf0])
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  let V4 : ℝ := ((volume : Measure ℂ) (Metric.closedBall (0 : ℂ) 4)).toReal
  have hV4_nn : 0 ≤ V4 := ENNReal.toReal_nonneg
  let ε' : ℝ := ε / (Real.sqrt V4 + 1)
  have hε'_pos : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨η, hη_pos, hη_le, hη⟩ := hunif ε' hε'_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨η, hη_pos, fun t ht_dist ht_ne => ?_⟩
  rw [zero_add]
  have ht_pos : 0 < |t| := abs_pos.mpr (Set.mem_compl_singleton_iff.mp ht_ne)
  have ht_lt : |t| < η := by simpa [Real.dist_eq, sub_zero] using ht_dist
  have ht_le : |t| ≤ δ := ht_lt.le.trans hη_le
  have h0_eq : sl2cPrincipalSeriesRep ν m (γ 0) (psEmbed f) = psEmbed f := by rw [hγ0, map_one]; rfl
  rw [h0_eq, dist_eq_norm]
  let diff_vec : SL2CPrincipalSeriesL2 :=
    t⁻¹ • (sl2cPrincipalSeriesRep ν m (γ t) (psEmbed f) - psEmbed f) - psEmbed (sl2cDiffOp α β X f)
  let g : ℂ → ℂ := fun z => ((t : ℂ)⁻¹ * (act t z - f z)) - sl2cDiffOp α β X f z
  have hg_out : ∀ z, z ∉ Metric.closedBall (0 : ℂ) 4 → g z = 0 := fun z hz => by
    have h42 : z ∉ Metric.closedBall (0 : ℂ) 2 := fun h2 => hz (Metric.closedBall_subset_closedBall (by norm_num) h2)
    have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport fun hm => h42 (hsupp hm)
    have hD0 : sl2cDiffOp α β X f z = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
      h42 (hsupp (tsupport_sl2cDiffOp_subset α β X f hm))
    simp [g, hout_zero t ht_le z hz, hf0, hD0]
  have hact_cont : Continuous (act t) := continuous_iff_continuousAt.mpr fun z => by
    by_cases hz5 : ‖z‖ < 4
    · have hopen : IsOpen (Metric.ball (0 : ℂ) 4) := Metric.isOpen_ball
      have hne_on : ∀ w ∈ Metric.ball (0 : ℂ) 4, mobiusDenom (γ t)⁻¹ w ≠ 0 := fun w hw => by
        have hb := hden_ball t ht_le w (Metric.ball_subset_closedBall hw)
        intro h0; rw [h0, Metric.mem_ball, dist_eq_norm, zero_sub, norm_neg, norm_one] at hb; norm_num at hb
      have hden_c : Continuous (mobiusDenom (γ t)⁻¹) := (continuous_const.mul continuous_id).add continuous_const
      have hact_c : ContinuousAt (fun w => mulChar α β (mobiusDenom (γ t)⁻¹ w) * f (mobiusAct (γ t)⁻¹ w)) z := by
        have hbz := hden_ball t ht_le z (Metric.ball_subset_closedBall (by simpa [Metric.mem_ball, dist_zero_right] using hz5))
        have hslit : mobiusDenom (γ t)⁻¹ z ∈ Complex.slitPlane := by
          left; have hre := (Complex.abs_re_le_norm (mobiusDenom (γ t)⁻¹ z - 1)).trans_lt
            (by simpa [Metric.mem_ball, dist_eq_norm] using hbz)
          simp only [Complex.sub_re, Complex.one_re] at hre; linarith [(abs_lt.mp hre).1]
        have hlog_c : ContinuousAt (fun w => Complex.log (mobiusDenom (γ t)⁻¹ w)) z :=
          (Complex.hasDerivAt_log hslit).continuousAt.comp hden_c.continuousAt
        have hM_c : ContinuousAt (fun w => mulChar α β (mobiusDenom (γ t)⁻¹ w)) z :=
          Complex.continuous_exp.continuousAt.comp ((continuousAt_const.mul hlog_c).add
            (continuousAt_const.mul (Complex.conjCLE.continuous.continuousAt.comp hlog_c)))
        have hw_c : ContinuousAt (mobiusAct (γ t)⁻¹) z :=
          (((continuous_const.mul continuous_id).add continuous_const).continuousAt).div hden_c.continuousAt
            (hne_on z (by simpa [Metric.mem_ball, dist_zero_right] using hz5))
        exact hM_c.mul (hf.continuous.continuousAt.comp hw_c)
      refine hact_c.congr (Filter.eventually_of_mem (hopen.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hz5))
        fun w hw => ?_)
      have hdom : w ∈ mobiusDom (γ t)⁻¹ := hne_on w hw
      simp only [act, psChar_eq_mulChar ν m hdom, α, β]
    · push Not at hz5
      have hzero_ball : ∀ w, 4 < ‖w‖ → act t w = 0 := fun w hw => hout_zero t ht_le w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
      by_cases hgt : 4 < ‖z‖
      · exact continuousAt_const.congr (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt)
          fun w hw => (hzero_ball w hw).symm)
      · have heq4 : ‖z‖ = 4 := le_antisymm (not_lt.mp hgt) hz5
        have hdom_z : mobiusDenom (γ t)⁻¹ z ≠ 0 := by
          have hb := hden_ball t ht_le z (by simp [Metric.mem_closedBall, dist_zero_right, heq4])
          intro h0; rw [h0, Metric.mem_ball, dist_eq_norm, zero_sub, norm_neg, norm_one] at hb; norm_num at hb
        have hden_c : Continuous (mobiusDenom (γ t)⁻¹) := (continuous_const.mul continuous_id).add continuous_const
        have hopen_ne : IsOpen {w : ℂ | mobiusDenom (γ t)⁻¹ w ∈ Metric.ball (1 : ℂ) (3 / 4)} :=
          Metric.isOpen_ball.preimage hden_c
        have hz_in : mobiusDenom (γ t)⁻¹ z ∈ Metric.ball (1 : ℂ) (3 / 4) :=
          Metric.ball_subset_ball (by norm_num) (hden_ball t ht_le z (by simp [Metric.mem_closedBall, dist_zero_right, heq4]))
        have hbz := hden_ball t ht_le z (by simp [Metric.mem_closedBall, dist_zero_right, heq4])
        have hslit : mobiusDenom (γ t)⁻¹ z ∈ Complex.slitPlane := by
          left; have hre := (Complex.abs_re_le_norm (mobiusDenom (γ t)⁻¹ z - 1)).trans_lt
            (by simpa [Metric.mem_ball, dist_eq_norm] using hbz)
          simp only [Complex.sub_re, Complex.one_re] at hre; linarith [(abs_lt.mp hre).1]
        have hlog_c : ContinuousAt (fun w => Complex.log (mobiusDenom (γ t)⁻¹ w)) z :=
          (Complex.hasDerivAt_log hslit).continuousAt.comp hden_c.continuousAt
        have hM_c : ContinuousAt (fun w => mulChar α β (mobiusDenom (γ t)⁻¹ w)) z :=
          Complex.continuous_exp.continuousAt.comp ((continuousAt_const.mul hlog_c).add
            (continuousAt_const.mul (Complex.conjCLE.continuous.continuousAt.comp hlog_c)))
        have hw_c : ContinuousAt (mobiusAct (γ t)⁻¹) z :=
          (((continuous_const.mul continuous_id).add continuous_const).continuousAt).div hden_c.continuousAt hdom_z
        refine (hM_c.mul (hf.continuous.continuousAt.comp hw_c)).congr
          (Filter.eventually_of_mem (hopen_ne.mem_nhds hz_in) fun w hw => ?_)
        have hdom_w : mobiusDenom (γ t)⁻¹ w ≠ 0 := by
          intro h0; have hw' : mobiusDenom (γ t)⁻¹ w ∈ Metric.ball (1 : ℂ) (3 / 4) := hw
          rw [h0, Metric.mem_ball, dist_eq_norm, zero_sub, norm_neg, norm_one] at hw'; norm_num at hw'
        simp only [act, psChar_eq_mulChar ν m hdom_w, α, β, Pi.mul_apply, Function.comp_apply]
  have hdiff_ae : (diff_vec : ℂ → ℂ) =ᵐ[volume] g := by
    have hf_mlp := memLp_of_contDiff_ball hf hsupp
    have hD_mlp := memLp_of_contDiff_ball (contDiff_sl2cDiffOp α β X hf)
      ((tsupport_sl2cDiffOp_subset α β X f).trans hsupp)
    have hact_mlp : MemLp (act t) 2 (volume : Measure ℂ) :=
      hact_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : ℂ) 4) fun z hz => by by_contra hnot; exact hz (hout_zero t ht_le z hnot))
    have hqmp := sl2c_mobius_ae_comp (γ t)⁻¹ (psEmbed_coeFn hf_mlp)
    have hmem_toLp : MemLp (fun z => psChar ν m (mobiusDenom (γ t)⁻¹ z) * (psEmbed f : ℂ → ℂ) (mobiusAct (γ t)⁻¹ z)) 2 volume :=
      hact_mlp.ae_eq (by filter_upwards [hqmp] with z hz; simp only [act, hz])
    filter_upwards [Lp.coeFn_sub (t⁻¹ • (sl2cPrincipalSeriesRep ν m (γ t) (psEmbed f) - psEmbed f))
        (psEmbed (sl2cDiffOp α β X f)),
      Lp.coeFn_smul t⁻¹ (sl2cPrincipalSeriesRep ν m (γ t) (psEmbed f) - psEmbed f),
      Lp.coeFn_sub (sl2cPrincipalSeriesRep ν m (γ t) (psEmbed f)) (psEmbed f),
      hmem_toLp.coeFn_toLp, psEmbed_coeFn hf_mlp, psEmbed_coeFn hD_mlp, hqmp]
      with z h1 h2 h3 h4 h5 h6 h7
    simp only [diff_vec, g, act, Pi.sub_apply, Pi.smul_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3, h5, h6]
    have h4' : (sl2cPrincipalSeriesRep ν m (γ t) (psEmbed f) : ℂ → ℂ) z =
        psChar ν m (mobiusDenom (γ t)⁻¹ z) * (psEmbed f : ℂ → ℂ) (mobiusAct (γ t)⁻¹ z) := h4
    rw [h4', h7, Complex.real_smul, Complex.ofReal_inv]
  have hnorm_sq : ‖diff_vec‖ ^ 2 = ∫ z : ℂ, ‖g z‖ ^ 2 ∂volume := by
    have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) diff_vec diff_vec)
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) diff_vec diff_vec)] at hi
    rw [show ‖diff_vec‖ ^ 2 = ∫ z, ‖(diff_vec : ℂ → ℂ) z‖ ^ 2 ∂volume by
      simpa only [inner_self_eq_norm_sq] using hi]
    exact integral_congr_ae (by filter_upwards [hdiff_ae] with z hz; rw [hz])
  have hg_cont : Continuous g :=
    (continuous_const.mul (hact_cont.sub hf.continuous)).sub (contDiff_sl2cDiffOp α β X hf).continuous
  have hbd2 := (integral_norm_le_of_ball4 hg_cont hg_out (hη t ht_pos ht_lt)).2
  have hsq_lt : ‖diff_vec‖ ^ 2 < ε ^ 2 := by
    rw [hnorm_sq]
    have h1 : ε' ^ 2 * V4 < ε ^ 2 := by
      have hsq_v : V4 = Real.sqrt V4 ^ 2 := (Real.sq_sqrt hV4_nn).symm
      have hlt1 : ε' * Real.sqrt V4 < ε := by
        dsimp only [ε']; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      have hnn1 : 0 ≤ ε' * Real.sqrt V4 := mul_nonneg hε'_pos.le (Real.sqrt_nonneg _)
      rw [hsq_v, ← mul_pow]; exact sq_lt_sq' (by linarith) hlt1
    exact hbd2.trans_lt h1
  nlinarith [norm_nonneg diff_vec]

/-- **Exact Principal-Series Realization:**
For every `(n : ℕ, ρ : ℝ)` with `n = 0 → 0 ≤ ρ`, `sl2cPrincipalSeriesRep (-2 * ρ) (n : ℤ)` realizes
`SL2CUnitaryFamily.principal n ρ hnρ`. -/
theorem sl2cPrincipalSeriesRep_realizes (n : ℕ) (ρ : ℝ) (hnρ : n = 0 → 0 ≤ ρ) :
    Nonempty (SL2CGKUnitaryEquiv
      (sl2cIrredToGKModule (sl2cPrincipalSeriesRep (-2 * ρ) (n : ℤ))
        (sl2cPrincipalSeriesRep_strongly_continuous (-2 * ρ) (n : ℤ))
        (sl2cPrincipalSeriesRep_isTopologicallyIrreducible (-2 * ρ) (n : ℤ)))
      (sl2cGKModel (.principal n ρ hnρ))) := by
  let U := sl2cPrincipalSeriesRep (-2 * ρ) (n : ℤ)
  let hU := sl2cPrincipalSeriesRep_strongly_continuous (-2 * ρ) (n : ℤ)
  let hirr := sl2cPrincipalSeriesRep_isTopologicallyIrreducible (-2 * ρ) (n : ℤ)
  obtain ⟨F, ⟨e⟩, _⟩ := (sl2c_unconditional_gk_classification U hU hirr).2.2
  let α : ℂ := (-2 + ((n : ℤ) : ℂ) + I * ((-2 * ρ : ℝ) : ℂ)) / 2
  let β : ℂ := (-2 - ((n : ℤ) : ℂ) + I * ((-2 * ρ : ℝ) : ℂ)) / 2
  have hf₀_ne : psEmbed sl2cTestBump ≠ 0 := fun h0 => by
    have hae := psEmbed_coeFn (memLp_of_contDiff_ball contDiff_sl2cTestBump tsupport_sl2cTestBump_subset)
    rw [h0] at hae
    have hzero : ∀ᵐ z ∂(volume : Measure ℂ), sl2cTestBump z = 0 := by
      filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with z hz1 hz2
      rw [← hz1, hz2]; rfl
    have hball0 : (volume : Measure ℂ) (Metric.ball (0 : ℂ) 1) = 0 :=
      measure_mono_null (fun z hz => by
        intro hval
        have h1 : sl2cTestBump z = 1 := by
          simp [sl2cTestBump, sl2cBumpObj.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
        exact one_ne_zero (h1.symm.trans hval)) (ae_iff.mp hzero)
    exact (Metric.measure_ball_pos (volume : Measure ℂ) 0 zero_lt_one).ne' hball0
  rcases sl2c_mat_traces with ⟨htJ1, htJ2, htJ3, htK1, htK2, htK3⟩
  have hcas := sl2c_casimirs_of_duality U hU hirr e α β psEmbed
    (fun f g hf hsf hg hsg => Lp.ext <| by
      have hf' := memLp_of_contDiff_ball hf hsf; have hg' := memLp_of_contDiff_ball hg hsg
      have hfg' : MemLp (fun z => f z + g z) 2 (volume : Measure ℂ) := hf'.add hg'
      filter_upwards [psEmbed_coeFn hfg', Lp.coeFn_add (psEmbed f) (psEmbed g),
        psEmbed_coeFn hf', psEmbed_coeFn hg'] with z h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4])
    (fun c f hf hsf => Lp.ext <| by
      have hf' := memLp_of_contDiff_ball hf hsf
      filter_upwards [psEmbed_coeFn (hf'.const_mul c), Lp.coeFn_smul c (psEmbed f), psEmbed_coeFn hf']
        with z h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3])
    (fun f g hfg => by congr 1; exact funext hfg)
    (fun f hf hs => psEmbed_hasDerivAt (-2 * ρ) (n : ℤ) hf hs su2Rot1_zero su2Rot1_contDiff su2Rot1_hasDerivAt htJ1)
    (fun f hf hs => psEmbed_hasDerivAt (-2 * ρ) (n : ℤ) hf hs su2Rot2_zero su2Rot2_contDiff su2Rot2_hasDerivAt htJ2)
    (fun f hf hs => psEmbed_hasDerivAt (-2 * ρ) (n : ℤ) hf hs su2Rot3_zero su2Rot3_contDiff su2Rot3_hasDerivAt htJ3)
    (fun f hf hs => psEmbed_hasDerivAt (-2 * ρ) (n : ℤ) hf hs sl2cBoost1_zero sl2cBoost1_contDiff sl2cBoost1_hasDerivAt htK1)
    (fun f hf hs => psEmbed_hasDerivAt (-2 * ρ) (n : ℤ) hf hs sl2cBoost2_zero sl2cBoost2_contDiff sl2cBoost2_hasDerivAt htK2)
    (fun f hf hs => psEmbed_hasDerivAt (-2 * ρ) (n : ℤ) hf hs sl2cBoost3_zero sl2cBoost3_contDiff sl2cBoost3_hasDerivAt htK3)
    contDiff_sl2cTestBump tsupport_sl2cTestBump_subset hf₀_ne
  have hc1 : F.casimir1Val = ((n : ℝ) / 2) ^ 2 - ρ ^ 2 - 1 := by
    have h1 := congr_arg Complex.re hcas.1
    rw [Complex.ofReal_re] at h1
    have hval : ((α * (α + 2) + β * (β + 2)) / 2) = ((((n : ℝ) / 2) ^ 2 - ρ ^ 2 - 1 : ℝ) : ℂ) := by
      dsimp only [α, β]; push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [hval, Complex.ofReal_re] at h1; exact h1
  have hc2 : F.casimir2Val = ((n : ℝ) / 2) * ρ := by
    have h2 := congr_arg Complex.re hcas.2
    rw [Complex.ofReal_re] at h2
    have hval : (I * (α * (α + 2) - β * (β + 2)) / 4) = ((((n : ℝ) / 2) * ρ : ℝ) : ℂ) := by
      dsimp only [α, β]; push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [hval, Complex.ofReal_re] at h2; exact h2
  have hpar : ∀ ψ : SL2CPrincipalSeriesL2, U (-1) ψ = ((-1 : ℂ) ^ n) • ψ := fun ψ => by
    change wignerZeroPrincipalSeriesRep (-2 * ρ) (n : ℤ) (poincareRot (-1)) ψ = _
    simpa [zpow_natCast] using wignerZeroPrincipalSeriesRep_neg_one (-2 * ρ) (n : ℤ) ψ
  have hnontriv : ∃ (A : SL2C) (ψ : SL2CPrincipalSeriesL2), U A ψ ≠ ψ := by
    obtain ⟨A, hA⟩ := sl2cPrincipalSeriesRep_nontrivial (-2 * ρ) (n : ℤ)
    by_contra hall; push Not at hall
    exact hA (LinearIsometry.ext (hall A))
  have hF := sl2c_family_eq_principal_of_casimirs U hU hirr e n ρ hnρ hc1 hc2 hpar hnontriv
  subst hF; exact ⟨e⟩

/-! ### Section 3: Complementary-Series Realization (`SL2CUnitaryFamily.complementary σ hσ0 hσ1`) -/

private def compEmbed (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (f : ℂ → ℂ) : SL2CComplementaryHilb σ :=
  if h : ContDiff ℝ ∞ f ∧ HasCompactSupport f then rieszEmbed σ hσ0 hσ1 (h.2.toSchwartzMap h.1) else 0

private lemma compEmbed_eq {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {f : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) :
    compEmbed σ hσ0 hσ1 f = rieszEmbed σ hσ0 hσ1 (hcs.toSchwartzMap hf) :=
  dif_pos ⟨hf, hcs⟩

private lemma compEmbed_hasDerivAt {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hsupp : tsupport f ⊆ Metric.closedBall (0 : ℂ) 2)
    {γ : ℝ → SL2C} {X : Mat2} (hγ0 : γ 0 = 1)
    (hγ_cd : ContDiff ℝ ∞ fun t => matOfSL2C (γ t))
    (hγ_d : HasDerivAt (fun t => matOfSL2C (γ t)) X 0)
    (hX_tr : X 0 0 + X 1 1 = 0) :
    HasDerivAt (fun t => sl2cComplementarySeriesRep σ hσ0 hσ1 (γ t) (compEmbed σ hσ0 hσ1 f))
      (compEmbed σ hσ0 hσ1 (sl2cDiffOp (-1 - (σ : ℂ)) (-1 - (σ : ℂ)) X f)) 0 := by
  let α : ℂ := -1 - (σ : ℂ)
  let act : ℝ → ℂ → ℂ := fun t z => compActFn σ (γ t) f z
  obtain ⟨δ, hδ_pos, _, hout_zero, hpole_gt, hunif⟩ := sl2c_action_unif_deriv α α hf hsupp hγ0 hγ_cd hγ_d hX_tr act
    (fun t z hdom _ => by simp only [act, compActFn, if_pos hdom, compChar_eq_mulChar σ hdom, α])
    (fun t z hdom => by simp [act, compActFn, hdom])
    (fun t z hdom hf0 => by simp [act, compActFn, hdom, hf0])
  have hcs_f : HasCompactSupport f := hasCompactSupport_of_tsupport_ball hsupp
  let fS : 𝓢(ℂ, ℂ) := hcs_f.toSchwartzMap hf
  have hcs_Df : HasCompactSupport (sl2cDiffOp α α X f) :=
    hasCompactSupport_of_tsupport_ball ((tsupport_sl2cDiffOp_subset α α X f).trans hsupp)
  let DfS : 𝓢(ℂ, ℂ) := hcs_Df.toSchwartzMap (contDiff_sl2cDiffOp α α X hf)
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  let V4 : ℝ := ((volume : Measure ℂ) (Metric.closedBall (0 : ℂ) 4)).toReal
  let I1 : ℝ := ∫ ξ in Metric.closedBall (0 : ℂ) 1, ‖ξ‖ ^ (-2 * σ) ∂volume
  have hV4_nn : 0 ≤ V4 := ENNReal.toReal_nonneg
  have hI1_nn : 0 ≤ I1 := setIntegral_nonneg measurableSet_closedBall fun ξ _ => Real.rpow_nonneg (norm_nonneg _) _
  let Kconst : ℝ := rieszConst σ * (I1 * V4 ^ 2 + V4)
  have hK_nn : 0 ≤ Kconst := mul_nonneg (rieszConst_pos hσ0 hσ1).le (by positivity)
  let ε' : ℝ := ε / (Real.sqrt Kconst + 1)
  have hε'_pos : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨η, hη_pos, hη_le, hη⟩ := hunif ε' hε'_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨η, hη_pos, fun t ht_dist ht_ne => ?_⟩
  rw [zero_add]
  have ht_pos : 0 < |t| := abs_pos.mpr (Set.mem_compl_singleton_iff.mp ht_ne)
  have ht_lt : |t| < η := by simpa [Real.dist_eq, sub_zero] using ht_dist
  have ht_le : |t| ≤ δ := ht_lt.le.trans hη_le
  have hvan : VanishesNear (sl2cPoleSet (γ t) : Set ℂ) fS := fun p hp => by
    have hp4 : 4 < ‖p‖ := hpole_gt t ht_le p hp
    refine ⟨Metric.ball p 1, Metric.ball_mem_nhds p zero_lt_one, fun z hz => ?_⟩
    have hz_gt : 2 < ‖z‖ := by
      have := norm_sub_norm_le p z
      have hlt1 : ‖p - z‖ < 1 := by rw [norm_sub_rev]; simpa [Metric.mem_ball, dist_eq_norm] using hz
      linarith
    exact image_eq_zero_of_notMem_tsupport fun hm => by
      have hz2 : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hsupp hm
      linarith
  have h0_eq : sl2cComplementarySeriesRep σ hσ0 hσ1 (γ 0) (compEmbed σ hσ0 hσ1 f) = compEmbed σ hσ0 hσ1 f := by
    rw [hγ0, map_one]; rfl
  rw [h0_eq, dist_eq_norm, compEmbed_eq hσ0 hσ1 hf hcs_f,
    compEmbed_eq hσ0 hσ1 (contDiff_sl2cDiffOp α α X hf) hcs_Df]
  have hact_emb : sl2cComplementarySeriesRep σ hσ0 hσ1 (γ t) (rieszEmbed σ hσ0 hσ1 fS) =
      rieszEmbed σ hσ0 hσ1 (compActSchwartz σ (γ t) fS hcs_f hvan) :=
    sl2cCompOp_rieszEmbed hσ0 hσ1 (γ t) hcs_f hvan
  rw [hact_emb]
  let hS : 𝓢(ℂ, ℂ) := ((t⁻¹ : ℝ) : ℂ) • (compActSchwartz σ (γ t) fS hcs_f hvan - fS) - DfS
  have hvec_eq : t⁻¹ • (rieszEmbed σ hσ0 hσ1 (compActSchwartz σ (γ t) fS hcs_f hvan) - rieszEmbed σ hσ0 hσ1 fS) -
      rieszEmbed σ hσ0 hσ1 DfS = rieszEmbed σ hσ0 hσ1 hS := by
    simp only [hS, map_sub, map_smul]; rw [Complex.coe_smul]; rfl
  rw [hvec_eq]
  have hhS_apply (z : ℂ) : hS z = ((t : ℂ)⁻¹ * (act t z - f z)) - sl2cDiffOp α α X f z := by
    change ((t⁻¹ : ℝ) : ℂ) * (compActFn σ (γ t) f z - f z) - sl2cDiffOp α α X f z = _
    rw [Complex.ofReal_inv]
  have hhS_out : ∀ z, z ∉ Metric.closedBall (0 : ℂ) 4 → hS z = 0 := fun z hz => by
    have h42 : z ∉ Metric.closedBall (0 : ℂ) 2 := fun h2 => hz (Metric.closedBall_subset_closedBall (by norm_num) h2)
    have hf0 : f z = 0 := image_eq_zero_of_notMem_tsupport fun hm => h42 (hsupp hm)
    have hD0 : sl2cDiffOp α α X f z = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
      h42 (hsupp (tsupport_sl2cDiffOp_subset α α X f hm))
    rw [hhS_apply, hout_zero t ht_le z hz, hf0, hD0]; simp
  have hbd := integral_norm_le_of_ball4 hS.continuous hhS_out
    (fun z hz => by rw [hhS_apply]; exact hη t ht_pos ht_lt z hz)
  have hnorm_le := rieszEmbed_norm_sq_le hσ0 hσ1 hS
  have hsq_le : ‖rieszEmbed σ hσ0 hσ1 hS‖ ^ 2 ≤ ε' ^ 2 * Kconst := by
    have h1 : (∫ z : ℂ, ‖hS z‖ ∂volume) ^ 2 ≤ (ε' * V4) ^ 2 :=
      pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hbd.1 2
    have h2 : I1 * (∫ z : ℂ, ‖hS z‖ ∂volume) ^ 2 + (∫ z : ℂ, ‖hS z‖ ^ 2 ∂volume) ≤
        I1 * (ε' * V4) ^ 2 + ε' ^ 2 * V4 := add_le_add (mul_le_mul_of_nonneg_left h1 hI1_nn) hbd.2
    calc ‖rieszEmbed σ hσ0 hσ1 hS‖ ^ 2
        ≤ rieszConst σ * (I1 * (∫ z : ℂ, ‖hS z‖ ∂volume) ^ 2 + ∫ z : ℂ, ‖hS z‖ ^ 2 ∂volume) := hnorm_le
      _ ≤ rieszConst σ * (I1 * (ε' * V4) ^ 2 + ε' ^ 2 * V4) :=
          mul_le_mul_of_nonneg_left h2 (rieszConst_pos hσ0 hσ1).le
      _ = ε' ^ 2 * Kconst := by dsimp only [Kconst]; ring
  have hsq_lt : ‖rieszEmbed σ hσ0 hσ1 hS‖ ^ 2 < ε ^ 2 := by
    refine hsq_le.trans_lt ?_
    have hsq_k : Kconst = Real.sqrt Kconst ^ 2 := (Real.sq_sqrt hK_nn).symm
    have hlt1 : ε' * Real.sqrt Kconst < ε := by
      dsimp only [ε']; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    have hnn1 : 0 ≤ ε' * Real.sqrt Kconst := mul_nonneg hε'_pos.le (Real.sqrt_nonneg _)
    rw [hsq_k, ← mul_pow]; exact sq_lt_sq' (by linarith) hlt1
  nlinarith [norm_nonneg (rieszEmbed σ hσ0 hσ1 hS)]

/-- **Exact Complementary-Series Realization:**
For every `0 < σ < 1`, `sl2cComplementarySeriesRep σ hσ0 hσ1` realizes
`SL2CUnitaryFamily.complementary σ hσ0 hσ1`. -/
theorem sl2cComplementarySeriesRep_realizes {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    Nonempty (SL2CGKUnitaryEquiv
      (sl2cIrredToGKModule (sl2cComplementarySeriesRep σ hσ0 hσ1)
        (sl2cComplementarySeriesRep_strongly_continuous hσ0 hσ1)
        (sl2cComplementarySeriesRep_isTopologicallyIrreducible hσ0 hσ1))
      (sl2cGKModel (.complementary σ hσ0 hσ1))) := by
  let U := sl2cComplementarySeriesRep σ hσ0 hσ1
  let hU := sl2cComplementarySeriesRep_strongly_continuous hσ0 hσ1
  let hirr := sl2cComplementarySeriesRep_isTopologicallyIrreducible hσ0 hσ1
  obtain ⟨F, ⟨e⟩, _⟩ := (sl2c_unconditional_gk_classification U hU hirr).2.2
  let α : ℂ := -1 - (σ : ℂ)
  have hf₀_ne : compEmbed σ hσ0 hσ1 sl2cTestBump ≠ 0 := by
    have hcs := hasCompactSupport_of_tsupport_ball tsupport_sl2cTestBump_subset
    rw [compEmbed_eq hσ0 hσ1 contDiff_sl2cTestBump hcs]
    intro h0
    have hS0 : hcs.toSchwartzMap contDiff_sl2cTestBump = 0 :=
      rieszEmbed_injective hσ0 hσ1 (h0.trans (map_zero _).symm)
    have hval := congr_fun (congr_arg DFunLike.coe hS0) (0 : ℂ)
    change sl2cTestBump 0 = 0 at hval; rw [sl2cTestBump_zero] at hval; exact one_ne_zero hval
  rcases sl2c_mat_traces with ⟨htJ1, htJ2, htJ3, htK1, htK2, htK3⟩
  have hcas := sl2c_casimirs_of_duality U hU hirr e α α (compEmbed σ hσ0 hσ1)
    (fun f g hf hsf hg hsg => by
      have hcsf := hasCompactSupport_of_tsupport_ball hsf
      have hcsg := hasCompactSupport_of_tsupport_ball hsg
      rw [compEmbed_eq hσ0 hσ1 hf hcsf, compEmbed_eq hσ0 hσ1 hg hcsg,
        compEmbed_eq hσ0 hσ1 (hf.add hg) (hcsf.add hcsg), ← map_add]
      congr 1)
    (fun c f hf hsf => by
      have hcsf := hasCompactSupport_of_tsupport_ball hsf
      rw [compEmbed_eq hσ0 hσ1 hf hcsf,
        compEmbed_eq hσ0 hσ1 (contDiff_const.mul hf)
          (hasCompactSupport_of_tsupport_ball ((tsupport_mul_subset_right (f := fun _ => c) (g := f)).trans hsf)),
        ← map_smul]
      congr 1)
    (fun f g hfg => by congr 1; exact funext hfg)
    (fun f hf hs => compEmbed_hasDerivAt hσ0 hσ1 hf hs su2Rot1_zero su2Rot1_contDiff su2Rot1_hasDerivAt htJ1)
    (fun f hf hs => compEmbed_hasDerivAt hσ0 hσ1 hf hs su2Rot2_zero su2Rot2_contDiff su2Rot2_hasDerivAt htJ2)
    (fun f hf hs => compEmbed_hasDerivAt hσ0 hσ1 hf hs su2Rot3_zero su2Rot3_contDiff su2Rot3_hasDerivAt htJ3)
    (fun f hf hs => compEmbed_hasDerivAt hσ0 hσ1 hf hs sl2cBoost1_zero sl2cBoost1_contDiff sl2cBoost1_hasDerivAt htK1)
    (fun f hf hs => compEmbed_hasDerivAt hσ0 hσ1 hf hs sl2cBoost2_zero sl2cBoost2_contDiff sl2cBoost2_hasDerivAt htK2)
    (fun f hf hs => compEmbed_hasDerivAt hσ0 hσ1 hf hs sl2cBoost3_zero sl2cBoost3_contDiff sl2cBoost3_hasDerivAt htK3)
    contDiff_sl2cTestBump tsupport_sl2cTestBump_subset hf₀_ne
  have hc1 : F.casimir1Val = σ ^ 2 - 1 := by
    have h1 := congr_arg Complex.re hcas.1
    rw [Complex.ofReal_re] at h1
    have hval : ((α * (α + 2) + α * (α + 2)) / 2) = ((σ ^ 2 - 1 : ℝ) : ℂ) := by
      dsimp only [α]; push_cast; ring
    rw [hval, Complex.ofReal_re] at h1; exact h1
  have hc2 : F.casimir2Val = 0 := by
    have h2 := congr_arg Complex.re hcas.2
    simp only [sub_self, mul_zero, zero_div, Complex.ofReal_re, Complex.zero_re] at h2
    exact h2
  have hpar : ∀ ψ : SL2CComplementaryHilb σ, U (-1) ψ = (1 : ℂ) • ψ := by
    have heq : U (-1) = LinearIsometry.id := sl2cCompOp_eq_of_dense hσ0 hσ1 ∅ fun f hfs _ => by
      have hfv : VanishesNear (sl2cPoleSet (-1 : SL2C) : Set ℂ) f := fun p hp => by simp [sl2cPoleSet] at hp
      change sl2cCompOp hσ0 hσ1 (-1) (rieszEmbed σ hσ0 hσ1 f) = rieszEmbed σ hσ0 hσ1 f
      rw [sl2cCompOp_rieszEmbed hσ0 hσ1 (-1) hfs hfv]
      congr 1; apply SchwartzMap.ext; intro z
      change compActFn σ (-1) f z = f z
      rw [compActFn, sl2c_neg_one_inv]
      have hden : mobiusDenom (-1 : SL2C) z = -1 := by simp [mobiusDenom]
      have hact : mobiusAct (-1 : SL2C) z = z := by simp [mobiusAct, mobiusDenom]
      have hdom : z ∈ mobiusDom (-1 : SL2C) := by simp [mobiusDom, hden]
      rw [if_pos hdom, hden, hact]; simp
    intro ψ; rw [heq, one_smul]; rfl
  have hF := sl2c_family_eq_complementary_of_casimirs U hU hirr e hσ0 hσ1 hc1 hc2 hpar
  subst hF; exact ⟨e⟩

/-! ### Section 4: Complete Surjectivity & Exact `↔` Bijection Theorems for `SL(2, ℂ)` -/

/-- **Surjectivity / Concrete Hilbert-Space Realization of `SL(2, ℂ)`:**
EVERY `F : SL2CUnitaryFamily` is realized by a concrete strongly continuous topologically
irreducible unitary Hilbert-space representation of `SL(2, ℂ)` whose canonical
`(𝔰𝔩(2, ℂ), SU(2))`-module is unitarily `(𝔤, K)`-isomorphic to `sl2cGKModel F`. -/
theorem sl2c_gelfandNaimark_realization (F : SL2CUnitaryFamily) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (U : SL2C →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
      (hirr : IsUnitaryIrreducible U),
      Nonempty (SL2CGKUnitaryEquiv (sl2cIrredToGKModule U hU hirr) (sl2cGKModel F)) := by
  cases F with
  | trivial =>
    exact ⟨ℂ, inferInstance, inferInstance, inferInstance, sl2cTrivialRep,
      sl2cTrivialRep_strongly_continuous, sl2cTrivialRep_isIrreducible, sl2cTrivialRep_realizes_trivial⟩
  | principal n ρ hnρ =>
    exact ⟨SL2CPrincipalSeriesL2, inferInstance, inferInstance, inferInstance,
      sl2cPrincipalSeriesRep (-2 * ρ) (n : ℤ),
      sl2cPrincipalSeriesRep_strongly_continuous (-2 * ρ) (n : ℤ),
      sl2cPrincipalSeriesRep_isTopologicallyIrreducible (-2 * ρ) (n : ℤ),
      sl2cPrincipalSeriesRep_realizes n ρ hnρ⟩
  | complementary σ hσ0 hσ1 =>
    exact ⟨SL2CComplementaryHilb σ, inferInstance, inferInstance, inferInstance,
      sl2cComplementarySeriesRep σ hσ0 hσ1,
      sl2cComplementarySeriesRep_strongly_continuous hσ0 hσ1,
      sl2cComplementarySeriesRep_isTopologicallyIrreducible hσ0 hσ1,
      sl2cComplementarySeriesRep_realizes hσ0 hσ1⟩

end SL2CRealization

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
