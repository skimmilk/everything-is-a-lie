/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanTwoPoint

/-!
# Non-Vacuous Non-Radial Witnesses for Arbitrary-`TestFnR2` 2-Point Wightman Theory

Provides explicit non-vacuous witnesses for the unconditional interacting 2-point Minkowski
Wightman distribution `dirHDWightman2 hm hlam` (`m > 0, lam ≥ 0`):

1. **Non-Radial Spacelike Locality (`nonRadialBumpLeft`, `nonRadialBumpRight`,
   `nonRadialBumpLeft_not_radial`, `nonRadialBumpRight_not_radial`,
   `nonRadialBumps_spacelike_separated`, `nonRadialBumps_spacelike_locality`):**
   two explicit non-radial bumps centered at `(0, -3)` and `(0, 3)` whose supports are spacelike
   separated and satisfy `dirHDWightman2 hm hlam L R = dirHDWightman2 hm hlam R L` for all
   `m > 0, lam ≥ 0`.
2. **Timelike Separation Check (`nonRadialBumpPast`, `nonRadialBumpFuture`,
   `nonRadialBumps_timelike_separated`):**
   two explicit bumps centered at `(-3, 0)` and `(3, 0)` that are strictly timelike separated.
3. **Non-Radial Poincaré Covariance Check (`nonRadialBumpRight_poincare_ne`,
   `nonRadialBumps_poincare_covariance`):**
   verifies `R.poincareAct 1 (2, 3) ≠ R` and exact 1+1D Poincaré invariance of `dirHDWightman2`.
4. **Free-Field (`m = 1, lam = 0`) Non-Radial Strict Positivity Witness
   (`dirHDWightman2_free_field_nonradial_strict_pos`):**
   constructs an explicit non-radial `f : TestFnR2` with `0 < (dirHDWightman2 one_pos le_rfl f f).re`,
   certifying that `dirHDWightman2` is strictly non-trivial.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section GeneralWightmanWitnesses

lemma normRadialDisk_at_zero_pos : 0 < normRadialDisk.fn.toFun (0, 0) := by
  change 0 < (∫ x : ℝ × ℝ, radialDiskTestFnR2.fn.toFun x)⁻¹ * radialDiskTestFnR2.fn.toFun (0, 0)
  rw [radialDiskTestFnR2_at_zero, mul_one]
  exact inv_pos.mpr radialDiskTestFnR2_integral_pos

private lemma tsupport_translate_normRadialDisk_subset (c : ℝ × ℝ) :
    tsupport (normRadialDisk.fn.translate c).toFun ⊆
      {x : ℝ × ℝ | (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ 1} := by
  have hclosed : IsClosed {x : ℝ × ℝ | (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  refine closure_minimal (fun x hx => ?_) hclosed
  change (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ 1
  by_contra hnot
  push Not at hnot
  have h0 : (normRadialDisk.fn.translate c).toFun x = 0 := by
    rw [TestFnR2.translate_toFun]
    exact normRadialDisk.diskSupp (x.1 - c.1, x.2 - c.2) fun hmem => by
      have hmem' : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < 1 ^ 2 := hmem
      linarith
  exact hx h0

/-! ### 1. Non-Radial Spacelike-Separated Bumps & Locality Witness -/

/-- Non-radial bump centered at `(0, -3)` of radius `1`. -/
def nonRadialBumpLeft : TestFnR2 := normRadialDisk.fn.translate (0, -3)

/-- Non-radial bump centered at `(0, 3)` of radius `1`. -/
def nonRadialBumpRight : TestFnR2 := normRadialDisk.fn.translate (0, 3)

theorem nonRadialBumpLeft_not_radial : ¬ ∀ θ : ℝ, nonRadialBumpLeft.rotate θ = nonRadialBumpLeft := by
  intro hall
  have h := congr_arg (fun f : TestFnR2 => f.toFun (0, -3)) (hall Real.pi)
  have hL : (nonRadialBumpLeft.rotate Real.pi).toFun (0, -3) = 0 := by
    simp only [nonRadialBumpLeft, TestFnR2.rotate_toFun, TestFnR2.translate_toFun, rot2D,
      Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
    refine normRadialDisk.diskSupp _ fun hmem => ?_
    dsimp only [euclidOpenDisk] at hmem; norm_num at hmem
  have hR : nonRadialBumpLeft.toFun (0, -3) = normRadialDisk.fn.toFun (0, 0) := by
    simp [nonRadialBumpLeft, TestFnR2.translate_toFun]
  rw [hL, hR] at h
  exact normRadialDisk_at_zero_pos.ne h

theorem nonRadialBumpRight_not_radial : ¬ ∀ θ : ℝ, nonRadialBumpRight.rotate θ = nonRadialBumpRight := by
  intro hall
  have h := congr_arg (fun f : TestFnR2 => f.toFun (0, 3)) (hall Real.pi)
  have hL : (nonRadialBumpRight.rotate Real.pi).toFun (0, 3) = 0 := by
    simp only [nonRadialBumpRight, TestFnR2.rotate_toFun, TestFnR2.translate_toFun, rot2D,
      Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
    refine normRadialDisk.diskSupp _ fun hmem => ?_
    dsimp only [euclidOpenDisk] at hmem; norm_num at hmem
  have hR : nonRadialBumpRight.toFun (0, 3) = normRadialDisk.fn.toFun (0, 0) := by
    simp [nonRadialBumpRight, TestFnR2.translate_toFun]
  rw [hL, hR] at h
  exact normRadialDisk_at_zero_pos.ne h

theorem nonRadialBumps_spacelike_separated :
    ∀ x ∈ tsupport nonRadialBumpLeft.toFun, ∀ y ∈ tsupport nonRadialBumpRight.toFun,
      (x.1 - y.1) ^ 2 < (x.2 - y.2) ^ 2 := by
  intro x hx y hy
  have hx' : (x.1 - 0) ^ 2 + (x.2 - -3) ^ 2 ≤ 1 := tsupport_translate_normRadialDisk_subset (0, -3) hx
  have hy' : (y.1 - 0) ^ 2 + (y.2 - 3) ^ 2 ≤ 1 := tsupport_translate_normRadialDisk_subset (0, 3) hy
  have hx1 : |x.1| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (x.2 - -3)]
  have hy1 : |y.1| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (y.2 - 3)]
  have hx2 : x.2 ≤ -2 := by nlinarith [sq_nonneg (x.1 - 0)]
  have hy2 : 2 ≤ y.2 := by nlinarith [sq_nonneg (y.1 - 0)]
  have hd1 : |x.1 - y.1| ≤ 2 := by
    have := abs_sub x.1 y.1; linarith
  have hsq1 : (x.1 - y.1) ^ 2 ≤ 4 := by
    nlinarith [sq_abs (x.1 - y.1), abs_nonneg (x.1 - y.1)]
  have hsq2 : 16 ≤ (x.2 - y.2) ^ 2 := by nlinarith
  linarith

theorem nonRadialBumps_spacelike_locality {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) :
    dirHDWightman2 hm hlam nonRadialBumpLeft nonRadialBumpRight =
      dirHDWightman2 hm hlam nonRadialBumpRight nonRadialBumpLeft :=
  dirHDWightman2_spacelike_locality hm hlam nonRadialBumpLeft nonRadialBumpRight
    nonRadialBumps_spacelike_separated

/-! ### 2. Timelike Separation Check -/

/-- Non-radial bump centered at `(-3, 0)` of radius `1`. -/
def nonRadialBumpPast : TestFnR2 := normRadialDisk.fn.translate (-3, 0)

/-- Non-radial bump centered at `(3, 0)` of radius `1`. -/
def nonRadialBumpFuture : TestFnR2 := normRadialDisk.fn.translate (3, 0)

theorem nonRadialBumps_timelike_separated :
    ∀ x ∈ tsupport nonRadialBumpPast.toFun, ∀ y ∈ tsupport nonRadialBumpFuture.toFun,
      (x.2 - y.2) ^ 2 < (x.1 - y.1) ^ 2 := by
  intro x hx y hy
  have hx' : (x.1 - -3) ^ 2 + (x.2 - 0) ^ 2 ≤ 1 := tsupport_translate_normRadialDisk_subset (-3, 0) hx
  have hy' : (y.1 - 3) ^ 2 + (y.2 - 0) ^ 2 ≤ 1 := tsupport_translate_normRadialDisk_subset (3, 0) hy
  have hx2 : |x.2| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (x.1 - -3)]
  have hy2 : |y.2| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (y.1 - 3)]
  have hx1 : x.1 ≤ -2 := by nlinarith [sq_nonneg (x.2 - 0)]
  have hy1 : 2 ≤ y.1 := by nlinarith [sq_nonneg (y.2 - 0)]
  have hd2 : |x.2 - y.2| ≤ 2 := by have := abs_sub x.2 y.2; linarith
  have hsq2 : (x.2 - y.2) ^ 2 ≤ 4 := by nlinarith [sq_abs (x.2 - y.2), abs_nonneg (x.2 - y.2)]
  have hsq1 : 16 ≤ (x.1 - y.1) ^ 2 := by nlinarith
  linarith

/-! ### 3. Non-Radial Boost & Poincaré Covariance Check -/

theorem nonRadialBumpRight_poincare_ne :
    nonRadialBumpRight.poincareAct 1 (2, 3) ≠ nonRadialBumpRight := by
  intro heq
  have h := congr_arg (fun f : TestFnR2 => f.toFun (0, 3)) heq
  have hR : nonRadialBumpRight.toFun (0, 3) = normRadialDisk.fn.toFun (0, 0) := by
    simp [nonRadialBumpRight, TestFnR2.translate_toFun]
  have hL : (nonRadialBumpRight.poincareAct 1 (2, 3)).toFun (0, 3) = 0 := by
    simp only [TestFnR2.poincareAct, TestFnR2.translate_toFun, TestFnR2.minkBoost_toFun,
      nonRadialBumpRight, minkBoost2D, Real.cosh_neg, Real.sinh_neg]
    refine normRadialDisk.diskSupp _ fun hmem => ?_
    have hmem' : ((0 - 2) * Real.cosh 1 - (3 - 3) * -Real.sinh 1 - 0) ^ 2 +
        ((3 - 3) * Real.cosh 1 - (0 - 2) * -Real.sinh 1 - 3) ^ 2 < 1 ^ 2 := hmem
    have hcosh : 1 ≤ Real.cosh 1 := by
      rw [Real.cosh_eq]
      have hsq : 0 ≤ (Real.exp 1 - 1) ^ 2 := sq_nonneg _
      have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith [mul_nonneg (inv_nonneg.mpr hpos.le) hsq,
        show (Real.exp 1)⁻¹ = Real.exp (-1) by rw [Real.exp_neg]]
    have hx1 : ((0 - 2) * Real.cosh 1 - (3 - 3) * -Real.sinh 1 - 0) ^ 2 = 4 * (Real.cosh 1) ^ 2 := by ring
    nlinarith [sq_nonneg (((3 - 3) * Real.cosh 1 - (0 - 2) * -Real.sinh 1) - 3)]
  rw [hL, hR] at h
  exact normRadialDisk_at_zero_pos.ne h

theorem nonRadialBumps_poincare_covariance {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) :
    dirHDWightman2 hm hlam (nonRadialBumpLeft.poincareAct 1 (2, 3))
        (nonRadialBumpRight.poincareAct 1 (2, 3)) =
      dirHDWightman2 hm hlam nonRadialBumpLeft nonRadialBumpRight :=
  dirHDWightman2_poincare_invariant hm hlam 1 (2, 3) nonRadialBumpLeft nonRadialBumpRight

/-! ### 4. Free-Field (`m = 1, lam = 0`) Non-Radial Strict Positivity Witness -/

private lemma dirHDInfSchwinger_free_reflected_pos :
    let g := normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two
    0 < phi4R2HDSchwinger 1 one_pos 0 le_rfl 2 ![g.fn.reflect1, g.fn] := by
  intro g
  have hMB := unconditionalDirichletHDMonotoneAndBounded 1 one_pos 0 le_rfl
  have hg_nn : ∀ x, 0 ≤ g.fn.toFun x := fun x => normRadialDisk_nonneg _
  have hpair_nn : ∀ (i : Fin 2) (x : ℝ × ℝ), 0 ≤ (![g.fn.reflect1, g.fn] i).toFun x := fun i x => by
    fin_cases i
    · exact hg_nn _
    · exact hg_nn _
  have h8 : (0 : ℝ) < 8 := by norm_num
  have hsq8 : IsDirSquare (dirSquare 0 (0, 0) 8) := ⟨0, (0, 0), 8, h8, rfl⟩
  have hge_fin : dirHDSchwinger 1 one_pos 0 le_rfl 0 (0, 0) 8 h8 2 ![g.fn.reflect1, g.fn] ≤
      phi4R2HDSchwinger 1 one_pos 0 le_rfl 2 ![g.fn.reflect1, g.fn] := by
    rw [phi4R2HDSchwinger, dirHDInfSchwinger_eq_sSup_of_nonneg hMB _ hpair_nn,
      ← dirHDSchwingerSet_dirSquare 1 one_pos 0 le_rfl 0 (0, 0) 8 h8 2 ![g.fn.reflect1, g.fn]]
    obtain ⟨M, hM⟩ := hMB.bdd_above_nonneg _ hpair_nn
    exact le_csSup ⟨M, fun _ ⟨Ω, hΩ, hy⟩ => hy ▸ hM Ω hΩ⟩ ⟨dirSquare 0 (0, 0) 8, hsq8, rfl⟩
  refine lt_of_lt_of_le ?_ hge_fin
  have h8m : (0 : ℝ) < 8 * 1 := by norm_num
  let μ := gffMeasure (2 * (8 * 1)) (by positivity)
  have hmeas_eq : dirHDMeasure 1 one_pos 8 h8 0 le_rfl = μ := by
    unfold dirHDMeasure; dsimp only [μ]
    simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one,
      dirHDPartition, integral_const, probReal_univ, smul_eq_mul, mul_one, inv_one, one_smul]
    exact withDensity_one
  let d : DirPosTimeTest :=
    { toFun := dirPullback 0 (0, 0) 8 g.fn
      measurable := measurable_dirPullback 0 (0, 0) 8 g.fn
      integrable := (integrableOn_dirPullback 0 (0, 0) 8 g.fn).1
      integrable_sq := (integrableOn_dirPullback 0 (0, 0) 8 g.fn).2
      support_pos := fun y _ hy => by
        unfold dirPullback unitToDirSquare euclidIsom
        simp only [rot2D_zero, add_zero]
        exact g.posSupp _ (by dsimp only; linarith) }
  have hphi_tr : (fun ω => phiDirSquare 1 one_pos 0 (0, 0) 8 h8 g.fn (dirTimeReflect ω)) =ᵐ[μ]
      phiDirSquare 1 one_pos 0 (0, 0) 8 h8 g.fn.reflect1 := by
    have hpull : ∀ y : ℝ × ℝ, dirPullback 0 (0, 0) 8 g.fn (timeReflect y) =
        dirPullback 0 (0, 0) 8 g.fn.reflect1 y := fun y => by
      unfold dirPullback unitToDirSquare euclidIsom timeReflect TestFnR2.reflect1
      simp only [rot2D_zero, add_zero]; exact congrArg g.fn.toFun (Prod.ext (by ring) rfl)
    have hstep : ∀ K ω, dirWick (8 * 1) K 1 (dirPullback 0 (0, 0) 8 g.fn) (dirTimeReflect ω) =
        dirWick (8 * 1) K 1 (dirPullback 0 (0, 0) 8 g.fn.reflect1) ω := fun K ω => by
      rw [dirWick_comp_timeReflect (8 * 1) K 1 (integrableOn_dirPullback 0 (0, 0) 8 g.fn).1 ω]
      unfold dirWick; exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [hpull y])
    exact (dirWickLimitRep_comp_mp (8 * 1) h8m (by omega : 1 ≤ 1) dirTimeReflect
      (measurePreserving_dirTimeReflect (8 * 1) h8m)
      (measurable_dirPullback 0 (0, 0) 8 g.fn) (measurable_dirPullback 0 (0, 0) 8 g.fn.reflect1)
      (integrableOn_dirPullback 0 (0, 0) 8 g.fn).1 (integrableOn_dirPullback 0 (0, 0) 8 g.fn.reflect1).1
      (integrableOn_dirPullback 0 (0, 0) 8 g.fn).2 (integrableOn_dirPullback 0 (0, 0) 8 g.fn.reflect1).2 hstep).mono
      fun ω hω => by dsimp only at hω ⊢; unfold phiDirSquare phiDirUnit; rw [hω]
  have hrew : dirHDSchwinger 1 one_pos 0 le_rfl 0 (0, 0) 8 h8 2 ![g.fn.reflect1, g.fn] =
      (8 : ℝ) ^ 4 * ∫ ω, phiDirPos (8 * 1) h8m d (dirTimeReflect ω) * phiDirPos (8 * 1) h8m d ω ∂μ := by
    unfold dirHDSchwinger; rw [hmeas_eq, ← integral_const_mul]
    refine integral_congr_ae (hphi_tr.mono fun ω hω => ?_)
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← hω]
    unfold phiDirSquare phiDirPos d; ring
  rw [hrew]
  refine mul_pos (by positivity) ?_
  have hsum := hasSum_integral_phiDirPos_timeReflect_mul (8 * 1) h8m d d
  have hterm1_le : (dirReflectedFeat (8 * 1) 1 d) ^ 2 ≤
      ∫ ω, phiDirPos (8 * 1) h8m d (dirTimeReflect ω) * phiDirPos (8 * 1) h8m d ω ∂μ := by
    have hnn (k₂ : ℕ) : 0 ≤ (if k₂ = 0 then 0 else dirReflectedFeat (8 * 1) k₂ d * dirReflectedFeat (8 * 1) k₂ d) := by
      split_ifs; exact le_rfl; exact mul_self_nonneg _
    have hle := hsum.summable.le_tsum 1 fun k _ => hnn k
    rw [hsum.tsum_eq] at hle
    simpa [sq, μ] using hle
  refine lt_of_lt_of_le (sq_pos_of_pos ?_) hterm1_le
  unfold dirReflectedFeat
  let F : ℝ × ℝ → ℝ := fun x => dirGreen1DPhi (dirFreq (8 * 1) 1) (1 - x.1) * sin1D 1 x.2 * d.toFun x
  have hω : 0 < dirFreq (8 * 1) 1 := dirFreq_pos h8m 1
  have hF_nn : ∀ x ∈ unitSquare, 0 ≤ F x := fun x hx => by
    dsimp only [F]
    by_cases hx1 : x.1 < 1 / 2
    · rw [d.support_pos x hx hx1, mul_zero]
    · push Not at hx1
      have hu0 : 0 ≤ 1 - x.1 := by linarith [hx.1.2]
      have hphi_nn : 0 ≤ dirGreen1DPhi (dirFreq (8 * 1) 1) (1 - x.1) := by
        unfold dirGreen1DPhi
        exact div_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))))
          (Real.sqrt_nonneg _)
      have hsin_nn : 0 ≤ sin1D 1 x.2 := by
        simp only [sin1D, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one]
        exact mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hx.2.1, Real.pi_pos])
          (by nlinarith [hx.2.2, Real.pi_pos]))
      exact mul_nonneg (mul_nonneg hphi_nn hsin_nn) (hg_nn _)
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun x : ℝ × ℝ => dirGreen1DPhi (dirFreq (8 * 1) 1) (1 - x.1)) := by
      unfold dirGreen1DPhi; fun_prop
    have h2 : Continuous (fun x : ℝ × ℝ => sin1D 1 x.2) := by
      have : (fun x : ℝ × ℝ => sin1D 1 x.2) = fun x => Real.sqrt 2 * Real.sin (Real.pi * x.2) := by
        funext x; simp [sin1D]
      rw [this]; fun_prop
    exact (h1.mul h2).mul (continuous_dirPullback 0 (0, 0) 8 g.fn)
  have hF_int : IntegrableOn F unitSquare volume :=
    hF_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_unitSquare hF_nn) hF_int]
  have hpt_pos : 0 < F (3 / 4, 1 / 2) := by
    dsimp only [F]
    have hphi_p : 0 < dirGreen1DPhi (dirFreq (8 * 1) 1) (1 - 3 / 4) := by
      unfold dirGreen1DPhi
      have hpos_arg : 0 < dirFreq (8 * 1) 1 * (1 - 3 / 4) := mul_pos hω (by norm_num)
      refine div_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))))
        (Real.sqrt_pos.mpr (mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))))
    have hsin_p : 0 < sin1D 1 (1 / 2) := by
      simp only [sin1D, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one, mul_one_div, Real.sin_pi_div_two]
      positivity
    have hd_p : 0 < d.toFun (3 / 4, 1 / 2) := by
      dsimp only [d, dirPullback, unitToDirSquare, euclidIsom, g, DiskTestFnR2.toPosTestFnR2]
      rw [rot2D_zero, TestFnR2.translate_toFun]
      have heq : (8 * ((3 / 4 : ℝ) - 1 / 2) + 0 - 2, 8 * ((1 / 2 : ℝ) - 1 / 2) + 0 - 0) = (0, 0) := by
        ext <;> norm_num
      rw [heq]; exact normRadialDisk_at_zero_pos
    exact mul_pos (mul_pos hphi_p hsin_p) hd_p
  have hopen : IsOpen (Function.support F ∩ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :=
    (hF_cont.isOpen_support).inter (isOpen_Ioo.prod isOpen_Ioo)
  have hmem : ((3 / 4 : ℝ), (1 / 2 : ℝ)) ∈ Function.support F ∩ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    ⟨hpt_pos.ne', ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hsub : Function.support F ∩ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ⊆ Function.support F ∩ unitSquare :=
    Set.inter_subset_inter_right _ (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  refine lt_of_lt_of_le (hopen.measure_pos volume ⟨_, hmem⟩) ?_
  rw [Measure.restrict_apply (hF_cont.isOpen_support.measurableSet)]
  exact measure_mono hsub

/-- **Free-Field (`m = 1, lam = 0`) Non-Radial Strict Positivity Witness:**
there exists an explicit non-radial test function `f : TestFnR2` such that
`0 < (dirHDWightman2 one_pos le_rfl f f).re`. -/
theorem dirHDWightman2_free_field_nonradial_strict_pos :
    ∃ f : TestFnR2, (¬ ∀ θ : ℝ, f.rotate θ = f) ∧
      0 < (dirHDWightman2 one_pos le_rfl f f).re := by
  let ν := dirHDWightmanMeasure2 one_pos le_rfl
  let g := normRadialDisk.toPosTestFnR2 zero_lt_one one_lt_two
  have hpos_int : 0 < (∫ z, (‖euclidLF g.fn z‖ ^ 2 : ℂ) ∂ν).re := by
    have hmatch := dirHDWightman2_euclid_match one_pos le_rfl g g le_rfl 0
    have hre := congr_arg Complex.re hmatch
    simp only [Complex.ofReal_re, Complex.ofReal_zero] at hre
    have hEq : (∫ z, coneExpKernel ((0 : ℂ), (0 : ℂ)) z * starRingEnd ℂ (euclidLF g.fn z) * euclidLF g.fn z ∂ν) =
        ∫ z, (‖euclidLF g.fn z‖ ^ 2 : ℂ) ∂ν :=
      integral_congr_ae (ae_of_all _ fun z => by
        unfold coneExpKernel; simp [Complex.conj_mul'])
    have hg0 : ((g.translateSpace 0).translateTime 0 le_rfl).fn = g.fn := by
      ext x; simp [PosTestFnR2.translateTime, PosTestFnR2.translateSpace]
    have hS : phi4R2HDSchwinger 1 one_pos 0 le_rfl 2 ![g.fn.reflect1, ((g.translateSpace 0).translateTime 0 le_rfl).fn] =
        phi4R2HDSchwinger 1 one_pos 0 le_rfl 2 ![g.fn.reflect1, g.fn] := by rw [hg0]
    dsimp only [ν] at hEq ⊢
    rw [← hEq, ← hre, hS]
    exact dirHDInfSchwinger_free_reflected_pos
  have hν_ne : ν ≠ 0 := by
    intro h0; simp [h0] at hpos_int
  have hN : ∃ N : ℕ, 0 < ν {z : ℂ | z.re ≤ (N : ℝ) + 1} := by
    by_contra hall; push Not at hall
    have hzero : ∀ N : ℕ, ν {z : ℂ | z.re ≤ (N : ℝ) + 1} = 0 := fun N => le_antisymm (hall N) zero_le
    have huniv : ν Set.univ = 0 := by
      have hcov : (Set.univ : Set ℂ) = ⋃ N : ℕ, {z : ℂ | z.re ≤ (N : ℝ) + 1} :=
        (Set.eq_univ_iff_forall.mpr fun (z : ℂ) => Set.mem_iUnion.mpr ⟨Nat.ceil (max z.re 0), by
          show z.re ≤ (Nat.ceil (max z.re 0) : ℝ) + 1
          have h1 : z.re ≤ max z.re 0 := le_max_left _ _
          have h2 : max z.re 0 ≤ (Nat.ceil (max z.re 0) : ℝ) := Nat.le_ceil _
          linarith⟩).symm
      rw [hcov]; exact measure_iUnion_null hzero
    exact hν_ne (Measure.measure_univ_eq_zero.mp huniv)
  obtain ⟨N, hN_pos⟩ := hN
  let Λ : ℝ := (N : ℝ) + 1
  have hΛ : 1 ≤ Λ := by dsimp only [Λ]; linarith [Nat.cast_nonneg (α := ℝ) N]
  let ε : ℝ := 1 / (8 * Λ)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let f : TestFnR2 := (scaledRadialDisk ε hε).fn.translate (1, 2)
  refine ⟨f, ?_, ?_⟩
  · intro hall
    have h := congr_arg (fun h : TestFnR2 => h.toFun (1, 2)) (hall Real.pi)
    have hR : f.toFun (1, 2) = (ε ^ 2)⁻¹ * normRadialDisk.fn.toFun (0, 0) := by
      simp [f, scaledRadialDisk, TestFnR2.translate_toFun]
    have hL : (f.rotate Real.pi).toFun (1, 2) = 0 := by
      simp only [f, TestFnR2.rotate_toFun, TestFnR2.translate_toFun, rot2D,
        Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
      refine (scaledRadialDisk ε hε).diskSupp _ fun hmem => ?_
      have hmem' : (-1 * 1 - -0 * 2 - 1) ^ 2 + (-0 * 1 + -1 * 2 - 2) ^ 2 < ε ^ 2 := hmem
      have hε1 : ε ≤ 1 / 8 := by dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    rw [hL, hR] at h
    exact (mul_pos (inv_pos.mpr (sq_pos_of_pos hε)) normRadialDisk_at_zero_pos).ne h
  · have hre_eq : (dirHDWightman2 one_pos le_rfl f f).re = ∫ z, ‖minkFourier f z‖ ^ 2 ∂ν := by
      have h1 : dirHDWightman2 one_pos le_rfl f f = ((∫ z, ‖minkFourier f z‖ ^ 2 ∂ν : ℝ) : ℂ) := by
        unfold dirHDWightman2
        change _ = Complex.ofRealCLM (∫ z, ‖minkFourier f z‖ ^ 2 ∂ν)
        rw [← Complex.ofRealCLM.integral_comp_comm ((dirHDWightman2_integrable one_pos le_rfl f f).norm.congr
          (ae_of_all _ fun z => by dsimp only; rw [norm_mul, Complex.norm_conj, sq]))]
        exact integral_congr_ae (ae_of_all _ fun z => by
          dsimp only [Complex.ofRealCLM_apply]; rw [Complex.conj_mul', Complex.ofReal_pow])
      rw [h1, Complex.ofReal_re]
    rw [hre_eq]
    let A : Set ℂ := {z : ℂ | z.re ≤ Λ}
    have hA_meas : MeasurableSet A := measurableSet_le Complex.continuous_re.measurable measurable_const
    obtain ⟨C, _, hbd⟩ := dirHDWightmanMeasure2_Iic_le one_pos le_rfl
    have hA_fin : ν A ≠ ⊤ := (lt_of_le_of_lt (hbd hΛ) ENNReal.ofReal_lt_top).ne
    have hA_real_pos : 0 < ν.real A := ENNReal.toReal_pos hN_pos.ne' hA_fin
    have hlb : ∀ z ∈ A, |z.im| ≤ z.re → (1 / 4 : ℝ) ≤ ‖minkFourier f z‖ ^ 2 := fun z hzA hcone => by
      have hnorm_eq : ‖minkFourier f z‖ = ‖minkFourier (scaledRadialDisk ε hε).fn z‖ := by
        dsimp only [f]; rw [minkFourier_translate, norm_mul]
        have hker : ‖coneExpKernel (I * (((1, 2) : ℝ × ℝ).1 : ℂ), (((1, 2) : ℝ × ℝ).2 : ℂ)) z‖ = 1 := by
          unfold coneExpKernel; rw [Complex.norm_exp]; simp
        rw [hker, one_mul]
      rw [hnorm_eq]
      have hre_ge : (1 / 2 : ℝ) ≤ (minkFourier (scaledRadialDisk ε hε).fn z).re := by
        unfold minkFourier
        change (1 / 2 : ℝ) ≤ Complex.reCLM _
        rw [← Complex.reCLM.integral_comp_comm (integrable_minkFourier_integrand _ z)]
        have h1 := scaledRadialDisk_integral hε
        calc (1 / 2 : ℝ) = ∫ x : ℝ × ℝ, (1 / 2 : ℝ) * (scaledRadialDisk ε hε).fn.toFun x := by
              rw [integral_const_mul, h1, mul_one]
          _ ≤ ∫ x : ℝ × ℝ, Complex.reCLM (((scaledRadialDisk ε hε).fn.toFun x : ℂ) *
                coneExpKernel (I * (x.1 : ℂ), (x.2 : ℂ)) z) := by
              refine integral_mono ((scaledRadialDisk ε hε).fn.integrable.const_mul _)
                (Complex.reCLM.integrable_comp (integrable_minkFourier_integrand _ z)) fun x => ?_
              dsimp only [Complex.reCLM_apply]
              by_cases hx : x ∈ euclidOpenDisk ε
              · have hx' : x.1 ^ 2 + x.2 ^ 2 < ε ^ 2 := hx
                have hx1 : |x.1| ≤ ε := by
                  rw [← abs_of_pos hε, ← sq_le_sq]; nlinarith [sq_nonneg x.2]
                have hx2 : |x.2| ≤ ε := by
                  rw [← abs_of_pos hε, ← sq_le_sq]; nlinarith [sq_nonneg x.1]
                have hcos : (1 / 2 : ℝ) ≤ Real.cos (-x.1 * z.re + x.2 * z.im) := by
                  have hθ : |-x.1 * z.re + x.2 * z.im| ≤ Real.pi / 3 := by
                    have h1' : |-x.1 * z.re + x.2 * z.im| ≤ |x.1| * z.re + |x.2| * |z.im| := by
                      calc |-x.1 * z.re + x.2 * z.im| ≤ |-x.1 * z.re| + |x.2 * z.im| := abs_add_le _ _
                        _ = |x.1| * z.re + |x.2| * |z.im| := by
                          rw [abs_mul, abs_neg, abs_of_nonneg ((abs_nonneg _).trans hcone), abs_mul]
                    have h2' : |x.1| * z.re + |x.2| * |z.im| ≤ 2 * ε * Λ := by
                      have hzΛ : z.re ≤ Λ := hzA
                      nlinarith [abs_nonneg x.1, abs_nonneg x.2, abs_nonneg z.im]
                    have h3' : 2 * ε * Λ = 1 / 4 := by
                      dsimp only [ε]; field_simp [(by linarith : 0 < Λ).ne']; norm_num
                    linarith [Real.two_le_pi]
                  rw [← Real.cos_pi_div_three, ← Real.cos_abs (-x.1 * z.re + x.2 * z.im)]
                  exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
                    ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ
                have hre_k : (((scaledRadialDisk ε hε).fn.toFun x : ℂ) *
                    coneExpKernel (I * (x.1 : ℂ), (x.2 : ℂ)) z).re =
                    (scaledRadialDisk ε hε).fn.toFun x * Real.cos (-x.1 * z.re + x.2 * z.im) := by
                  unfold coneExpKernel
                  have hexp : Complex.exp (-(I * (x.1 : ℂ)) * (z.re : ℂ) + I * (x.2 : ℂ) * (z.im : ℂ)) =
                      Complex.exp (((-x.1 * z.re + x.2 * z.im : ℝ) : ℂ) * I) := by congr 1; push_cast; ring
                  rw [hexp, Complex.exp_mul_I, Complex.re_ofReal_mul]
                  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
                  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
                    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
                rw [hre_k, mul_comm (1 / 2 : ℝ)]
                exact mul_le_mul_of_nonneg_left hcos (scaledRadialDisk_nonneg hε x)
              · rw [(scaledRadialDisk ε hε).diskSupp x hx]; simp
      have := hre_ge.trans (Complex.re_le_norm _)
      nlinarith
    have hint_f : Integrable (fun z : ℂ => ‖minkFourier f z‖ ^ 2) ν :=
      (dirHDWightman2_integrable one_pos le_rfl f f).norm.congr
        (ae_of_all _ fun z => by dsimp only; rw [norm_mul, Complex.norm_conj, sq])
    calc (0 : ℝ) < (1 / 4 : ℝ) * ν.real A := mul_pos (by norm_num) hA_real_pos
      _ = ∫ _z in A, (1 / 4 : ℝ) ∂ν := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in A, ‖minkFourier f z‖ ^ 2 ∂ν :=
          setIntegral_mono_ae_restrict (integrableOn_const hA_fin) hint_f.integrableOn
            ((ae_restrict_iff' hA_meas).mpr ((dirHDWightmanMeasure2_ae_cone one_pos le_rfl).mono
              fun z hcone hzA => hlb z hzA hcone))
      _ ≤ ∫ z, ‖minkFourier f z‖ ^ 2 ∂ν :=
          setIntegral_le_integral hint_f (ae_of_all _ fun _ => sq_nonneg _)

end GeneralWightmanWitnesses

end

end SymmetryPhysics.QFT2D.Phi42D
