/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDCrossSum

/-!
# Wick-Shift-Weighted Quadratic Cross-Covariance Sum Convergence

Proves `tendsto_latSum_wickShift_crossCov_sq`: discrete-to-continuum convergence of
`δ_r⁴ ∑_{z, w ∈ Λ_r} w_r(z) w_r(w) (latCrossCov ... z w)²` to
`L⁴ ∬_{U²} (dirCov (L * m) K u v)² δC(u) δC(v)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Classical
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- Convergence of `δ_r⁴ ∑_{z, w ∈ Λ_r} w_r(z) w_r(w) (latCrossCov ... z w)²`. -/
theorem tendsto_latSum_wickShift_crossCov_sq {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    (K : ℕ) {δ : ℕ → ℝ} (hδ_pos : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => (δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
        ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
          latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z *
          latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) w *
          (latCrossCov (δ r) m θ a L K z w) ^ 2)
      atTop (nhds (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        (dirCov (L * m) K uv.1 uv.2) ^ 2 *
          (dirWickShiftUnit (L * m) uv.1 * dirWickShiftUnit (L * m) uv.2))) := by
  let c := dirSquareCorner θ a L
  let Ω := dirSquare θ a L
  have hΩ_eq : Ω = rotSquare θ c L := dirSquare_eq_rotSquare θ a L
  have hΩfin : volume Ω ≠ ⊤ := by rw [volume_dirSquare θ a hL.le]; exact ENNReal.ofReal_ne_top
  have hΩ2fin : volume (Ω ×ˢ Ω) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_dirSquare θ a hL.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hΩfin⟩
  have : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ω)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hΩ2fin⟩
  have hLm : 0 < L * m := mul_pos hL hm
  let w_r : ℕ → ℝ × ℝ → ℝ := fun r x =>
    latticeWickShift (δ r) m (latticeSites (δ r) Ω) (latticeFloor (δ r) x)
  let w_c : ℝ × ℝ → ℝ := rotSquareWickShift m θ c L
  let C_r : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun r xy =>
    latCrossCov (δ r) m θ a L K (latticeFloor (δ r) xy.1) (latticeFloor (δ r) xy.2)
  let C_c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun xy =>
    dirCov (L * m) K (dirSquareToUnit θ a L xy.1) (dirSquareToUnit θ a L xy.2)
  have hmeas_fl : ∀ r, Measurable (latticeFloor (δ r)) := fun r =>
    (Int.measurable_floor.comp (measurable_fst.div_const _)).prodMk
      (Int.measurable_floor.comp (measurable_snd.div_const _))
  have hmeas_wr : ∀ r, Measurable (w_r r) := fun r =>
    (measurable_of_countable (latticeWickShift (δ r) m (latticeSites (δ r) Ω))).comp (hmeas_fl r)
  have hmeas_Cr : ∀ r, Measurable (C_r r) := fun r => by
    have h1 := (measurable_of_countable (Function.uncurry (latCrossCov (δ r) m θ a L K))).comp
      (((hmeas_fl r).comp measurable_fst).prodMk ((hmeas_fl r).comp measurable_snd))
    exact h1
  have hcont_Cc : Continuous C_c := by
    have hdir_cont : Continuous (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirCov (L * m) K uv.1 uv.2) := by
      have hrew : (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirCov (L * m) K uv.1 uv.2) =
          fun uv => ∑ k ∈ posBox2D K, (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ *
            (sin2D (k.1.toNat, k.2.toNat) uv.1 * sin2D (k.1.toNat, k.2.toNat) uv.2) :=
        funext fun uv => dirCov_eq_posBox2D_sin2D _ _ _ _
      rw [hrew]
      exact continuous_finsetSum _ fun k _ =>
        continuous_const.mul (((continuous_sin2D _).comp continuous_fst).mul ((continuous_sin2D _).comp continuous_snd))
    have hp : Continuous (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => (dirSquareToUnit θ a L xy.1, dirSquareToUnit θ a L xy.2)) :=
      ((continuous_dirSquareToUnit θ a L).comp continuous_fst).prodMk
        ((continuous_dirSquareToUnit θ a L).comp continuous_snd)
    have hres := hdir_cont.comp hp
    exact hres
  set MK : ℝ := ((posBox2D K).card : ℝ) * (4 * (L ^ 2)⁻¹ * (m ^ 2)⁻¹) +
    ∑ k ∈ posBox2D K, 4 * (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹
  have hMK_nn : 0 ≤ MK := add_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num) (inv_nonneg.mpr (dirEig_pos hLm _).le))
  have hCr_bd : ∀ r xy, |C_r r xy| ≤ MK := fun r xy =>
    (abs_latCrossCov_le (θ := θ) (a := a) (L := L) (hδ_pos r) hm K _ _).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num) (inv_nonneg.mpr (dirEig_pos hLm _).le)))
  have hCc_bd : ∀ xy, |C_c xy| ≤ MK := fun xy => by
    have h1 : |C_c xy| ≤ ∑ k ∈ posBox2D K, 4 * (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ := by
      dsimp only [C_c]; rw [dirCov_eq_posBox2D_sin2D]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (dirEig_pos hLm _))]
      have h4 := mul_le_mul (abs_sin2D_le (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L xy.1))
        (abs_sin2D_le (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L xy.2)) (abs_nonneg _) zero_le_two
      have hnn := (inv_pos.mpr (dirEig_pos hLm (k.1.toNat, k.2.toNat))).le
      nlinarith
    exact h1.trans (le_add_of_nonneg_left (by positivity))
  have hwr_le : ∀ r x, 0 ≤ w_r r x ∧ w_r r x ≤ freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) := fun r x =>
    ⟨latticeWickShift_nonneg (hδ_pos r) hm _ _,
     (show w_r r x ≤ freeLatticeGreen (δ r) m 0 by
        dsimp only [w_r]; unfold latticeWickShift
        linarith [latticeDirichletGreen_nonneg (hδ_pos r) hm (latticeSites (δ r) Ω) (latticeFloor (δ r) x) (latticeFloor (δ r) x)]).trans
       (freeLatticeGreen_zero_le_rpow (hδ_pos r) hm)⟩
  have hwc2 : MemLp w_c 2 (volume.restrict Ω) := memLp_rotSquareWickShift_two hm θ a hL
  have hw_L2 : Tendsto (fun r => ∫ x in Ω, (w_r r x - w_c x) ^ 2) atTop (nhds 0) := by
    have h := tendsto_latticeWickShift_rotSquare_L2 hm hL (θ := θ) (a := c) hδ_pos hδ0
    exact h.congr fun r => by simp_rw [← hΩ_eq, sq_abs]; rfl
  have hw_sq_lim : Tendsto (fun r => ∫ x in Ω, (w_r r x) ^ 2) atTop (nhds (∫ x in Ω, (w_c x) ^ 2)) := by
    have h1 : Tendsto (fun r => ∫ x in Ω, (w_r r x - w_c x) ^ 2) atTop (nhds 0) := hw_L2
    have h2 : Tendsto (fun r => ∫ x in Ω, |w_r r x - w_c x| * |w_c x|) atTop (nhds 0) := by
      refine squeeze_zero (fun _ => integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (fun r => ?_)
        (by
          have hcont := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp h1
          rw [Real.zero_rpow (by norm_num)] at hcont
          simpa using hcont.mul_const ((∫ x in Ω, (w_c x) ^ 2) ^ ((1 : ℝ) / 2)))
      have hmem_d : MemLp (fun x => |w_r r x - w_c x|) 2 (volume.restrict Ω) :=
        ((MemLp.of_bound (hmeas_wr r).aestronglyMeasurable
          (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)))
          (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hwr_le r x).1]; exact (hwr_le r x).2)).sub hwc2).abs
      have hwc_abs : MemLp (fun x => |w_c x|) 2 (volume.restrict Ω) := hwc2.abs
      have h := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
        (by constructor <;> norm_num : Real.HolderConjugate 2 2)
        (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => abs_nonneg _)
        (by simpa using hmem_d) (by simpa using hwc_abs)
      refine h.trans_eq ?_
      congr 1
      · congr 1
        · exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only; rw [Real.rpow_two, sq_abs])
        · norm_num
      · congr 1
        · exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only; rw [Real.rpow_two, sq_abs])
        · norm_num
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) (by simpa using h1.add (h2.const_mul 2))
    have hi_wr : Integrable (fun x => (w_r r x) ^ 2) (volume.restrict Ω) :=
      (integrableOn_const (C := (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))) ^ 2) hΩfin).mono'
        ((hmeas_wr r).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (hwr_le r x).1 (hwr_le r x).2 2)
    have hi_wc : Integrable (fun x => (w_c x) ^ 2) (volume.restrict Ω) := hwc2.integrable_sq
    have hi_d : Integrable (fun x => (w_r r x - w_c x) ^ 2) (volume.restrict Ω) :=
      ((MemLp.of_bound (hmeas_wr r).aestronglyMeasurable
        (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)))
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hwr_le r x).1]; exact (hwr_le r x).2)).sub hwc2).integrable_sq
    have hi_cr : Integrable (fun x => |w_r r x - w_c x| * |w_c x|) (volume.restrict Ω) :=
      ((MemLp.of_bound (hmeas_wr r).aestronglyMeasurable
        (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)))
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hwr_le r x).1]; exact (hwr_le r x).2)).sub hwc2).abs.integrable_mul hwc2.abs
    have hi_sub : Integrable (fun x => |(w_r r x) ^ 2 - (w_c x) ^ 2|) (volume.restrict Ω) :=
      (hi_wr.sub hi_wc).abs
    have hi_rhs : Integrable (fun x => (w_r r x - w_c x) ^ 2 + 2 * (|w_r r x - w_c x| * |w_c x|)) (volume.restrict Ω) :=
      hi_d.add (hi_cr.const_mul 2)
    rw [Real.norm_eq_abs, ← integral_sub hi_wr hi_wc]
    refine abs_integral_le_integral_abs.trans ((integral_mono hi_sub hi_rhs fun x => ?_).trans_eq ?_)
    · have hid : (w_r r x) ^ 2 - (w_c x) ^ 2 = (w_r r x - w_c x) ^ 2 + 2 * (w_r r x - w_c x) * w_c x := by ring
      rw [hid]; refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_nonneg (sq_nonneg _))) ?_)
      rw [mul_assoc, abs_mul, abs_of_nonneg zero_le_two, abs_mul]
    · rw [integral_add hi_d (hi_cr.const_mul 2), integral_const_mul]
  -- `∫_{Ω×Ω} (C_r - C_c)^2 → 0` from `tendsto_latCrossCov_L4`:
  have hC_L2 : Tendsto (fun r => ∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2) atTop (nhds 0) := by
    have h4 := tendsto_latCrossCov_L4 hm θ a hL K hδ_pos hδ0
    have hsq_zero : Tendsto (fun r => (∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2) ^ 2) atTop (nhds 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun r => ?_) (by simpa using h4.const_mul (L ^ 4))
      have hmem2 : MemLp (fun xy => (C_r r xy - C_c xy) ^ 2) 2 (volume.restrict (Ω ×ˢ Ω)) :=
        MemLp.of_bound (((hmeas_Cr r).sub hcont_Cc.measurable).pow_const 2).aestronglyMeasurable ((2 * MK) ^ 2)
          (Eventually.of_forall fun xy => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hCr_bd r xy, hCc_bd xy])) 2)
      have hvol2 : (volume (Ω ×ˢ Ω)).toReal = L ^ 4 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, volume_dirSquare θ a hL.le,
          ← ENNReal.ofReal_mul (sq_nonneg L), ENNReal.toReal_ofReal (by positivity)]; ring
      have h := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
        (by constructor <;> norm_num : Real.HolderConjugate 2 2)
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ => zero_le_one)
        (by simpa using hmem2) (memLp_const (1 : ℝ))
      have h1 : (∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2) ≤
          (∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 4) ^ ((1 : ℝ) / 2) * (L ^ 4) ^ ((1 : ℝ) / 2) := by
        have hmul1 : ∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2 = ∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2 * (1 : ℝ) :=
          integral_congr_ae (Eventually.of_forall fun _ => (mul_one _).symm)
        rw [hmul1]; refine h.trans_eq ?_
        congr 1
        · congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only; rw [Real.rpow_two]; ring)
        · rw [show (fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (1 : ℝ) ^ (2 : ℝ)) = fun _ => (1 : ℝ) by ext; simp,
            setIntegral_const, Measure.real_def, hvol2, smul_eq_mul, mul_one]
      calc (∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2) ^ 2
          ≤ ((∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 4) ^ ((1 : ℝ) / 2) * (L ^ 4) ^ ((1 : ℝ) / 2)) ^ 2 :=
            pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) h1 2
        _ = L ^ 4 * ∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 4 := by
            rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
              ← Real.rpow_natCast ((L ^ 4) ^ _), ← Real.rpow_mul (by positivity)]
            norm_num; ring
    have h0 := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp hsq_zero
    rw [Real.zero_rpow (by norm_num)] at h0
    refine h0.congr fun r => ?_
    change ((∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2) ^ 2) ^ ((1 : ℝ) / 2) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]; norm_num
  have htarget : ∫ xy in Ω ×ˢ Ω, w_c xy.1 * w_c xy.2 * (C_c xy) ^ 2 =
      L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        (dirCov (L * m) K uv.1 uv.2) ^ 2 * (dirWickShiftUnit (L * m) uv.1 * dirWickShiftUnit (L * m) uv.2) := by
    have hae := ae_dirWickShift_eq_rotSquare hm θ a hL
    have hae2 : ∀ᵐ xy : (ℝ × ℝ) × (ℝ × ℝ) ∂(volume.restrict (Ω ×ˢ Ω)),
        w_c xy.1 * w_c xy.2 * (C_c xy) ^ 2 =
          (dirCov (L * m) K (dirSquareToUnit θ a L xy.1) (dirSquareToUnit θ a L xy.2)) ^ 2 *
          (dirWickShiftUnit (L * m) (dirSquareToUnit θ a L xy.1) *
            dirWickShiftUnit (L * m) (dirSquareToUnit θ a L xy.2)) := by
      have h1 : ∀ᵐ xy : (ℝ × ℝ) × (ℝ × ℝ) ∂((volume.restrict Ω).prod (volume.restrict Ω)),
          w_c xy.1 = dirWickShiftUnit (L * m) (dirSquareToUnit θ a L xy.1) :=
        Measure.quasiMeasurePreserving_fst.ae hae
      have h2 : ∀ᵐ xy : (ℝ × ℝ) × (ℝ × ℝ) ∂((volume.restrict Ω).prod (volume.restrict Ω)),
          w_c xy.2 = dirWickShiftUnit (L * m) (dirSquareToUnit θ a L xy.2) :=
        Measure.quasiMeasurePreserving_snd.ae hae
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h1 h2
      filter_upwards [h1, h2] with xy hx hy
      dsimp only [C_c]; rw [hx, hy]; ring
    have hi_tgt : IntegrableOn (fun xy : (ℝ × ℝ) × (ℝ × ℝ) =>
        (dirCov (L * m) K (dirSquareToUnit θ a L xy.1) (dirSquareToUnit θ a L xy.2)) ^ 2 *
        (dirWickShiftUnit (L * m) (dirSquareToUnit θ a L xy.1) *
          dirWickShiftUnit (L * m) (dirSquareToUnit θ a L xy.2)))
        (dirSquare θ a L ×ˢ dirSquare θ a L) volume := by
      have hi_wc_prod : Integrable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => |w_c xy.1| * |w_c xy.2|) (volume.restrict (Ω ×ˢ Ω)) := by
        have h := (hwc2.abs.integrable one_le_two).mul_prod (hwc2.abs.integrable one_le_two)
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
      have hwc_cc : Integrable (fun xy => w_c xy.1 * w_c xy.2 * (C_c xy) ^ 2) (volume.restrict (Ω ×ˢ Ω)) :=
        (hi_wc_prod.const_mul (MK ^ 2)).mono'
          (((hwc2.1.comp_quasiMeasurePreserving (by rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact Measure.quasiMeasurePreserving_fst)).mul
            (hwc2.1.comp_quasiMeasurePreserving (by rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact Measure.quasiMeasurePreserving_snd))).mul
            (hcont_Cc.measurable.pow_const 2).aestronglyMeasurable)
          (Eventually.of_forall fun xy => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (C_c xy)), ← sq_abs]
            have hcc := pow_le_pow_left₀ (abs_nonneg _) (hCc_bd xy) 2
            nlinarith [mul_nonneg (abs_nonneg (w_c xy.1)) (abs_nonneg (w_c xy.2))])
      exact hwc_cc.congr hae2
    rw [integral_congr_ae hae2]
    change ∫ xy in dirSquare θ a L ×ˢ dirSquare θ a L, _ = _
    rw [integral_dirSquare_prod_eq_unitSquare θ a hL hi_tgt]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun uv => ?_)
    dsimp only; rw [dirSquareToUnit_unitToDirSquare θ a hL.ne', dirSquareToUnit_unitToDirSquare θ a hL.ne']
  rw [← htarget, tendsto_iff_norm_sub_tendsto_zero]
  let E_r : ℕ → ℝ := fun r =>
    (freeGreenLogConst m) ^ 2 * MK ^ 2 * ((5 * L ^ 2) * ((16 * L + 16) * (δ r * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ 2))) +
    2 * MK * (∫ x in Ω, (w_r r x) ^ 2) * (∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2) ^ ((1 : ℝ) / 2) +
    MK ^ 2 * (∫ x in Ω, (w_r r x - w_c x) ^ 2) ^ ((1 : ℝ) / 2) *
      ((∫ x in Ω, (w_r r x) ^ 2) ^ ((1 : ℝ) / 2) + (∫ x in Ω, (w_c x) ^ 2) ^ ((1 : ℝ) / 2)) * L ^ 2
  have hE0 : Tendsto E_r atTop (nhds 0) := by
    have ht1 : Tendsto (fun r => (freeGreenLogConst m) ^ 2 * MK ^ 2 *
        ((5 * L ^ 2) * ((16 * L + 16) * (δ r * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ 2)))) atTop (nhds 0) := by
      simpa using (((tendsto_mul_rpow_log_zero (by omega : 2 ≤ 4) hδ_pos hδ0).const_mul (16 * L + 16)).const_mul
        (5 * L ^ 2)).const_mul ((freeGreenLogConst m) ^ 2 * MK ^ 2)
    have ht2 : Tendsto (fun r => 2 * MK * (∫ x in Ω, (w_r r x) ^ 2) *
        (∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2) ^ ((1 : ℝ) / 2)) atTop (nhds 0) := by
      have hsq := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp hC_L2
      rw [Real.zero_rpow (by norm_num)] at hsq
      simpa using ((hw_sq_lim.const_mul (2 * MK)).mul hsq)
    have ht3 : Tendsto (fun r => MK ^ 2 * (∫ x in Ω, (w_r r x - w_c x) ^ 2) ^ ((1 : ℝ) / 2) *
        ((∫ x in Ω, (w_r r x) ^ 2) ^ ((1 : ℝ) / 2) + (∫ x in Ω, (w_c x) ^ 2) ^ ((1 : ℝ) / 2)) * L ^ 2) atTop (nhds 0) := by
      have hd := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp hw_L2
      rw [Real.zero_rpow (by norm_num)] at hd
      have hws := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp hw_sq_lim
      simpa using (((hd.const_mul (MK ^ 2)).mul (hws.add_const _)).mul_const (L ^ 2))
    simpa [E_r] using (ht1.add ht2).add ht3
  have hev : ∀ᶠ r in atTop,
      ‖(δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) Ω, ∑ w ∈ latticeSites (δ r) Ω,
        latticeWickShift (δ r) m (latticeSites (δ r) Ω) z *
        latticeWickShift (δ r) m (latticeSites (δ r) Ω) w *
        (latCrossCov (δ r) m θ a L K z w) ^ 2 -
        ∫ xy in Ω ×ˢ Ω, w_c xy.1 * w_c xy.2 * (C_c xy) ^ 2‖ ≤ E_r r := by
    filter_upwards [hδ0.eventually (Iio_mem_nhds (lt_min (by positivity : (0 : ℝ) < L / 4) one_pos))] with r hr
    have hrL : δ r ≤ L / 4 := (lt_min_iff.mp hr).1.le
    have hr1 : δ r ≤ 1 := (lt_min_iff.mp hr).2.le
    rw [Real.norm_eq_abs, mul_sum_sum_eq_setIntegral_latCell_prod (hδ_pos r) (latticeSites (δ r) Ω)]
    set W0 := freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))
    have hW0_nn : 0 ≤ W0 := mul_nonneg (freeGreenLogConst_pos m).le (by positivity [hδ_pos r])
    have hstrip : |(∫ xy in latCellUnion (δ r) (latticeSites (δ r) Ω) ×ˢ
          latCellUnion (δ r) (latticeSites (δ r) Ω), w_r r xy.1 * w_r r xy.2 * (C_r r xy) ^ 2) -
        ∫ xy in Ω ×ˢ Ω, w_r r xy.1 * w_r r xy.2 * (C_r r xy) ^ 2| ≤
        (freeGreenLogConst m) ^ 2 * MK ^ 2 * ((5 * L ^ 2) * ((16 * L + 16) * (δ r * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ 2))) := by
      have hs := abs_setIntegral_latCells_prod_sub_dirSquare_of_bd θ a hL (hδ_pos r) hrL
        ((((hmeas_wr r).comp measurable_fst).mul ((hmeas_wr r).comp measurable_snd)).mul ((hmeas_Cr r).pow_const 2))
        (mul_nonneg (sq_nonneg W0) (sq_nonneg MK)) (fun xy => by
          dsimp only [Pi.mul_apply, Function.comp_apply]
          rw [abs_mul, abs_mul, abs_of_nonneg (hwr_le r xy.1).1, abs_of_nonneg (hwr_le r xy.2).1,
            abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have hw := mul_le_mul (hwr_le r xy.1).2 (hwr_le r xy.2).2 (hwr_le r xy.2).1 hW0_nn
          have hc := pow_le_pow_left₀ (abs_nonneg _) (hCr_bd r xy) 2
          exact (mul_le_mul hw hc (sq_nonneg _) (by positivity)).trans_eq (by ring))
      refine hs.trans ?_
      have hsq : (δ r) ^ 2 ≤ δ r := by nlinarith [hδ_pos r]
      have hle : 16 * L * δ r + 16 * (δ r) ^ 2 ≤ (16 * L + 16) * δ r := by nlinarith
      calc W0 ^ 2 * MK ^ 2 * ((5 * L ^ 2) * (16 * L * δ r + 16 * (δ r) ^ 2))
          ≤ W0 ^ 2 * MK ^ 2 * ((5 * L ^ 2) * ((16 * L + 16) * δ r)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
        _ = (freeGreenLogConst m) ^ 2 * MK ^ 2 * ((5 * L ^ 2) * ((16 * L + 16) * (δ r * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ 2))) := by
            dsimp only [W0]; ring
    -- Split interior `Ω × Ω` difference into `W_r * (C_r^2 - C_c^2)` + `(W_r - W_c) * C_c^2`:
    have hWr2 : MemLp (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => w_r r xy.1 * w_r r xy.2) 2 (volume.restrict (Ω ×ˢ Ω)) :=
      MemLp.of_bound (((hmeas_wr r).comp measurable_fst).mul ((hmeas_wr r).comp measurable_snd)).aestronglyMeasurable
        (W0 ^ 2) (Eventually.of_forall fun xy => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwr_le r xy.1).1, abs_of_nonneg (hwr_le r xy.2).1]
          exact (mul_le_mul (hwr_le r xy.1).2 (hwr_le r xy.2).2 (hwr_le r xy.2).1 hW0_nn).trans_eq (by ring))
    have hWc2 : MemLp (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => w_c xy.1 * w_c xy.2) 2 (volume.restrict (Ω ×ˢ Ω)) := by
      have h12 : Integrable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => (w_c xy.1) ^ 2 * (w_c xy.2) ^ 2)
          ((volume.restrict Ω).prod (volume.restrict Ω)) := hwc2.integrable_sq.mul_prod hwc2.integrable_sq
      have hm2 : AEStronglyMeasurable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => w_c xy.1 * w_c xy.2)
          ((volume.restrict Ω).prod (volume.restrict Ω)) :=
        (hwc2.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
          (hwc2.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hm2 h12
      refine ⟨hm2, ?_⟩
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      simp_rw [h2, Real.enorm_eq_ofReal_abs, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, mul_pow]
      rw [← ofReal_integral_eq_lintegral_ofReal h12 (Eventually.of_forall fun _ => by positivity)]; exact ENNReal.ofReal_lt_top
    have hint1 : Integrable (fun xy => w_r r xy.1 * w_r r xy.2 * (C_r r xy) ^ 2) (volume.restrict (Ω ×ˢ Ω)) :=
      hWr2.integrable_mul (MemLp.of_bound (p := 2) ((hmeas_Cr r).pow_const 2).aestronglyMeasurable (MK ^ 2)
        (Eventually.of_forall fun xy => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCr_bd r xy) 2))
    have hint2 : Integrable (fun xy => w_r r xy.1 * w_r r xy.2 * (C_c xy) ^ 2) (volume.restrict (Ω ×ˢ Ω)) :=
      hWr2.integrable_mul (MemLp.of_bound (p := 2) (hcont_Cc.measurable.pow_const 2).aestronglyMeasurable (MK ^ 2)
        (Eventually.of_forall fun xy => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCc_bd xy) 2))
    have hint3 : Integrable (fun xy => w_c xy.1 * w_c xy.2 * (C_c xy) ^ 2) (volume.restrict (Ω ×ˢ Ω)) :=
      hWc2.integrable_mul (MemLp.of_bound (p := 2) (hcont_Cc.measurable.pow_const 2).aestronglyMeasurable (MK ^ 2)
        (Eventually.of_forall fun xy => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCc_bd xy) 2))
    -- Bound `|∫ W_r (C_r^2 - C_c^2)|`:
    have hterm_C : |(∫ xy in Ω ×ˢ Ω, w_r r xy.1 * w_r r xy.2 * (C_r r xy) ^ 2) -
        ∫ xy in Ω ×ˢ Ω, w_r r xy.1 * w_r r xy.2 * (C_c xy) ^ 2| ≤
        2 * MK * (∫ x in Ω, (w_r r x) ^ 2) * (∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← integral_sub hint1 hint2]
      have hCd2 : MemLp (fun xy => |C_r r xy - C_c xy|) 2 (volume.restrict (Ω ×ˢ Ω)) :=
        MemLp.of_bound ((hmeas_Cr r).sub hcont_Cc.measurable).abs.aestronglyMeasurable (2 * MK)
          (Eventually.of_forall fun xy => by rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith [hCr_bd r xy, hCc_bd xy]))
      have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
        (by constructor <;> norm_num : Real.HolderConjugate 2 2)
        (Eventually.of_forall fun xy : (ℝ × ℝ) × (ℝ × ℝ) => mul_nonneg (hwr_le r xy.1).1 (hwr_le r xy.2).1)
        (Eventually.of_forall fun _ : (ℝ × ℝ) × (ℝ × ℝ) => abs_nonneg _) (by simpa using hWr2) (by simpa using hCd2)
      have hWr_sq : ∫ xy in Ω ×ˢ Ω, (w_r r xy.1 * w_r r xy.2) ^ (2 : ℝ) = (∫ x in Ω, (w_r r x) ^ 2) ^ 2 := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        simp_rw [Real.rpow_two, mul_pow]
        rw [integral_prod_mul (f := fun x => (w_r r x) ^ 2) (g := fun y => (w_r r y) ^ 2), sq]
      have hi_lC : Integrable (fun xy => |w_r r xy.1 * w_r r xy.2 * ((C_r r xy) ^ 2 - (C_c xy) ^ 2)|)
          (volume.restrict (Ω ×ˢ Ω)) :=
        (hint1.sub hint2).abs.congr (Eventually.of_forall fun xy => by
          change |w_r r xy.1 * w_r r xy.2 * (C_r r xy) ^ 2 - w_r r xy.1 * w_r r xy.2 * (C_c xy) ^ 2| = _
          congr 1; ring)
      have hi_rC : Integrable (fun xy => 2 * MK * (w_r r xy.1 * w_r r xy.2 * |C_r r xy - C_c xy|))
          (volume.restrict (Ω ×ˢ Ω)) := (hWr2.integrable_mul hCd2).const_mul (2 * MK)
      calc |∫ xy in Ω ×ˢ Ω, (w_r r xy.1 * w_r r xy.2 * (C_r r xy) ^ 2 - w_r r xy.1 * w_r r xy.2 * (C_c xy) ^ 2)|
          ≤ ∫ xy in Ω ×ˢ Ω, |w_r r xy.1 * w_r r xy.2 * ((C_r r xy) ^ 2 - (C_c xy) ^ 2)| :=
            abs_integral_le_integral_abs.trans_eq (integral_congr_ae (Eventually.of_forall fun xy => by dsimp only; congr 1; ring))
        _ ≤ ∫ xy in Ω ×ˢ Ω, 2 * MK * (w_r r xy.1 * w_r r xy.2 * |C_r r xy - C_c xy|) :=
            integral_mono hi_lC hi_rC fun xy => by
                rw [abs_mul, abs_of_nonneg (mul_nonneg (hwr_le r xy.1).1 (hwr_le r xy.2).1),
                  show (C_r r xy) ^ 2 - (C_c xy) ^ 2 = (C_r r xy + C_c xy) * (C_r r xy - C_c xy) by ring, abs_mul]
                have hadd : |C_r r xy + C_c xy| ≤ 2 * MK := (abs_add_le _ _).trans (by linarith [hCr_bd r xy, hCc_bd xy])
                have hnn := mul_nonneg (mul_nonneg (hwr_le r xy.1).1 (hwr_le r xy.2).1) (abs_nonneg (C_r r xy - C_c xy))
                nlinarith
        _ = 2 * MK * ∫ xy in Ω ×ˢ Ω, w_r r xy.1 * w_r r xy.2 * |C_r r xy - C_c xy| := integral_const_mul _ _
        _ ≤ 2 * MK * ((∫ xy in Ω ×ˢ Ω, (w_r r xy.1 * w_r r xy.2) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
              (∫ xy in Ω ×ˢ Ω, |C_r r xy - C_c xy| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = 2 * MK * (∫ x in Ω, (w_r r x) ^ 2) * (∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2) ^ ((1 : ℝ) / 2) := by
            rw [hWr_sq, ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
            simp_rw [Real.rpow_two, sq_abs]; norm_num; ring
    -- Bound `|∫ (W_r - W_c) C_c^2|`:
    have hterm_W : |(∫ xy in Ω ×ˢ Ω, w_r r xy.1 * w_r r xy.2 * (C_c xy) ^ 2) -
        ∫ xy in Ω ×ˢ Ω, w_c xy.1 * w_c xy.2 * (C_c xy) ^ 2| ≤
        MK ^ 2 * (∫ x in Ω, (w_r r x - w_c x) ^ 2) ^ ((1 : ℝ) / 2) *
          ((∫ x in Ω, (w_r r x) ^ 2) ^ ((1 : ℝ) / 2) + (∫ x in Ω, (w_c x) ^ 2) ^ ((1 : ℝ) / 2)) * L ^ 2 := by
      rw [← integral_sub hint2 hint3]
      have hwr_m : MemLp (w_r r) 2 (volume.restrict Ω) :=
        MemLp.of_bound (hmeas_wr r).aestronglyMeasurable W0
          (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hwr_le r x).1]; exact (hwr_le r x).2)
      have hcs1d : ∀ f : ℝ × ℝ → ℝ, MemLp f 2 (volume.restrict Ω) →
          ∫ x in Ω, |f x| ≤ L * (∫ x in Ω, (f x) ^ 2) ^ ((1 : ℝ) / 2) := fun f hf => by
        have hf_abs : MemLp (fun x => |f x|) 2 (volume.restrict Ω) := hf.abs
        have h := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
          (by constructor <;> norm_num : Real.HolderConjugate 2 2)
          (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => zero_le_one)
          (by simpa using hf_abs) (memLp_const (1 : ℝ))
        have hmul1 : ∫ x in Ω, |f x| = ∫ x in Ω, |f x| * (1 : ℝ) :=
          integral_congr_ae (Eventually.of_forall fun _ => (mul_one _).symm)
        rw [hmul1]; refine h.trans_eq ?_
        rw [show (fun _ : ℝ × ℝ => (1 : ℝ) ^ (2 : ℝ)) = fun _ => (1 : ℝ) by ext; simp,
          setIntegral_const, Measure.real_def, volume_dirSquare θ a hL.le, ENNReal.toReal_ofReal (sq_nonneg L),
          smul_eq_mul, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
        norm_num
        rw [mul_comm]
      have hd1 : ∫ x in Ω, |w_r r x - w_c x| ≤ L * (∫ x in Ω, (w_r r x - w_c x) ^ 2) ^ ((1 : ℝ) / 2) :=
        hcs1d _ (hwr_m.sub hwc2)
      have hr1d : ∫ x in Ω, |w_r r x| ≤ L * (∫ x in Ω, (w_r r x) ^ 2) ^ ((1 : ℝ) / 2) := hcs1d _ hwr_m
      have hc1d : ∫ x in Ω, |w_c x| ≤ L * (∫ x in Ω, (w_c x) ^ 2) ^ ((1 : ℝ) / 2) := hcs1d _ hwc2
      have hprod_id : ∫ xy in Ω ×ˢ Ω, (|w_r r xy.1 - w_c xy.1| * |w_r r xy.2| + |w_c xy.1| * |w_r r xy.2 - w_c xy.2|) =
          (∫ x in Ω, |w_r r x - w_c x|) * (∫ x in Ω, |w_r r x|) + (∫ x in Ω, |w_c x|) * (∫ x in Ω, |w_r r x - w_c x|) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        have hiA : Integrable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => |w_r r xy.1 - w_c xy.1| * |w_r r xy.2|)
            ((volume.restrict Ω).prod (volume.restrict Ω)) :=
          ((hwr_m.sub hwc2).abs.integrable one_le_two).mul_prod (hwr_m.abs.integrable one_le_two)
        have hiB : Integrable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => |w_c xy.1| * |w_r r xy.2 - w_c xy.2|)
            ((volume.restrict Ω).prod (volume.restrict Ω)) :=
          (hwc2.abs.integrable one_le_two).mul_prod ((hwr_m.sub hwc2).abs.integrable one_le_two)
        rw [integral_add hiA hiB,
          integral_prod_mul (f := fun x => |w_r r x - w_c x|) (g := fun y => |w_r r y|),
          integral_prod_mul (f := fun x => |w_c x|) (g := fun y => |w_r r y - w_c y|)]
      have hiAB : Integrable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) =>
          |w_r r xy.1 - w_c xy.1| * |w_r r xy.2| + |w_c xy.1| * |w_r r xy.2 - w_c xy.2|) (volume.restrict (Ω ×ˢ Ω)) := by
        have hiA := ((hwr_m.sub hwc2).abs.integrable one_le_two).mul_prod (hwr_m.abs.integrable one_le_two)
        have hiB := (hwc2.abs.integrable one_le_two).mul_prod ((hwr_m.sub hwc2).abs.integrable one_le_two)
        have h := hiA.add hiB; rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
      have hi_lW : Integrable (fun xy => |(w_r r xy.1 * w_r r xy.2 - w_c xy.1 * w_c xy.2) * (C_c xy) ^ 2|)
          (volume.restrict (Ω ×ˢ Ω)) :=
        (hint2.sub hint3).abs.congr (Eventually.of_forall fun xy => by
          change |w_r r xy.1 * w_r r xy.2 * (C_c xy) ^ 2 - w_c xy.1 * w_c xy.2 * (C_c xy) ^ 2| = _
          congr 1; ring)
      have hi_rW : Integrable (fun xy => MK ^ 2 * (|w_r r xy.1 - w_c xy.1| * |w_r r xy.2| + |w_c xy.1| * |w_r r xy.2 - w_c xy.2|))
          (volume.restrict (Ω ×ˢ Ω)) := hiAB.const_mul (MK ^ 2)
      calc |∫ xy in Ω ×ˢ Ω, (w_r r xy.1 * w_r r xy.2 * (C_c xy) ^ 2 - w_c xy.1 * w_c xy.2 * (C_c xy) ^ 2)|
          ≤ ∫ xy in Ω ×ˢ Ω, |(w_r r xy.1 * w_r r xy.2 - w_c xy.1 * w_c xy.2) * (C_c xy) ^ 2| :=
            abs_integral_le_integral_abs.trans_eq (integral_congr_ae (Eventually.of_forall fun xy => by dsimp only; congr 1; ring))
        _ ≤ ∫ xy in Ω ×ˢ Ω, MK ^ 2 * (|w_r r xy.1 - w_c xy.1| * |w_r r xy.2| + |w_c xy.1| * |w_r r xy.2 - w_c xy.2|) :=
            integral_mono hi_lW hi_rW fun xy => by
              rw [abs_mul, abs_of_nonneg (sq_nonneg (C_c xy)), ← sq_abs]
              have hcc : |C_c xy| ^ 2 ≤ MK ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hCc_bd xy) 2
              have hwd : |w_r r xy.1 * w_r r xy.2 - w_c xy.1 * w_c xy.2| ≤
                  |w_r r xy.1 - w_c xy.1| * |w_r r xy.2| + |w_c xy.1| * |w_r r xy.2 - w_c xy.2| := by
                rw [show w_r r xy.1 * w_r r xy.2 - w_c xy.1 * w_c xy.2 =
                    (w_r r xy.1 - w_c xy.1) * w_r r xy.2 + w_c xy.1 * (w_r r xy.2 - w_c xy.2) by ring]
                exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
              calc |w_r r xy.1 * w_r r xy.2 - w_c xy.1 * w_c xy.2| * |C_c xy| ^ 2
                  ≤ (|w_r r xy.1 - w_c xy.1| * |w_r r xy.2| + |w_c xy.1| * |w_r r xy.2 - w_c xy.2|) * MK ^ 2 :=
                    mul_le_mul hwd hcc (sq_nonneg _) (by positivity)
                _ = MK ^ 2 * _ := mul_comm _ _
        _ = MK ^ 2 * ((∫ x in Ω, |w_r r x - w_c x|) * ((∫ x in Ω, |w_r r x|) + ∫ x in Ω, |w_c x|)) := by
            rw [integral_const_mul, hprod_id]; ring
        _ ≤ MK ^ 2 * ((L * (∫ x in Ω, (w_r r x - w_c x) ^ 2) ^ ((1 : ℝ) / 2)) *
              (L * (∫ x in Ω, (w_r r x) ^ 2) ^ ((1 : ℝ) / 2) + L * (∫ x in Ω, (w_c x) ^ 2) ^ ((1 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hd1 (add_le_add hr1d hc1d)
              (add_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)) (by positivity))
              (sq_nonneg MK)
        _ = MK ^ 2 * (∫ x in Ω, (w_r r x - w_c x) ^ 2) ^ ((1 : ℝ) / 2) *
              ((∫ x in Ω, (w_r r x) ^ 2) ^ ((1 : ℝ) / 2) + (∫ x in Ω, (w_c x) ^ 2) ^ ((1 : ℝ) / 2)) * L ^ 2 := by ring
    have htri1 := abs_sub_le (∫ xy in latCellUnion (δ r) (latticeSites (δ r) Ω) ×ˢ
        latCellUnion (δ r) (latticeSites (δ r) Ω), w_r r xy.1 * w_r r xy.2 * (C_r r xy) ^ 2)
      (∫ xy in Ω ×ˢ Ω, w_r r xy.1 * w_r r xy.2 * (C_r r xy) ^ 2)
      (∫ xy in Ω ×ˢ Ω, w_c xy.1 * w_c xy.2 * (C_c xy) ^ 2)
    have htri2 := abs_sub_le (∫ xy in Ω ×ˢ Ω, w_r r xy.1 * w_r r xy.2 * (C_r r xy) ^ 2)
      (∫ xy in Ω ×ˢ Ω, w_r r xy.1 * w_r r xy.2 * (C_c xy) ^ 2)
      (∫ xy in Ω ×ˢ Ω, w_c xy.1 * w_c xy.2 * (C_c xy) ^ 2)
    dsimp only [E_r]; linarith
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hev hE0


end

end SymmetryPhysics.QFT2D.Phi42D
