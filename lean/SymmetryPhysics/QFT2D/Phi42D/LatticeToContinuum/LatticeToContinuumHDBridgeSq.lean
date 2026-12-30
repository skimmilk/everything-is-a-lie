/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDBridge

/-!
# Discrete-to-Continuum Wick-Shift-Weighted Quadratic Green Sum Convergence

Proves `tendsto_latSum_wickShift_green_sq`: for every mass `m > 0`, rotated square
`Ω = dirSquare θ a L`, and spacing `δ_r → 0⁺`,
`δ_r⁴ ∑_{z, w ∈ Λ_r} w_r(z) w_r(w) G_r(z, w)² → L⁴ ∬_{U²} (dirGreenKernelUnit (L * m) u v)² δC(u) δC(v)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Classical
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- Convergence of `δ_r⁴ ∑_{z, w ∈ Λ_r} w_r(z) w_r(w) G_r(z, w)²`. -/
theorem tendsto_latSum_wickShift_green_sq {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    {δ : ℕ → ℝ} (hδ_pos : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => (δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
        ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
          latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z *
          latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) w *
          (latticeDirichletGreenRegion (δ r) m (dirSquare θ a L) z w) ^ 2)
      atTop (nhds (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        (dirGreenKernelUnit (L * m) uv.1 uv.2) ^ 2 *
          (dirWickShiftUnit (L * m) uv.1 * dirWickShiftUnit (L * m) uv.2))) := by
  let c := dirSquareCorner θ a L
  let Ω := dirSquare θ a L
  have hΩ_eq : Ω = rotSquare θ c L := dirSquare_eq_rotSquare θ a L
  have hΩfin : volume Ω ≠ ⊤ := by rw [volume_dirSquare θ a hL.le]; exact ENNReal.ofReal_ne_top
  have hΩ2fin : volume (Ω ×ˢ Ω) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_dirSquare θ a hL.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  let μ2 : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := volume.restrict (Ω ×ˢ Ω)
  let G_r : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun r xy =>
    latticeDirichletGreenRegion (δ r) m Ω (latticeFloor (δ r) xy.1) (latticeFloor (δ r) xy.2)
  let G_c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun xy => rotSquareDirichletGreen m θ c L xy.1 xy.2
  let w_r : ℕ → ℝ × ℝ → ℝ := fun r x =>
    latticeWickShift (δ r) m (latticeSites (δ r) Ω) (latticeFloor (δ r) x)
  let w_c : ℝ × ℝ → ℝ := rotSquareWickShift m θ c L
  let W_r : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun r xy => w_r r xy.1 * w_r r xy.2
  let W_c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun xy => w_c xy.1 * w_c xy.2
  have hmeas_fl : ∀ r, Measurable (latticeFloor (δ r)) := fun r =>
    (Int.measurable_floor.comp (measurable_fst.div_const _)).prodMk (Int.measurable_floor.comp (measurable_snd.div_const _))
  have hmeas_Gr : ∀ r, Measurable (G_r r) := fun r =>
    (measurable_of_countable (Function.uncurry (latticeDirichletGreenRegion (δ r) m Ω))).comp
      (((hmeas_fl r).comp measurable_fst).prodMk ((hmeas_fl r).comp measurable_snd))
  have hmeas_wr : ∀ r, Measurable (w_r r) := fun r =>
    (measurable_of_countable (latticeWickShift (δ r) m (latticeSites (δ r) Ω))).comp (hmeas_fl r)
  have hmeas_Wr : ∀ r, Measurable (W_r r) := fun r =>
    ((hmeas_wr r).comp measurable_fst).mul ((hmeas_wr r).comp measurable_snd)
  have hGr_le : ∀ r xy, 0 ≤ G_r r xy ∧ G_r r xy ≤ freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) := fun r xy =>
    ⟨latticeDirichletGreen_nonneg (hδ_pos r) hm _ _ _,
     ((latticeDirichletGreen_le_free (hδ_pos r) hm _ _ _).trans
       (freeLatticeGreen_le_diag (hδ_pos r) hm _)).trans (freeLatticeGreen_zero_le_rpow (hδ_pos r) hm)⟩
  have hwr_le : ∀ r x, 0 ≤ w_r r x ∧ w_r r x ≤ freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) := fun r x =>
    ⟨latticeWickShift_nonneg (hδ_pos r) hm _ _,
     (show latticeWickShift (δ r) m (latticeSites (δ r) Ω) (latticeFloor (δ r) x) ≤ freeLatticeGreen (δ r) m 0 by
       unfold latticeWickShift; linarith [latticeDirichletGreen_nonneg (hδ_pos r) hm (latticeSites (δ r) Ω) (latticeFloor (δ r) x) (latticeFloor (δ r) x)]).trans
       (freeLatticeGreen_zero_le_rpow (hδ_pos r) hm)⟩
  have hwc_mem : MemLp w_c 2 (volume.restrict Ω) := memLp_rotSquareWickShift_two hm θ a hL
  have hGc4 : MemLp G_c 4 μ2 := memLp_rotSquareDirichletGreen_four hm θ a hL
  have hWc2 : MemLp W_c 2 μ2 := by
    have hq1 : Measure.QuasiMeasurePreserving Prod.fst μ2 (volume.restrict Ω) := by
      rw [show μ2 = (volume.restrict Ω).prod (volume.restrict Ω) by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]]
      exact Measure.quasiMeasurePreserving_fst
    have hq2 : Measure.QuasiMeasurePreserving Prod.snd μ2 (volume.restrict Ω) := by
      rw [show μ2 = (volume.restrict Ω).prod (volume.restrict Ω) by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]]
      exact Measure.quasiMeasurePreserving_snd
    refine (memLp_two_iff_integrable_sq ((hwc_mem.1.comp_quasiMeasurePreserving hq1).mul (hwc_mem.1.comp_quasiMeasurePreserving hq2))).mpr ?_
    have hprod : Integrable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => (w_c xy.1) ^ 2 * (w_c xy.2) ^ 2)
        ((volume.restrict Ω).prod (volume.restrict Ω)) := hwc_mem.integrable_sq.mul_prod hwc_mem.integrable_sq
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
    exact hprod.congr (Eventually.of_forall fun xy => by dsimp only [W_c, Pi.mul_apply, Function.comp_apply]; ring)
  have hGc2_sq : MemLp (fun xy => (G_c xy) ^ 2) 2 μ2 := by
    refine (memLp_two_iff_integrable_sq (hGc4.1.pow 2)).mpr ?_
    exact (hGc4.integrable_norm_rpow (by norm_num) (by norm_num)).congr (Eventually.of_forall fun xy => by
      change ‖G_c xy‖ ^ (4 : ℝ≥0∞).toReal = ((G_c xy) ^ 2) ^ 2
      rw [show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs])
  have hTarget_eq : L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        (dirGreenKernelUnit (L * m) uv.1 uv.2) ^ 2 * (dirWickShiftUnit (L * m) uv.1 * dirWickShiftUnit (L * m) uv.2) =
      ∫ xy in Ω ×ˢ Ω, W_c xy * (G_c xy) ^ 2 := by
    have hae_w1 : ∀ᵐ xy ∂μ2, w_c xy.1 = dirWickShiftUnit (L * m) (dirSquareToUnit θ a L xy.1) := by
      have h1 := ae_dirWickShift_eq_rotSquare hm θ a hL
      have hmp : Measure.QuasiMeasurePreserving Prod.fst μ2 (volume.restrict Ω) := by
        rw [show μ2 = (volume.restrict Ω).prod (volume.restrict Ω) by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]]
        exact Measure.quasiMeasurePreserving_fst
      exact hmp.ae h1
    have hae_w2 : ∀ᵐ xy ∂μ2, w_c xy.2 = dirWickShiftUnit (L * m) (dirSquareToUnit θ a L xy.2) := by
      have h1 := ae_dirWickShift_eq_rotSquare hm θ a hL
      have hmp : Measure.QuasiMeasurePreserving Prod.snd μ2 (volume.restrict Ω) := by
        rw [show μ2 = (volume.restrict Ω).prod (volume.restrict Ω) by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]]
        exact Measure.quasiMeasurePreserving_snd
      exact hmp.ae h1
    have hae : (fun xy => W_c xy * (G_c xy) ^ 2) =ᵐ[μ2]
        fun xy => (dirGreenKernelUnit (L * m) (dirSquareToUnit θ a L xy.1) (dirSquareToUnit θ a L xy.2)) ^ 2 *
          (dirWickShiftUnit (L * m) (dirSquareToUnit θ a L xy.1) * dirWickShiftUnit (L * m) (dirSquareToUnit θ a L xy.2)) := by
      filter_upwards [hae_w1, hae_w2, ae_dirGreen_eq_rotSquare hm θ a hL] with xy h1 h2 hG
      dsimp only [W_c, G_c]; rw [h1, h2, hG]; ring
    have hint_c := (hWc2.integrable_mul hGc2_sq).congr hae
    rw [integral_congr_ae hae, integral_dirSquare_prod_eq_unitSquare θ a hL hint_c]
    simp_rw [dirSquareToUnit_unitToDirSquare θ a hL.ne']
  rw [hTarget_eq]
  have hWr_L2 : Tendsto (fun r => ∫ xy in Ω ×ˢ Ω, (W_r r xy - W_c xy) ^ 2) atTop (nhds 0) := by
    have hw_L2 : Tendsto (fun r => ∫ x in Ω, (w_r r x - w_c x) ^ 2) atTop (nhds 0) := by
      have h := tendsto_latticeWickShift_rotSquare_L2 hm hL (θ := θ) (a := c) hδ_pos hδ0
      exact h.congr fun r => by simp_rw [← hΩ_eq, sq_abs]; rfl
    have hw_sq_lim : Tendsto (fun r => ∫ x in Ω, (w_r r x) ^ 2) atTop (nhds (∫ x in Ω, (w_c x) ^ 2)) := by
      have hbd : ∀ r, |(∫ x in Ω, (w_r r x) ^ 2) - ∫ x in Ω, (w_c x) ^ 2| ≤
          (∫ x in Ω, (w_r r x - w_c x) ^ 2) + 2 * Real.sqrt (∫ x in Ω, (w_c x) ^ 2) * Real.sqrt (∫ x in Ω, (w_r r x - w_c x) ^ 2) := fun r => by
        have hwr_mem : MemLp (w_r r) 2 (volume.restrict Ω) :=
          (memLp_two_iff_integrable_sq (hmeas_wr r).aestronglyMeasurable).mpr
            ((integrableOn_const (C := (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))) ^ 2) hΩfin).mono'
              ((hmeas_wr r).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hwr_le r x).1 (hwr_le r x).2 2))
        have hid : (∫ x in Ω, (w_r r x) ^ 2) - ∫ x in Ω, (w_c x) ^ 2 =
            (∫ x in Ω, (w_r r x - w_c x) ^ 2) + 2 * ∫ x in Ω, w_c x * (w_r r x - w_c x) := by
          have hi1 : Integrable (fun x => (w_r r x - w_c x) ^ 2) (volume.restrict Ω) := (hwr_mem.sub hwc_mem).integrable_sq
          have hi2 : Integrable (fun x => 2 * (w_c x * (w_r r x - w_c x))) (volume.restrict Ω) :=
            (hwc_mem.integrable_mul (hwr_mem.sub hwc_mem)).const_mul 2
          rw [← integral_const_mul, ← integral_add hi1 hi2, ← integral_sub hwr_mem.integrable_sq hwc_mem.integrable_sq]
          exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only; ring)
        rw [hid]
        have hcs := abs_integral_mul_le_sqrt_mul_sqrt hwc_mem (hwr_mem.sub hwc_mem)
        dsimp only [Pi.sub_apply] at hcs
        have h1 : |∫ x in Ω, (w_r r x - w_c x) ^ 2| = ∫ x in Ω, (w_r r x - w_c x) ^ 2 :=
          abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)
        have h2 : |2 * ∫ x in Ω, w_c x * (w_r r x - w_c x)| = 2 * |∫ x in Ω, w_c x * (w_r r x - w_c x)| := by
          rw [abs_mul, abs_of_pos zero_lt_two]
        have htri := abs_add_le (∫ x in Ω, (w_r r x - w_c x) ^ 2) (2 * ∫ x in Ω, w_c x * (w_r r x - w_c x))
        rw [h1, h2] at htri; linarith
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm (fun r => by simpa [Real.norm_eq_abs] using hbd r) ?_
      simpa using hw_L2.add ((hw_L2.sqrt).const_mul (2 * Real.sqrt (∫ x in Ω, (w_c x) ^ 2)))
    have hle : ∀ r, ∫ xy in Ω ×ˢ Ω, (W_r r xy - W_c xy) ^ 2 ≤
        2 * ((∫ x in Ω, (w_r r x - w_c x) ^ 2) * (∫ x in Ω, (w_r r x) ^ 2) +
          (∫ x in Ω, (w_c x) ^ 2) * (∫ x in Ω, (w_r r x - w_c x) ^ 2)) := fun r => by
      have hwr_mem : MemLp (w_r r) 2 (volume.restrict Ω) :=
        (memLp_two_iff_integrable_sq (hmeas_wr r).aestronglyMeasurable).mpr
          ((integrableOn_const (C := (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))) ^ 2) hΩfin).mono'
            ((hmeas_wr r).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hwr_le r x).1 (hwr_le r x).2 2))
      have hWr2 : MemLp (W_r r) 2 μ2 :=
        (memLp_two_iff_integrable_sq (hmeas_Wr r).aestronglyMeasurable).mpr
          ((integrableOn_const (C := (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))) ^ 4) hΩ2fin).mono'
            ((hmeas_Wr r).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun xy => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [W_r]
              have h12 : w_r r xy.1 * w_r r xy.2 ≤ (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))) ^ 2 := by
                rw [sq]; exact mul_le_mul (hwr_le r xy.1).2 (hwr_le r xy.2).2 (hwr_le r xy.2).1 (mul_nonneg (freeGreenLogConst_pos m).le (by positivity [hδ_pos r]))
              exact (pow_le_pow_left₀ (mul_nonneg (hwr_le r xy.1).1 (hwr_le r xy.2).1) h12 2).trans_eq (by ring)))
      have hi1 : Integrable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => (w_r r xy.1 - w_c xy.1) ^ 2 * (w_r r xy.2) ^ 2) μ2 := by
        have h := (hwr_mem.sub hwc_mem).integrable_sq.mul_prod hwr_mem.integrable_sq
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
      have hi2 : Integrable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => (w_c xy.1) ^ 2 * (w_r r xy.2 - w_c xy.2) ^ 2) μ2 := by
        have h := hwc_mem.integrable_sq.mul_prod (hwr_mem.sub hwc_mem).integrable_sq
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
      have hmono : ∫ xy in Ω ×ˢ Ω, (W_r r xy - W_c xy) ^ 2 ≤
          ∫ xy in Ω ×ˢ Ω, 2 * ((w_r r xy.1 - w_c xy.1) ^ 2 * (w_r r xy.2) ^ 2 + (w_c xy.1) ^ 2 * (w_r r xy.2 - w_c xy.2) ^ 2) :=
        integral_mono (hWr2.sub hWc2).integrable_sq ((hi1.add hi2).const_mul 2) fun xy => by
          change (w_r r xy.1 * w_r r xy.2 - w_c xy.1 * w_c xy.2) ^ 2 ≤ _
          have h1 : w_r r xy.1 * w_r r xy.2 - w_c xy.1 * w_c xy.2 =
              (w_r r xy.1 - w_c xy.1) * w_r r xy.2 + w_c xy.1 * (w_r r xy.2 - w_c xy.2) := by ring
          rw [h1]; nlinarith [sq_nonneg ((w_r r xy.1 - w_c xy.1) * w_r r xy.2 - w_c xy.1 * (w_r r xy.2 - w_c xy.2))]
      refine hmono.trans_eq ?_
      rw [integral_const_mul, integral_add hi1 hi2]
      have hprod1 : ∫ xy in Ω ×ˢ Ω, (w_r r xy.1 - w_c xy.1) ^ 2 * (w_r r xy.2) ^ 2 =
          (∫ x in Ω, (w_r r x - w_c x) ^ 2) * ∫ x in Ω, (w_r r x) ^ 2 := by
        change ∫ xy, (w_r r xy.1 - w_c xy.1) ^ 2 * (w_r r xy.2) ^ 2 ∂μ2 = _
        rw [show μ2 = (volume.restrict Ω).prod (volume.restrict Ω) by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]]
        exact integral_prod_mul (f := fun x => (w_r r x - w_c x) ^ 2) (g := fun y => (w_r r y) ^ 2)
      have hprod2 : ∫ xy in Ω ×ˢ Ω, (w_c xy.1) ^ 2 * (w_r r xy.2 - w_c xy.2) ^ 2 =
          (∫ x in Ω, (w_c x) ^ 2) * ∫ x in Ω, (w_r r x - w_c x) ^ 2 := by
        change ∫ xy, (w_c xy.1) ^ 2 * (w_r r xy.2 - w_c xy.2) ^ 2 ∂μ2 = _
        rw [show μ2 = (volume.restrict Ω).prod (volume.restrict Ω) by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]]
        exact integral_prod_mul (f := fun x => (w_c x) ^ 2) (g := fun y => (w_r r y - w_c y) ^ 2)
      rw [hprod1, hprod2]
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hle ?_
    simpa using ((hw_L2.mul hw_sq_lim).add (tendsto_const_nhds.mul hw_L2)).const_mul 2
  have hG2_L2 : Tendsto (fun r => ∫ xy in Ω ×ˢ Ω, ((G_r r xy) ^ 2 - (G_c xy) ^ 2) ^ 2) atTop (nhds 0) := by
    have hL4 : Tendsto (fun r => ∫ xy in Ω ×ˢ Ω, |G_r r xy - G_c xy| ^ 4) atTop (nhds 0) := by
      have h := tendsto_latticeDirichletGreen_rotSquare_L4 hm hL (θ := θ) (a := c) hδ_pos hδ0
      exact h.congr fun r => by simp_rw [← hΩ_eq]; rfl
    have hbd : ∀ r, ∫ xy in Ω ×ˢ Ω, ((G_r r xy) ^ 2 - (G_c xy) ^ 2) ^ 2 ≤
        Real.sqrt (∫ xy in Ω ×ˢ Ω, |G_r r xy - G_c xy| ^ 4) *
          Real.sqrt (16 * (∫ xy in Ω ×ˢ Ω, |G_r r xy - G_c xy| ^ 4) + 128 * ∫ xy in Ω ×ˢ Ω, (G_c xy) ^ 4) := fun r => by
      have hGr4i : Integrable (fun xy => (G_r r xy) ^ 4) μ2 :=
        (integrableOn_const (C := (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))) ^ 4) hΩ2fin).mono'
          ((hmeas_Gr r).pow_const 4).aestronglyMeasurable (Eventually.of_forall fun xy => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (hGr_le r xy).1 (hGr_le r xy).2 4)
      have hGc4i : Integrable (fun xy => (G_c xy) ^ 4) μ2 :=
        (hGc4.integrable_norm_rpow (by norm_num) (by norm_num)).congr (Eventually.of_forall fun xy => by
          change ‖G_c xy‖ ^ (4 : ℝ≥0∞).toReal = (G_c xy) ^ 4
          rw [show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
            show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])
      have hdiff4i : Integrable (fun xy => |G_r r xy - G_c xy| ^ 4) μ2 :=
        ((hGr4i.add hGc4i).const_mul 8).mono' ((((hmeas_Gr r).aestronglyMeasurable.sub hGc4.1).norm).pow 4)
          (Eventually.of_forall fun xy => by
            change ‖|G_r r xy - G_c xy| ^ 4‖ ≤ 8 * ((G_r r xy) ^ 4 + (G_c xy) ^ 4)
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
              show |G_r r xy - G_c xy| ^ 4 = ((G_r r xy - G_c xy) ^ 2) ^ 2 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]]
            have h1 : (G_r r xy - G_c xy) ^ 2 ≤ 2 * ((G_r r xy) ^ 2 + (G_c xy) ^ 2) := by nlinarith [sq_nonneg (G_r r xy + G_c xy)]
            have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
            nlinarith [sq_nonneg ((G_r r xy) ^ 2 - (G_c xy) ^ 2)])
      have hm_sub : MemLp (fun xy => (G_r r xy - G_c xy) ^ 2) 2 μ2 :=
        (memLp_two_iff_integrable_sq (((hmeas_Gr r).aestronglyMeasurable.sub hGc4.1).pow 2)).mpr
          (hdiff4i.congr (Eventually.of_forall fun xy => by
            dsimp only [Pi.pow_apply, Pi.sub_apply]; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]))
      have hm_add : MemLp (fun xy => (G_r r xy + G_c xy) ^ 2) 2 μ2 :=
        (memLp_two_iff_integrable_sq (((hmeas_Gr r).aestronglyMeasurable.add hGc4.1).pow 2)).mpr
          (((hGr4i.add hGc4i).const_mul 8).mono' ((((hmeas_Gr r).aestronglyMeasurable.add hGc4.1).pow 2).pow 2)
            (Eventually.of_forall fun xy => by
              change ‖((G_r r xy + G_c xy) ^ 2) ^ 2‖ ≤ 8 * ((G_r r xy) ^ 4 + (G_c xy) ^ 4)
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have h1 : (G_r r xy + G_c xy) ^ 2 ≤ 2 * ((G_r r xy) ^ 2 + (G_c xy) ^ 2) := by nlinarith [sq_nonneg (G_r r xy - G_c xy)]
              have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
              nlinarith [sq_nonneg ((G_r r xy) ^ 2 - (G_c xy) ^ 2)]))
      have hrew : (fun xy => ((G_r r xy) ^ 2 - (G_c xy) ^ 2) ^ 2) = fun xy => (G_r r xy - G_c xy) ^ 2 * (G_r r xy + G_c xy) ^ 2 :=
        funext fun _ => by ring
      rw [hrew]
      have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt hm_sub hm_add)
      have h1_eq : ∫ xy in Ω ×ˢ Ω, ((G_r r xy - G_c xy) ^ 2) ^ 2 = ∫ xy in Ω ×ˢ Ω, |G_r r xy - G_c xy| ^ 4 :=
        integral_congr_ae (Eventually.of_forall fun xy => by dsimp only; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs])
      have h2_le : ∫ xy in Ω ×ˢ Ω, ((G_r r xy + G_c xy) ^ 2) ^ 2 ≤
          16 * (∫ xy in Ω ×ˢ Ω, |G_r r xy - G_c xy| ^ 4) + 128 * ∫ xy in Ω ×ˢ Ω, (G_c xy) ^ 4 := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hdiff4i.const_mul 16) (hGc4i.const_mul 128)]
        refine integral_mono hm_add.integrable_sq ((hdiff4i.const_mul 16).add (hGc4i.const_mul 128)) fun xy => ?_
        change ((G_r r xy + G_c xy) ^ 2) ^ 2 ≤ 16 * |G_r r xy - G_c xy| ^ 4 + 128 * (G_c xy) ^ 4
        have habs4 : |G_r r xy - G_c xy| ^ 4 = (G_r r xy - G_c xy) ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        rw [habs4]
        have h1 : (G_r r xy + G_c xy) ^ 2 = ((G_r r xy - G_c xy) + 2 * G_c xy) ^ 2 := by ring
        have h2 : ((G_r r xy - G_c xy) + 2 * G_c xy) ^ 2 ≤ 2 * ((G_r r xy - G_c xy) ^ 2 + (2 * G_c xy) ^ 2) := by
          nlinarith [sq_nonneg ((G_r r xy - G_c xy) - 2 * G_c xy)]
        have h3 := pow_le_pow_left₀ (sq_nonneg _) (h1 ▸ h2) 2
        nlinarith [sq_nonneg ((G_r r xy - G_c xy) ^ 2 - (2 * G_c xy) ^ 2), pow_nonneg (sq_nonneg (G_r r xy - G_c xy)) 2]
      rw [h1_eq] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2_le) (Real.sqrt_nonneg _))
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hbd ?_
    simpa using (hL4.sqrt).mul (((hL4.const_mul 16).add tendsto_const_nhds).sqrt)
  have hΩ_conv : Tendsto (fun r => ∫ xy in Ω ×ˢ Ω, W_r r xy * (G_r r xy) ^ 2) atTop
      (nhds (∫ xy in Ω ×ˢ Ω, W_c xy * (G_c xy) ^ 2)) := by
    have hWr_sq_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ r, Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_r r xy) ^ 2) ≤ M := by
      have hlim_Wr : Tendsto (fun r => Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_r r xy) ^ 2)) atTop
          (nhds (Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_c xy) ^ 2))) := by
        have hbd : ∀ r, |Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_r r xy) ^ 2) - Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_c xy) ^ 2)| ≤
            Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_r r xy - W_c xy) ^ 2) := fun r => by
          have hWr2 : MemLp (W_r r) 2 μ2 :=
            (memLp_two_iff_integrable_sq (hmeas_Wr r).aestronglyMeasurable).mpr
              ((integrableOn_const (C := (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))) ^ 4) hΩ2fin).mono'
                ((hmeas_Wr r).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun xy => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [W_r]
                  have h12 : w_r r xy.1 * w_r r xy.2 ≤ (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))) ^ 2 := by
                    rw [sq]; exact mul_le_mul (hwr_le r xy.1).2 (hwr_le r xy.2).2 (hwr_le r xy.2).1 (mul_nonneg (freeGreenLogConst_pos m).le (by positivity [hδ_pos r]))
                  exact (pow_le_pow_left₀ (mul_nonneg (hwr_le r xy.1).1 (hwr_le r xy.2).1) h12 2).trans_eq (by ring)))
          have htri1 : Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_r r xy) ^ 2) ≤
              Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_r r xy - W_c xy) ^ 2) + Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_c xy) ^ 2) := by
            have hsq : ∫ xy in Ω ×ˢ Ω, (W_r r xy) ^ 2 ≤
                (Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_r r xy - W_c xy) ^ 2) + Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_c xy) ^ 2)) ^ 2 := by
              have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt (hWr2.sub hWc2) hWc2)
              dsimp only [Pi.sub_apply] at hcs
              have hid : ∫ xy in Ω ×ˢ Ω, (W_r r xy) ^ 2 =
                  (∫ xy in Ω ×ˢ Ω, (W_r r xy - W_c xy) ^ 2) + 2 * (∫ xy in Ω ×ˢ Ω, (W_r r xy - W_c xy) * W_c xy) + ∫ xy in Ω ×ˢ Ω, (W_c xy) ^ 2 := by
                have hi1 : Integrable (fun xy => (W_r r xy - W_c xy) ^ 2) μ2 := (hWr2.sub hWc2).integrable_sq
                have hi2 : Integrable (fun xy => 2 * ((W_r r xy - W_c xy) * W_c xy)) μ2 := ((hWr2.sub hWc2).integrable_mul hWc2).const_mul 2
                have hi12 : Integrable (fun xy => (W_r r xy - W_c xy) ^ 2 + 2 * ((W_r r xy - W_c xy) * W_c xy)) μ2 := hi1.add hi2
                rw [← integral_const_mul, ← integral_add hi1 hi2, ← integral_add hi12 hWc2.integrable_sq]
                exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only; ring)
              rw [hid, add_sq, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
              linarith
            exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          have htri2 : Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_c xy) ^ 2) ≤
              Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_r r xy - W_c xy) ^ 2) + Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_r r xy) ^ 2) := by
            have hsq : ∫ xy in Ω ×ˢ Ω, (W_c xy) ^ 2 ≤
                (Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_r r xy - W_c xy) ^ 2) + Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_r r xy) ^ 2)) ^ 2 := by
              have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt (hWc2.sub hWr2) hWr2)
              dsimp only [Pi.sub_apply] at hcs
              have hid : ∫ xy in Ω ×ˢ Ω, (W_c xy) ^ 2 =
                  (∫ xy in Ω ×ˢ Ω, (W_c xy - W_r r xy) ^ 2) + 2 * (∫ xy in Ω ×ˢ Ω, (W_c xy - W_r r xy) * W_r r xy) + ∫ xy in Ω ×ˢ Ω, (W_r r xy) ^ 2 := by
                have hi1 : Integrable (fun xy => (W_c xy - W_r r xy) ^ 2) μ2 := (hWc2.sub hWr2).integrable_sq
                have hi2 : Integrable (fun xy => 2 * ((W_c xy - W_r r xy) * W_r r xy)) μ2 := ((hWc2.sub hWr2).integrable_mul hWr2).const_mul 2
                have hi12 : Integrable (fun xy => (W_c xy - W_r r xy) ^ 2 + 2 * ((W_c xy - W_r r xy) * W_r r xy)) μ2 := hi1.add hi2
                rw [← integral_const_mul, ← integral_add hi1 hi2, ← integral_add hi12 hWr2.integrable_sq]
                exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only; ring)
              have hsym : ∫ xy in Ω ×ˢ Ω, (W_c xy - W_r r xy) ^ 2 = ∫ xy in Ω ×ˢ Ω, (W_r r xy - W_c xy) ^ 2 :=
                integral_congr_ae (Eventually.of_forall fun _ => by ring)
              rw [hsym] at hcs hid
              rw [hid, add_sq, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
              linarith
            exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          rw [abs_le]; constructor <;> linarith
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero_norm (fun r => by simpa [Real.norm_eq_abs] using hbd r) (by simpa using hWr_L2.sqrt)
      obtain ⟨M, hM⟩ := hlim_Wr.isBoundedUnder_le
      obtain ⟨N, hN⟩ := eventually_atTop.mp hM
      let M' := max (max M 0) ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ (fun r => Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_r r xy) ^ 2)))
      refine ⟨M', le_trans (le_max_right M 0) (le_max_left _ _), fun r => ?_⟩
      by_cases hr : r < N + 1
      · exact (Finset.le_sup' (f := fun r => Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_r r xy) ^ 2)) (Finset.mem_range.mpr hr)).trans (le_max_right _ _)
      · exact (hN r (by omega)).trans ((le_max_left M 0).trans (le_max_left _ _))
    obtain ⟨M, _, hM⟩ := hWr_sq_bd
    have hbd : ∀ r, |(∫ xy in Ω ×ˢ Ω, W_r r xy * (G_r r xy) ^ 2) - ∫ xy in Ω ×ˢ Ω, W_c xy * (G_c xy) ^ 2| ≤
        M * Real.sqrt (∫ xy in Ω ×ˢ Ω, ((G_r r xy) ^ 2 - (G_c xy) ^ 2) ^ 2) +
          Real.sqrt (∫ xy in Ω ×ˢ Ω, (W_r r xy - W_c xy) ^ 2) * Real.sqrt (∫ xy in Ω ×ˢ Ω, ((G_c xy) ^ 2) ^ 2) := fun r => by
      have hWr2 : MemLp (W_r r) 2 μ2 :=
        (memLp_two_iff_integrable_sq (hmeas_Wr r).aestronglyMeasurable).mpr
          ((integrableOn_const (C := (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))) ^ 4) hΩ2fin).mono'
            ((hmeas_Wr r).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun xy => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [W_r]
              have h12 : w_r r xy.1 * w_r r xy.2 ≤ (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))) ^ 2 := by
                rw [sq]; exact mul_le_mul (hwr_le r xy.1).2 (hwr_le r xy.2).2 (hwr_le r xy.2).1 (mul_nonneg (freeGreenLogConst_pos m).le (by positivity [hδ_pos r]))
              exact (pow_le_pow_left₀ (mul_nonneg (hwr_le r xy.1).1 (hwr_le r xy.2).1) h12 2).trans_eq (by ring)))
      have hGr2_sq : MemLp (fun xy => (G_r r xy) ^ 2) 2 μ2 :=
        (memLp_two_iff_integrable_sq ((hmeas_Gr r).pow_const 2).aestronglyMeasurable).mpr
          ((integrableOn_const (C := (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))) ^ 4) hΩ2fin).mono'
            (((hmeas_Gr r).pow_const 2).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun xy => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (hGr_le r xy).1 (hGr_le r xy).2 2) 2).trans_eq (by ring)))
      have hsplit : (∫ xy in Ω ×ˢ Ω, W_r r xy * (G_r r xy) ^ 2) - ∫ xy in Ω ×ˢ Ω, W_c xy * (G_c xy) ^ 2 =
          (∫ xy in Ω ×ˢ Ω, W_r r xy * ((G_r r xy) ^ 2 - (G_c xy) ^ 2)) + ∫ xy in Ω ×ˢ Ω, (W_r r xy - W_c xy) * (G_c xy) ^ 2 := by
        have h1 : Integrable (fun xy => W_r r xy * (G_r r xy) ^ 2) μ2 := hWr2.integrable_mul hGr2_sq
        have h2 : Integrable (fun xy => W_r r xy * (G_c xy) ^ 2) μ2 := hWr2.integrable_mul hGc2_sq
        have h3 : Integrable (fun xy => W_c xy * (G_c xy) ^ 2) μ2 := hWc2.integrable_mul hGc2_sq
        rw [show (fun xy => W_r r xy * ((G_r r xy) ^ 2 - (G_c xy) ^ 2)) = fun xy => W_r r xy * (G_r r xy) ^ 2 - W_r r xy * (G_c xy) ^ 2 from funext fun _ => by ring,
          show (fun xy => (W_r r xy - W_c xy) * (G_c xy) ^ 2) = fun xy => W_r r xy * (G_c xy) ^ 2 - W_c xy * (G_c xy) ^ 2 from funext fun _ => by ring,
          integral_sub h1 h2, integral_sub h2 h3]; ring
      rw [hsplit]
      have hcs1 := (abs_integral_mul_le_sqrt_mul_sqrt hWr2 (hGr2_sq.sub hGc2_sq)).trans
        (mul_le_mul_of_nonneg_right (hM r) (Real.sqrt_nonneg _))
      have hcs2 := abs_integral_mul_le_sqrt_mul_sqrt (hWr2.sub hWc2) hGc2_sq
      dsimp only [Pi.sub_apply] at hcs1 hcs2
      exact (abs_add_le _ _).trans (add_le_add hcs1 hcs2)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm (fun r => by simpa [Real.norm_eq_abs] using hbd r) ?_
    simpa using ((hG2_L2.sqrt).const_mul M).add ((hWr_L2.sqrt).mul_const _)
  have hdiff_zero : Tendsto (fun r => (δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) Ω, ∑ w ∈ latticeSites (δ r) Ω,
        latticeWickShift (δ r) m (latticeSites (δ r) Ω) z *
        latticeWickShift (δ r) m (latticeSites (δ r) Ω) w *
        (latticeDirichletGreenRegion (δ r) m Ω z w) ^ 2 -
      ∫ xy in Ω ×ˢ Ω, W_r r xy * (G_r r xy) ^ 2) atTop (nhds 0) := by
    let C0 : ℝ := (freeGreenLogConst m) ^ 4 * ((5 * L ^ 2) * (8 * L + 16))
    have hbd : ∀ᶠ r in atTop, |(δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) Ω, ∑ w ∈ latticeSites (δ r) Ω,
        latticeWickShift (δ r) m (latticeSites (δ r) Ω) z *
        latticeWickShift (δ r) m (latticeSites (δ r) Ω) w *
        (latticeDirichletGreenRegion (δ r) m Ω z w) ^ 2 -
      ∫ xy in Ω ×ˢ Ω, W_r r xy * (G_r r xy) ^ 2| ≤ C0 * (δ r * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ 4) := by
      filter_upwards [hδ0.eventually (ge_mem_nhds (show 0 < min (L / 4) 1 by positivity))] with r hr
      have hrL : δ r ≤ L / 4 := hr.trans (min_le_left _ _)
      have hr1 : δ r ≤ 1 := hr.trans (min_le_right _ _)
      rw [mul_sum_sum_eq_setIntegral_latCell_prod (hδ_pos r) (latticeSites (δ r) Ω)]
      set W0 : ℝ := freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))
      have hW0_nn : 0 ≤ W0 := mul_nonneg (freeGreenLogConst_pos m).le (by positivity [hδ_pos r])
      have hstrip := setIntegral_latCells_prod_sub_dirSquare θ a hL (hδ_pos r) hrL
        ((hmeas_Wr r).mul ((hmeas_Gr r).pow_const 2)) (B := W0 ^ 4) (by positivity)
        (fun xy _ => by
          change |W_r r xy * (G_r r xy) ^ 2| ≤ W0 ^ 4
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hwr_le r xy.1).1 (hwr_le r xy.2).1) (sq_nonneg _))]
          have h12 : w_r r xy.1 * w_r r xy.2 ≤ W0 ^ 2 := by
            rw [sq]; exact mul_le_mul (hwr_le r xy.1).2 (hwr_le r xy.2).2 (hwr_le r xy.2).1 hW0_nn
          have h3 : (G_r r xy) ^ 2 ≤ W0 ^ 2 := pow_le_pow_left₀ (hGr_le r xy).1 (hGr_le r xy).2 2
          exact (mul_le_mul h12 h3 (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring))
        (fun xy hxy => by
          change W_r r xy * (G_r r xy) ^ 2 = 0
          have hnot : latticeFloor (δ r) xy.1 ∉ latticeSites (δ r) Ω ∨ latticeFloor (δ r) xy.2 ∉ latticeSites (δ r) Ω := by
            by_contra hall; push Not at hall
            exact hxy.2 ⟨(mem_latCellUnion_iff (hδ_pos r)).mpr hall.1, (mem_latCellUnion_iff (hδ_pos r)).mpr hall.2⟩
          rw [show G_r r xy = 0 from latticeDirichletGreenRegion_eq_zero_of_notMem hnot]; ring)
      refine hstrip.trans ?_
      calc W0 ^ 4 * ((5 * L ^ 2) * (8 * L * δ r + 16 * (δ r) ^ 2))
          ≤ W0 ^ 4 * ((5 * L ^ 2) * ((8 * L + 16) * δ r)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith [hδ_pos r]) (by positivity)) (by positivity)
        _ = C0 * (δ r * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ 4) := by dsimp only [C0, W0]; ring
    refine squeeze_zero_norm' hbd ?_
    simpa using (tendsto_mul_rpow_log_zero le_rfl hδ_pos hδ0).const_mul C0
  simpa using hdiff_zero.add hΩ_conv

end

end SymmetryPhysics.QFT2D.Phi42D
