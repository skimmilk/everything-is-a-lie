/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDWickBridge

/-!
# Discrete-to-Continuum Green Function Sum Convergence on Rotated Squares

Builds on `LatticeToContinuumHDWickBridge` to prove discrete-to-continuum convergence of bilinear
and quartic lattice Dirichlet Green function sums on every rotated square `Ω = dirSquare θ a L`:

1. `tendsto_latSum_green_mul`: `δ_r⁴ ∑_{z, w} g₁(δ_r z) g₂(δ_r w) G_r(z, w) → L⁴ ∬_{U²} g₁(Φ⁻¹ u) g₂(Φ⁻¹ v) G_unit(u, v)`.
2. `tendsto_latSum_green_pow4`: `δ_r⁴ ∑_{z, w} G_r(z, w)⁴ → L⁴ ∬_{U²} G_unit(u, v)⁴`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Classical
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

theorem latCells_prod_sdiff_volume_le (θ : ℝ) (a : ℝ × ℝ) {L δ : ℝ} (hL : 0 < L)
    (hδ : 0 < δ) (hδL : δ ≤ L / 4) :
    volume ((latCellUnion δ (latticeSites δ (dirSquare θ a L)) ×ˢ
        latCellUnion δ (latticeSites δ (dirSquare θ a L))) \
        (dirSquare θ a L ×ˢ dirSquare θ a L)) ≤
      ENNReal.ofReal ((5 * L ^ 2) * (8 * L * δ + 16 * δ ^ 2)) := by
  let c := dirSquareCorner θ a L
  let Ω := dirSquare θ a L
  have hΩ_eq : Ω = rotSquare θ c L := dirSquare_eq_rotSquare θ a L
  let S := latCellUnion δ (latticeSites δ Ω)
  have hvol := volume_latCells_diff_rotSquare_le θ c hL hδ hδL
  rw [← hΩ_eq] at hvol
  have hS_le : volume S ≤ ENNReal.ofReal (4 * L ^ 2) := by
    rw [show S = (S ∩ Ω) ∪ (S \ Ω) by ext x; by_cases h : x ∈ Ω <;> simp]
    calc volume ((S ∩ Ω) ∪ (S \ Ω))
        ≤ volume (S ∩ Ω) + volume (S \ Ω) := measure_union_le _ _
      _ ≤ volume Ω + ENNReal.ofReal (8 * L * δ + 16 * δ ^ 2) :=
            add_le_add (measure_mono Set.inter_subset_right) hvol.1
      _ = ENNReal.ofReal (L ^ 2 + (8 * L * δ + 16 * δ ^ 2)) := by
            rw [volume_dirSquare θ a hL.le, ← ENNReal.ofReal_add (sq_nonneg L) (by positivity)]
      _ ≤ ENNReal.ofReal (4 * L ^ 2) := ENNReal.ofReal_le_ofReal (by nlinarith)
  have h := volume_prod_sdiff_le (by positivity) (sq_nonneg L) (by positivity)
    hS_le (by rw [volume_dirSquare θ a hL.le]) hvol.1
  exact h.trans_eq (by congr 1; ring)

theorem setIntegral_latCells_prod_sub_dirSquare (θ : ℝ) (a : ℝ × ℝ) {L δ : ℝ} (hL : 0 < L)
    (hδ : 0 < δ) (hδL : δ ≤ L / 4)
    {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hFm : Measurable F) {B : ℝ} (hB : 0 ≤ B)
    (hF_bd : ∀ xy ∈ latCellUnion δ (latticeSites δ (dirSquare θ a L)) ×ˢ
        latCellUnion δ (latticeSites δ (dirSquare θ a L)), |F xy| ≤ B)
    (hF_zero : ∀ xy ∈ (dirSquare θ a L ×ˢ dirSquare θ a L) \
        (latCellUnion δ (latticeSites δ (dirSquare θ a L)) ×ˢ
          latCellUnion δ (latticeSites δ (dirSquare θ a L))), F xy = 0) :
    |(∫ xy in latCellUnion δ (latticeSites δ (dirSquare θ a L)) ×ˢ
        latCellUnion δ (latticeSites δ (dirSquare θ a L)), F xy) -
      ∫ xy in dirSquare θ a L ×ˢ dirSquare θ a L, F xy| ≤
      B * ((5 * L ^ 2) * (8 * L * δ + 16 * δ ^ 2)) := by
  let Ω := dirSquare θ a L
  let S := latCellUnion δ (latticeSites δ Ω)
  have hvol2 := latCells_prod_sdiff_volume_le θ a hL hδ hδL
  have hS2_fin : volume (S ×ˢ S) ≠ ⊤ := by
    have hvol := volume_latCells_diff_rotSquare_le θ (dirSquareCorner θ a L) hL hδ hδL
    rw [← dirSquare_eq_rotSquare θ a L] at hvol
    have hS_fin : volume S ≠ ⊤ := by
      rw [show S = (S ∩ Ω) ∪ (S \ Ω) by ext x; by_cases h : x ∈ Ω <;> simp]
      exact (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr
        ⟨lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by rw [volume_dirSquare θ a hL.le]; exact ENNReal.ofReal_lt_top),
         lt_of_le_of_lt hvol.1 ENNReal.ofReal_lt_top⟩)).ne
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hS_fin hS_fin
  have hint_S2 : IntegrableOn F (S ×ˢ S) volume :=
    (integrableOn_const (C := B) hS2_fin).mono' hFm.aestronglyMeasurable
      ((ae_restrict_mem ((measurableSet_latCellUnion _ _).prod (measurableSet_latCellUnion _ _))).mono fun xy hxy => by
        rw [Real.norm_eq_abs]; exact hF_bd xy hxy)
  have hΩ_eq_inter : ∫ xy in Ω ×ˢ Ω, F xy = ∫ xy in (S ×ˢ S) ∩ (Ω ×ˢ Ω), F xy := by
    have hint_out : IntegrableOn F ((Ω ×ˢ Ω) \ (S ×ˢ S)) volume :=
      (integrableOn_zero (μ := volume)).congr_fun (fun xy hxy => (hF_zero xy hxy).symm)
        (((isOpen_dirSquare θ a L).measurableSet.prod (isOpen_dirSquare θ a L).measurableSet).diff
          ((measurableSet_latCellUnion _ _).prod (measurableSet_latCellUnion _ _)))
    conv_lhs => rw [← Set.inter_union_sdiff (Ω ×ˢ Ω) (S ×ˢ S)]
    rw [setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)
        (((isOpen_dirSquare θ a L).measurableSet.prod (isOpen_dirSquare θ a L).measurableSet).diff
          ((measurableSet_latCellUnion _ _).prod (measurableSet_latCellUnion _ _)))
        (hint_S2.mono_set Set.inter_subset_right) hint_out,
      setIntegral_eq_zero_of_forall_eq_zero hF_zero, add_zero, Set.inter_comm]
  have hS_split : ∫ xy in S ×ˢ S, F xy = (∫ xy in (S ×ˢ S) ∩ (Ω ×ˢ Ω), F xy) + ∫ xy in (S ×ˢ S) \ (Ω ×ˢ Ω), F xy := by
    conv_lhs => rw [← Set.inter_union_sdiff (S ×ˢ S) (Ω ×ˢ Ω)]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)
      (((measurableSet_latCellUnion _ _).prod (measurableSet_latCellUnion _ _)).diff
        ((isOpen_dirSquare θ a L).measurableSet.prod (isOpen_dirSquare θ a L).measurableSet))
      (hint_S2.mono_set Set.inter_subset_left) (hint_S2.mono_set Set.sdiff_subset)
  rw [hS_split, hΩ_eq_inter, add_sub_cancel_left]
  calc |∫ xy in (S ×ˢ S) \ (Ω ×ˢ Ω), F xy|
      ≤ ∫ xy in (S ×ˢ S) \ (Ω ×ˢ Ω), |F xy| := abs_integral_le_integral_abs
    _ ≤ ∫ _xy in (S ×ˢ S) \ (Ω ×ˢ Ω), B := setIntegral_mono_on (hint_S2.mono_set Set.sdiff_subset).abs
        (integrableOn_const (lt_of_le_of_lt hvol2 ENNReal.ofReal_lt_top).ne)
        (((measurableSet_latCellUnion _ _).prod (measurableSet_latCellUnion _ _)).diff
          ((isOpen_dirSquare θ a L).measurableSet.prod (isOpen_dirSquare θ a L).measurableSet))
        fun xy hxy => hF_bd xy hxy.1
    _ = B * (volume ((S ×ˢ S) \ (Ω ×ˢ Ω))).toReal := by rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
    _ ≤ B * ((5 * L ^ 2) * (8 * L * δ + 16 * δ ^ 2)) := mul_le_mul_of_nonneg_left
        ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol2).trans_eq
          (ENNReal.toReal_ofReal (by positivity))) hB

/-- Convergence of `δ_r⁴ ∑_{z, w ∈ Λ_r} g₁(δ_r z) g₂(δ_r w) G_r(z, w)`. -/
theorem tendsto_latSum_green_mul {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    {g₁ g₂ : ℝ × ℝ → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    {δ : ℕ → ℝ} (hδ_pos : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => (δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
        ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
          g₁ (latticeScale (δ r) z) * g₂ (latticeScale (δ r) w) *
            latticeDirichletGreenRegion (δ r) m (dirSquare θ a L) z w)
      atTop (nhds (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        g₁ (unitToDirSquare θ a L uv.1) * g₂ (unitToDirSquare θ a L uv.2) *
          dirGreenKernelUnit (L * m) uv.1 uv.2)) := by
  let c := dirSquareCorner θ a L
  let Ω := dirSquare θ a L
  have hΩ_eq : Ω = rotSquare θ c L := dirSquare_eq_rotSquare θ a L
  have hΩb : Bornology.IsBounded Ω := isBounded_dirSquare θ a L
  have hΩ2fin : volume (Ω ×ˢ Ω) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_dirSquare θ a hL.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ω)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hΩ2fin⟩
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℝ × ℝ) (R + 4)).exists_bound_of_continuousOn hg₁.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℝ × ℝ) (R + 4)).exists_bound_of_continuousOn hg₂.continuousOn
  set M0 : ℝ := max (max M₁ 0) (max M₂ 0)
  have hM0_nn : 0 ≤ M0 := le_trans (le_max_right _ _) (le_max_left _ _)
  let G_r : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun r xy =>
    latticeDirichletGreenRegion (δ r) m Ω (latticeFloor (δ r) xy.1) (latticeFloor (δ r) xy.2)
  let G_c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun xy => rotSquareDirichletGreen m θ c L xy.1 xy.2
  let P_r : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun r xy =>
    g₁ (latticeScale (δ r) (latticeFloor (δ r) xy.1)) * g₂ (latticeScale (δ r) (latticeFloor (δ r) xy.2))
  let P_c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun xy => g₁ xy.1 * g₂ xy.2
  have hmeas_fl : ∀ r, Measurable (latticeFloor (δ r)) := fun r =>
    (Int.measurable_floor.comp (measurable_fst.div_const _)).prodMk (Int.measurable_floor.comp (measurable_snd.div_const _))
  have hmeas_Gr : ∀ r, Measurable (G_r r) := fun r =>
    (measurable_of_countable (Function.uncurry (latticeDirichletGreenRegion (δ r) m Ω))).comp
      (((hmeas_fl r).comp measurable_fst).prodMk ((hmeas_fl r).comp measurable_snd))
  have hmeas_Pr : ∀ r, Measurable (P_r r) := fun r =>
    (hg₁.measurable.comp ((measurable_of_countable (latticeScale (δ r))).comp ((hmeas_fl r).comp measurable_fst))).mul
      (hg₂.measurable.comp ((measurable_of_countable (latticeScale (δ r))).comp ((hmeas_fl r).comp measurable_snd)))
  have hGc4 : MemLp G_c 4 (volume.restrict (Ω ×ˢ Ω)) := memLp_rotSquareDirichletGreen_four hm θ a hL
  have hGc2 : MemLp G_c 2 (volume.restrict (Ω ×ˢ Ω)) := hGc4.mono_exponent (by norm_num)
  have hPc_cont : Continuous P_c := (hg₁.comp continuous_fst).mul (hg₂.comp continuous_snd)
  have hPc2 : MemLp P_c 2 (volume.restrict (Ω ×ˢ Ω)) :=
    (memLp_two_iff_integrable_sq hPc_cont.aestronglyMeasurable).mpr
      (((hPc_cont.pow 2).continuousOn.integrableOn_compact
        ((isCompact_closedBall (0 : ℝ × ℝ) (R + 4)).prod (isCompact_closedBall (0 : ℝ × ℝ) (R + 4)))).mono_set
        (Set.prod_mono (hR.trans (Metric.closedBall_subset_closedBall (by linarith)))
          (hR.trans (Metric.closedBall_subset_closedBall (by linarith)))))
  have hGr_le : ∀ r xy, 0 ≤ G_r r xy ∧ G_r r xy ≤ freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) := fun r xy =>
    ⟨latticeDirichletGreen_nonneg (hδ_pos r) hm _ _ _,
     ((latticeDirichletGreen_le_free (hδ_pos r) hm _ _ _).trans
       (freeLatticeGreen_le_diag (hδ_pos r) hm _)).trans (freeLatticeGreen_zero_le_rpow (hδ_pos r) hm)⟩
  have hTarget_eq : L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        g₁ (unitToDirSquare θ a L uv.1) * g₂ (unitToDirSquare θ a L uv.2) * dirGreenKernelUnit (L * m) uv.1 uv.2 =
      ∫ xy in Ω ×ˢ Ω, P_c xy * G_c xy := by
    have hae : (fun xy => P_c xy * G_c xy) =ᵐ[volume.restrict (Ω ×ˢ Ω)]
        fun xy => P_c xy * dirGreenKernelUnit (L * m) (dirSquareToUnit θ a L xy.1) (dirSquareToUnit θ a L xy.2) :=
      (ae_dirGreen_eq_rotSquare hm θ a hL).mono fun xy hxy => by dsimp only [G_c]; rw [hxy]
    have hint_c : IntegrableOn (fun xy => P_c xy * dirGreenKernelUnit (L * m) (dirSquareToUnit θ a L xy.1) (dirSquareToUnit θ a L xy.2))
        (Ω ×ˢ Ω) volume := (hPc2.integrable_mul hGc2).congr hae
    rw [integral_congr_ae hae, integral_dirSquare_prod_eq_unitSquare θ a hL hint_c]
    simp_rw [P_c, dirSquareToUnit_unitToDirSquare θ a hL.ne']
  rw [hTarget_eq]
  have hG_L2 : Tendsto (fun r => ∫ xy in Ω ×ˢ Ω, (G_r r xy - G_c xy) ^ 2) atTop (nhds 0) := by
    have hL4 : Tendsto (fun r => ∫ xy in Ω ×ˢ Ω, (G_r r xy - G_c xy) ^ 4) atTop (nhds 0) := by
      have h := tendsto_latticeDirichletGreen_rotSquare_L4 hm hL (θ := θ) (a := c) hδ_pos hδ0
      exact h.congr fun r => by
        simp_rw [← hΩ_eq, show ∀ t : ℝ, |t| ^ 4 = t ^ 4 from fun t => by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]; rfl
    have hle : ∀ r, ∫ xy in Ω ×ˢ Ω, (G_r r xy - G_c xy) ^ 2 ≤
        Real.sqrt (∫ xy in Ω ×ˢ Ω, (G_r r xy - G_c xy) ^ 4) * L ^ 2 := fun r => by
      have hGr4 : MemLp (G_r r) 4 (volume.restrict (Ω ×ˢ Ω)) := by
        refine ⟨(hmeas_Gr r).aestronglyMeasurable, ?_⟩
        rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
        have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
        set W := freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))
        calc ∫⁻ xy in Ω ×ˢ Ω, ‖G_r r xy‖ₑ ^ (4 : ℝ≥0∞).toReal
            ≤ ∫⁻ _xy in Ω ×ˢ Ω, ENNReal.ofReal (W ^ 4) := lintegral_mono fun xy => by
              rw [h4, Real.enorm_eq_ofReal (hGr_le r xy).1, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (hGr_le r xy).1]
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hGr_le r xy).1 (hGr_le r xy).2 4)
          _ < ⊤ := by rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hΩ2fin)
      have hm_sq : MemLp (fun xy => (G_r r xy - G_c xy) ^ 2) 2 (volume.restrict (Ω ×ˢ Ω)) := by
        refine (memLp_two_iff_integrable_sq (((hmeas_Gr r).aestronglyMeasurable.sub hGc4.1).pow 2)).mpr ?_
        have h4i := (hGr4.sub hGc4).integrable_norm_rpow (by norm_num) (by norm_num)
        exact h4i.congr (Eventually.of_forall fun xy => by
          change ‖G_r r xy - G_c xy‖ ^ (4 : ℝ≥0∞).toReal = ((G_r r xy - G_c xy) ^ 2) ^ 2
          rw [show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
            show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs])
      have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt hm_sq (memLp_const (1 : ℝ)))
      simp_rw [mul_one, one_pow] at hcs
      have hsq_eq : ∫ xy in Ω ×ˢ Ω, ((G_r r xy - G_c xy) ^ 2) ^ 2 = ∫ xy in Ω ×ˢ Ω, (G_r r xy - G_c xy) ^ 4 :=
        integral_congr_ae (Eventually.of_forall fun _ => by ring)
      have hone_eq : Real.sqrt (∫ _xy in Ω ×ˢ Ω, (1 : ℝ)) = L ^ 2 := by
        rw [setIntegral_const, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod,
          volume_dirSquare θ a hL.le, ← ENNReal.ofReal_mul (sq_nonneg L), ENNReal.toReal_ofReal (by positivity),
          smul_eq_mul, mul_one, ← sq, Real.sqrt_sq (sq_nonneg L)]
      rwa [hsq_eq, hone_eq] at hcs
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hle ?_
    simpa using (hL4.sqrt).mul_const (L ^ 2)
  have hP_L2 : Tendsto (fun r => ∫ xy in Ω ×ˢ Ω, (P_r r xy - P_c xy) ^ 2) atTop (nhds 0) := by
    have hev : ∀ᶠ r in atTop, δ r ≤ 1 := hδ0.eventually (ge_mem_nhds zero_lt_one)
    have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * M0 ^ 2) ^ 2)
      (Eventually.of_forall fun r => (((hmeas_Pr r).sub hPc_cont.measurable).pow_const 2).aestronglyMeasurable)
      (hev.mono fun r hr => (ae_restrict_mem ((isOpen_dirSquare θ a L).measurableSet.prod (isOpen_dirSquare θ a L).measurableSet)).mono fun xy hxy => by
        have hbPr : |P_r r xy| ≤ M0 ^ 2 := by
          dsimp only [P_r]; rw [abs_mul, sq]
          exact mul_le_mul
            ((by simpa [Real.norm_eq_abs] using hM₁ _ (latticeScale_floor_mem_closedBall (hδ_pos r) hr (hR hxy.1)) : |g₁ _| ≤ M₁).trans ((le_max_left _ _).trans (le_max_left _ _)))
            ((by simpa [Real.norm_eq_abs] using hM₂ _ (latticeScale_floor_mem_closedBall (hδ_pos r) hr (hR hxy.2)) : |g₂ _| ≤ M₂).trans ((le_max_left _ _).trans (le_max_right _ _)))
            (abs_nonneg _) hM0_nn
        have hbPc : |P_c xy| ≤ M0 ^ 2 := by
          dsimp only [P_c]; rw [abs_mul, sq]
          exact mul_le_mul
            ((by simpa [Real.norm_eq_abs] using hM₁ _ (Metric.closedBall_subset_closedBall (by linarith) (hR hxy.1)) : |g₁ _| ≤ M₁).trans ((le_max_left _ _).trans (le_max_left _ _)))
            ((by simpa [Real.norm_eq_abs] using hM₂ _ (Metric.closedBall_subset_closedBall (by linarith) (hR hxy.2)) : |g₂ _| ≤ M₂).trans ((le_max_left _ _).trans (le_max_right _ _)))
            (abs_nonneg _) hM0_nn
        change ‖(P_r r xy - P_c xy) ^ 2‖ ≤ (2 * M0 ^ 2) ^ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2)
      (integrableOn_const hΩ2fin) (Eventually.of_forall fun xy => by
        have h1 := hg₁.continuousAt.tendsto.comp (tendsto_latticeScale_floor hδ_pos hδ0 xy.1)
        have h2 := hg₂.continuousAt.tendsto.comp (tendsto_latticeScale_floor hδ_pos hδ0 xy.2)
        simpa [P_r, P_c] using ((h1.mul h2).sub_const (P_c xy)).pow 2)
    simpa using hlim
  have hΩ_conv : Tendsto (fun r => ∫ xy in Ω ×ˢ Ω, P_r r xy * G_r r xy) atTop (nhds (∫ xy in Ω ×ˢ Ω, P_c xy * G_c xy)) := by
    have hbd : ∀ᶠ r in atTop, |(∫ xy in Ω ×ˢ Ω, P_r r xy * G_r r xy) - ∫ xy in Ω ×ˢ Ω, P_c xy * G_c xy| ≤
        (M0 ^ 2 * L ^ 2) * Real.sqrt (∫ xy in Ω ×ˢ Ω, (G_r r xy - G_c xy) ^ 2) +
          Real.sqrt (∫ xy in Ω ×ˢ Ω, (P_r r xy - P_c xy) ^ 2) * Real.sqrt (∫ xy in Ω ×ˢ Ω, (G_c xy) ^ 2) := by
      filter_upwards [hδ0.eventually (ge_mem_nhds zero_lt_one)] with r hr1
      have hPr_le : ∀ᵐ xy ∂(volume.restrict (Ω ×ˢ Ω)), |P_r r xy| ≤ M0 ^ 2 :=
        (ae_restrict_mem ((isOpen_dirSquare θ a L).measurableSet.prod (isOpen_dirSquare θ a L).measurableSet)).mono fun xy hxy => by
          dsimp only [P_r]; rw [abs_mul, sq]
          exact mul_le_mul
            ((by simpa [Real.norm_eq_abs] using hM₁ _ (latticeScale_floor_mem_closedBall (hδ_pos r) hr1 (hR hxy.1)) : |g₁ _| ≤ M₁).trans ((le_max_left _ _).trans (le_max_left _ _)))
            ((by simpa [Real.norm_eq_abs] using hM₂ _ (latticeScale_floor_mem_closedBall (hδ_pos r) hr1 (hR hxy.2)) : |g₂ _| ≤ M₂).trans ((le_max_left _ _).trans (le_max_right _ _)))
            (abs_nonneg _) hM0_nn
      have hPr2 : MemLp (P_r r) 2 (volume.restrict (Ω ×ˢ Ω)) :=
        (memLp_two_iff_integrable_sq (hmeas_Pr r).aestronglyMeasurable).mpr
          ((integrableOn_const (C := M0 ^ 4) hΩ2fin).mono' ((hmeas_Pr r).pow_const 2).aestronglyMeasurable
            (hPr_le.mono fun xy hxy => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact (pow_le_pow_left₀ (abs_nonneg _) hxy 2).trans_eq (by ring)))
      have hGr2 : MemLp (G_r r) 2 (volume.restrict (Ω ×ˢ Ω)) :=
        (memLp_two_iff_integrable_sq (hmeas_Gr r).aestronglyMeasurable).mpr
          ((integrableOn_const (C := (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))) ^ 2) hΩ2fin).mono'
            ((hmeas_Gr r).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun xy => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (hGr_le r xy).1 (hGr_le r xy).2 2))
      have hsplit : (∫ xy in Ω ×ˢ Ω, P_r r xy * G_r r xy) - ∫ xy in Ω ×ˢ Ω, P_c xy * G_c xy =
          (∫ xy in Ω ×ˢ Ω, P_r r xy * (G_r r xy - G_c xy)) + ∫ xy in Ω ×ˢ Ω, (P_r r xy - P_c xy) * G_c xy := by
        have h1 : Integrable (fun xy => P_r r xy * G_r r xy) (volume.restrict (Ω ×ˢ Ω)) := hPr2.integrable_mul hGr2
        have h2 : Integrable (fun xy => P_r r xy * G_c xy) (volume.restrict (Ω ×ˢ Ω)) := hPr2.integrable_mul hGc2
        have h3 : Integrable (fun xy => P_c xy * G_c xy) (volume.restrict (Ω ×ˢ Ω)) := hPc2.integrable_mul hGc2
        rw [show (fun xy => P_r r xy * (G_r r xy - G_c xy)) = fun xy => P_r r xy * G_r r xy - P_r r xy * G_c xy from funext fun _ => by ring,
          show (fun xy => (P_r r xy - P_c xy) * G_c xy) = fun xy => P_r r xy * G_c xy - P_c xy * G_c xy from funext fun _ => by ring,
          integral_sub h1 h2, integral_sub h2 h3]; ring
      rw [hsplit]
      have hcs1 := abs_integral_mul_le_sqrt_mul_sqrt hPr2 (hGr2.sub hGc2)
      have hcs2 := abs_integral_mul_le_sqrt_mul_sqrt (hPr2.sub hPc2) hGc2
      have hPr_sq : Real.sqrt (∫ xy in Ω ×ˢ Ω, (P_r r xy) ^ 2) ≤ M0 ^ 2 * L ^ 2 := by
        have h1 : ∫ xy in Ω ×ˢ Ω, (P_r r xy) ^ 2 ≤ (M0 ^ 2 * L ^ 2) ^ 2 := by
          calc ∫ xy in Ω ×ˢ Ω, (P_r r xy) ^ 2
              ≤ ∫ _xy in Ω ×ˢ Ω, M0 ^ 4 := integral_mono_ae hPr2.integrable_sq (integrableOn_const hΩ2fin)
                  (hPr_le.mono fun xy hxy => by dsimp only; rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hxy 2).trans_eq (by ring))
            _ = (M0 ^ 2 * L ^ 2) ^ 2 := by
                rw [setIntegral_const, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod,
                  volume_dirSquare θ a hL.le, ← ENNReal.ofReal_mul (sq_nonneg L),
                  ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
        exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
      exact (abs_add_le _ _).trans (add_le_add (hcs1.trans (mul_le_mul_of_nonneg_right hPr_sq (Real.sqrt_nonneg _))) hcs2)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (hbd.mono fun r hr => by simpa [Real.norm_eq_abs] using hr) ?_
    simpa using ((hG_L2.sqrt).const_mul (M0 ^ 2 * L ^ 2)).add ((hP_L2.sqrt).mul_const (Real.sqrt (∫ xy in Ω ×ˢ Ω, (G_c xy) ^ 2)))
  have hdiff_zero : Tendsto (fun r => (δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) Ω, ∑ w ∈ latticeSites (δ r) Ω,
        g₁ (latticeScale (δ r) z) * g₂ (latticeScale (δ r) w) * latticeDirichletGreenRegion (δ r) m Ω z w -
      ∫ xy in Ω ×ˢ Ω, P_r r xy * G_r r xy) atTop (nhds 0) := by
    let C0 : ℝ := M0 ^ 2 * freeGreenLogConst m * ((5 * L ^ 2) * (8 * L + 16))
    have hbd : ∀ᶠ r in atTop, |(δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) Ω, ∑ w ∈ latticeSites (δ r) Ω,
        g₁ (latticeScale (δ r) z) * g₂ (latticeScale (δ r) w) * latticeDirichletGreenRegion (δ r) m Ω z w -
      ∫ xy in Ω ×ˢ Ω, P_r r xy * G_r r xy| ≤ C0 * (δ r * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ 1) := by
      filter_upwards [hδ0.eventually (ge_mem_nhds (show 0 < min (L / 4) 1 by positivity))] with r hr
      have hrL : δ r ≤ L / 4 := hr.trans (min_le_left _ _)
      have hr1 : δ r ≤ 1 := hr.trans (min_le_right _ _)
      rw [mul_sum_sum_eq_setIntegral_latCell_prod (hδ_pos r) (latticeSites (δ r) Ω)]
      set W0 : ℝ := freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))
      have hW0_nn : 0 ≤ W0 := mul_nonneg (freeGreenLogConst_pos m).le (by positivity [hδ_pos r])
      have hstrip := setIntegral_latCells_prod_sub_dirSquare θ a hL (hδ_pos r) hrL
        ((hmeas_Pr r).mul (hmeas_Gr r)) (B := M0 ^ 2 * W0) (mul_nonneg (sq_nonneg M0) hW0_nn)
        (fun xy hxy => by
          change |P_r r xy * G_r r xy| ≤ M0 ^ 2 * W0
          rw [abs_mul, abs_of_nonneg (hGr_le r xy).1]
          have hP : |P_r r xy| ≤ M0 ^ 2 := by
            dsimp only [P_r]; rw [abs_mul, sq]
            have h1 := (mem_latticeSites (hδ_pos r) hΩb).mp ((mem_latCellUnion_iff (hδ_pos r)).mp hxy.1)
            have h2 := (mem_latticeSites (hδ_pos r) hΩb).mp ((mem_latCellUnion_iff (hδ_pos r)).mp hxy.2)
            exact mul_le_mul
              ((by simpa [Real.norm_eq_abs] using hM₁ _ (Metric.closedBall_subset_closedBall (by linarith) (hR h1)) : |g₁ _| ≤ M₁).trans ((le_max_left _ _).trans (le_max_left _ _)))
              ((by simpa [Real.norm_eq_abs] using hM₂ _ (Metric.closedBall_subset_closedBall (by linarith) (hR h2)) : |g₂ _| ≤ M₂).trans ((le_max_left _ _).trans (le_max_right _ _)))
              (abs_nonneg _) hM0_nn
          exact mul_le_mul hP (hGr_le r xy).2 (hGr_le r xy).1 (sq_nonneg M0))
        (fun xy hxy => by
          change P_r r xy * G_r r xy = 0
          have hnot : latticeFloor (δ r) xy.1 ∉ latticeSites (δ r) Ω ∨ latticeFloor (δ r) xy.2 ∉ latticeSites (δ r) Ω := by
            by_contra hall; push Not at hall
            exact hxy.2 ⟨(mem_latCellUnion_iff (hδ_pos r)).mpr hall.1, (mem_latCellUnion_iff (hδ_pos r)).mpr hall.2⟩
          rw [show G_r r xy = 0 from latticeDirichletGreenRegion_eq_zero_of_notMem hnot, mul_zero])
      refine hstrip.trans ?_
      calc (M0 ^ 2 * W0) * ((5 * L ^ 2) * (8 * L * δ r + 16 * (δ r) ^ 2))
          ≤ (M0 ^ 2 * W0) * ((5 * L ^ 2) * ((8 * L + 16) * δ r)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith [hδ_pos r]) (by positivity)) (mul_nonneg (sq_nonneg _) hW0_nn)
        _ = C0 * (δ r * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ 1) := by dsimp only [C0, W0]; ring
    refine squeeze_zero_norm' hbd ?_
    simpa using (tendsto_mul_rpow_log_zero (by omega : 1 ≤ 4) hδ_pos hδ0).const_mul C0
  simpa using hdiff_zero.add hΩ_conv

/-- Convergence of `δ_r⁴ ∑_{z, w ∈ Λ_r} G_r(z, w)⁴ → L⁴ ∬_{U²} (dirGreenKernelUnit (L * m) u v)⁴`. -/
theorem tendsto_latSum_green_pow4 {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    {δ : ℕ → ℝ} (hδ_pos : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => (δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
        ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
          (latticeDirichletGreenRegion (δ r) m (dirSquare θ a L) z w) ^ 4)
      atTop (nhds (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare, (dirGreenKernelUnit (L * m) uv.1 uv.2) ^ 4)) := by
  let c := dirSquareCorner θ a L
  let Ω := dirSquare θ a L
  have hΩ_eq : Ω = rotSquare θ c L := dirSquare_eq_rotSquare θ a L
  have hΩ2fin : volume (Ω ×ˢ Ω) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_dirSquare θ a hL.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ω)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hΩ2fin⟩
  let μ2 : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := volume.restrict (Ω ×ˢ Ω)
  let G_r : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun r xy =>
    latticeDirichletGreenRegion (δ r) m Ω (latticeFloor (δ r) xy.1) (latticeFloor (δ r) xy.2)
  let G_c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun xy => rotSquareDirichletGreen m θ c L xy.1 xy.2
  have hmeas_fl : ∀ r, Measurable (latticeFloor (δ r)) := fun r =>
    (Int.measurable_floor.comp (measurable_fst.div_const _)).prodMk (Int.measurable_floor.comp (measurable_snd.div_const _))
  have hmeas_Gr : ∀ r, Measurable (G_r r) := fun r =>
    (measurable_of_countable (Function.uncurry (latticeDirichletGreenRegion (δ r) m Ω))).comp
      (((hmeas_fl r).comp measurable_fst).prodMk ((hmeas_fl r).comp measurable_snd))
  have hGc4 : MemLp G_c 4 μ2 := memLp_rotSquareDirichletGreen_four hm θ a hL
  have hGr_le : ∀ r xy, 0 ≤ G_r r xy ∧ G_r r xy ≤ freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) := fun r xy =>
    ⟨latticeDirichletGreen_nonneg (hδ_pos r) hm _ _ _,
     ((latticeDirichletGreen_le_free (hδ_pos r) hm _ _ _).trans
       (freeLatticeGreen_le_diag (hδ_pos r) hm _)).trans (freeLatticeGreen_zero_le_rpow (hδ_pos r) hm)⟩
  have hGr4 : ∀ r, MemLp (G_r r) 4 μ2 := fun r => by
    refine ⟨(hmeas_Gr r).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
    set W := freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))
    calc ∫⁻ xy in Ω ×ˢ Ω, ‖G_r r xy‖ₑ ^ (4 : ℝ≥0∞).toReal
        ≤ ∫⁻ _xy in Ω ×ˢ Ω, ENNReal.ofReal (W ^ 4) := lintegral_mono fun xy => by
          rw [h4, Real.enorm_eq_ofReal (hGr_le r xy).1, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (hGr_le r xy).1]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hGr_le r xy).1 (hGr_le r xy).2 4)
      _ < ⊤ := by rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hΩ2fin)
  have hTarget_eq : L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare, (dirGreenKernelUnit (L * m) uv.1 uv.2) ^ 4 =
      ∫ xy in Ω ×ˢ Ω, (G_c xy) ^ 4 := by
    have hae : (fun xy => (G_c xy) ^ 4) =ᵐ[μ2]
        fun xy => (dirGreenKernelUnit (L * m) (dirSquareToUnit θ a L xy.1) (dirSquareToUnit θ a L xy.2)) ^ 4 :=
      (ae_dirGreen_eq_rotSquare hm θ a hL).mono fun xy hxy => by dsimp only [G_c]; rw [hxy]
    have hG4i : Integrable (fun xy => (G_c xy) ^ 4) μ2 := by
      have h := hGc4.integrable_norm_rpow (by norm_num) (by norm_num)
      exact h.congr (Eventually.of_forall fun xy => by
        change ‖G_c xy‖ ^ (4 : ℝ≥0∞).toReal = (G_c xy) ^ 4
        rw [show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
          show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])
    rw [integral_congr_ae hae, integral_dirSquare_prod_eq_unitSquare θ a hL (hG4i.congr hae)]
    simp_rw [dirSquareToUnit_unitToDirSquare θ a hL.ne']
  rw [hTarget_eq]
  have hΩ_conv : Tendsto (fun r => ∫ xy in Ω ×ˢ Ω, (G_r r xy) ^ 4) atTop (nhds (∫ xy in Ω ×ˢ Ω, (G_c xy) ^ 4)) := by
    have hnorm_eq : ∀ {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}, MemLp f 4 μ2 →
        (eLpNorm f 4 μ2).toReal ^ 4 = ∫ xy in Ω ×ˢ Ω, |f xy| ^ 4 := fun {f} hf => by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
      rw [h4, one_div, ← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
      norm_num
      have hint4 : Integrable (fun z => |f z| ^ 4) μ2 := by
        simpa [Real.norm_eq_abs] using hf.integrable_norm_rpow (by norm_num) (by norm_num)
      have heq : ∫⁻ z, ‖f z‖ₑ ^ (4 : ℕ) ∂μ2 = ENNReal.ofReal (∫ z, |f z| ^ 4 ∂μ2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint4 (Eventually.of_forall fun _ => by positivity)]
        exact lintegral_congr fun z => by rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
      exact (congrArg ENNReal.toReal heq).trans (ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity))
    have hL4 : Tendsto (fun r => ∫ xy in Ω ×ˢ Ω, |G_r r xy - G_c xy| ^ 4) atTop (nhds 0) := by
      have h := tendsto_latticeDirichletGreen_rotSquare_L4 hm hL (θ := θ) (a := c) hδ_pos hδ0
      exact h.congr fun r => by simp_rw [← hΩ_eq]; rfl
    have hnorm_diff : Tendsto (fun r => (eLpNorm (fun xy => G_r r xy - G_c xy) 4 μ2).toReal) atTop (nhds 0) := by
      have hpow4 : Tendsto (fun r => (eLpNorm (fun xy => G_r r xy - G_c xy) 4 μ2).toReal ^ 4) atTop (nhds 0) :=
        hL4.congr fun r => (hnorm_eq ((hGr4 r).sub hGc4)).symm
      have hlim := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousAt.tendsto.comp hpow4
      simp only [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] at hlim
      exact hlim.congr fun r => by dsimp only [Function.comp_apply]; rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]; norm_num
    have hnorm_lim : Tendsto (fun r => (eLpNorm (G_r r) 4 μ2).toReal) atTop (nhds (eLpNorm G_c 4 μ2).toReal) := by
      rw [Metric.tendsto_atTop] at hnorm_diff ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hnorm_diff ε hε
      refine ⟨N, fun r hr => ?_⟩
      have h1 := hN r hr; rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h1
      rw [Real.dist_eq]
      have hsub1 : MemLp (fun xy => G_r r xy - G_c xy) 4 μ2 := (hGr4 r).sub hGc4
      have hsub2 : MemLp (fun xy => G_c xy - G_r r xy) 4 μ2 := hGc4.sub (hGr4 r)
      have hle1 : (eLpNorm (G_r r) 4 μ2).toReal ≤ (eLpNorm (fun xy => G_r r xy - G_c xy) 4 μ2).toReal + (eLpNorm G_c 4 μ2).toReal := by
        have htri := eLpNorm_add_le hsub1.1 hGc4.1 (by norm_num : (1 : ℝ≥0∞) ≤ 4)
        rw [show (fun xy => G_r r xy - G_c xy) + G_c = G_r r from funext fun _ => by simp] at htri
        have hfin := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsub1.2.ne, hGc4.2.ne⟩) htri
        rwa [ENNReal.toReal_add hsub1.2.ne hGc4.2.ne] at hfin
      have hle2 : (eLpNorm G_c 4 μ2).toReal ≤ (eLpNorm (fun xy => G_r r xy - G_c xy) 4 μ2).toReal + (eLpNorm (G_r r) 4 μ2).toReal := by
        have htri := eLpNorm_add_le hsub2.1 (hGr4 r).1 (by norm_num : (1 : ℝ≥0∞) ≤ 4)
        rw [show (fun xy => G_c xy - G_r r xy) + G_r r = G_c from funext fun _ => by simp,
          show (fun xy => G_c xy - G_r r xy) = -(fun xy => G_r r xy - G_c xy) from funext fun _ => by simp, eLpNorm_neg] at htri
        have hfin := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsub1.2.ne, (hGr4 r).2.ne⟩) htri
        rwa [ENNReal.toReal_add hsub1.2.ne (hGr4 r).2.ne] at hfin
      rw [abs_lt]; constructor <;> linarith
    have habs4 : ∀ t : ℝ, |t| ^ 4 = t ^ 4 := fun t => by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    have hlim4 := hnorm_lim.pow 4
    rw [hnorm_eq hGc4] at hlim4; simp_rw [habs4] at hlim4
    exact hlim4.congr fun r => by rw [hnorm_eq (hGr4 r)]; simp_rw [habs4]
  have hdiff_zero : Tendsto (fun r => (δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) Ω, ∑ w ∈ latticeSites (δ r) Ω,
        (latticeDirichletGreenRegion (δ r) m Ω z w) ^ 4 - ∫ xy in Ω ×ˢ Ω, (G_r r xy) ^ 4) atTop (nhds 0) := by
    let C0 : ℝ := (freeGreenLogConst m) ^ 4 * ((5 * L ^ 2) * (8 * L + 16))
    have hbd : ∀ᶠ r in atTop, |(δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) Ω, ∑ w ∈ latticeSites (δ r) Ω,
        (latticeDirichletGreenRegion (δ r) m Ω z w) ^ 4 - ∫ xy in Ω ×ˢ Ω, (G_r r xy) ^ 4| ≤
        C0 * (δ r * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ 4) := by
      filter_upwards [hδ0.eventually (ge_mem_nhds (show 0 < min (L / 4) 1 by positivity))] with r hr
      have hrL : δ r ≤ L / 4 := hr.trans (min_le_left _ _)
      have hr1 : δ r ≤ 1 := hr.trans (min_le_right _ _)
      rw [mul_sum_sum_eq_setIntegral_latCell_prod (hδ_pos r) (latticeSites (δ r) Ω)]
      set W0 : ℝ := freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))
      have hstrip := setIntegral_latCells_prod_sub_dirSquare θ a hL (hδ_pos r) hrL
        ((hmeas_Gr r).pow_const 4) (B := W0 ^ 4) (by positivity)
        (fun xy _ => by rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (hGr_le r xy).1 (hGr_le r xy).2 4)
        (fun xy hxy => by
          have hnot : latticeFloor (δ r) xy.1 ∉ latticeSites (δ r) Ω ∨ latticeFloor (δ r) xy.2 ∉ latticeSites (δ r) Ω := by
            by_contra hall; push Not at hall
            exact hxy.2 ⟨(mem_latCellUnion_iff (hδ_pos r)).mpr hall.1, (mem_latCellUnion_iff (hδ_pos r)).mpr hall.2⟩
          rw [show G_r r xy = 0 from latticeDirichletGreenRegion_eq_zero_of_notMem hnot]; norm_num)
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
