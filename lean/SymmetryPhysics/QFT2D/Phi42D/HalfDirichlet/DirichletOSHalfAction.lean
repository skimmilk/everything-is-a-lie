/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletOSWick
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletHalfSymmetry

/-!
# Positive-Time Half-Dirichlet Action: Reflection Splitting and Exponential Closure

Establishes the exact positive-time splitting and exponential `L²`-closure properties of the
continuum Half-Dirichlet `φ⁴₂` action `dirHDActionUnit m hm`:

1. **Positive-Time Half-Action (`dirPosHalfInd`, `dirHDActionPosCutoff`, `dirHDActionPosUnit`):**
   defines the positive-time half `[1/2, 1] × [0, 1]` of the continuum Half-Dirichlet action and
   proves `dirHDActionPosUnit m hm ∈ InDirPosTimeL2Closure m hm`.
2. **Exact Reflection Splitting (`dirHDActionUnit_ae_split`):**
   proves `dirHDActionUnit m hm = dirHDActionPosUnit m hm + dirHDActionPosUnit m hm ∘ dirTimeReflect`
   almost everywhere under `gffMeasure (2 * m)`.
3. **Half-Action Nelson Exponential Integrability & Closure
   (`integrable_exp_neg_dirHDActionPosUnit`, `exp_neg_dirHDActionPosUnit_inDirPosTimeL2Closure`):**
   proves `exp (-α V_+) ∈ L¹(gffMeasure (2 * m))` for every `α ≥ 0` and
   `exp (-α V_+) ∈ InDirPosTimeL2Closure m hm`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Positive-Time Half-Action and Exact Reflection Splitting -/

/-- Indicator of the positive-time half-square `{x | 1/2 ≤ x₁}`. -/
def dirPosHalfInd (x : ℝ × ℝ) : ℝ := if (1 / 2 : ℝ) ≤ x.1 then 1 else 0

private lemma measurable_dirPosHalfInd : Measurable dirPosHalfInd :=
  measurable_const.ite (measurableSet_Ici.preimage measurable_fst) measurable_const

private lemma abs_dirPosHalfInd_le_one (x : ℝ × ℝ) : |dirPosHalfInd x| ≤ 1 := by
  unfold dirPosHalfInd; split_ifs <;> norm_num

private lemma integrableOn_dirPosHalfInd : IntegrableOn dirPosHalfInd unitSquare volume :=
  (integrableOn_const (C := (1 : ℝ)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
    measurable_dirPosHalfInd.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using abs_dirPosHalfInd_le_one x)

private lemma integrableOn_dirPosHalfInd_sq : IntegrableOn (fun x => (dirPosHalfInd x) ^ 2) unitSquare volume :=
  (integrableOn_const (C := (1 : ℝ)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
    (measurable_dirPosHalfInd.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_dirPosHalfInd_le_one x))

private lemma dirPosHalfShift_integrableOn_sq {m : ℝ} (hm : 0 < m) :
    Measurable (fun x => dirPosHalfInd x * dirWickShiftUnit m x) ∧
    IntegrableOn (fun x => dirPosHalfInd x * dirWickShiftUnit m x) unitSquare volume ∧
    IntegrableOn (fun x => (dirPosHalfInd x * dirWickShiftUnit m x) ^ 2) unitSquare volume := by
  have hδ := dirWickShiftUnit_integrableOn_sq hm
  refine ⟨measurable_dirPosHalfInd.mul hδ.1, ?_, ?_⟩
  · exact hδ.2.1.norm.mono' (measurable_dirPosHalfInd.mul hδ.1).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_dirPosHalfInd_le_one x))
  · exact hδ.2.2.mono' ((measurable_dirPosHalfInd.mul hδ.1).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_dirPosHalfInd_le_one x)))

/-- UV-cutoff positive-time Half-Dirichlet action on `[1/2, 1] × [0, 1]`. -/
def dirHDActionPosCutoff (m : ℝ) (K : ℕ) (ω : GFFSample) : ℝ :=
  dirWick m K 4 dirPosHalfInd ω -
    6 * dirWick m K 2 (fun x => dirPosHalfInd x * dirWickShiftUnit m x) ω +
    3 * ∫ x in unitSquare, dirPosHalfInd x * (dirWickShiftUnit m x) ^ 2

/-- Continuum positive-time Half-Dirichlet action on `[1/2, 1] × [0, 1]`. -/
def dirHDActionPosUnit (m : ℝ) (hm : 0 < m) (ω : GFFSample) : ℝ :=
  dirWickLimitRep m hm (by omega : 1 ≤ 4) measurable_dirPosHalfInd integrableOn_dirPosHalfInd integrableOn_dirPosHalfInd_sq ω -
    6 * dirWickLimitRep m hm (by omega : 1 ≤ 2) (dirPosHalfShift_integrableOn_sq hm).1
      (dirPosHalfShift_integrableOn_sq hm).2.1 (dirPosHalfShift_integrableOn_sq hm).2.2 ω +
    3 * ∫ x in unitSquare, dirPosHalfInd x * (dirWickShiftUnit m x) ^ 2

theorem measurable_dirHDActionPosUnit (m : ℝ) (hm : 0 < m) : Measurable (dirHDActionPosUnit m hm) :=
  ((measurable_dirWickLimitRep m hm (by omega : 1 ≤ 4) measurable_dirPosHalfInd
      integrableOn_dirPosHalfInd integrableOn_dirPosHalfInd_sq).sub
    (measurable_const.mul (measurable_dirWickLimitRep m hm (by omega : 1 ≤ 2)
      (dirPosHalfShift_integrableOn_sq hm).1 (dirPosHalfShift_integrableOn_sq hm).2.1
      (dirPosHalfShift_integrableOn_sq hm).2.2))).add measurable_const

theorem measurable_dirHDActionPosCutoff (m : ℝ) (hm : 0 < m) (K : ℕ) : Measurable (dirHDActionPosCutoff m K) := by
  have hm4 : Measurable (dirWick m K 4 dirPosHalfInd) := by
    obtain ⟨I, c, _, he⟩ := isModePoly_dirWick m K 4 integrableOn_dirPosHalfInd
    rw [show dirWick m K 4 dirPosHalfInd = fun ω => ∑ α ∈ I, c α * ∏ k : posBox2D K, (ω k.1) ^ (α k) from funext he]
    exact Finset.measurable_sum I fun _ _ => measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const _)
  have hm2 : Measurable (dirWick m K 2 (fun x => dirPosHalfInd x * dirWickShiftUnit m x)) := by
    obtain ⟨I, c, _, he⟩ := isModePoly_dirWick m K 2 (dirPosHalfShift_integrableOn_sq hm).2.1
    rw [show dirWick m K 2 (fun x => dirPosHalfInd x * dirWickShiftUnit m x) = fun ω => ∑ α ∈ I, c α * ∏ k : posBox2D K, (ω k.1) ^ (α k) from funext he]
    exact Finset.measurable_sum I fun _ _ => measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const _)
  exact (hm4.sub (measurable_const.mul hm2)).add measurable_const

theorem dirHDActionPosUnit_inDirPosTimeL2Closure (m : ℝ) (hm : 0 < m) :
    InDirPosTimeL2Closure m hm (dirHDActionPosUnit m hm) := by
  have h4 := dirWickPos_inDirPosTimeL2Closure m hm (by omega : 1 ≤ 4) measurable_dirPosHalfInd
    integrableOn_dirPosHalfInd integrableOn_dirPosHalfInd_sq (fun x _ hx => by unfold dirPosHalfInd; rw [if_neg (not_le.mpr hx)])
  have h2 := dirWickPos_inDirPosTimeL2Closure m hm (by omega : 1 ≤ 2) (dirPosHalfShift_integrableOn_sq hm).1
    (dirPosHalfShift_integrableOn_sq hm).2.1 (dirPosHalfShift_integrableOn_sq hm).2.2
    (fun x _ hx => by unfold dirPosHalfInd; rw [if_neg (not_le.mpr hx), zero_mul])
  have hrew : dirHDActionPosUnit m hm = fun ω =>
      (dirWickLimitRep m hm (by omega : 1 ≤ 4) measurable_dirPosHalfInd integrableOn_dirPosHalfInd integrableOn_dirPosHalfInd_sq ω +
        (-6) * dirWickLimitRep m hm (by omega : 1 ≤ 2) (dirPosHalfShift_integrableOn_sq hm).1
          (dirPosHalfShift_integrableOn_sq hm).2.1 (dirPosHalfShift_integrableOn_sq hm).2.2 ω) +
      3 * ∫ x in unitSquare, dirPosHalfInd x * (dirWickShiftUnit m x) ^ 2 := funext fun ω => by unfold dirHDActionPosUnit; ring
  rw [hrew]
  exact inDirPosTimeL2Closure_add m hm (inDirPosTimeL2Closure_add m hm h4 (inDirPosTimeL2Closure_smul m hm (-6) h2))
    (inDirPosTimeL2Closure_of_trig m hm (isDirPosTimeTrig_const m hm _))

private lemma ae_dirPosHalfInd_add_timeReflect :
    ∀ᵐ x ∂(volume.restrict unitSquare), dirPosHalfInd x + dirPosHalfInd (timeReflect x) = 1 := by
  have hzero : volume {x : ℝ × ℝ | x.1 = (1 / 2 : ℝ)} = 0 := by
    rw [show {x : ℝ × ℝ | x.1 = (1 / 2 : ℝ)} = {(1 / 2 : ℝ)} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  filter_upwards [ae_restrict_of_ae (by rw [ae_iff]; simpa using hzero : ∀ᵐ x : ℝ × ℝ, x.1 ≠ 1 / 2)] with x hne
  unfold dirPosHalfInd timeReflect
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [if_neg (not_le.mpr hlt), if_pos (by linarith)]; norm_num
  · rw [if_pos hgt.le, if_neg (by linarith)]; norm_num

private lemma measurePreserving_timeReflect_unitSquare :
    MeasurePreserving timeReflect (volume.restrict unitSquare) (volume.restrict unitSquare) := by
  have hmp1D : MeasurePreserving (fun t : ℝ => 1 - t) (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have hpre : (fun t : ℝ => 1 - t) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
      ext t; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)).restrict_preimage
      (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
    rwa [hpre] at h
  rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hmp1D.prod (MeasurePreserving.id _)

private lemma dirHDActionCutoff_split (m : ℝ) (hm : 0 < m) (K : ℕ) (ω : GFFSample) :
    dirHDActionCutoff m K ω = dirHDActionPosCutoff m K ω + dirHDActionPosCutoff m K (dirTimeReflect ω) := by
  have hδ := dirWickShiftUnit_integrableOn_sq hm
  have hmp := measurePreserving_timeReflect_unitSquare
  have hsplit_wick : ∀ (d : ℕ) (g : ℝ × ℝ → ℝ), Measurable g → IntegrableOn g unitSquare volume →
      (∀ x, g (timeReflect x) = g x) →
      dirWick m K d g ω = dirWick m K d (fun x => dirPosHalfInd x * g x) ω +
        dirWick m K d (fun x => dirPosHalfInd x * g x) (dirTimeReflect ω) := fun d g hgm hgi hgsym => by
    have hpg : IntegrableOn (fun x => dirPosHalfInd x * g x) unitSquare volume :=
      hgi.norm.mono' (measurable_dirPosHalfInd.mul hgm).aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_dirPosHalfInd_le_one x))
    have hpg_tr : IntegrableOn (fun y => dirPosHalfInd (timeReflect y) * g (timeReflect y)) unitSquare volume :=
      (integrable_map_measure (g := fun x => dirPosHalfInd x * g x) (by rw [hmp.map_eq]; exact hpg.1) hmp.measurable.aemeasurable).mp
        (by rw [hmp.map_eq]; exact hpg)
    rw [dirWick_comp_timeReflect m K d hpg ω]
    have hphi_c : Continuous (phiDir K ω) :=
      continuous_finsetSum _ fun _ _ => (continuous_const.mul (continuous_sin2D _)).mul continuous_const
    have hW_c : Continuous (fun x => wickPoly d (dirVar m K x) (phiDir K ω x)) :=
      (continuous_wickPoly_pair d).comp ((continuous_dirVar m K).prodMk hphi_c)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hW_c.continuousOn
    have hint_f : ∀ (u : ℝ × ℝ → ℝ), IntegrableOn u unitSquare volume →
        IntegrableOn (fun x => wickPoly d (dirVar m K x) (phiDir K ω x) * u x) unitSquare volume := fun u hu =>
      (hu.norm.const_mul (max C 0)).mono' (hW_c.aestronglyMeasurable.mul hu.1)
        ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right ((by simpa [Real.norm_eq_abs] using hC x hx : |_| ≤ C).trans (le_max_left _ _)) (abs_nonneg _))
    unfold dirWick
    rw [← integral_add (hint_f _ hpg) (hint_f _ hpg_tr)]
    refine integral_congr_ae (ae_dirPosHalfInd_add_timeReflect.mono fun x hx => ?_)
    dsimp only; rw [hgsym x]
    calc _ = wickPoly d (dirVar m K x) (phiDir K ω x) * ((dirPosHalfInd x + dirPosHalfInd (timeReflect x)) * g x) := by rw [hx, one_mul]
      _ = _ := by ring
  have hconst : ∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2 =
      2 * ∫ x in unitSquare, dirPosHalfInd x * (dirWickShiftUnit m x) ^ 2 := by
    have hi : IntegrableOn (fun x => dirPosHalfInd x * (dirWickShiftUnit m x) ^ 2) unitSquare volume :=
      hδ.2.2.mono' (measurable_dirPosHalfInd.mul (hδ.1.pow_const 2)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (dirWickShiftUnit m x))]
          exact mul_le_of_le_one_left (sq_nonneg _) (abs_dirPosHalfInd_le_one x))
    have htr_i : ∫ x in unitSquare, dirPosHalfInd (timeReflect x) * (dirWickShiftUnit m x) ^ 2 =
        ∫ x in unitSquare, dirPosHalfInd x * (dirWickShiftUnit m x) ^ 2 := by
      have h1 := integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hi.1)
      rw [hmp.map_eq] at h1
      exact (integral_congr_ae (Eventually.of_forall fun x => by rw [dirWickShiftUnit_timeReflect])).symm.trans h1.symm
    have hi_tr : IntegrableOn (fun x => dirPosHalfInd (timeReflect x) * (dirWickShiftUnit m x) ^ 2) unitSquare volume :=
      ((integrable_map_measure (g := fun x => dirPosHalfInd x * (dirWickShiftUnit m x) ^ 2)
        (by rw [hmp.map_eq]; exact hi.1) hmp.measurable.aemeasurable).mp (by rw [hmp.map_eq]; exact hi)).congr
        (Eventually.of_forall fun x => by dsimp only [Function.comp_apply]; rw [dirWickShiftUnit_timeReflect])
    rw [two_mul, ← htr_i]
    calc ∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2
        = ∫ x in unitSquare, (dirPosHalfInd x * (dirWickShiftUnit m x) ^ 2 + dirPosHalfInd (timeReflect x) * (dirWickShiftUnit m x) ^ 2) :=
          integral_congr_ae (ae_dirPosHalfInd_add_timeReflect.mono fun x hx => by
            calc (dirWickShiftUnit m x) ^ 2 = (dirPosHalfInd x + dirPosHalfInd (timeReflect x)) * (dirWickShiftUnit m x) ^ 2 := by rw [hx, one_mul]
              _ = _ := by ring)
      _ = (∫ x in unitSquare, dirPosHalfInd x * (dirWickShiftUnit m x) ^ 2) +
          ∫ x in unitSquare, dirPosHalfInd (timeReflect x) * (dirWickShiftUnit m x) ^ 2 := integral_add hi hi_tr
      _ = _ := by rw [htr_i]
  have h1i : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) unitSquare volume := integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have h4 := hsplit_wick 4 (fun _ => 1) measurable_const h1i (fun _ => rfl)
  have h2 := hsplit_wick 2 (dirWickShiftUnit m) hδ.1 hδ.2.1 (fun x => dirWickShiftUnit_timeReflect m x)
  simp only [mul_one] at h4
  unfold dirHDActionCutoff dirHDActionPosCutoff; rw [h4, h2, hconst]; ring

/-- **Exact Time-Reflection Splitting of the Continuum Half-Dirichlet Action:**
`dirHDActionUnit m hm = dirHDActionPosUnit m hm + dirHDActionPosUnit m hm ∘ dirTimeReflect` a.e. -/
theorem dirHDActionUnit_ae_split (m : ℝ) (hm : 0 < m) :
    dirHDActionUnit m hm =ᵐ[gffMeasure (2 * m) (mul_pos zero_lt_two hm)]
      fun ω => dirHDActionPosUnit m hm ω + dirHDActionPosUnit m hm (dirTimeReflect ω) := by
  let μ := gffMeasure (2 * m) (mul_pos zero_lt_two hm)
  have hδ := dirWickShiftUnit_integrableOn_sq hm
  have hps := dirPosHalfShift_integrableOn_sq hm
  have h1i : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) unitSquare volume := integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have h1s : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ) ^ 2) unitSquare volume := integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  obtain ⟨ns₁, hns₁_m, hns₁_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) (tendsto_dirWickLp m hm (by omega : 1 ≤ 4) measurable_const h1i h1s)).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂_m, hns₂_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) ((tendsto_dirWickLp m hm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2).comp hns₁_m.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨ns₃, hns₃_m, hns₃_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) ((tendsto_dirWickLp m hm (by omega : 1 ≤ 4) measurable_dirPosHalfInd integrableOn_dirPosHalfInd integrableOn_dirPosHalfInd_sq).comp (hns₁_m.comp hns₂_m).tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨ns₄, hns₄_m, hns₄_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) ((tendsto_dirWickLp m hm (by omega : 1 ≤ 2) hps.1 hps.2.1 hps.2.2).comp ((hns₁_m.comp hns₂_m).comp hns₃_m).tendsto_atTop)).exists_seq_tendsto_ae
  let φ := ns₁ ∘ ns₂ ∘ ns₃ ∘ ns₄
  have hmp := measurePreserving_dirTimeReflect m hm
  have hae_pos : ∀ᵐ ω ∂μ, Tendsto (fun r => dirHDActionPosCutoff m (φ r) ω) atTop (𝓝 (dirHDActionPosUnit m hm ω)) := by
    filter_upwards [hns₃_ae, hns₄_ae,
      dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 4) measurable_dirPosHalfInd integrableOn_dirPosHalfInd integrableOn_dirPosHalfInd_sq,
      dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 2) hps.1 hps.2.1 hps.2.2,
      ae_all_iff.mpr fun r => MemLp.coeFn_toLp (memLp_dirWick m hm (φ r) 4 integrableOn_dirPosHalfInd 2 (by simp)),
      ae_all_iff.mpr fun r => MemLp.coeFn_toLp (memLp_dirWick m hm (φ r) 2 hps.2.1 2 (by simp))] with ω h3 h4 hr4 hr2 hc4 hc2
    have hl4 : Tendsto (fun r => dirWick m (φ r) 4 dirPosHalfInd ω) atTop (𝓝 (dirWickLimitRep m hm (by omega : 1 ≤ 4) measurable_dirPosHalfInd integrableOn_dirPosHalfInd integrableOn_dirPosHalfInd_sq ω)) := by
      rw [hr4]; exact (h3.comp hns₄_m.tendsto_atTop).congr fun r => hc4 r
    have hl2 : Tendsto (fun r => dirWick m (φ r) 2 (fun x => dirPosHalfInd x * dirWickShiftUnit m x) ω) atTop (𝓝 (dirWickLimitRep m hm (by omega : 1 ≤ 2) hps.1 hps.2.1 hps.2.2 ω)) := by
      rw [hr2]; exact h4.congr fun r => hc2 r
    exact (hl4.sub (hl2.const_mul 6)).add tendsto_const_nhds
  have hae_full : ∀ᵐ ω ∂μ, Tendsto (fun r => dirHDActionCutoff m (φ r) ω) atTop (𝓝 (dirHDActionUnit m hm ω)) := by
    filter_upwards [hns₁_ae, hns₂_ae,
      dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 4) measurable_const h1i h1s,
      dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2,
      ae_all_iff.mpr fun r => MemLp.coeFn_toLp (memLp_dirWick m hm (φ r) 4 h1i 2 (by simp)),
      ae_all_iff.mpr fun r => MemLp.coeFn_toLp (memLp_dirWick m hm (φ r) 2 hδ.2.1 2 (by simp))] with ω h1 h2 hr4 hr2 hc4 hc2
    have hl4 : Tendsto (fun r => dirWick m (φ r) 4 (fun _ => 1) ω) atTop (𝓝 (dirWickLimitRep m hm (by omega : 1 ≤ 4) measurable_const h1i h1s ω)) := by
      rw [hr4]; exact (h1.comp (hns₂_m.comp (hns₃_m.comp hns₄_m)).tendsto_atTop).congr fun r => hc4 r
    have hl2 : Tendsto (fun r => dirWick m (φ r) 2 (dirWickShiftUnit m) ω) atTop (𝓝 (dirWickLimitRep m hm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2 ω)) := by
      rw [hr2]; exact (h2.comp (hns₃_m.comp hns₄_m).tendsto_atTop).congr fun r => hc2 r
    exact (hl4.sub (hl2.const_mul 6)).add tendsto_const_nhds
  filter_upwards [hae_full, hae_pos, hmp.quasiMeasurePreserving.ae hae_pos] with ω hf hp hptr
  exact tendsto_nhds_unique hf ((hp.add hptr).congr fun r => (dirHDActionCutoff_split m hm (φ r) ω).symm)

/-! ### 2. Half-Action Nelson Exponential Integrability & Positive-Time Closure -/

private lemma dirHDActionPosCutoff_ge_log (m : ℝ) (hm : 0 < m) (K : ℕ) (ω : GFFSample) :
    -(dirHDLogConst m * (1 + Real.log ((K : ℝ) + 1)) ^ 2) ≤ dirHDActionPosCutoff m K ω := by
  have h2m : 0 < 2 * m := mul_pos zero_lt_two hm
  have hδ := dirWickShiftUnit_integrableOn_sq hm
  have hps := dirPosHalfShift_integrableOn_sq hm
  have hphi_c : Continuous (phiDir K ω) :=
    continuous_finsetSum _ fun _ _ => (continuous_const.mul (continuous_sin2D _)).mul continuous_const
  have hw4_c : Continuous (fun x => wickPoly 4 (dirVar m K x) (phiDir K ω x)) :=
    (continuous_wickPoly_pair 4).comp ((continuous_dirVar m K).prodMk hphi_c)
  have hw2_c : Continuous (fun x => wickPoly 2 (dirVar m K x) (phiDir K ω x)) :=
    (continuous_wickPoly_pair 2).comp ((continuous_dirVar m K).prodMk hphi_c)
  obtain ⟨C4, hC4⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hw4_c.continuousOn
  obtain ⟨C2, hC2⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hw2_c.continuousOn
  have hi4 : IntegrableOn (fun x => wickPoly 4 (dirVar m K x) (phiDir K ω x) * dirPosHalfInd x) unitSquare volume :=
    (integrableOn_const (C := max C4 0) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      (hw4_c.measurable.mul measurable_dirPosHalfInd).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_dirPosHalfInd_le_one x)).trans ((by simpa [Real.norm_eq_abs] using hC4 x hx : |_| ≤ C4).trans (le_max_left _ _)))
  have hi2 : IntegrableOn (fun x => 6 * (wickPoly 2 (dirVar m K x) (phiDir K ω x) * (dirPosHalfInd x * dirWickShiftUnit m x))) unitSquare volume :=
    (hps.2.1.norm.const_mul (6 * max C2 0)).mono'
      (measurable_const.mul (hw2_c.measurable.mul hps.1)).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), Real.norm_eq_abs]
        have hc : |wickPoly 2 (dirVar m K x) (phiDir K ω x)| ≤ max C2 0 :=
          (by simpa [Real.norm_eq_abs] using hC2 x hx : |_| ≤ C2).trans (le_max_left _ _)
        nlinarith [abs_nonneg (dirPosHalfInd x * dirWickShiftUnit m x)])
  have hi3 : IntegrableOn (fun x => 3 * (dirPosHalfInd x * (dirWickShiftUnit m x) ^ 2)) unitSquare volume :=
    (hδ.2.2.const_mul 3).mono' (measurable_const.mul (measurable_dirPosHalfInd.mul (hδ.1.pow_const 2))).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg (sq_nonneg (dirWickShiftUnit m x))]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (abs_dirPosHalfInd_le_one x)) (by norm_num))
  have hi42 : IntegrableOn (fun x => wickPoly 4 (dirVar m K x) (phiDir K ω x) * dirPosHalfInd x -
      6 * (wickPoly 2 (dirVar m K x) (phiDir K ω x) * (dirPosHalfInd x * dirWickShiftUnit m x))) unitSquare volume := hi4.sub hi2
  have hrew : dirHDActionPosCutoff m K ω = ∫ x in unitSquare,
      (wickPoly 4 (dirVar m K x) (phiDir K ω x) * dirPosHalfInd x -
        6 * (wickPoly 2 (dirVar m K x) (phiDir K ω x) * (dirPosHalfInd x * dirWickShiftUnit m x)) +
        3 * (dirPosHalfInd x * (dirWickShiftUnit m x) ^ 2)) := by
    unfold dirHDActionPosCutoff dirWick
    rw [integral_add hi42 hi3, integral_sub hi4 hi2, integral_const_mul, integral_const_mul]
  have hpt_lb : ∀ x : ℝ × ℝ,
      -12 * (16 * (gffVar (2 * m) K) ^ 2 + (dirWickShiftUnit m x) ^ 2) ≤
        wickPoly 4 (dirVar m K x) (phiDir K ω x) * dirPosHalfInd x -
          6 * (wickPoly 2 (dirVar m K x) (phiDir K ω x) * (dirPosHalfInd x * dirWickShiftUnit m x)) +
          3 * (dirPosHalfInd x * (dirWickShiftUnit m x) ^ 2) := fun x => by
    unfold dirPosHalfInd; split_ifs
    · rw [mul_one, one_mul, one_mul, wickPoly_four, wickPoly_two]
      have hv : (dirVar m K x) ^ 2 ≤ 16 * (gffVar (2 * m) K) ^ 2 := by
        have hsq := pow_le_pow_left₀ (dirVar_nonneg hm K x) (dirVar_le_four_gffVar m hm K x) 2; linarith
      have hshift : (phiDir K ω x) ^ 4 - 6 * dirVar m K x * (phiDir K ω x) ^ 2 + 3 * (dirVar m K x) ^ 2 -
          6 * (((phiDir K ω x) ^ 2 - dirVar m K x) * dirWickShiftUnit m x) + 3 * (dirWickShiftUnit m x) ^ 2 =
          ((phiDir K ω x) ^ 2 - 3 * (dirVar m K x + dirWickShiftUnit m x)) ^ 2 -
            6 * (dirVar m K x + dirWickShiftUnit m x) ^ 2 := by ring
      rw [hshift]; nlinarith [sq_nonneg ((phiDir K ω x) ^ 2 - 3 * (dirVar m K x + dirWickShiftUnit m x)),
        sq_nonneg (dirVar m K x - dirWickShiftUnit m x)]
    · simp only [mul_zero, zero_mul, sub_zero, add_zero]
      nlinarith [sq_nonneg (gffVar (2 * m) K), sq_nonneg (dirWickShiftUnit m x)]
  have hconst_int : IntegrableOn (fun _ : ℝ × ℝ => 16 * (gffVar (2 * m) K) ^ 2) unitSquare volume :=
    integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have hlb_int : IntegrableOn (fun x => -12 * (16 * (gffVar (2 * m) K) ^ 2 + (dirWickShiftUnit m x) ^ 2)) unitSquare volume :=
    (hconst_int.add hδ.2.2).const_mul (-12)
  have hI_ge : -12 * (16 * (gffVar (2 * m) K) ^ 2 + ∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2) ≤ dirHDActionPosCutoff m K ω := by
    rw [hrew]
    calc _ = ∫ x in unitSquare, -12 * (16 * (gffVar (2 * m) K) ^ 2 + (dirWickShiftUnit m x) ^ 2) := by
          rw [integral_const_mul, integral_add hconst_int hδ.2.2]; simp [Measure.real_def]
      _ ≤ _ := setIntegral_mono_on hlb_int (hi42.add hi3) measurableSet_unitSquare fun x _ => hpt_lb x
  have hlog_nn : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])
  have hlog_ge1 : (1 : ℝ) ≤ (1 + Real.log ((K : ℝ) + 1)) ^ 2 := by nlinarith
  have hv_le : gffVar (2 * m) K ≤ (((2 * m) ^ 2)⁻¹ + 2 / Real.pi ^ 2) * (1 + Real.log ((K : ℝ) + 1)) := by
    nlinarith [gffVar_le_log (2 * m) h2m K, inv_nonneg.mpr (sq_nonneg (2 * m)), div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg Real.pi)]
  have hv2 : (gffVar (2 * m) K) ^ 2 ≤ (((2 * m) ^ 2)⁻¹ + 2 / Real.pi ^ 2) ^ 2 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (gffVar_pos h2m K).le hv_le 2; rwa [mul_pow] at hsq
  have hδ_nn : 0 ≤ ∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  unfold dirHDLogConst; nlinarith

private lemma dirHDActionPosCutoff_diff_moment_le (m : ℝ) (hm : 0 < m) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {p : ℕ} (hp : 1 ≤ p) :
    Integrable (fun ω => (dirHDActionPosCutoff m K₂ ω - dirHDActionPosCutoff m K₁ ω) ^ (2 * p)) (gffMeasure (2 * m) (mul_pos zero_lt_two hm)) ∧
    ∫ ω, (dirHDActionPosCutoff m K₂ ω - dirHDActionPosCutoff m K₁ ω) ^ (2 * p) ∂gffMeasure (2 * m) (mul_pos zero_lt_two hm) ≤
      ((2 * p - 1 : ℝ) ^ 4 * (dirHDTailConst m * ((K₁ : ℝ) + 1)⁻¹)) ^ p := by
  have h2m : 0 < 2 * m := mul_pos zero_lt_two hm
  have hδ := dirWickShiftUnit_integrableOn_sq hm
  have hps := dirPosHalfShift_integrableOn_sq hm
  have hdiff_eq : (fun ω => dirHDActionPosCutoff m K₂ ω - dirHDActionPosCutoff m K₁ ω) =
      fun ω => (dirWick m K₂ 4 dirPosHalfInd ω - dirWick m K₁ 4 dirPosHalfInd ω) -
        6 * (dirWick m K₂ 2 (fun x => dirPosHalfInd x * dirWickShiftUnit m x) ω -
          dirWick m K₁ 2 (fun x => dirPosHalfInd x * dirWickShiftUnit m x) ω) :=
    funext fun ω => by unfold dirHDActionPosCutoff; ring
  have hdiff_mem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun ω => dirHDActionPosCutoff m K₂ ω - dirHDActionPosCutoff m K₁ ω) q (gffMeasure (2 * m) h2m) := fun q hq => by
    rw [hdiff_eq]
    exact ((memLp_dirWick m hm K₂ 4 integrableOn_dirPosHalfInd q hq).sub (memLp_dirWick m hm K₁ 4 integrableOn_dirPosHalfInd q hq)).sub
      (((memLp_dirWick m hm K₂ 2 hps.2.1 q hq).sub (memLp_dirWick m hm K₁ 2 hps.2.1 q hq)).const_mul 6)
  refine ⟨memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all hdiff_mem (2 * p) 1 (by simp)), ?_⟩
  have hpoly : IsModePoly (posBox2D K₂) 4 (fun ω => dirHDActionPosCutoff m K₂ ω - dirHDActionPosCutoff m K₁ ω) := by
    rw [hdiff_eq]
    have h4₂ := isModePoly_dirWick m K₂ 4 integrableOn_dirPosHalfInd
    have h4₁ := isModePoly_mono_set (posBox2D_mono hK) (isModePoly_dirWick m K₁ 4 integrableOn_dirPosHalfInd)
    have h2₂ : IsModePoly (posBox2D K₂) 4 (dirWick m K₂ 2 (fun x => dirPosHalfInd x * dirWickShiftUnit m x)) := by
      obtain ⟨I, c, hd, he⟩ := isModePoly_dirWick m K₂ 2 hps.2.1; exact ⟨I, c, fun α hα => (hd α hα).trans (by omega), he⟩
    have h2₁ : IsModePoly (posBox2D K₂) 4 (dirWick m K₁ 2 (fun x => dirPosHalfInd x * dirWickShiftUnit m x)) := by
      obtain ⟨I, c, hd, he⟩ := isModePoly_mono_set (posBox2D_mono hK) (isModePoly_dirWick m K₁ 2 hps.2.1)
      exact ⟨I, c, fun α hα => (hd α hα).trans (by omega), he⟩
    simpa [sub_eq_add_neg, neg_mul] using isModePoly_linear_comb 1 (-6)
      (isModePoly_linear_comb 1 (-1) h4₂ h4₁) (isModePoly_linear_comb 1 (-1) h2₂ h2₁)
  have hhc := gff_hypercontractivity_modePoly (2 * m) h2m (posBox2D K₂) 4 p hp hpoly
  have hI4_le : ∫ x in unitSquare, (dirPosHalfInd x) ^ 2 ≤ 1 := by
    calc _ ≤ ∫ _x in unitSquare, (1 : ℝ) := setIntegral_mono_on integrableOn_dirPosHalfInd_sq
            (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)) measurableSet_unitSquare
            fun x _ => by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_dirPosHalfInd_le_one x)
      _ = 1 := by simp [Measure.real_def]
  have hI2_le : ∫ x in unitSquare, (dirPosHalfInd x * dirWickShiftUnit m x) ^ 2 ≤ ∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2 :=
    setIntegral_mono_on hps.2.2 hδ.2.2 measurableSet_unitSquare fun x _ => by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_dirPosHalfInd_le_one x))
  have hL2_4 : ∫ ω, (dirWick m K₂ 4 dirPosHalfInd ω - dirWick m K₁ 4 dirPosHalfInd ω) ^ 2 ∂gffMeasure (2 * m) h2m ≤
      (4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 * ((K₁ : ℝ) + 1)⁻¹ :=
    (integral_dirWick_sub_sq_le m hm hK (by omega : 1 ≤ 4) measurable_dirPosHalfInd integrableOn_dirPosHalfInd integrableOn_dirPosHalfInd_sq).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg (by positivity) (wickConvConst_nonneg (2 * m) h2m 4)) hI4_le) (by positivity))
  have hL2_2 : ∫ ω, (dirWick m K₂ 2 (fun x => dirPosHalfInd x * dirWickShiftUnit m x) ω -
        dirWick m K₁ 2 (fun x => dirPosHalfInd x * dirWickShiftUnit m x) ω) ^ 2 ∂gffMeasure (2 * m) h2m ≤
      (4 : ℝ) ^ 2 * wickConvConst (2 * m) 2 * (∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2) * ((K₁ : ℝ) + 1)⁻¹ :=
    (integral_dirWick_sub_sq_le m hm hK (by omega : 1 ≤ 2) hps.1 hps.2.1 hps.2.2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI2_le (mul_nonneg (by positivity) (wickConvConst_nonneg (2 * m) h2m 2))) (by positivity))
  have hL2 : ∫ ω, (dirHDActionPosCutoff m K₂ ω - dirHDActionPosCutoff m K₁ ω) ^ 2 ∂gffMeasure (2 * m) h2m ≤
      dirHDTailConst m * ((K₁ : ℝ) + 1)⁻¹ := by
    have hi4 : Integrable (fun ω => (dirWick m K₂ 4 dirPosHalfInd ω - dirWick m K₁ 4 dirPosHalfInd ω) ^ 2) (gffMeasure (2 * m) h2m) :=
      ((memLp_dirWick m hm K₂ 4 integrableOn_dirPosHalfInd 2 (by simp)).sub
        (memLp_dirWick m hm K₁ 4 integrableOn_dirPosHalfInd 2 (by simp))).integrable_sq
    have hi2 : Integrable (fun ω => 36 * (dirWick m K₂ 2 (fun x => dirPosHalfInd x * dirWickShiftUnit m x) ω -
        dirWick m K₁ 2 (fun x => dirPosHalfInd x * dirWickShiftUnit m x) ω) ^ 2) (gffMeasure (2 * m) h2m) :=
      (((memLp_dirWick m hm K₂ 2 hps.2.1 2 (by simp)).sub (memLp_dirWick m hm K₁ 2 hps.2.1 2 (by simp))).integrable_sq).const_mul 36
    have hle1 : ∫ ω, (dirHDActionPosCutoff m K₂ ω - dirHDActionPosCutoff m K₁ ω) ^ 2 ∂gffMeasure (2 * m) h2m ≤
        2 * ((∫ ω, (dirWick m K₂ 4 dirPosHalfInd ω - dirWick m K₁ 4 dirPosHalfInd ω) ^ 2 ∂gffMeasure (2 * m) h2m) +
          36 * ∫ ω, (dirWick m K₂ 2 (fun x => dirPosHalfInd x * dirWickShiftUnit m x) ω -
            dirWick m K₁ 2 (fun x => dirPosHalfInd x * dirWickShiftUnit m x) ω) ^ 2 ∂gffMeasure (2 * m) h2m) := by
      rw [← integral_const_mul, ← integral_add hi4 hi2, ← integral_const_mul]
      exact integral_mono (hdiff_mem 2 (by simp)).integrable_sq ((hi4.add hi2).const_mul 2) fun ω => by
        rw [congrFun hdiff_eq ω]
        nlinarith [sq_nonneg ((dirWick m K₂ 4 dirPosHalfInd ω - dirWick m K₁ 4 dirPosHalfInd ω) +
          6 * (dirWick m K₂ 2 (fun x => dirPosHalfInd x * dirWickShiftUnit m x) ω -
            dirWick m K₁ 2 (fun x => dirPosHalfInd x * dirWickShiftUnit m x) ω))]
    have hmax := le_max_left (2 * ((4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 +
      36 * (4 : ℝ) ^ 2 * wickConvConst (2 * m) 2 * ∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2)) 1
    calc _ ≤ 2 * ((4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 +
          36 * (4 : ℝ) ^ 2 * wickConvConst (2 * m) 2 * ∫ x in unitSquare, (dirWickShiftUnit m x) ^ 2) * ((K₁ : ℝ) + 1)⁻¹ := by linarith
      _ ≤ dirHDTailConst m * ((K₁ : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_right hmax (by positivity)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h2p1_nn : (0 : ℝ) ≤ (2 * (p : ℝ) - 1) ^ 4 := pow_nonneg (by linarith) 4
  exact hhc.trans (pow_le_pow_left₀ (mul_nonneg h2p1_nn (integral_nonneg fun _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_left hL2 h2p1_nn) p)

/-- **Half-Action Nelson Exponential Integrability:**
`exp (-α * dirHDActionPosUnit m hm) ∈ L¹(gffMeasure (2 * m))` for every `m > 0` and `α ≥ 0`. -/
theorem integrable_exp_neg_dirHDActionPosUnit (m : ℝ) (hm : 0 < m) {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun ω => Real.exp (-α * dirHDActionPosUnit m hm ω)) (gffMeasure (2 * m) (mul_pos zero_lt_two hm)) ∧
      ∫ ω, Real.exp (-α * dirHDActionPosUnit m hm ω) ∂gffMeasure (2 * m) (mul_pos zero_lt_two hm) ≤ dirHDExpBound m α := by
  have h2m : 0 < 2 * m := mul_pos zero_lt_two hm
  let μ := gffMeasure (2 * m) h2m
  have hps := dirPosHalfShift_integrableOn_sq hm
  have hunif : ∀ K : ℕ, Integrable (fun ω => Real.exp (-α * dirHDActionPosCutoff m K ω)) μ ∧
      ∫ ω, Real.exp (-α * dirHDActionPosCutoff m K ω) ∂μ ≤ dirHDExpBound m α := fun K => by
    refine nelson_exp_integrable_abstract (2 * m) h2m (dirHDLogConst_pos hm) (le_max_right _ _)
      (measurable_dirHDActionPosCutoff m hm K) (fun N => ?_) hα
    by_cases hNK : N ≤ K
    · exact ⟨dirHDActionPosCutoff m N, dirHDActionPosCutoff_ge_log m hm N, fun p hp => dirHDActionPosCutoff_diff_moment_le m hm hNK hp⟩
    · refine ⟨dirHDActionPosCutoff m K, fun ω => ?_, fun p hp => ?_⟩
      · have hlog_mono : 1 + Real.log ((K : ℝ) + 1) ≤ 1 + Real.log ((N : ℝ) + 1) := by
          linarith [Real.log_le_log (by positivity) (by exact_mod_cast (by omega : K + 1 ≤ N + 1) : (K : ℝ) + 1 ≤ (N : ℝ) + 1)]
        have hsq := pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K] : (1 : ℝ) ≤ (K : ℝ) + 1)]) hlog_mono 2
        exact (by nlinarith [dirHDLogConst_pos hm] : -(dirHDLogConst m * (1 + Real.log ((N : ℝ) + 1)) ^ 2) ≤
          -(dirHDLogConst m * (1 + Real.log ((K : ℝ) + 1)) ^ 2)).trans (dirHDActionPosCutoff_ge_log m hm K ω)
      · rw [show (fun ω => (dirHDActionPosCutoff m K ω - dirHDActionPosCutoff m K ω) ^ (2 * p)) = fun _ => 0 from
            funext fun _ => by rw [sub_self, zero_pow (by omega)], integral_zero]
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        exact ⟨integrable_zero _ _ _, pow_nonneg (mul_nonneg (pow_nonneg (by linarith) 4)
          (mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (by positivity))) p⟩
  obtain ⟨ns₁, hns₁_m, hns₁_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) (tendsto_dirWickLp m hm (by omega : 1 ≤ 4) measurable_dirPosHalfInd integrableOn_dirPosHalfInd integrableOn_dirPosHalfInd_sq)).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂_m, hns₂_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) ((tendsto_dirWickLp m hm (by omega : 1 ≤ 2) hps.1 hps.2.1 hps.2.2).comp hns₁_m.tendsto_atTop)).exists_seq_tendsto_ae
  let φ := ns₁ ∘ ns₂
  have hae_lim : ∀ᵐ ω ∂μ, Tendsto (fun r => dirHDActionPosCutoff m (φ r) ω) atTop (𝓝 (dirHDActionPosUnit m hm ω)) := by
    filter_upwards [hns₁_ae, hns₂_ae,
      dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 4) measurable_dirPosHalfInd integrableOn_dirPosHalfInd integrableOn_dirPosHalfInd_sq,
      dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 2) hps.1 hps.2.1 hps.2.2,
      ae_all_iff.mpr fun r => MemLp.coeFn_toLp (memLp_dirWick m hm (φ r) 4 integrableOn_dirPosHalfInd 2 (by simp)),
      ae_all_iff.mpr fun r => MemLp.coeFn_toLp (memLp_dirWick m hm (φ r) 2 hps.2.1 2 (by simp))] with ω h1 h2 hr4 hr2 h4a h2a
    have h4' : Tendsto (fun r => dirWick m (φ r) 4 dirPosHalfInd ω) atTop
        (𝓝 (dirWickLimitRep m hm (by omega : 1 ≤ 4) measurable_dirPosHalfInd integrableOn_dirPosHalfInd integrableOn_dirPosHalfInd_sq ω)) := by
      rw [hr4]; exact (h1.comp hns₂_m.tendsto_atTop).congr fun r => h4a r
    have h2' : Tendsto (fun r => dirWick m (φ r) 2 (fun x => dirPosHalfInd x * dirWickShiftUnit m x) ω) atTop
        (𝓝 (dirWickLimitRep m hm (by omega : 1 ≤ 2) hps.1 hps.2.1 hps.2.2 ω)) := by
      rw [hr2]; exact h2.congr fun r => h2a r
    exact (h4'.sub (h2'.const_mul 6)).add tendsto_const_nhds
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (-α * dirHDActionPosUnit m hm ω)) ∂μ ≤ ENNReal.ofReal (dirHDExpBound m α) := by
    have hlim_e : (fun ω => ENNReal.ofReal (Real.exp (-α * dirHDActionPosUnit m hm ω))) =ᵐ[μ]
        fun ω => liminf (fun r => ENNReal.ofReal (Real.exp (-α * dirHDActionPosCutoff m (φ r) ω))) atTop :=
      hae_lim.mono fun ω hω =>
        (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.tendsto.comp hω).liminf_eq).symm
    rw [lintegral_congr_ae hlim_e]
    refine (lintegral_liminf_le' fun r => (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionPosCutoff m hm (φ r))))).aemeasurable).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun r => by
        change ∫⁻ ω, ENNReal.ofReal (Real.exp (-α * dirHDActionPosCutoff m (φ r) ω)) ∂μ ≤ _
        rw [← ofReal_integral_eq_lintegral_ofReal (hunif (φ r)).1 (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (hunif (φ r)).2))
  have hint : Integrable (fun ω => Real.exp (-α * dirHDActionPosUnit m hm ω)) μ := by
    refine ⟨(Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionPosUnit m hm))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (∫⁻ ω, ‖Real.exp (-α * dirHDActionPosUnit m hm ω)‖ₑ ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-α * dirHDActionPosUnit m hm ω)) ∂μ from
      lintegral_congr fun _ => Real.enorm_eq_ofReal (Real.exp_pos _).le]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (dirHDExpBound_pos m α).le).mp hlint

theorem exp_neg_dirHDActionPosUnit_inDirPosTimeL2Closure (m : ℝ) (hm : 0 < m) {α : ℝ} (hα : 0 ≤ α) :
    InDirPosTimeL2Closure m hm (fun ω => Real.exp (-α * dirHDActionPosUnit m hm ω)) := by
  have hmem_exp : MemLp (fun ω => Real.exp (-α * dirHDActionPosUnit m hm ω)) 2 (gffMeasure (2 * m) (mul_pos zero_lt_two hm)) := by
    have hm_exp : Measurable (fun ω => Real.exp (-α * dirHDActionPosUnit m hm ω)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionPosUnit m hm))
    refine (memLp_two_iff_integrable_sq hm_exp.aestronglyMeasurable).mpr ?_
    exact (integrable_exp_neg_dirHDActionPosUnit m hm (by linarith : 0 ≤ 2 * α)).1.congr
      (Eventually.of_forall fun ω => by dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have htrunc_in : ∀ R : ℕ, InDirPosTimeL2Closure m hm (fun ω => Real.exp (-α * max (dirHDActionPosUnit m hm ω) (-(R : ℝ)))) := fun R => by
    refine inDirPosTimeL2Closure_comp_lipschitz_bdd m hm (dirHDActionPosUnit_inDirPosTimeL2Closure m hm)
      (ψ := fun t => Real.exp (-α * max t (-(R : ℝ)))) (L := α * Real.exp (α * (R : ℝ)))
      (M := Real.exp (α * (R : ℝ))) (by positivity) (fun x y => ?_) (fun x => ?_)
    · have hexp_lip : ∀ a b : ℝ, a ≤ α * (R : ℝ) → b ≤ α * (R : ℝ) →
          |Real.exp a - Real.exp b| ≤ Real.exp (α * (R : ℝ)) * |a - b| := by
        have hone : ∀ u v : ℝ, u ≤ v → v ≤ α * (R : ℝ) → Real.exp v - Real.exp u ≤ Real.exp (α * (R : ℝ)) * (v - u) := fun u v huv hv => by
          rw [show Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) by rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
          exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u - v)]) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv) (by linarith))
        intro a b ha hb; rcases le_total a b with hab | hba
        · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]; exact hone a b hab hb
        · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)), abs_of_nonneg (sub_nonneg.mpr hba)]; exact hone b a hba ha
      refine (hexp_lip _ _ (by nlinarith [le_max_right x (-(R : ℝ))]) (by nlinarith [le_max_right y (-(R : ℝ))])).trans ?_
      rw [show -α * max x (-(R : ℝ)) - (-α * max y (-(R : ℝ))) = (-α) * (max x (-(R : ℝ)) - max y (-(R : ℝ))) by ring,
        abs_mul, abs_neg, abs_of_nonneg hα]
      have hmax_le : ∀ u v : ℝ, max u (-(R : ℝ)) - max v (-(R : ℝ)) ≤ |u - v| := fun u v =>
        sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left v (-(R : ℝ)), le_abs_self (u - v)])
          (by linarith [le_max_right v (-(R : ℝ)), abs_nonneg (u - v)]))
      have hmax_lip : |max x (-(R : ℝ)) - max y (-(R : ℝ))| ≤ |x - y| :=
        abs_le.mpr ⟨by linarith [hmax_le y x, abs_sub_comm y x], hmax_le x y⟩
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax_lip hα) (Real.exp_pos (α * (R : ℝ))).le]
    · rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by nlinarith [le_max_right x (-(R : ℝ))])
  refine inDirPosTimeL2Closure_of_approx m hm hmem_exp fun ε hε => ?_
  have hdom : Tendsto (fun R : ℕ => ∫ ω, (Real.exp (-α * dirHDActionPosUnit m hm ω) -
      Real.exp (-α * max (dirHDActionPosUnit m hm ω) (-(R : ℝ)))) ^ 2 ∂gffMeasure (2 * m) (mul_pos zero_lt_two hm)) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (fun ω => (Real.exp (-α * dirHDActionPosUnit m hm ω)) ^ 2)
      (fun R => ((hmem_exp.aestronglyMeasurable.sub (htrunc_in R).1.aestronglyMeasurable).pow 2))
      hmem_exp.integrable_sq (fun R => Eventually.of_forall fun ω => by
        dsimp only [Pi.pow_apply, Pi.sub_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle : Real.exp (-α * max (dirHDActionPosUnit m hm ω) (-(R : ℝ))) ≤ Real.exp (-α * dirHDActionPosUnit m hm ω) :=
          Real.exp_le_exp.mpr (by nlinarith [le_max_left (dirHDActionPosUnit m hm ω) (-(R : ℝ))])
        nlinarith [Real.exp_pos (-α * dirHDActionPosUnit m hm ω), Real.exp_pos (-α * max (dirHDActionPosUnit m hm ω) (-(R : ℝ)))])
      (Eventually.of_forall fun ω => by
        obtain ⟨R₀, hR₀⟩ := exists_nat_gt (-dirHDActionPosUnit m hm ω)
        refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
        filter_upwards [eventually_ge_atTop R₀] with R hR
        have hRle : -(R : ℝ) ≤ dirHDActionPosUnit m hm ω := by
          have : (R₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
          linarith
        dsimp only [Pi.pow_apply, Pi.sub_apply]; rw [max_eq_left hRle, sub_self, zero_pow (by norm_num)])
    simpa only [Pi.pow_apply, Pi.sub_apply, integral_zero] using hlim
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hdom (ε ^ 2) (sq_pos_of_pos hε)
  have hlt := hR R le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
  exact ⟨_, htrunc_in R, hlt⟩

end

end SymmetryPhysics.QFT2D.Phi42D
