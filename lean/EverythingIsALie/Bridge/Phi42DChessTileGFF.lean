/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DHeatKernelWick

/-!
# Periodic-Translate Chessboard Tile Measures and Volume-Uniform Free-GFF Product Bounds

Combines the heat-kernel `L²` approximation and Fatou passage (`Phi42DHeatKernelWick`), the
`L`-independent Green's-function integral bounds (`Phi42DHeatKernelIntegrals`), and the finite-mode
Hafnian row-sum bound (`Phi42DWickContraction`) to prove the volume-uniform (`k`-independent)
area-extensive free-GFF product bound `gff_prod_chessTile_wick_le` for reflected chessboard tiles
`chessTile k u i j` (`d₀ ∈ {1, 2, 3}`, `p ≥ 1`).
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Periodic Translation and Reflected Chessboard Tile Helpers -/

theorem measurePreserving_fractAdd (a : ℝ × ℝ) :
    MeasurePreserving (fun x : ℝ × ℝ => fractPt (x.1 + a.1, x.2 + a.2))
      (volume.restrict unitSquare) (volume.restrict unitSquare) := by
  have hm : Measurable (fun x : ℝ × ℝ => fractPt (x.1 + a.1, x.2 + a.2)) :=
    measurable_fractPt.comp ((measurable_fst.add measurable_const).prodMk (measurable_snd.add measurable_const))
  refine ⟨hm, ?_⟩; ext s hs; rw [Measure.map_apply hm hs]
  have heq := integral_unitSquare_fractAdd a ((integrableOn_const (C := (1 : ℝ)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).indicator hs)
  rw [show (fun x : ℝ × ℝ => s.indicator (fun _ => (1 : ℝ)) (fractPt (x.1 + a.1, x.2 + a.2))) =
      ((fun x : ℝ × ℝ => fractPt (x.1 + a.1, x.2 + a.2)) ⁻¹' s).indicator (fun _ => (1 : ℝ)) from
    funext fun x => by by_cases hx : fractPt (x.1 + a.1, x.2 + a.2) ∈ s <;> simp [hx],
    integral_indicator (hm hs), integral_indicator hs, setIntegral_const, setIntegral_const, Measure.real_def, Measure.real_def,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at heq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq

theorem unitGreenHeat_fractAdd (mL δ : ℝ) (x y a : ℝ × ℝ) :
    unitGreenHeat mL δ (fractPt (x.1 + a.1, x.2 + a.2)) (fractPt (y.1 + a.1, y.2 + a.2)) = unitGreenHeat mL δ x y := by
  unfold unitGreenHeat fractPt; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [show Int.fract (x.1 + a.1) - Int.fract (y.1 + a.1) = (x.1 - y.1) + ((⌊y.1 + a.1⌋ - ⌊x.1 + a.1⌋ : ℤ) : ℝ) by rw [Int.fract, Int.fract]; push_cast; ring,
    show Int.fract (x.2 + a.2) - Int.fract (y.2 + a.2) = (x.2 - y.2) + ((⌊y.2 + a.2⌋ - ⌊x.2 + a.2⌋ : ℤ) : ℝ) by rw [Int.fract, Int.fract]; push_cast; ring,
    heatKernel1D_periodic, heatKernel1D_periodic]

private lemma fract_sub_cell_1d {L : ℕ} (hL : 1 ≤ L) (a : Fin L) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (¬ ((a.1 : ℝ) / (L : ℝ) ≤ t ∧ t < ((a.1 : ℝ) + 1) / (L : ℝ)) → (3 / 4 : ℝ) / (L : ℝ) < Int.fract (t - (a.1 : ℝ) / (L : ℝ))) ∧
    ((a.1 : ℝ) / (L : ℝ) ≤ t ∧ t < ((a.1 : ℝ) + 1) / (L : ℝ) → Int.fract (t - (a.1 : ℝ) / (L : ℝ)) = t - (a.1 : ℝ) / (L : ℝ)) := by
  have hLp : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL; have haL : (a.1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast a.isLt
  have h34 : (3 / 4 : ℝ) / (L : ℝ) < 1 / (L : ℝ) := div_lt_div_of_pos_right (by norm_num) hLp
  refine ⟨fun hnot => ?_, fun ⟨hlo, hhi⟩ => Int.fract_eq_self.mpr ⟨by linarith, by
    have : (1 : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hLp).mpr (by exact_mod_cast hL)
    have : ((a.1 : ℝ) + 1) / (L : ℝ) - (a.1 : ℝ) / (L : ℝ) = 1 / (L : ℝ) := by ring
    linarith⟩⟩
  rw [not_and_or, not_le, not_lt] at hnot; rcases hnot with hlt | hge
  · rw [show t - (a.1 : ℝ) / (L : ℝ) = (t - (a.1 : ℝ) / (L : ℝ) + 1) + ((-1 : ℤ) : ℝ) by push_cast; ring,
      Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith [(div_le_one hLp).mpr (by linarith : (a.1 : ℝ) ≤ L)], by linarith⟩]
    have : (1 : ℝ) / (L : ℝ) ≤ 1 - (a.1 : ℝ) / (L : ℝ) := by
      rw [show 1 - (a.1 : ℝ) / (L : ℝ) = ((L : ℝ) - (a.1 : ℝ)) / (L : ℝ) by field_simp [hLp.ne']]; exact div_le_div_of_nonneg_right (by linarith) hLp.le
    linarith
  · rw [Int.fract_eq_self.mpr ⟨by linarith [div_le_div_of_nonneg_right (by linarith : (a.1 : ℝ) ≤ (a.1 : ℝ) + 1) hLp.le],
      by linarith [div_nonneg (Nat.cast_nonneg a.1) hLp.le]⟩]
    rw [show ((a.1 : ℝ) + 1) / (L : ℝ) = (a.1 : ℝ) / (L : ℝ) + 1 / (L : ℝ) by ring] at hge; linarith

theorem chessTile_eq_fractSub (k : ℕ) {u : ℝ × ℝ → ℝ}
    (hu_supp : ∀ x, x ∉ innerCell (2 ^ k) (⟨0, Nat.one_le_two_pow⟩, ⟨0, Nat.one_le_two_pow⟩) → u x = 0)
    (hsym1 : ∀ x : ℝ × ℝ, 0 ≤ x.1 → x.1 ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ → 0 ≤ x.2 → x.2 ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ →
      u (((2 ^ k : ℕ) : ℝ)⁻¹ - x.1, x.2) = u x)
    (hsym2 : ∀ x : ℝ × ℝ, 0 ≤ x.1 → x.1 ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ → 0 ≤ x.2 → x.2 ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ →
      u (x.1, ((2 ^ k : ℕ) : ℝ)⁻¹ - x.2) = u x)
    (i j : Fin (2 ^ k)) {y : ℝ × ℝ} (hy : y ∈ unitSquare) (hy1 : y.1 < 1) (hy2 : y.2 < 1) :
    chessTile k u i j y = u (fractPt (y.1 - (i.1 : ℝ) / ((2 ^ k : ℕ) : ℝ), y.2 - (j.1 : ℝ) / ((2 ^ k : ℕ) : ℝ))) := by
  have hLp : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have h1 := fract_sub_cell_1d (L := 2 ^ k) Nat.one_le_two_pow i hy.1.1 hy1
  have h2 := fract_sub_cell_1d (L := 2 ^ k) Nat.one_le_two_pow j hy.2.1 hy2
  have h34 : (3 / 4 : ℝ) / ((2 ^ k : ℕ) : ℝ) < 1 / ((2 ^ k : ℕ) : ℝ) := div_lt_div_of_pos_right (by norm_num) hLp
  rw [chessTile_eq_translate_of_symm k hsym1 hsym2 i j y]
  by_cases hin : ((i.1 : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ y.1 ∧ y.1 < ((i.1 : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ)) ∧
      ((j.1 : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ y.2 ∧ y.2 < ((j.1 : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ))
  · rw [if_pos ⟨hin.1.1, hin.1.2.le, hin.2.1, hin.2.2.le⟩, fractPt, h1.2 hin.1, h2.2 hin.2]
  · have hR0 : u (fractPt (y.1 - (i.1 : ℝ) / ((2 ^ k : ℕ) : ℝ), y.2 - (j.1 : ℝ) / ((2 ^ k : ℕ) : ℝ))) = 0 :=
      hu_supp _ fun hm => by
        simp only [innerCell, Nat.cast_zero, zero_add, Set.mem_prod, Set.mem_Icc, fractPt] at hm
        rw [not_and_or] at hin; rcases hin with hn1 | hn2 <;> [linarith [h1.1 hn1, hm.1.2]; linarith [h2.1 hn2, hm.2.2]]
    rw [hR0]; split_ifs with hc
    · refine hu_supp _ fun hm => ?_
      simp only [innerCell, Nat.cast_zero, zero_add, Set.mem_prod, Set.mem_Icc] at hm
      rw [not_and_or] at hin; rcases hin with hn1 | hn2
      · have heq : y.1 = ((i.1 : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) := le_antisymm hc.2.1 (by by_contra h; exact hn1 ⟨hc.1, lt_of_not_ge h⟩)
        have : y.1 - (i.1 : ℝ) / ((2 ^ k : ℕ) : ℝ) = 1 / ((2 ^ k : ℕ) : ℝ) := by rw [heq]; ring
        linarith [hm.1.2]
      · have heq : y.2 = ((j.1 : ℝ) + 1) / ((2 ^ k : ℕ) : ℝ) := le_antisymm hc.2.2.2 (by by_contra h; exact hn2 ⟨hc.2.2.1, lt_of_not_ge h⟩)
        have : y.2 - (j.1 : ℝ) / ((2 ^ k : ℕ) : ℝ) = 1 / ((2 ^ k : ℕ) : ℝ) := by rw [heq]; ring
        linarith [hm.2.2]
    · rfl

theorem ae_openUnitSquare :
    ∀ᵐ y : ℝ × ℝ ∂(volume.restrict unitSquare), y.1 < 1 ∧ y.2 < 1 := by
  have hz1 : volume {y : ℝ × ℝ | y.1 = 1} = 0 := by
    rw [show {y : ℝ × ℝ | y.1 = 1} = {(1 : ℝ)} ×ˢ Set.univ by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hz2 : volume {y : ℝ × ℝ | y.2 = 1} = 0 := by
    rw [show {y : ℝ × ℝ | y.2 = 1} = Set.univ ×ˢ {(1 : ℝ)} by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  filter_upwards [ae_restrict_mem measurableSet_unitSquare,
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz1 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 1),
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz2 : ∀ᵐ y : ℝ × ℝ, y.2 ≠ 1)] with y hy h1 h2
  exact ⟨lt_of_le_of_ne hy.1.2 h1, lt_of_le_of_ne hy.2.2 h2⟩

private lemma ae_physTorusDist_one_pos :
    ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂((volume.restrict unitSquare).prod (volume.restrict unitSquare)),
      0 < physTorusDist 1 p.1 p.2 := by
  have hdiag : ∀ c : ℝ, ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ), p.1.1 - p.2.1 ≠ c := fun c => by
    rw [ae_iff]; simp only [not_not]; rw [Measure.volume_eq_prod]
    have hms : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 - p.2.1 = c} :=
      measurableSet_eq_fun ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)) measurable_const
    rw [Measure.prod_apply hms]
    have hz : ∀ x : ℝ × ℝ, volume {a : ℝ × ℝ | x.1 - a.1 = c} = 0 := fun x => by
      rw [show {a : ℝ × ℝ | x.1 - a.1 = c} = {x.1 - c} ×ˢ Set.univ by ext ⟨y₁, y₂⟩; simp; constructor <;> intro h <;> linarith,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    simp_rw [show ∀ x : ℝ × ℝ, Prod.mk x ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 - p.2.1 = c} = {a : ℝ × ℝ | x.1 - a.1 = c} from fun _ => rfl, hz]; simp
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  filter_upwards [ae_restrict_mem (measurableSet_unitSquare.prod measurableSet_unitSquare),
    ae_restrict_of_ae (hdiag 0), ae_restrict_of_ae (hdiag 1), ae_restrict_of_ae (hdiag (-1))] with p hp h0 h1 hm1
  have hu_bd : |p.1.1 - p.2.1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.1.1, hp.2.1.2], by linarith [hp.1.1.2, hp.2.1.1]⟩
  have hround : round (p.1.1 - p.2.1) = 0 ∨ round (p.1.1 - p.2.1) = 1 ∨ round (p.1.1 - p.2.1) = -1 := by
    have h2' := abs_add_le (p.1.1 - p.2.1) (-((p.1.1 - p.2.1) - (round (p.1.1 - p.2.1) : ℝ)))
    rw [abs_neg, show p.1.1 - p.2.1 + -((p.1.1 - p.2.1) - (round (p.1.1 - p.2.1) : ℝ)) = (round (p.1.1 - p.2.1) : ℝ) by ring] at h2'
    have hi : |round (p.1.1 - p.2.1)| < 2 := by
      by_contra hc; push Not at hc
      linarith [abs_sub_round (p.1.1 - p.2.1), show (2 : ℝ) ≤ |(round (p.1.1 - p.2.1) : ℝ)| by exact_mod_cast hc]
    rcases abs_lt.mp hi with ⟨ha, hb⟩; omega
  have htd : 0 < torusDist1D (p.1.1 - p.2.1) := by
    unfold torusDist1D; rcases hround with hr | hr | hr <;> rw [hr]
    · simpa using abs_pos.mpr h0
    · simp only [Int.cast_one]; exact abs_pos.mpr (sub_ne_zero.mpr h1)
    · simp only [Int.cast_neg, Int.cast_one]; exact abs_pos.mpr (sub_ne_zero.mpr hm1)
  unfold physTorusDist; rw [Nat.cast_one, one_mul]
  exact Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos htd, sq_nonneg (torusDist1D (p.1.2 - p.2.2))])

private def finSubMod {L : ℕ} (a b : Fin L) : Fin L := if h : a.1 ≤ b.1 then ⟨b.1 - a.1, by omega⟩ else ⟨b.1 + L - a.1, by omega⟩
private def finAddMod {L : ℕ} (a j : Fin L) : Fin L := if h : a.1 + j.1 < L then ⟨a.1 + j.1, h⟩ else ⟨a.1 + j.1 - L, by omega⟩
private lemma finSubMod_finAddMod {L : ℕ} (a j : Fin L) : finSubMod a (finAddMod a j) = j := by
  have ha := a.isLt; have hj := j.isLt; ext; by_cases h1 : a.1 + j.1 < L
  · simp [finAddMod, h1, finSubMod]
  · have h2 : ¬ a.1 ≤ a.1 + j.1 - L := by omega
    simp [finAddMod, h1, finSubMod, h2]; omega
private lemma finSubMod_eq_zero_iff {L : ℕ} (hL : 1 ≤ L) (a b : Fin L) : finSubMod a b = ⟨0, hL⟩ ↔ a = b := by
  have ha := a.isLt; have hb := b.isLt; constructor
  · intro h; ext; have hv := congrArg Fin.val h; unfold finSubMod at hv; split_ifs at hv <;> dsimp only at hv <;> omega
  · rintro rfl; ext; simp [finSubMod]
private lemma finSubMod_inj {L : ℕ} (a : Fin L) : Function.Injective (finSubMod a) := fun b₁ b₂ h => by
  have ha := a.isLt; have h1 := b₁.isLt; have h2 := b₂.isLt; ext; have hv := congrArg Fin.val h; unfold finSubMod at hv; split_ifs at hv <;> dsimp only at hv <;> omega

private lemma prod_withDensity_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [IsFiniteMeasure (μ.withDensity f)] [IsFiniteMeasure (μ.withDensity g)] :
    (μ.withDensity f).prod (μ.withDensity g) = (μ.prod μ).withDensity (fun p => f p.1 * g p.2) := by
  refine Measure.ext_prod fun hs ht => ?_
  rw [Measure.prod_prod, withDensity_apply _ (hs.prod ht), withDensity_apply _ hs, withDensity_apply _ ht,
    ← Measure.prod_restrict,
    lintegral_prod _ (show AEMeasurable (fun p : α × α => f p.1 * g p.2) _ from (hf.comp measurable_fst |>.mul (hg.comp measurable_snd)).aemeasurable)]
  simp_rw [lintegral_const_mul _ hg, lintegral_mul_const _ hf]

private lemma tileMeasure_shift_mp (k : ℕ) {u : ℝ × ℝ → ℝ} (hu_m : Measurable u)
    (hu_supp : ∀ x, x ∉ innerCell (2 ^ k) (⟨0, Nat.one_le_two_pow⟩, ⟨0, Nat.one_le_two_pow⟩) → u x = 0)
    (hsym1 : ∀ x : ℝ × ℝ, 0 ≤ x.1 → x.1 ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ → 0 ≤ x.2 → x.2 ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ →
      u (((2 ^ k : ℕ) : ℝ)⁻¹ - x.1, x.2) = u x)
    (hsym2 : ∀ x : ℝ × ℝ, 0 ≤ x.1 → x.1 ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ → 0 ≤ x.2 → x.2 ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ →
      u (x.1, ((2 ^ k : ℕ) : ℝ)⁻¹ - x.2) = u x)
    (c : Fin (2 ^ k) × Fin (2 ^ k)) :
    let L : ℕ := 2 ^ k
    let cL : ℝ := (L : ℝ) ^ 2
    MeasurePreserving (fun x : ℝ × ℝ => fractPt (x.1 + (c.1.1 : ℝ) / (L : ℝ), x.2 + (c.2.1 : ℝ) / (L : ℝ)))
      ((volume.restrict unitSquare).withDensity (fun y => ENNReal.ofReal (cL * u y)))
      ((volume.restrict unitSquare).withDensity (fun y => ENNReal.ofReal (cL * chessTile k u c.1 c.2 y))) := by
  intro L cL
  let shift : ℝ × ℝ → ℝ × ℝ := fun x => fractPt (x.1 + (c.1.1 : ℝ) / (L : ℝ), x.2 + (c.2.1 : ℝ) / (L : ℝ))
  have hmp_vol := measurePreserving_fractAdd ((c.1.1 : ℝ) / (L : ℝ), (c.2.1 : ℝ) / (L : ℝ))
  have hmp_neg := measurePreserving_fractAdd (-(c.1.1 : ℝ) / (L : ℝ), -(c.2.1 : ℝ) / (L : ℝ))
  refine ⟨hmp_vol.measurable, ?_⟩
  ext s hs; rw [Measure.map_apply hmp_vol.measurable hs,
    withDensity_apply _ (hmp_vol.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (hmp_vol.measurable hs), ← lintegral_indicator hs]
  let g : ℝ × ℝ → ℝ≥0∞ := (shift ⁻¹' s).indicator (fun x => ENNReal.ofReal (cL * u x))
  have hg_m : Measurable g := (ENNReal.measurable_ofReal.comp (hu_m.const_mul cL)).indicator (hmp_vol.measurable hs)
  change ∫⁻ x in unitSquare, g x = _; rw [(hmp_neg.lintegral_comp hg_m).symm]; refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_unitSquare, ae_openUnitSquare] with y hy hopen
  have hsh := chessTile_eq_fractSub k hu_supp hsym1 hsym2 c.1 c.2 hy hopen.1 hopen.2
  have hcomp : shift (fractPt (y.1 - (c.1.1 : ℝ) / (L : ℝ), y.2 - (c.2.1 : ℝ) / (L : ℝ))) = y := by
    dsimp only [shift, fractPt]; ext <;> dsimp only
    · rw [show Int.fract (y.1 - (c.1.1 : ℝ) / (L : ℝ)) + (c.1.1 : ℝ) / (L : ℝ) =
        y.1 + ((-⌊y.1 - (c.1.1 : ℝ) / (L : ℝ)⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hy.1.1, hopen.1⟩]
    · rw [show Int.fract (y.2 - (c.2.1 : ℝ) / (L : ℝ)) + (c.2.1 : ℝ) / (L : ℝ) =
        y.2 + ((-⌊y.2 - (c.2.1 : ℝ) / (L : ℝ)⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hy.2.1, hopen.2⟩]
  dsimp only [g]
  rw [show y.1 + -(c.1.1 : ℝ) / (L : ℝ) = y.1 - (c.1.1 : ℝ) / (L : ℝ) by ring,
    show y.2 + -(c.2.1 : ℝ) / (L : ℝ) = y.2 - (c.2.1 : ℝ) / (L : ℝ) by ring]
  by_cases hys : y ∈ s
  · rw [Set.indicator_of_mem (by rw [Set.mem_preimage, hcomp]; exact hys), Set.indicator_of_mem hys, hsh]
  · rw [Set.indicator_of_notMem (by rw [Set.mem_preimage, hcomp]; exact hys), Set.indicator_of_notMem hys]

private lemma cellDiff_shift_green_eq {L : ℕ} (hL : 1 ≤ L) (mL : ℝ)
    (c₁ c₂ : Fin L × Fin L) (x y : ℝ × ℝ) :
    unitGreenHeat mL 0 (fractPt (x.1 + (c₁.1.1 : ℝ) / (L : ℝ), x.2 + (c₁.2.1 : ℝ) / (L : ℝ)))
      (fractPt (y.1 + (c₂.1.1 : ℝ) / (L : ℝ), y.2 + (c₂.2.1 : ℝ) / (L : ℝ))) =
      unitGreenHeat mL 0 x (y.1 + ((finSubMod c₁.1 c₂.1).1 : ℝ) / (L : ℝ), y.2 + ((finSubMod c₁.2 c₂.2).1 : ℝ) / (L : ℝ)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have h1d : ∀ (a b : Fin L) (u₁ u₂ : ℝ), ∃ z : ℤ,
      Int.fract (u₁ + (a.1 : ℝ) / (L : ℝ)) - Int.fract (u₂ + (b.1 : ℝ) / (L : ℝ)) =
        (u₁ - (u₂ + ((finSubMod a b).1 : ℝ) / (L : ℝ))) + (z : ℝ) := fun a b u₁ u₂ => by
    unfold finSubMod; split_ifs with hab
    · exact ⟨⌊u₂ + (b.1 : ℝ) / (L : ℝ)⌋ - ⌊u₁ + (a.1 : ℝ) / (L : ℝ)⌋, by rw [Int.fract, Int.fract, Nat.cast_sub hab]; push_cast; ring⟩
    · have hle : a.1 ≤ b.1 + L := by have := a.isLt; omega
      exact ⟨⌊u₂ + (b.1 : ℝ) / (L : ℝ)⌋ - ⌊u₁ + (a.1 : ℝ) / (L : ℝ)⌋ + 1, by rw [Int.fract, Int.fract, Nat.cast_sub hle, Nat.cast_add]; push_cast; field_simp [hLpos.ne']; ring⟩
  obtain ⟨z₁, hz₁⟩ := h1d c₁.1 c₂.1 x.1 y.1; obtain ⟨z₂, hz₂⟩ := h1d c₁.2 c₂.2 x.2 y.2
  unfold unitGreenHeat fractPt
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [hz₁, hz₂, heatKernel1D_periodic, heatKernel1D_periodic]

private lemma sameCell_unitGreenHeat_int_le (k : ℕ) {m B ε : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {d₀ : ℕ} (hd1 : 1 ≤ d₀) (hd3 : d₀ ≤ 3) {u : ℝ × ℝ → ℝ} (hu_meas : Measurable u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_supp : ∀ x, x ∉ innerCell (2 ^ k) (⟨0, Nat.one_le_two_pow⟩, ⟨0, Nat.one_le_two_pow⟩) → u x = 0)
    (hu_int : ∫ x in unitSquare, ((2 ^ k : ℕ) : ℝ) ^ 2 * u x = 1)
    (hu_bd : ∀ x ∈ unitSquare, u x ≤ B / ε ^ 2) :
    let mL := torusMass (2 ^ k) m
    let ν0 : Measure (ℝ × ℝ) := (volume.restrict unitSquare).withDensity (fun y => ENNReal.ofReal (((2 ^ k : ℕ) : ℝ) ^ 2 * u y))
    Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (unitGreenHeat mL 0 p.1 p.2) ^ d₀) (ν0.prod ν0) ∧
    ∫ p : (ℝ × ℝ) × (ℝ × ℝ), (unitGreenHeat mL 0 p.1 p.2) ^ d₀ ∂(ν0.prod ν0) ≤
      (diagBumpConst m B * ε ^ (-(1 : ℝ) / 6)) ^ d₀ := by
  intro mL ν0
  let L : ℕ := 2 ^ k; have hL : 1 ≤ L := Nat.one_le_two_pow; have hmL : 0 < mL := torusMass_pos hL hm
  let cL : ℝ := (L : ℝ) ^ 2; let M_u : ℝ := B / ε ^ 2; have hMu : 0 ≤ M_u := div_nonneg hB (sq_nonneg ε)
  have hu_int_on : IntegrableOn (fun y => cL * u y) unitSquare volume :=
    (integrableOn_const (C := cL * M_u) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      (hu_meas.const_mul cL).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hu_nn y))]; exact mul_le_mul_of_nonneg_left (hu_bd y hy) (sq_nonneg _))
  have hdens_m : Measurable (fun y : ℝ × ℝ => ENNReal.ofReal (cL * u y)) := ENNReal.measurable_ofReal.comp (hu_meas.const_mul cL)
  have : IsProbabilityMeasure ν0 := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hu_int_on (Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (hu_nn y)), hu_int, ENNReal.ofReal_one]⟩
  have hG3 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (unitGreenHeat mL 0 p.1 p.2) ^ 3) (ν0.prod ν0) := by
    have hwd : ν0.prod ν0 = ((volume.restrict unitSquare).prod (volume.restrict unitSquare)).withDensity
        (fun p => ENNReal.ofReal ((cL * u p.1) * (cL * u p.2))) := by
      dsimp only [ν0]; rw [prod_withDensity_eq (volume.restrict unitSquare) hdens_m hdens_m]
      congr 1; ext p; exact (ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (hu_nn p.1))).symm
    have hd_m : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal ((cL * u p.1) * (cL * u p.2))) :=
      ENNReal.measurable_ofReal.comp (((hu_meas.const_mul cL).comp measurable_fst).mul ((hu_meas.const_mul cL).comp measurable_snd))
    rw [hwd, integrable_withDensity_iff hd_m (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine ((integrableOn_unitGreenHeat_cube hmL).const_mul ((cL * M_u) ^ 2)).mono'
      (((measurable_unitGreenHeat_zero mL).pow_const 3).mul hd_m.ennreal_toReal).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitSquare.prod measurableSet_unitSquare)] with p hp
    have hnn1 : 0 ≤ cL * u p.1 := mul_nonneg (sq_nonneg _) (hu_nn p.1)
    have hnn2 : 0 ≤ cL * u p.2 := mul_nonneg (sq_nonneg _) (hu_nn p.2)
    rw [ENNReal.toReal_ofReal (mul_nonneg hnn1 hnn2), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (pow_nonneg (unitGreenHeat_nonneg _ _ _ _) 3) (mul_nonneg hnn1 hnn2)), mul_comm, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (hu_bd p.1 hp.1) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (hu_bd p.2 hp.2) (sq_nonneg _)) hnn2 (mul_nonneg (sq_nonneg _) hMu))
      (pow_nonneg (unitGreenHeat_nonneg _ _ _ _) 3)
  have hGd : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (unitGreenHeat mL 0 p.1 p.2) ^ d₀) (ν0.prod ν0) :=
    (hG3.add (integrable_const (1 : ℝ))).mono' ((measurable_unitGreenHeat_zero mL).pow_const d₀).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (unitGreenHeat_nonneg _ _ _ _) d₀)]; dsimp
        have hg0 := unitGreenHeat_nonneg mL 0 p.1 p.2
        interval_cases d₀ <;> nlinarith [sq_nonneg (unitGreenHeat mL 0 p.1 p.2 - 1), mul_nonneg hg0 (sq_nonneg (unitGreenHeat mL 0 p.1 p.2 - 1))])
  refine ⟨hGd, ?_⟩
  have hν0_int : ∀ F : ℝ × ℝ → ℝ, ∫ y, F y ∂ν0 = ∫ y in unitSquare, (cL * u y) * F y := fun F => by
    dsimp only [ν0]; rw [integral_withDensity_eq_integral_toReal_smul hdens_m (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (hu_nn y)), smul_eq_mul])
  rw [integral_prod _ hGd]; simp_rw [hν0_int]
  rw [show ∫ x in unitSquare, (cL * u x) * ∫ y in unitSquare, (cL * u y) * (unitGreenHeat mL 0 x y) ^ d₀ =
      ∫ x in unitSquare, ∫ y in unitSquare, (cL * u x) * (cL * u y) * (unitGreenHeat mL 0 x y) ^ d₀ from
    setIntegral_congr_fun measurableSet_unitSquare fun x _ => by rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_unitSquare fun y _ => by ring]
  have hnnI : 0 ≤ ∫ x in unitSquare, ∫ y in unitSquare, (cL * u x) * (cL * u y) * (unitGreenHeat mL 0 x y) ^ d₀ :=
    setIntegral_nonneg measurableSet_unitSquare fun _ _ => setIntegral_nonneg measurableSet_unitSquare fun _ _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hu_nn _)) (mul_nonneg (sq_nonneg _) (hu_nn _))) (pow_nonneg (unitGreenHeat_nonneg _ _ _ _) d₀)
  change ∫ x in unitSquare, ∫ y in unitSquare, (cL * u x) * (cL * u y) * (unitGreenHeat ((L : ℝ) * m) 0 x y) ^ d₀ ≤ _
  interval_cases d₀
  · simpa only [pow_one] using unitGreenHeat_sameCell_L1_bump_le hL hm hB hε0 hε1 hu_meas hu_nn hu_supp hu_int hu_bd
  · have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hnnI _) (unitGreenHeat_sameCell_L2_bump_le hL hm hB hε0 hε1 hu_meas hu_nn hu_supp hu_int hu_bd) 2
    rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnnI, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
  · have hcb := pow_le_pow_left₀ (Real.rpow_nonneg hnnI _) (unitGreenHeat_sameCell_L3_bump_le hL hm hB hε0 hε1 hu_meas hu_nn hu_supp hu_int hu_bd) 3
    rwa [← Real.rpow_natCast _ 3, ← Real.rpow_mul hnnI, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one] at hcb

/-! ### 3. Volume-Uniform Free-GFF Cell-Product Bound for Reflected Bump Tiles -/

/-- **Volume-Uniform Free-GFF Cell-Product Bound for Reflected Bump Tiles (`d₀ ∈ {1, 2, 3}`, `p ≥ 1`):**
for every `k : ℕ`, `m > 0`, `B ≥ 0`, `ε ∈ (0, 1]`, and every nonnegative reflection-symmetric bump `u`
supported in `innerCell (2^k) (0, 0)` with `∫ (2^k)² u = 1` and `u ≤ B / ε²`,
`∫⁻ ∏_{i, j} ofReal (((2^k)² * W_{i, j})^{4p}) ∂ν_k ≤ ofReal (((d₀ * S) ^ (2 * p * d₀)) ^ ((2^k)²))`
with `S = 4 * p * (diagBumpConst m B + farCellSumConst m) * ε ^ (-1/6)` independent of `k`. -/
theorem gff_prod_chessTile_wick_le (k : ℕ) {m B ε : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {d₀ p : ℕ} (hd1 : 1 ≤ d₀) (hd3 : d₀ ≤ 3) (hp : 1 ≤ p)
    {u : ℝ × ℝ → ℝ} (hu_meas : Measurable u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_supp : ∀ x, x ∉ innerCell (2 ^ k) (⟨0, Nat.one_le_two_pow⟩, ⟨0, Nat.one_le_two_pow⟩) → u x = 0)
    (hu_int : ∫ x in unitSquare, ((2 ^ k : ℕ) : ℝ) ^ 2 * u x = 1)
    (hu_bd : ∀ x ∈ unitSquare, u x ≤ B / ε ^ 2)
    (hsym1 : ∀ x : ℝ × ℝ, 0 ≤ x.1 → x.1 ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ → 0 ≤ x.2 → x.2 ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ →
      u (((2 ^ k : ℕ) : ℝ)⁻¹ - x.1, x.2) = u x)
    (hsym2 : ∀ x : ℝ × ℝ, 0 ≤ x.1 → x.1 ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ → 0 ≤ x.2 → x.2 ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ →
      u (x.1, ((2 ^ k : ℕ) : ℝ)⁻¹ - x.2) = u x)
    (W : Fin (2 ^ k) → Fin (2 ^ k) → GFFSample → ℝ)
    (hW_meas : ∀ i j, Measurable (W i j))
    (hW_ae : ∀ i j, W i j =ᵐ[torusGFFMeasure (2 ^ k) Nat.one_le_two_pow m hm]
      (wickSmearedLimit (torusMass (2 ^ k) m) (torusMass_pos Nat.one_le_two_pow hm) hd1
        (measurable_chessTile k hu_meas i j) (div_nonneg hB (sq_nonneg ε))
        (fun y _ => abs_chessTile_le k (div_nonneg hB (sq_nonneg ε))
          (fun z hz => by rw [abs_of_nonneg (hu_nn z)]; exact hu_bd z hz) i j y) : GFFSample → ℝ)) :
    let S : ℝ := (4 * p : ℕ) * (diagBumpConst m B + farCellSumConst m) * ε ^ (-(1 : ℝ) / 6)
    ∫⁻ ω, ∏ i : Fin (2 ^ k), ∏ j : Fin (2 ^ k),
      ENNReal.ofReal ((((2 ^ k : ℕ) : ℝ) ^ 2 * W i j ω) ^ (4 * p))
      ∂torusGFFMeasure (2 ^ k) Nat.one_le_two_pow m hm ≤
      ENNReal.ofReal ((((d₀ : ℝ) * S) ^ (2 * p * d₀)) ^ ((2 ^ k) ^ 2)) := by
  intro S
  let L : ℕ := 2 ^ k; have hL : 1 ≤ L := Nat.one_le_two_pow; have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let mL : ℝ := torusMass L m; have hmL : 0 < mL := torusMass_pos hL hm
  let μ := torusGFFMeasure L hL m hm; let cL : ℝ := (L : ℝ) ^ 2
  let M_u : ℝ := B / ε ^ 2; have hMu : 0 ≤ M_u := div_nonneg hB (sq_nonneg ε)
  have hu_abd : ∀ z ∈ unitSquare, |u z| ≤ M_u := fun z hz => by rw [abs_of_nonneg (hu_nn z)]; exact hu_bd z hz
  let til : Fin L × Fin L → ℝ × ℝ → ℝ := fun c => chessTile k u c.1 c.2
  have htil_m : ∀ c, Measurable (til c) := fun c => measurable_chessTile k hu_meas c.1 c.2
  have htil_nn : ∀ c x, 0 ≤ til c x := fun c x => by unfold til chessTile; dsimp; split_ifs; exact hu_nn _; exact le_rfl
  have htil_bd : ∀ c, ∀ x ∈ unitSquare, |til c x| ≤ M_u := fun c x _ => abs_chessTile_le k hMu hu_abd c.1 c.2 x
  let ν0 : Measure (ℝ × ℝ) := (volume.restrict unitSquare).withDensity (fun y => ENNReal.ofReal (cL * u y))
  let νc : Fin L × Fin L → Measure (ℝ × ℝ) := fun c =>
    (volume.restrict unitSquare).withDensity (fun y => ENNReal.ofReal (cL * til c y))
  let shift (c : Fin L × Fin L) (x : ℝ × ℝ) : ℝ × ℝ := fractPt (x.1 + (c.1.1 : ℝ) / (L : ℝ), x.2 + (c.2.1 : ℝ) / (L : ℝ))
  have hshift_mp : ∀ c, MeasurePreserving (shift c) ν0 (νc c) := fun c => tileMeasure_shift_mp k hu_meas hu_supp hsym1 hsym2 c
  have hu_int_on : IntegrableOn (fun y => cL * u y) unitSquare volume :=
    (integrableOn_const (C := cL * M_u) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      (hu_meas.const_mul cL).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (hu_abd y hy) (sq_nonneg _))
  have hν0_prob : IsProbabilityMeasure ν0 := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hu_int_on (Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (hu_nn y)), hu_int, ENNReal.ofReal_one]⟩
  have hν_prob : ∀ c, IsProbabilityMeasure (νc c) := fun c => ⟨by
    rw [← (hshift_mp c).map_eq, Measure.map_apply (hshift_mp c).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν_int : ∀ (c : Fin L × Fin L) (F : ℝ × ℝ → ℝ), ∫ y, F y ∂(νc c) = ∫ y in unitSquare, (cL * til c y) * F y := fun c F => by
    dsimp only [νc]; rw [integral_withDensity_eq_integral_toReal_smul (show Measurable (fun y => ENNReal.ofReal (cL * til c y)) from
      ENNReal.measurable_ofReal.comp ((htil_m c).const_mul cL)) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (htil_nn c y)), smul_eq_mul])
  have hsame0 := sameCell_unitGreenHeat_int_le k hm hB hε0 hε1 hd1 hd3 hu_meas hu_nn hu_supp hu_int hu_bd
  have hsame_bd : ∀ c : Fin L × Fin L,
      Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (unitGreenHeat mL 0 p.1 p.2) ^ d₀) ((νc c).prod (νc c)) ∧
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), (unitGreenHeat mL 0 p.1 p.2) ^ d₀ ∂((νc c).prod (νc c)) ≤
        (diagBumpConst m B * ε ^ (-(1 : ℝ) / 6)) ^ d₀ := fun c => by
    have hmp2 := (hshift_mp c).prod (hshift_mp c)
    have hcomp : (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (unitGreenHeat mL 0 p.1 p.2) ^ d₀) ∘ Prod.map (shift c) (shift c) =
        fun p => (unitGreenHeat mL 0 p.1 p.2) ^ d₀ := funext fun ⟨x, y⟩ => by
      change (unitGreenHeat mL 0 (shift c x) (shift c y)) ^ d₀ = _
      dsimp only [shift]; rw [unitGreenHeat_fractAdd mL 0 x y ((c.1.1 : ℝ) / (L : ℝ), (c.2.1 : ℝ) / (L : ℝ))]
    refine ⟨by rw [← hmp2.map_eq, integrable_map_measure ((measurable_unitGreenHeat_zero mL).pow_const d₀).aestronglyMeasurable
      hmp2.measurable.aemeasurable, hcomp]; exact hsame0.1, ?_⟩
    rw [← hmp2.map_eq, integral_map hmp2.measurable.aemeasurable ((measurable_unitGreenHeat_zero mL).pow_const d₀).aestronglyMeasurable]
    exact (integral_congr_ae (Eventually.of_forall fun ⟨x, y⟩ => by
      change (unitGreenHeat mL 0 (shift c x) (shift c y)) ^ d₀ = _
      dsimp only [shift]; rw [unitGreenHeat_fractAdd mL 0 x y ((c.1.1 : ℝ) / (L : ℝ), (c.2.1 : ℝ) / (L : ℝ))])).trans_le hsame0.2
  let cellDiff (c₁ c₂ : Fin L × Fin L) : Fin L × Fin L := (finSubMod c₁.1 c₂.1, finSubMod c₁.2 c₂.2)
  have hcellDiff_ne : ∀ {c₁ c₂ : Fin L × Fin L}, c₁ ≠ c₂ → cellDiff c₁ c₂ ≠ (⟨0, hL⟩, ⟨0, hL⟩) := fun hne heq =>
    hne (Prod.ext ((finSubMod_eq_zero_iff hL _ _).mp (congrArg Prod.fst heq)) ((finSubMod_eq_zero_iff hL _ _).mp (congrArg Prod.snd heq)))
  have hcellDiff_inj : ∀ c₁ : Fin L × Fin L, Function.Injective (cellDiff c₁) := fun c₁ _ _ h =>
    Prod.ext (finSubMod_inj c₁.1 (congrArg Prod.fst h)) (finSubMod_inj c₁.2 (congrArg Prod.snd h))
  let offSup (j : Fin L × Fin L) : ℝ :=
    sSup ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => unitGreenHeat mL 0 p.1 p.2) '' (innerCell L (⟨0, hL⟩, ⟨0, hL⟩) ×ˢ innerCell L j))
  have hoff_bdd : ∀ {j : Fin L × Fin L}, j ≠ (⟨0, hL⟩, ⟨0, hL⟩) →
      BddAbove ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => unitGreenHeat mL 0 p.1 p.2) '' (innerCell L (⟨0, hL⟩, ⟨0, hL⟩) ×ˢ innerCell L j)) := fun {j} hj =>
    ⟨farExpConst m * Real.exp (-m * ((min j.1.1 (L - j.1.1) : ℕ) : ℝ) / 16) * Real.exp (-m * ((min j.2.1 (L - j.2.1) : ℕ) : ℝ) / 16), by
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact unitGreenHeat_innerCell_le hL hm hj ha hb⟩
  have hoff_ae : ∀ c₁ c₂ : Fin L × Fin L, c₁ ≠ c₂ →
      ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂((νc c₁).prod (νc c₂)), unitGreenHeat mL 0 p.1 p.2 ≤ offSup (cellDiff c₁ c₂) := fun c₁ c₂ hne => by
    have hmp2 := (hshift_mp c₁).prod (hshift_mp c₂)
    have hsupp_ae : ∀ᵐ x ∂ν0, x ∈ innerCell L (⟨0, hL⟩, ⟨0, hL⟩) := by
      rw [ae_iff]; dsimp only [ν0]
      rw [withDensity_apply _ (show MeasurableSet {a | a ∉ innerCell L (⟨0, hL⟩, ⟨0, hL⟩)} from (measurableSet_Icc.prod measurableSet_Icc).compl)]
      refine (lintegral_eq_zero_iff (show Measurable (fun y => ENNReal.ofReal (cL * u y)) from ENNReal.measurable_ofReal.comp (hu_meas.const_mul cL))).mpr ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc).compl] with x hx; simp [hu_supp x hx]
    have hae0 : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(ν0.prod ν0), p.1 ∈ innerCell L (⟨0, hL⟩, ⟨0, hL⟩) ∧ p.2 ∈ innerCell L (⟨0, hL⟩, ⟨0, hL⟩) :=
      (Measure.ae_prod_iff_ae_ae ((measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc))).mpr
        (by filter_upwards [hsupp_ae] with x hx; filter_upwards [hsupp_ae] with y hy; exact ⟨hx, hy⟩)
    rw [← hmp2.map_eq, ae_map_iff hmp2.measurable.aemeasurable (measurableSet_le (measurable_unitGreenHeat_zero mL) measurable_const)]
    refine hae0.mono fun ⟨x, y⟩ ⟨hx, hy⟩ => ?_
    let Δ := cellDiff c₁ c₂; let y' : ℝ × ℝ := (y.1 + (Δ.1.1 : ℝ) / (L : ℝ), y.2 + (Δ.2.1 : ℝ) / (L : ℝ))
    have hy'_mem : y' ∈ innerCell L Δ := by
      simp only [innerCell, Nat.cast_zero, zero_add, Set.mem_prod, Set.mem_Icc] at hy ⊢
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [y'] <;> rw [add_div] <;> linarith [hy.1.1, hy.1.2, hy.2.1, hy.2.2]
    change unitGreenHeat mL 0 (shift c₁ x) (shift c₂ y) ≤ offSup Δ
    rw [cellDiff_shift_green_eq hL mL c₁ c₂ x y]; exact le_csSup (hoff_bdd (hcellDiff_ne hne)) ⟨(x, y'), ⟨hx, hy'_mem⟩, rfl⟩
  have hcell_ex : ∀ r : ℕ, ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      (∀ c : Fin L × Fin L, ∫ ω, (cL * heatWickSmeared mL δ N d₀ (til c) ω - cL * W c.1 c.2 ω) ^ 2 ∂μ ≤ (1 / 2 : ℝ) ^ r) ∧
      (∀ x y : ℝ × ℝ, |heatCov mL δ N x y - unitGreenHeat mL δ x y| ≤ (1 : ℝ) / (((4 * p * L ^ 2 : ℕ) + 1 : ℝ) * ((r : ℝ) + 1))) := fun r => by
    set eps : ℝ := (1 / 2 : ℝ) ^ r; have hcL2 : 0 < cL ^ 2 := by positivity
    set thresh : ℝ := eps / (8 * cL ^ 2); have hthresh : 0 < thresh := by positivity
    obtain ⟨K, hK⟩ := exists_nat_gt (wickConvConst mL d₀ * M_u ^ 2 / thresh)
    let Λ_K : ℝ := mL ^ 2 + (2 * Real.pi) ^ 2 * (2 * (K : ℝ) ^ 2); have hΛK : 0 < Λ_K := by positivity
    let Qmax : ℝ := ∑ c : Fin L × Fin L, ∫ ω, (wickSmeared mL K d₀ (til c) ω) ^ 2 ∂μ
    have hQmax : 0 ≤ Qmax := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    let δ : ℝ := Real.sqrt (thresh / (Qmax + 1)) / ((d₀ : ℝ) * Λ_K / 2)
    have hδ : 0 < δ := div_pos (Real.sqrt_pos.mpr (div_pos hthresh (by linarith))) (by have : (0 : ℝ) < d₀ := Nat.cast_pos.mpr hd1; positivity)
    obtain ⟨N₁, hN₁⟩ := tendsto_unitGreenHeat_box2D_uniform hmL hδ ((1 : ℝ) / (((4 * p * L ^ 2 : ℕ) + 1 : ℝ) * ((r : ℝ) + 1))) (by positivity)
    refine ⟨δ, max K N₁, hδ, fun c => ?_, fun x y => (hN₁ (max K N₁) (le_max_right K N₁) x y).le⟩
    have hKN : K ≤ max K N₁ := le_max_left K N₁
    have hsq_til : ∫ x in unitSquare, (til c x) ^ 2 ≤ M_u ^ 2 := by
      calc ∫ x in unitSquare, (til c x) ^ 2 ≤ ∫ _x in unitSquare, M_u ^ 2 := integral_mono
            ((integrableOn_const (C := M_u ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
              ((htil_m c).pow_const 2).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
                rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (htil_bd c y hy) 2))
            (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
            fun y => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_chessTile_le k hMu hu_abd c.1 c.2 y) 2
        _ = M_u ^ 2 := by rw [setIntegral_const, Measure.real_def, volume_unitSquare, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have htail_le : wickConvConst mL d₀ * (∫ x in unitSquare, (til c x) ^ 2) * ((K : ℝ) + 1)⁻¹ ≤ thresh := by
      have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_til (wickConvConst_nonneg mL hmL d₀)) (inv_nonneg.mpr hKpos.le)).trans
        (by rw [mul_inv_le_iff₀ hKpos, ← div_le_iff₀' hthresh]; linarith)
    have hlow_le : ((d₀ : ℝ) * δ * Λ_K / 2) ^ 2 * (∫ ω, (wickSmeared mL K d₀ (til c) ω) ^ 2 ∂μ) ≤ thresh := by
      have hδeq : (d₀ : ℝ) * δ * Λ_K / 2 = Real.sqrt (thresh / (Qmax + 1)) := by
        dsimp only [δ]; have hdne : (d₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd1).ne'; field_simp [hdne, hΛK.ne']
      rw [hδeq, Real.sq_sqrt (div_nonneg hthresh.le (by linarith))]
      exact (mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ c)).trans
        (by linarith)) (div_nonneg hthresh.le (by linarith))).trans_eq (div_mul_cancel₀ thresh (by linarith : Qmax + 1 ≠ 0))
    have h1 : ∫ ω, (heatWickSmeared mL δ (max K N₁) d₀ (til c) ω - wickSmeared mL (max K N₁) d₀ (til c) ω) ^ 2 ∂μ ≤ thresh + thresh :=
      (integral_heatWickSmeared_sub_sq_le hmL hδ.le hKN hd1 (htil_m c) hMu (htil_bd c)).trans (add_le_add hlow_le htail_le)
    have h2 : ∫ ω, (wickSmeared mL (max K N₁) d₀ (til c) ω - W c.1 c.2 ω) ^ 2 ∂μ ≤ thresh := by
      have hrew : ∫ ω, (wickSmeared mL (max K N₁) d₀ (til c) ω - W c.1 c.2 ω) ^ 2 ∂μ =
          ‖wickSmearedLp mL hmL (max K N₁) d₀ (htil_m c) hMu (htil_bd c) - wickSmearedLimit mL hmL hd1 (htil_m c) hMu (htil_bd c)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (wickSmearedLp mL hmL (max K N₁) d₀ (htil_m c) hMu (htil_bd c))
            (wickSmearedLimit mL hmL hd1 (htil_m c) hMu (htil_bd c)),
          MemLp.coeFn_toLp (memLp_wickSmeared mL hmL (max K N₁) d₀ (htil_m c) hMu (htil_bd c) 2 (by simp)), hW_ae c.1 c.2] with ω hsub hlp hwae
        rw [hsub, Pi.sub_apply]; dsimp only [wickSmearedLp]; rw [hlp, ← hwae, RCLike.inner_apply, conj_trivial, sq]
      rw [hrew]
      exact (norm_sq_wickSmearedLp_sub_limit_le mL hmL (max K N₁) hd1 (htil_m c) hMu (htil_bd c)).trans
        ((mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hKN 1))
          (mul_nonneg (wickConvConst_nonneg mL hmL d₀) (integral_nonneg fun _ => sq_nonneg _))).trans htail_le)
    have hint1 : Integrable (fun ω => (heatWickSmeared mL δ (max K N₁) d₀ (til c) ω - wickSmeared mL (max K N₁) d₀ (til c) ω) ^ 2) μ :=
      ((memLp_heatWickSmeared hmL hδ.le (max K N₁) d₀ (htil_m c) (htil_bd c) 2 (by simp)).sub
        (memLp_wickSmeared mL hmL (max K N₁) d₀ (htil_m c) hMu (htil_bd c) 2 (by simp))).integrable_sq
    have hint2 : Integrable (fun ω => (wickSmeared mL (max K N₁) d₀ (til c) ω - W c.1 c.2 ω) ^ 2) μ :=
      ((memLp_wickSmeared mL hmL (max K N₁) d₀ (htil_m c) hMu (htil_bd c) 2 (by simp)).sub
        ((Lp.memLp (wickSmearedLimit mL hmL hd1 (htil_m c) hMu (htil_bd c))).ae_eq (hW_ae c.1 c.2).symm)).integrable_sq
    have htri : ∫ ω, (cL * heatWickSmeared mL δ (max K N₁) d₀ (til c) ω - cL * W c.1 c.2 ω) ^ 2 ∂μ ≤
        cL ^ 2 * (2 * ∫ ω, (heatWickSmeared mL δ (max K N₁) d₀ (til c) ω - wickSmeared mL (max K N₁) d₀ (til c) ω) ^ 2 ∂μ +
                  2 * ∫ ω, (wickSmeared mL (max K N₁) d₀ (til c) ω - W c.1 c.2 ω) ^ 2 ∂μ) := by
      rw [show ∫ ω, (cL * heatWickSmeared mL δ (max K N₁) d₀ (til c) ω - cL * W c.1 c.2 ω) ^ 2 ∂μ =
          cL ^ 2 * ∫ ω, (heatWickSmeared mL δ (max K N₁) d₀ (til c) ω - W c.1 c.2 ω) ^ 2 ∂μ from by
        rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ => by ring)]
      refine mul_le_mul_of_nonneg_left ?_ hcL2.le
      calc ∫ ω, (heatWickSmeared mL δ (max K N₁) d₀ (til c) ω - W c.1 c.2 ω) ^ 2 ∂μ
          ≤ ∫ ω, (2 * (heatWickSmeared mL δ (max K N₁) d₀ (til c) ω - wickSmeared mL (max K N₁) d₀ (til c) ω) ^ 2 +
                  2 * (wickSmeared mL (max K N₁) d₀ (til c) ω - W c.1 c.2 ω) ^ 2) ∂μ :=
            integral_mono (((memLp_heatWickSmeared hmL hδ.le (max K N₁) d₀ (htil_m c) (htil_bd c) 2 (by simp)).sub
              ((Lp.memLp (wickSmearedLimit mL hmL hd1 (htil_m c) hMu (htil_bd c))).ae_eq (hW_ae c.1 c.2).symm)).integrable_sq)
              ((hint1.const_mul 2).add (hint2.const_mul 2)) fun ω => by
              nlinarith [sq_nonneg ((heatWickSmeared mL δ (max K N₁) d₀ (til c) ω - wickSmeared mL (max K N₁) d₀ (til c) ω) -
                (wickSmeared mL (max K N₁) d₀ (til c) ω - W c.1 c.2 ω))]
        _ = _ := by rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul, integral_const_mul]
    calc _ ≤ cL ^ 2 * (2 * (thresh + thresh) + 2 * thresh) := htri.trans (mul_le_mul_of_nonneg_left (by linarith [h1, h2]) hcL2.le)
      _ ≤ cL ^ 2 * (8 * thresh) := mul_le_mul_of_nonneg_left (by linarith) hcL2.le
      _ = eps := by dsimp only [thresh]; have hcLne : cL ≠ 0 := by positivity
                    field_simp [hcLne]
  choose δseq Nseq hδseq hL2seq hcovseq using hcell_ex
  let eIdx : Fin (4 * p * L ^ 2) ≃ (Fin L × Fin L) × Fin (4 * p) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, sq]; ring)).symm
  let Xseq : ℕ → Fin L × Fin L → GFFSample → ℝ := fun r c ω => cL * heatWickSmeared mL (δseq r) (Nseq r) d₀ (til c) ω
  let Bseq : ℕ → ℝ := fun r => (((d₀ : ℝ) * (S + ((r : ℝ) + 1)⁻¹)) ^ (2 * p * d₀)) ^ (L ^ 2)
  have hB_lim : Tendsto Bseq atTop (nhds ((((d₀ : ℝ) * S) ^ (2 * p * d₀)) ^ (L ^ 2))) := by
    have hinv : Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [Bseq, add_zero] using (((tendsto_const_nhds.add hinv).const_mul (d₀ : ℝ)).pow (2 * p * d₀)).pow (L ^ 2)
  have hprod_le : ∀ r : ℕ, ∫ ω, ∏ c : Fin L × Fin L, (Xseq r c ω) ^ (4 * p) ∂μ ≤ Bseq r := fun r => by
    set η : ℝ := (1 : ℝ) / (((4 * p * L ^ 2 : ℕ) + 1 : ℝ) * ((r : ℝ) + 1)); have hη : 0 ≤ η := by positivity
    let νv : Fin (4 * p * L ^ 2) → Measure (ℝ × ℝ) := fun v => νc (eIdx v).1
    have : ∀ v, IsProbabilityMeasure (νv v) := fun v => hν_prob (eIdx v).1
    let av : Fin (4 * p * L ^ 2) → (ℝ × ℝ) → ℤ × ℤ → ℝ := fun _ x q => heatModeWeight mL (δseq r) x q
    have hcov_m : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => heatCov mL (δseq r) (Nseq r) p.1 p.2) :=
      Finset.measurable_sum (box2D (Nseq r)) fun q _ =>
        (measurable_const.mul ((continuous_fourierBasis2D q).measurable.comp measurable_fst)).mul
          ((continuous_fourierBasis2D q).measurable.comp measurable_snd)
    have hae_pos : ∀ c₁ c₂ : Fin L × Fin L, ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂((νc c₁).prod (νc c₂)), 0 < physTorusDist 1 p.1 p.2 := fun c₁ c₂ =>
      ((withDensity_absolutelyContinuous _ _).prod (withDensity_absolutelyContinuous _ _)).ae_le ae_physTorusDist_one_pos
    have hpair_same : ∀ c : Fin L × Fin L,
        (∫ p : (ℝ × ℝ) × (ℝ × ℝ), |gffModeCov mL (Nseq r) (heatModeWeight mL (δseq r) p.1) (heatModeWeight mL (δseq r) p.2)| ^ d₀ ∂((νc c).prod (νc c))) ^ ((1 : ℝ) / (d₀ : ℝ)) ≤
          diagBumpConst m B * ε ^ (-(1 : ℝ) / 6) + η := fun c => by
      simp_rw [gffModeCov_heatModeWeight, show (δseq r + δseq r) / 2 = δseq r by ring]
      refine rpow_inv_integral_abs_le_add hd1 hd3 hcov_m (measurable_unitGreenHeat_zero mL)
        (fun p => unitGreenHeat_nonneg mL 0 p.1 p.2) (hsame_bd c).1
        (mul_nonneg (diagBumpConst_pos hm hB).le (Real.rpow_nonneg hε0.le _)) hη ?_ (hsame_bd c).2
      filter_upwards [hae_pos c c] with p hp
      have h4 := abs_add_le (heatCov mL (δseq r) (Nseq r) p.1 p.2 - unitGreenHeat mL (δseq r) p.1 p.2) (unitGreenHeat mL (δseq r) p.1 p.2)
      rw [sub_add_cancel, abs_of_nonneg (unitGreenHeat_nonneg mL (δseq r) p.1 p.2)] at h4
      linarith [hcovseq r p.1 p.2, unitGreenHeat_anti hmL le_rfl (hδseq r).le (Or.inr hp)]
    have hpair_off : ∀ c₁ c₂ : Fin L × Fin L, c₁ ≠ c₂ →
        (∫ p : (ℝ × ℝ) × (ℝ × ℝ), |gffModeCov mL (Nseq r) (heatModeWeight mL (δseq r) p.1) (heatModeWeight mL (δseq r) p.2)| ^ d₀ ∂((νc c₁).prod (νc c₂))) ^ ((1 : ℝ) / (d₀ : ℝ)) ≤
          offSup (cellDiff c₁ c₂) + η := fun c₁ c₂ hne => by
      simp_rw [gffModeCov_heatModeWeight, show (δseq r + δseq r) / 2 = δseq r by ring]
      have hoff_nn : 0 ≤ offSup (cellDiff c₁ c₂) := by
        let x₀ : ℝ × ℝ := ((1 / 2 : ℝ) / L, (1 / 2 : ℝ) / L)
        let y₀ : ℝ × ℝ := ((((cellDiff c₁ c₂).1.1 : ℝ) + 1 / 2) / L, (((cellDiff c₁ c₂).2.1 : ℝ) + 1 / 2) / L)
        have hmem1 : x₀ ∈ innerCell L (⟨0, hL⟩, ⟨0, hL⟩) := by
          simp only [x₀, innerCell, Nat.cast_zero, zero_add, Set.mem_prod, Set.mem_Icc]
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
        have hmem2 : y₀ ∈ innerCell L (cellDiff c₁ c₂) := by
          simp only [y₀, innerCell, Set.mem_prod, Set.mem_Icc]
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> exact div_le_div_of_nonneg_right (by linarith) hLpos.le
        exact (unitGreenHeat_nonneg mL 0 x₀ y₀).trans (le_csSup (hoff_bdd (hcellDiff_ne hne)) ⟨(x₀, y₀), ⟨hmem1, hmem2⟩, rfl⟩)
      refine rpow_inv_integral_abs_le_add hd1 hd3 hcov_m measurable_const (fun _ => hoff_nn) (integrable_const _)
        hoff_nn hη ?_ (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
      filter_upwards [hae_pos c₁ c₂, hoff_ae c₁ c₂ hne] with p hp hoff
      have h4 := abs_add_le (heatCov mL (δseq r) (Nseq r) p.1 p.2 - unitGreenHeat mL (δseq r) p.1 p.2) (unitGreenHeat mL (δseq r) p.1 p.2)
      rw [sub_add_cancel, abs_of_nonneg (unitGreenHeat_nonneg mL (δseq r) p.1 p.2)] at h4
      linarith [hcovseq r p.1 p.2, unitGreenHeat_anti hmL le_rfl (hδseq r).le (Or.inr hp)]
    have hrow : ∀ u_v : Fin (4 * p * L ^ 2),
        ∑ v ∈ Finset.univ.erase u_v,
          (∫ q : (ℝ × ℝ) × (ℝ × ℝ), |gffModeCov mL (Nseq r) (av u_v q.1) (av v q.2)| ^ d₀ ∂((νv u_v).prod (νv v))) ^ ((1 : ℝ) / (d₀ : ℝ)) ≤
          S + ((r : ℝ) + 1)⁻¹ := fun u_v => by
      let c₀ := (eIdx u_v).1
      let normV : Fin (4 * p * L ^ 2) → ℝ := fun v =>
        (∫ q : (ℝ × ℝ) × (ℝ × ℝ), |gffModeCov mL (Nseq r) (av u_v q.1) (av v q.2)| ^ d₀ ∂((νv u_v).prod (νv v))) ^ ((1 : ℝ) / (d₀ : ℝ))
      have hreidx : ∑ v ∈ Finset.univ.erase u_v, normV v ≤
          ∑ c : Fin L × Fin L, ∑ _t : Fin (4 * p), (if c = c₀ then diagBumpConst m B * ε ^ (-(1 : ℝ) / 6) + η else offSup (cellDiff c₀ c) + η) := by
        calc ∑ v ∈ Finset.univ.erase u_v, normV v
            ≤ ∑ v : Fin (4 * p * L ^ 2), normV v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun _ _ _ => Real.rpow_nonneg (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) d₀) _)
          _ = ∑ q : (Fin L × Fin L) × Fin (4 * p), normV (eIdx.symm q) := (eIdx.symm.sum_comp normV).symm
          _ = ∑ c : Fin L × Fin L, ∑ t : Fin (4 * p), normV (eIdx.symm (c, t)) := Fintype.sum_prod_type _
          _ ≤ _ := Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun t _ => by
              dsimp only [normV, νv, av]; rw [eIdx.apply_symm_apply]; dsimp only
              split_ifs with hcc
              · subst hcc; exact hpair_same c₀
              · exact hpair_off c₀ c (Ne.symm hcc)
      have hoff_sum : ∑ c ∈ (Finset.univ : Finset (Fin L × Fin L)).erase c₀, offSup (cellDiff c₀ c) ≤ farCellSumConst m := by
        have himg : ∑ c ∈ (Finset.univ : Finset (Fin L × Fin L)).erase c₀, offSup (cellDiff c₀ c) =
            ∑ j ∈ (Finset.univ : Finset (Fin L × Fin L)).erase (⟨0, hL⟩, ⟨0, hL⟩), offSup j := by
          refine Finset.sum_nbij (cellDiff c₀) (fun c hc => Finset.mem_erase.mpr ⟨hcellDiff_ne (Finset.ne_of_mem_erase hc).symm, Finset.mem_univ _⟩)
            (fun a _ b _ h => hcellDiff_inj c₀ h) (fun j hj => ?_) (fun _ _ => rfl)
          let c : Fin L × Fin L := (finAddMod c₀.1 j.1, finAddMod c₀.2 j.2)
          have hcd : cellDiff c₀ c = j := Prod.ext (finSubMod_finAddMod c₀.1 j.1) (finSubMod_finAddMod c₀.2 j.2)
          exact ⟨c, Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hj) (by rw [← hcd, h]; ext <;> simp [cellDiff, finSubMod]), Finset.mem_univ _⟩, hcd⟩
        rw [himg]; exact unitGreenHeat_cell_sum_le hL hm
      have hsum_eval : ∑ c : Fin L × Fin L, ∑ _t : Fin (4 * p),
            (if c = c₀ then diagBumpConst m B * ε ^ (-(1 : ℝ) / 6) + η else offSup (cellDiff c₀ c) + η) =
          (4 * p : ℕ) * (diagBumpConst m B * ε ^ (-(1 : ℝ) / 6) +
            ∑ c ∈ (Finset.univ : Finset (Fin L × Fin L)).erase c₀, offSup (cellDiff c₀ c)) + ((4 * p * L ^ 2 : ℕ) : ℝ) * η := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀), if_pos rfl]
        have hrest : ∑ c ∈ (Finset.univ : Finset (Fin L × Fin L)).erase c₀,
            (4 * p : ℕ) * (if c = c₀ then diagBumpConst m B * ε ^ (-(1 : ℝ) / 6) + η else offSup (cellDiff c₀ c) + η) =
            (4 * p : ℕ) * (∑ c ∈ (Finset.univ : Finset (Fin L × Fin L)).erase c₀, offSup (cellDiff c₀ c)) + ((4 * p : ℕ) * (L ^ 2 - 1 : ℕ)) * η := by
          rw [Finset.sum_congr rfl (fun c hc => by rw [if_neg (Finset.ne_of_mem_erase hc), mul_add]), Finset.sum_add_distrib,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← sq]; push_cast; ring
        rw [hrest, show ((L ^ 2 - 1 : ℕ) : ℝ) = (L : ℝ) ^ 2 - 1 from by exact_mod_cast (Nat.cast_sub (by nlinarith : 1 ≤ L ^ 2))]; push_cast; ring
      have h1ε : (1 : ℝ) ≤ ε ^ (-(1 : ℝ) / 6) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1 (by norm_num)
      have hη_le : ((4 * p * L ^ 2 : ℕ) : ℝ) * η ≤ ((r : ℝ) + 1)⁻¹ := by
        dsimp only [η]; rw [one_div, mul_inv, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right ((mul_inv_le_iff₀ (by positivity)).mpr (by linarith)) (by positivity)).trans_eq (one_mul _)
      refine hreidx.trans (by rw [hsum_eval]; dsimp only [S]
                              nlinarith [hoff_sum, le_mul_of_one_le_right (farCellSumConst_pos hm).le h1ε, hη_le, (Nat.cast_nonneg (α := ℝ) (4 * p))])
    have hwick := abs_integral_prod_smeared_wickPoly_le_rowSum_pow mL hmL (Nseq r) (4 * p * L ^ 2) d₀ (2 * p * d₀ * L ^ 2)
      hd1 (by ring) νv av (fun _ q _ => measurable_const.mul (continuous_fourierBasis2D q).measurable)
      ⟨Real.sqrt 2, Real.sqrt_nonneg 2, fun _ x q _ => abs_heatModeWeight_le hmL (hδseq r).le x q⟩
      (by have := diagBumpConst_pos hm hB; have := farCellSumConst_pos hm; dsimp [S]; positivity) hrow
    have hprod_eq : ∀ ω, (∏ v : Fin (4 * p * L ^ 2), ∫ x : ℝ × ℝ,
        wickPoly d₀ (gffModeVarBox mL (Nseq r) (av v x)) (linMode (box2D (Nseq r)) (av v x) ω) ∂(νv v)) =
        ∏ c : Fin L × Fin L, (Xseq r c ω) ^ (4 * p) := fun ω => by
      simp_rw [show ∀ v : Fin (4 * p * L ^ 2), ∫ x : ℝ × ℝ,
          wickPoly d₀ (gffModeVarBox mL (Nseq r) (av v x)) (linMode (box2D (Nseq r)) (av v x) ω) ∂(νv v) = Xseq r (eIdx v).1 ω from fun v => by
        dsimp only [νv, av, Xseq, heatWickSmeared]; rw [hν_int (eIdx v).1, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_unitSquare fun x _ => by ring]
      rw [← eIdx.symm.prod_comp (fun v => Xseq r (eIdx v).1 ω)]
      simp_rw [eIdx.apply_symm_apply, Fintype.prod_prod_type, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ((le_abs_self _).trans (show |∫ ω, ∏ c : Fin L × Fin L, (Xseq r c ω) ^ (4 * p) ∂μ| ≤ _ from by
      dsimp only [μ, torusGFFMeasure]; simpa only [hprod_eq] using hwick)).trans_eq (by dsimp [Bseq]; rw [pow_mul])
  have hprod_int : ∀ r, Integrable (fun ω => ∏ c : Fin L × Fin L, (Xseq r c ω) ^ (4 * p)) μ := fun r =>
    memLp_one_iff_integrable.mp (memLp_finset_prod_of_all Finset.univ (fun c _ q hq =>
      memLp_pow_of_memLp_all (fun s hs => (memLp_heatWickSmeared hmL (hδseq r).le (Nseq r) d₀ (htil_m c) (htil_bd c) s hs).const_mul cL) (4 * p) q hq) 1 (by simp))
  have hL2_int : ∀ r c, Integrable (fun ω => (Xseq r c ω - cL * W c.1 c.2 ω) ^ 2) μ := fun r c =>
    (((memLp_heatWickSmeared hmL (hδseq r).le (Nseq r) d₀ (htil_m c) (htil_bd c) 2 (by simp)).const_mul cL).sub
      (((Lp.memLp (wickSmearedLimit mL hmL hd1 (htil_m c) hMu (htil_bd c))).ae_eq (hW_ae c.1 c.2).symm).const_mul cL)).integrable_sq
  simpa only [show 2 * (2 * p) = 4 * p by ring, Fintype.prod_prod_type] using
    lintegral_prod_le_of_L2_summable (2 * p) Xseq (fun c ω => cL * W c.1 c.2 ω)
      (fun r c => (measurable_heatWickSmeared (Nseq r) d₀ (htil_m c)).const_mul cL)
      (fun c => (hW_meas c.1 c.2).const_mul cL) hL2seq hL2_int hB_lim
      (by simpa [show 2 * (2 * p) = 4 * p by ring] using hprod_int)
      (by simpa [show 2 * (2 * p) = 4 * p by ring] using hprod_le)

end

end EverythingIsALie.Bridge.Phi42D
