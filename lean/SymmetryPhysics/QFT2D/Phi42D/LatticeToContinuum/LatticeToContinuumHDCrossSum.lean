/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDProj

/-!
# Cross-Covariance `L⁴` and Quartic Sum Convergence

Proves `dirCov_eq_posBox2D_sin2D`, the symmetric boundary-strip bound
`abs_setIntegral_latCells_prod_sub_dirSquare_of_bd`, `L⁴(Ω × Ω)` convergence
`tendsto_latCrossCov_L4`, and quartic sum convergence `tendsto_latSum_crossCov_pow4`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Classical
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- `dirCov m K u v` rewritten as a sum over `posBox2D K`. -/
theorem dirCov_eq_posBox2D_sin2D (m : ℝ) (K : ℕ) (u v : ℝ × ℝ) :
    dirCov m K u v = ∑ k ∈ posBox2D K,
      (dirEig m (k.1.toNat, k.2.toNat))⁻¹ *
        (sin2D (k.1.toNat, k.2.toNat) u * sin2D (k.1.toNat, k.2.toNat) v) := by
  rw [dirCov_eq_sin2D]
  let S : Finset (Fin (K + 1) × Fin (K + 1)) :=
    Finset.univ.filter fun n => 1 ≤ n.1.1 ∧ 1 ≤ n.2.1
  have hzero : ∀ n ∈ (Finset.univ : Finset (Fin (K + 1) × Fin (K + 1))), n ∉ S →
      (dirEig m (n.1.1, n.2.1))⁻¹ * (sin2D (n.1.1, n.2.1) u * sin2D (n.1.1, n.2.1) v) = 0 := by
    intro n _ hn
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hn
    rcases hn with h1 | h2
    · have h10 : n.1.1 = 0 := by omega
      simp [sin2D, sin1D, h10]
    · have h20 : n.2.1 = 0 := by omega
      simp [sin2D, sin1D, h20]
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
  exact Finset.sum_nbij (fun n : Fin (K + 1) × Fin (K + 1) => ((n.1.1 : ℤ), (n.2.1 : ℤ)))
    (fun n hn => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
      simp only [posBox2D, Finset.mem_product, Finset.mem_Icc]
      omega)
    (fun a _ b _ h => by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Fin.ext (by exact_mod_cast h1)) (Fin.ext (by exact_mod_cast h2)))
    (fun k hk => by
      simp only [Finset.mem_coe, posBox2D, Finset.mem_product, Finset.mem_Icc] at hk
      refine ⟨(⟨k.1.toNat, by omega⟩, ⟨k.2.toNat, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · exact Prod.ext (by dsimp; omega) (by dsimp; omega))
    (fun n _ => by simp)

/-- Symmetric boundary-strip integral bound for any uniformly bounded measurable function on `ℝ² × ℝ²`. -/
theorem abs_setIntegral_latCells_prod_sub_dirSquare_of_bd (θ : ℝ) (a : ℝ × ℝ) {L δ : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hδL : δ ≤ L / 4)
    {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hFm : Measurable F) {B : ℝ} (hB : 0 ≤ B)
    (hF_bd : ∀ xy, |F xy| ≤ B) :
    |(∫ xy in latCellUnion δ (latticeSites δ (dirSquare θ a L)) ×ˢ
        latCellUnion δ (latticeSites δ (dirSquare θ a L)), F xy) -
      ∫ xy in dirSquare θ a L ×ˢ dirSquare θ a L, F xy| ≤
      B * ((5 * L ^ 2) * (16 * L * δ + 16 * δ ^ 2)) := by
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
  have hvol_SΩ : volume ((S ×ˢ S) \ (Ω ×ˢ Ω)) ≤ ENNReal.ofReal ((5 * L ^ 2) * (8 * L * δ + 16 * δ ^ 2)) :=
    latCells_prod_sdiff_volume_le θ a hL hδ hδL
  have hvol_ΩS : volume ((Ω ×ˢ Ω) \ (S ×ˢ S)) ≤ ENNReal.ofReal ((5 * L ^ 2) * (8 * L * δ)) := by
    have h := volume_prod_sdiff_le (sq_nonneg L) (by positivity : (0 : ℝ) ≤ 4 * L ^ 2) (by positivity)
      (by rw [volume_dirSquare θ a hL.le]) hS_le hvol.2
    exact h.trans_eq (by congr 1; ring)
  have hS2_fin : volume (S ×ˢ S) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (lt_of_le_of_lt hS_le ENNReal.ofReal_lt_top).ne
      (lt_of_le_of_lt hS_le ENNReal.ofReal_lt_top).ne
  have hΩ2_fin : volume (Ω ×ˢ Ω) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_dirSquare θ a hL.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hS2_m : MeasurableSet (S ×ˢ S) := (measurableSet_latCellUnion _ _).prod (measurableSet_latCellUnion _ _)
  have hΩ2_m : MeasurableSet (Ω ×ˢ Ω) := (isOpen_dirSquare θ a L).measurableSet.prod (isOpen_dirSquare θ a L).measurableSet
  have hint_S2 : IntegrableOn F (S ×ˢ S) volume :=
    (integrableOn_const (C := B) hS2_fin).mono' hFm.aestronglyMeasurable
      (Eventually.of_forall fun xy => by rw [Real.norm_eq_abs]; exact hF_bd xy)
  have hint_Ω2 : IntegrableOn F (Ω ×ˢ Ω) volume :=
    (integrableOn_const (C := B) hΩ2_fin).mono' hFm.aestronglyMeasurable
      (Eventually.of_forall fun xy => by rw [Real.norm_eq_abs]; exact hF_bd xy)
  have hsplitS : ∫ xy in S ×ˢ S, F xy =
      (∫ xy in (S ×ˢ S) ∩ (Ω ×ˢ Ω), F xy) + ∫ xy in (S ×ˢ S) \ (Ω ×ˢ Ω), F xy := by
    conv_lhs => rw [← Set.inter_union_sdiff (S ×ˢ S) (Ω ×ˢ Ω)]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2) (hS2_m.diff hΩ2_m)
      (hint_S2.mono_set Set.inter_subset_left) (hint_S2.mono_set Set.sdiff_subset)
  have hsplitΩ : ∫ xy in Ω ×ˢ Ω, F xy =
      (∫ xy in (S ×ˢ S) ∩ (Ω ×ˢ Ω), F xy) + ∫ xy in (Ω ×ˢ Ω) \ (S ×ˢ S), F xy := by
    conv_lhs => rw [← Set.inter_union_sdiff (Ω ×ˢ Ω) (S ×ˢ S)]
    rw [setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2) (hΩ2_m.diff hS2_m)
      (hint_Ω2.mono_set Set.inter_subset_left) (hint_Ω2.mono_set Set.sdiff_subset), Set.inter_comm]
  rw [hsplitS, hsplitΩ, add_sub_add_left_eq_sub]
  have hb1 : |∫ xy in (S ×ˢ S) \ (Ω ×ˢ Ω), F xy| ≤ B * ((5 * L ^ 2) * (8 * L * δ + 16 * δ ^ 2)) :=
    calc |∫ xy in (S ×ˢ S) \ (Ω ×ˢ Ω), F xy|
        ≤ ∫ xy in (S ×ˢ S) \ (Ω ×ˢ Ω), |F xy| := abs_integral_le_integral_abs
      _ ≤ ∫ _xy in (S ×ˢ S) \ (Ω ×ˢ Ω), B := setIntegral_mono_on (hint_S2.mono_set Set.sdiff_subset).abs
            (integrableOn_const (C := B) (lt_of_le_of_lt hvol_SΩ ENNReal.ofReal_lt_top).ne)
            (hS2_m.diff hΩ2_m) fun xy _ => hF_bd xy
      _ = B * (volume ((S ×ˢ S) \ (Ω ×ˢ Ω))).toReal := by rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
      _ ≤ B * ((5 * L ^ 2) * (8 * L * δ + 16 * δ ^ 2)) := mul_le_mul_of_nonneg_left
            ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_SΩ).trans_eq
              (ENNReal.toReal_ofReal (by positivity))) hB
  have hb2 : |∫ xy in (Ω ×ˢ Ω) \ (S ×ˢ S), F xy| ≤ B * ((5 * L ^ 2) * (8 * L * δ)) :=
    calc |∫ xy in (Ω ×ˢ Ω) \ (S ×ˢ S), F xy|
        ≤ ∫ xy in (Ω ×ˢ Ω) \ (S ×ˢ S), |F xy| := abs_integral_le_integral_abs
      _ ≤ ∫ _xy in (Ω ×ˢ Ω) \ (S ×ˢ S), B := setIntegral_mono_on (hint_Ω2.mono_set Set.sdiff_subset).abs
            (integrableOn_const (C := B) (lt_of_le_of_lt hvol_ΩS ENNReal.ofReal_lt_top).ne)
            (hΩ2_m.diff hS2_m) fun xy _ => hF_bd xy
      _ = B * (volume ((Ω ×ˢ Ω) \ (S ×ˢ S))).toReal := by rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
      _ ≤ B * ((5 * L ^ 2) * (8 * L * δ)) := mul_le_mul_of_nonneg_left
            ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_ΩS).trans_eq
              (ENNReal.toReal_ofReal (by positivity))) hB
  calc |(∫ xy in (S ×ˢ S) \ (Ω ×ˢ Ω), F xy) - ∫ xy in (Ω ×ˢ Ω) \ (S ×ˢ S), F xy|
      ≤ |∫ xy in (S ×ˢ S) \ (Ω ×ˢ Ω), F xy| + |∫ xy in (Ω ×ˢ Ω) \ (S ×ˢ S), F xy| := abs_sub _ _
    _ ≤ B * ((5 * L ^ 2) * (8 * L * δ + 16 * δ ^ 2)) + B * ((5 * L ^ 2) * (8 * L * δ)) := add_le_add hb1 hb2
    _ = B * ((5 * L ^ 2) * (16 * L * δ + 16 * δ ^ 2)) := by ring

/-- `L⁴(Ω × Ω)` convergence of `latCrossCov` to `dirCov (L * m) K (Φ x) (Φ y)`. -/
theorem tendsto_latCrossCov_L4 {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    (K : ℕ) {δ : ℕ → ℝ} (hδ_pos : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => ∫ xy in dirSquare θ a L ×ˢ dirSquare θ a L,
        (latCrossCov (δ r) m θ a L K (latticeFloor (δ r) xy.1) (latticeFloor (δ r) xy.2) -
          dirCov (L * m) K (dirSquareToUnit θ a L xy.1) (dirSquareToUnit θ a L xy.2)) ^ 4)
      atTop (nhds 0) := by
  let Ω := dirSquare θ a L
  have hΩfin : volume Ω ≠ ⊤ := by rw [volume_dirSquare θ a hL.le]; exact ENNReal.ofReal_ne_top
  have hΩ2fin : volume (Ω ×ˢ Ω) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_dirSquare θ a hL.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hLm : 0 < L * m := mul_pos hL hm
  have hpow4 : ∀ t : ℝ, t ^ 4 = |t| ^ 4 := fun t => by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  have hmeas_fl : ∀ r, Measurable (latticeFloor (δ r)) := fun r =>
    (Int.measurable_floor.comp (measurable_fst.div_const _)).prodMk
      (Int.measurable_floor.comp (measurable_snd.div_const _))
  -- Mode-by-mode `L⁴(Ω × Ω)` convergence:
  let D : ℤ × ℤ → ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun k r xy =>
    sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) (latticeFloor (δ r) xy.2))) *
      latGreenProj (δ r) m θ a L k (latticeFloor (δ r) xy.1) -
    (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ *
      (sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L xy.1) *
        sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L xy.2))
  have hD_meas : ∀ k r, Measurable (D k r) := fun k r => by
    have hsk : Continuous (fun y => sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L y)) :=
      (continuous_sin2D _).comp (continuous_dirSquareToUnit θ a L)
    have hm1 : Measurable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) =>
        sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) (latticeFloor (δ r) xy.2)))) :=
      (measurable_of_countable (fun z => sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)))).comp
        ((hmeas_fl r).comp measurable_snd)
    have hm2 : Measurable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => latGreenProj (δ r) m θ a L k (latticeFloor (δ r) xy.1)) :=
      (measurable_of_countable (latGreenProj (δ r) m θ a L k)).comp ((hmeas_fl r).comp measurable_fst)
    have hres : Measurable (D k r) :=
      (hm1.mul hm2).sub (measurable_const.mul ((hsk.measurable.comp measurable_fst).mul (hsk.measurable.comp measurable_snd)))
    exact hres
  have hD_bd : ∀ k r xy, |D k r xy| ≤ 4 * (L ^ 2)⁻¹ * (m ^ 2)⁻¹ + 4 * (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ := fun k r xy => by
    dsimp only [D]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_mul (abs_sin2D_le _ _) (abs_latGreenProj_le (θ := θ) (a := a) (L := L) (hδ_pos r) hm k _) (abs_nonneg _) zero_le_two).trans_eq (by ring)
    · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (dirEig_pos hLm _))]
      have h4 := mul_le_mul (abs_sin2D_le (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L xy.1))
        (abs_sin2D_le (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L xy.2)) (abs_nonneg _) zero_le_two
      have hnn := (inv_pos.mpr (dirEig_pos hLm (k.1.toNat, k.2.toNat))).le
      nlinarith
  have hD_L4 : ∀ k : ℤ × ℤ, Tendsto (fun r => ∫ xy in Ω ×ˢ Ω, (D k r xy) ^ 4) atTop (nhds 0) := fun k => by
    let sk : ℝ × ℝ → ℝ := fun y => sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L y)
    have hsk_cont : Continuous sk := (continuous_sin2D _).comp (continuous_dirSquareToUnit θ a L)
    let e := (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹
    have he_pos : 0 < e := inv_pos.mpr (dirEig_pos hLm _)
    have h1 : Tendsto (fun r => ∫ xy in Ω ×ˢ Ω,
        (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) xy.1) - e * sk xy.1) ^ 4) atTop (nhds 0) := by
      have hp := (tendsto_latGreenProj_L4 hm θ a hL k hδ_pos hδ0).const_mul (L ^ 2)
      rw [mul_zero] at hp
      refine hp.congr fun r => ?_
      change L ^ 2 * ∫ x in Ω, _ = ∫ xy, _ ∂(volume.restrict (Ω ×ˢ Ω))
      conv_rhs => rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hm_p : Measurable (fun x => latGreenProj (δ r) m θ a L k (latticeFloor (δ r) x)) :=
        (measurable_of_countable (latGreenProj (δ r) m θ a L k)).comp (hmeas_fl r)
      set Cbd := 2 * (L ^ 2)⁻¹ * (m ^ 2)⁻¹ + e * 2
      have hint_x : Integrable (fun x => (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) x) - e * sk x) ^ 4)
          (volume.restrict Ω) :=
        (integrableOn_const (C := Cbd ^ 4) hΩfin).mono'
          ((hm_p.sub (measurable_const.mul hsk_cont.measurable)).pow_const 4).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow4]
            have ha := abs_latGreenProj_le (θ := θ) (a := a) (L := L) (hδ_pos r) hm k (latticeFloor (δ r) x)
            have hb : |e * sk x| ≤ e * 2 := by
              rw [abs_mul, abs_of_pos he_pos]; exact mul_le_mul_of_nonneg_left (abs_sin2D_le _ _) he_pos.le
            exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by dsimp only [Cbd]; linarith)) 4)
      have hint_xy : Integrable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) =>
          (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) xy.1) - e * sk xy.1) ^ 4)
          ((volume.restrict Ω).prod (volume.restrict Ω)) :=
        (hint_x.mul_prod (integrableOn_const (C := (1 : ℝ)) hΩfin)).congr (Eventually.of_forall fun xy => by simp)
      rw [integral_prod _ hint_xy]
      have hΩvol : volume Ω = ENNReal.ofReal (L ^ 2) := volume_dirSquare θ a hL.le
      simp_rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, hΩvol,
        ENNReal.toReal_ofReal (sq_nonneg L), smul_eq_mul, integral_const_mul]
      rfl
    have h2 : Tendsto (fun r => ∫ xy in Ω ×ˢ Ω,
        ((sk (latticeScale (δ r) (latticeFloor (δ r) xy.2)) - sk xy.2) * (e * sk xy.1)) ^ 4) atTop (nhds 0) := by
      have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (4 * (e * 2)) ^ 4)
        (Eventually.of_forall fun r => by
          have hsr : Measurable (fun y => sk (latticeScale (δ r) (latticeFloor (δ r) y))) :=
            (measurable_of_countable (fun z => sk (latticeScale (δ r) z))).comp (hmeas_fl r)
          have h1m : Measurable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) =>
              ((sk (latticeScale (δ r) (latticeFloor (δ r) xy.2)) - sk xy.2) * (e * sk xy.1)) ^ 4) :=
            (((hsr.comp measurable_snd).sub (hsk_cont.measurable.comp measurable_snd)).mul
              (measurable_const.mul (hsk_cont.measurable.comp measurable_fst))).pow_const 4
          exact h1m.aestronglyMeasurable)
        (Eventually.of_forall fun r => Eventually.of_forall fun xy => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow4, abs_mul, abs_mul, abs_of_pos he_pos]
          have hs1 := abs_sin2D_le (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) (latticeFloor (δ r) xy.2)))
          have hs2 := abs_sin2D_le (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L xy.2)
          have ha : |sk (latticeScale (δ r) (latticeFloor (δ r) xy.2)) - sk xy.2| ≤ 4 :=
            (abs_sub _ _).trans (by dsimp only [sk]; linarith)
          have hb : e * |sk xy.1| ≤ e * 2 := mul_le_mul_of_nonneg_left (abs_sin2D_le _ _) he_pos.le
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul ha hb (by positivity) (by norm_num)) 4)
        (integrableOn_const (C := (4 * (e * 2)) ^ 4) hΩ2fin)
        (Eventually.of_forall fun xy => by
          have ht := hsk_cont.continuousAt.tendsto.comp (tendsto_latticeScale_floor hδ_pos hδ0 xy.2)
          simpa using (((ht.sub_const (sk xy.2)).mul_const (e * sk xy.1)).pow 4))
      simpa using hlim
    refine squeeze_zero (fun _ => integral_nonneg fun _ => by positivity) (fun r => ?_)
      (by simpa using (h1.const_mul 128).add (h2.const_mul 8))
    have h4 : ∀ u v : ℝ, (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := fun u v => by
      have ha : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
      have hb := pow_le_pow_left₀ (sq_nonneg _) ha 2
      have hc : (u + v) ^ 4 = ((u + v) ^ 2) ^ 2 := by ring
      nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
    have hiD : Integrable (fun xy => (D k r xy) ^ 4) (volume.restrict (Ω ×ˢ Ω)) :=
      (integrableOn_const (C := (4 * (L ^ 2)⁻¹ * (m ^ 2)⁻¹ + 4 * e) ^ 4) hΩ2fin).mono'
        ((hD_meas k r).pow_const 4).aestronglyMeasurable (Eventually.of_forall fun xy => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow4]
          exact pow_le_pow_left₀ (abs_nonneg _) (hD_bd k r xy) 4)
    have hi1 : Integrable (fun xy => (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) xy.1) - e * sk xy.1) ^ 4)
        (volume.restrict (Ω ×ˢ Ω)) := by
      have hm_p : Measurable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => latGreenProj (δ r) m θ a L k (latticeFloor (δ r) xy.1)) :=
        (measurable_of_countable (latGreenProj (δ r) m θ a L k)).comp ((hmeas_fl r).comp measurable_fst)
      set Cbd := 2 * (L ^ 2)⁻¹ * (m ^ 2)⁻¹ + e * 2
      exact (integrableOn_const (C := Cbd ^ 4) hΩ2fin).mono'
        ((hm_p.sub (measurable_const.mul (hsk_cont.measurable.comp measurable_fst))).pow_const 4).aestronglyMeasurable
        (Eventually.of_forall fun xy => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow4]
          have ha := abs_latGreenProj_le (θ := θ) (a := a) (L := L) (hδ_pos r) hm k (latticeFloor (δ r) xy.1)
          have hb : |e * sk xy.1| ≤ e * 2 := by
            rw [abs_mul, abs_of_pos he_pos]; exact mul_le_mul_of_nonneg_left (abs_sin2D_le _ _) he_pos.le
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by dsimp only [Cbd]; linarith)) 4)
    have hi2 : Integrable (fun xy => ((sk (latticeScale (δ r) (latticeFloor (δ r) xy.2)) - sk xy.2) * (e * sk xy.1)) ^ 4)
        (volume.restrict (Ω ×ˢ Ω)) := by
      have hsr : Measurable (fun y => sk (latticeScale (δ r) (latticeFloor (δ r) y))) :=
        (measurable_of_countable (fun z => sk (latticeScale (δ r) z))).comp (hmeas_fl r)
      exact (integrableOn_const (C := (4 * (e * 2)) ^ 4) hΩ2fin).mono'
        ((((hsr.comp measurable_snd).sub (hsk_cont.measurable.comp measurable_snd)).mul
          (measurable_const.mul (hsk_cont.measurable.comp measurable_fst))).pow_const 4).aestronglyMeasurable
        (Eventually.of_forall fun xy => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow4, abs_mul, abs_mul, abs_of_pos he_pos]
          have hs1 := abs_sin2D_le (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) (latticeFloor (δ r) xy.2)))
          have hs2 := abs_sin2D_le (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L xy.2)
          have ha : |sk (latticeScale (δ r) (latticeFloor (δ r) xy.2)) - sk xy.2| ≤ 4 :=
            (abs_sub _ _).trans (by dsimp only [sk]; linarith)
          have hb : e * |sk xy.1| ≤ e * 2 := mul_le_mul_of_nonneg_left (abs_sin2D_le _ _) he_pos.le
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul ha hb (by positivity) (by norm_num)) 4)
    calc ∫ xy in Ω ×ˢ Ω, (D k r xy) ^ 4
        ≤ ∫ xy in Ω ×ˢ Ω, (128 * (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) xy.1) - e * sk xy.1) ^ 4 +
            8 * ((sk (latticeScale (δ r) (latticeFloor (δ r) xy.2)) - sk xy.2) * (e * sk xy.1)) ^ 4) :=
          integral_mono hiD ((hi1.const_mul 128).add (hi2.const_mul 8)) fun xy => by
            have hid : D k r xy = sk (latticeScale (δ r) (latticeFloor (δ r) xy.2)) *
                (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) xy.1) - e * sk xy.1) +
                (sk (latticeScale (δ r) (latticeFloor (δ r) xy.2)) - sk xy.2) * (e * sk xy.1) := by
              dsimp only [D, sk, e]; ring
            have hs4 : (sk (latticeScale (δ r) (latticeFloor (δ r) xy.2))) ^ 4 ≤ 16 := by
              rw [hpow4]
              exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sin2D_le _ _) 4).trans_eq (by norm_num)
            rw [hid]
            calc _ ≤ 8 * ((sk (latticeScale (δ r) (latticeFloor (δ r) xy.2)) *
                    (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) xy.1) - e * sk xy.1)) ^ 4 +
                    ((sk (latticeScale (δ r) (latticeFloor (δ r) xy.2)) - sk xy.2) * (e * sk xy.1)) ^ 4) := h4 _ _
              _ = 8 * ((sk (latticeScale (δ r) (latticeFloor (δ r) xy.2))) ^ 4 *
                    (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) xy.1) - e * sk xy.1) ^ 4) +
                    8 * ((sk (latticeScale (δ r) (latticeFloor (δ r) xy.2)) - sk xy.2) * (e * sk xy.1)) ^ 4 := by rw [mul_pow]; ring
              _ ≤ _ := by nlinarith [show (0 : ℝ) ≤ (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) xy.1) - e * sk xy.1) ^ 4 by positivity]
      _ = 128 * (∫ xy in Ω ×ˢ Ω, (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) xy.1) - e * sk xy.1) ^ 4) +
          8 * ∫ xy in Ω ×ˢ Ω, ((sk (latticeScale (δ r) (latticeFloor (δ r) xy.2)) - sk xy.2) * (e * sk xy.1)) ^ 4 := by
          rw [integral_add (hi1.const_mul 128) (hi2.const_mul 8), integral_const_mul, integral_const_mul]
  -- Sum over `posBox2D K` by finite induction using `(u + v)^4 ≤ 8 (u^4 + v^4)`:
  have hsum_L4 : ∀ S : Finset (ℤ × ℤ), Tendsto (fun r => ∫ xy in Ω ×ˢ Ω, (∑ k ∈ S, D k r xy) ^ 4) atTop (nhds 0) := by
    have h4 : ∀ u v : ℝ, (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := fun u v => by
      have ha : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
      have hb := pow_le_pow_left₀ (sq_nonneg _) ha 2
      have hc : (u + v) ^ 4 = ((u + v) ^ 2) ^ 2 := by ring
      nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
    have hi_fin : ∀ (T : Finset (ℤ × ℤ)) (r : ℕ),
        Integrable (fun xy => (∑ j ∈ T, D j r xy) ^ 4) (volume.restrict (Ω ×ˢ Ω)) := fun T r => by
      set B := ∑ j ∈ T, (4 * (L ^ 2)⁻¹ * (m ^ 2)⁻¹ + 4 * (dirEig (L * m) (j.1.toNat, j.2.toNat))⁻¹)
      have hmT : Measurable (fun xy => (∑ j ∈ T, D j r xy) ^ 4) :=
        (Finset.measurable_sum T fun j _ => hD_meas j r).pow_const 4
      exact (integrableOn_const (C := B ^ 4) hΩ2fin).mono' hmT.aestronglyMeasurable
        (Eventually.of_forall fun xy => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow4]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hD_bd j r xy)) 4)
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      refine squeeze_zero (fun _ => integral_nonneg fun _ => by positivity) (fun r => ?_)
        (by simpa using ((hD_L4 k).add ih).const_mul 8)
      have hik' : Integrable (fun xy => (D k r xy) ^ 4) (volume.restrict (Ω ×ˢ Ω)) :=
        (hi_fin {k} r).congr (Eventually.of_forall fun _ => by simp)
      calc ∫ xy in Ω ×ˢ Ω, (∑ j ∈ insert k s, D j r xy) ^ 4
          ≤ ∫ xy in Ω ×ˢ Ω, 8 * ((D k r xy) ^ 4 + (∑ j ∈ s, D j r xy) ^ 4) :=
            integral_mono (hi_fin (insert k s) r) ((hik'.add (hi_fin s r)).const_mul 8)
              fun xy => by rw [Finset.sum_insert hks]; exact h4 _ _
        _ = 8 * ((∫ xy in Ω ×ˢ Ω, (D k r xy) ^ 4) + ∫ xy in Ω ×ˢ Ω, (∑ j ∈ s, D j r xy) ^ 4) := by
            rw [integral_const_mul, integral_add hik' (hi_fin s r)]
  refine (hsum_L4 (posBox2D K)).congr fun r => ?_
  refine integral_congr_ae (Eventually.of_forall fun xy => ?_)
  have hpt : (∑ k ∈ posBox2D K, D k r xy) =
      latCrossCov (δ r) m θ a L K (latticeFloor (δ r) xy.1) (latticeFloor (δ r) xy.2) -
        dirCov (L * m) K (dirSquareToUnit θ a L xy.1) (dirSquareToUnit θ a L xy.2) := by
    unfold latCrossCov; rw [dirCov_eq_posBox2D_sin2D, ← Finset.sum_sub_distrib]
  dsimp only; rw [hpt]

/-- Convergence of `δ_r⁴ ∑_{z, w ∈ Λ_r} (latCrossCov ... z w)⁴`. -/
theorem tendsto_latSum_crossCov_pow4 {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    (K : ℕ) {δ : ℕ → ℝ} (hδ_pos : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => (δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
        ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
          (latCrossCov (δ r) m θ a L K z w) ^ 4)
      atTop (nhds (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare, (dirCov (L * m) K uv.1 uv.2) ^ 4)) := by
  let Ω := dirSquare θ a L
  have hΩ2fin : volume (Ω ×ˢ Ω) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_dirSquare θ a hL.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hLm : 0 < L * m := mul_pos hL hm
  have hpow4 : ∀ t : ℝ, t ^ 4 = |t| ^ 4 := fun t => by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  let C_r : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun r xy =>
    latCrossCov (δ r) m θ a L K (latticeFloor (δ r) xy.1) (latticeFloor (δ r) xy.2)
  let C_c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun xy =>
    dirCov (L * m) K (dirSquareToUnit θ a L xy.1) (dirSquareToUnit θ a L xy.2)
  have hmeas_fl : ∀ r, Measurable (latticeFloor (δ r)) := fun r =>
    (Int.measurable_floor.comp (measurable_fst.div_const _)).prodMk
      (Int.measurable_floor.comp (measurable_snd.div_const _))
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
  have htarget' : ∫ xy in Ω ×ˢ Ω, (C_c xy) ^ 4 =
      L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare, (dirCov (L * m) K uv.1 uv.2) ^ 4 := by
    have hi_Cc4 : IntegrableOn (fun xy => (C_c xy) ^ 4) (dirSquare θ a L ×ˢ dirSquare θ a L) volume :=
      (integrableOn_const (C := MK ^ 4) hΩ2fin).mono' (hcont_Cc.measurable.pow_const 4).aestronglyMeasurable
        (Eventually.of_forall fun xy => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow4]; exact pow_le_pow_left₀ (abs_nonneg _) (hCc_bd xy) 4)
    rw [integral_dirSquare_prod_eq_unitSquare θ a hL hi_Cc4]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun uv => ?_)
    dsimp only [C_c]; rw [dirSquareToUnit_unitToDirSquare θ a hL.ne', dirSquareToUnit_unitToDirSquare θ a hL.ne']
  rw [← htarget', tendsto_iff_norm_sub_tendsto_zero]
  have hL4 := tendsto_latCrossCov_L4 hm θ a hL K hδ_pos hδ0
  -- `(∫_{Ω×Ω} |C_r - C_c|)^4 ≤ (L^4)^3 * ∫_{Ω×Ω} (C_r - C_c)^4 → 0`:
  have hL1 : Tendsto (fun r => ∫ xy in Ω ×ˢ Ω, |C_r r xy - C_c xy|) atTop (nhds 0) := by
    have : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ω)) :=
      ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hΩ2fin⟩
    have h4_zero : Tendsto (fun r => (∫ xy in Ω ×ˢ Ω, |C_r r xy - C_c xy|) ^ 4) atTop (nhds 0) := by
      refine squeeze_zero (fun _ => by positivity) (fun r => ?_)
        (by simpa using hL4.const_mul (L ^ 12))
      have hmem : MemLp (fun xy => |C_r r xy - C_c xy|) 4 (volume.restrict (Ω ×ˢ Ω)) :=
        MemLp.of_bound ((hmeas_Cr r).sub hcont_Cc.measurable).abs.aestronglyMeasurable (2 * MK)
          (Eventually.of_forall fun xy => by rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith [hCr_bd r xy, hCc_bd xy]))
      have hvol2 : (volume (Ω ×ˢ Ω)).toReal = L ^ 4 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, volume_dirSquare θ a hL.le,
          ← ENNReal.ofReal_mul (sq_nonneg L), ENNReal.toReal_ofReal (by positivity)]; ring
      have hcs1 : (∫ xy in Ω ×ˢ Ω, |C_r r xy - C_c xy|) ^ 2 ≤
          L ^ 4 * ∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2 := by
        have h := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
          (by constructor <;> norm_num : Real.HolderConjugate 2 2)
          (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => zero_le_one)
          (by simpa using hmem.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)) (memLp_const (1 : ℝ))
        have h1 : (∫ xy in Ω ×ˢ Ω, |C_r r xy - C_c xy|) ≤
            (∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2) ^ ((1 : ℝ) / 2) * (L ^ 4) ^ ((1 : ℝ) / 2) := by
          have hmul1 : ∫ xy in Ω ×ˢ Ω, |C_r r xy - C_c xy| = ∫ xy in Ω ×ˢ Ω, |C_r r xy - C_c xy| * (1 : ℝ) :=
            integral_congr_ae (Eventually.of_forall fun _ => (mul_one _).symm)
          rw [hmul1]; refine h.trans_eq ?_
          congr 1
          · congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only; rw [Real.rpow_two, sq_abs])
          · rw [show (fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (1 : ℝ) ^ (2 : ℝ)) = fun _ => (1 : ℝ) by ext; simp,
              setIntegral_const, Measure.real_def, hvol2, smul_eq_mul, mul_one]
        calc (∫ xy in Ω ×ˢ Ω, |C_r r xy - C_c xy|) ^ 2
            ≤ ((∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2) ^ ((1 : ℝ) / 2) * (L ^ 4) ^ ((1 : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) h1 2
          _ = L ^ 4 * ∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _),
                ← Real.rpow_natCast ((L ^ 4) ^ _), ← Real.rpow_mul (by positivity)]
              norm_num; ring
      have hcs2 : (∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2) ^ 2 ≤
          L ^ 4 * ∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 4 := by
        have hmem2 : MemLp (fun xy => (C_r r xy - C_c xy) ^ 2) 2 (volume.restrict (Ω ×ˢ Ω)) :=
          MemLp.of_bound (((hmeas_Cr r).sub hcont_Cc.measurable).pow_const 2).aestronglyMeasurable ((2 * MK) ^ 2)
            (Eventually.of_forall fun xy => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hCr_bd r xy, hCc_bd xy])) 2)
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
      calc (∫ xy in Ω ×ˢ Ω, |C_r r xy - C_c xy|) ^ 4
          = ((∫ xy in Ω ×ˢ Ω, |C_r r xy - C_c xy|) ^ 2) ^ 2 := by ring
        _ ≤ (L ^ 4 * ∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = L ^ 8 * (∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 2) ^ 2 := by ring
        _ ≤ L ^ 8 * (L ^ 4 * ∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 4) := mul_le_mul_of_nonneg_left hcs2 (by positivity)
        _ = L ^ 12 * ∫ xy in Ω ×ˢ Ω, (C_r r xy - C_c xy) ^ 4 := by ring
    have hcont : ContinuousAt (fun t : ℝ => t ^ ((1 : ℝ) / 4)) 0 :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousAt
    have h0 := hcont.tendsto.comp h4_zero
    rw [Real.zero_rpow (by norm_num)] at h0
    refine h0.congr fun r => ?_
    change ((∫ xy in Ω ×ˢ Ω, |C_r r xy - C_c xy|) ^ 4) ^ ((1 : ℝ) / 4) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => abs_nonneg _)]
    norm_num
  have hev : ∀ᶠ r in atTop, ‖(δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) Ω, ∑ w ∈ latticeSites (δ r) Ω,
        (latCrossCov (δ r) m θ a L K z w) ^ 4 - ∫ xy in Ω ×ˢ Ω, (C_c xy) ^ 4‖ ≤
      MK ^ 4 * ((5 * L ^ 2) * (16 * L * δ r + 16 * (δ r) ^ 2)) +
        4 * MK ^ 3 * ∫ xy in Ω ×ˢ Ω, |C_r r xy - C_c xy| := by
    filter_upwards [hδ0.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < L / 4))] with r hr
    rw [Real.norm_eq_abs, mul_sum_sum_eq_setIntegral_latCell_prod (hδ_pos r) (latticeSites (δ r) Ω)]
    have hstrip := abs_setIntegral_latCells_prod_sub_dirSquare_of_bd θ a hL (hδ_pos r) hr.le
      ((hmeas_Cr r).pow_const 4) (pow_nonneg hMK_nn 4) (fun xy => by
        rw [abs_of_nonneg (by positivity), hpow4]; exact pow_le_pow_left₀ (abs_nonneg _) (hCr_bd r xy) 4)
    have hint_Cr4 : IntegrableOn (fun xy => (C_r r xy) ^ 4) (Ω ×ˢ Ω) volume :=
      (integrableOn_const (C := MK ^ 4) hΩ2fin).mono' ((hmeas_Cr r).pow_const 4).aestronglyMeasurable
        (Eventually.of_forall fun xy => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow4]; exact pow_le_pow_left₀ (abs_nonneg _) (hCr_bd r xy) 4)
    have hint_Cc4 : IntegrableOn (fun xy => (C_c xy) ^ 4) (Ω ×ˢ Ω) volume :=
      (integrableOn_const (C := MK ^ 4) hΩ2fin).mono' (hcont_Cc.measurable.pow_const 4).aestronglyMeasurable
        (Eventually.of_forall fun xy => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow4]; exact pow_le_pow_left₀ (abs_nonneg _) (hCc_bd xy) 4)
    have hint_diff : IntegrableOn (fun xy => |C_r r xy - C_c xy|) (Ω ×ˢ Ω) volume :=
      (integrableOn_const (C := 2 * MK) hΩ2fin).mono' ((hmeas_Cr r).sub hcont_Cc.measurable).abs.aestronglyMeasurable
        (Eventually.of_forall fun xy => by rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith [hCr_bd r xy, hCc_bd xy]))
    have hint_core : |(∫ xy in Ω ×ˢ Ω, (C_r r xy) ^ 4) - ∫ xy in Ω ×ˢ Ω, (C_c xy) ^ 4| ≤
        4 * MK ^ 3 * ∫ xy in Ω ×ˢ Ω, |C_r r xy - C_c xy| := by
      rw [← integral_sub hint_Cr4 hint_Cc4, ← integral_const_mul]
      have hi_l : Integrable (fun xy => |(C_r r xy) ^ 4 - (C_c xy) ^ 4|) (volume.restrict (Ω ×ˢ Ω)) :=
        (hint_Cr4.sub hint_Cc4).abs
      have hi_r : Integrable (fun xy => 4 * MK ^ 3 * |C_r r xy - C_c xy|) (volume.restrict (Ω ×ˢ Ω)) :=
        hint_diff.const_mul (4 * MK ^ 3)
      refine abs_integral_le_integral_abs.trans (integral_mono hi_l hi_r fun xy => ?_)
      have hfac : (C_r r xy) ^ 4 - (C_c xy) ^ 4 =
          (C_r r xy - C_c xy) * ((C_r r xy) ^ 3 + (C_r r xy) ^ 2 * C_c xy + C_r r xy * (C_c xy) ^ 2 + (C_c xy) ^ 3) := by ring
      rw [hfac, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have ha := hCr_bd r xy; have hb := hCc_bd xy
      have h3 : |(C_r r xy) ^ 3| ≤ MK ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha 3
      have h21 : |(C_r r xy) ^ 2 * C_c xy| ≤ MK ^ 3 := by
        rw [abs_mul, abs_pow]
        exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha 2) hb (abs_nonneg _) (sq_nonneg MK)).trans_eq (by ring)
      have h12 : |C_r r xy * (C_c xy) ^ 2| ≤ MK ^ 3 := by
        rw [abs_mul, abs_pow]
        exact (mul_le_mul ha (pow_le_pow_left₀ (abs_nonneg _) hb 2) (by positivity) hMK_nn).trans_eq (by ring)
      have h03 : |(C_c xy) ^ 3| ≤ MK ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hb 3
      calc |(C_r r xy) ^ 3 + (C_r r xy) ^ 2 * C_c xy + C_r r xy * (C_c xy) ^ 2 + (C_c xy) ^ 3|
          ≤ |(C_r r xy) ^ 3 + (C_r r xy) ^ 2 * C_c xy + C_r r xy * (C_c xy) ^ 2| + |(C_c xy) ^ 3| := abs_add_le _ _
        _ ≤ |(C_r r xy) ^ 3 + (C_r r xy) ^ 2 * C_c xy| + |C_r r xy * (C_c xy) ^ 2| + |(C_c xy) ^ 3| := by linarith [abs_add_le ((C_r r xy) ^ 3 + (C_r r xy) ^ 2 * C_c xy) (C_r r xy * (C_c xy) ^ 2)]
        _ ≤ |(C_r r xy) ^ 3| + |(C_r r xy) ^ 2 * C_c xy| + |C_r r xy * (C_c xy) ^ 2| + |(C_c xy) ^ 3| := by linarith [abs_add_le ((C_r r xy) ^ 3) ((C_r r xy) ^ 2 * C_c xy)]
        _ ≤ 4 * MK ^ 3 := by linarith
    have htri := abs_sub_le (∫ xy in latCellUnion (δ r) (latticeSites (δ r) Ω) ×ˢ
        latCellUnion (δ r) (latticeSites (δ r) Ω), (C_r r xy) ^ 4)
      (∫ xy in Ω ×ˢ Ω, (C_r r xy) ^ 4) (∫ xy in Ω ×ˢ Ω, (C_c xy) ^ 4)
    linarith
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hev ?_
  have hstrip0 : Tendsto (fun r => MK ^ 4 * ((5 * L ^ 2) * (16 * L * δ r + 16 * (δ r) ^ 2))) atTop (nhds 0) := by
    simpa using (((hδ0.const_mul (16 * L)).add ((hδ0.pow 2).const_mul 16)).const_mul (5 * L ^ 2)).const_mul (MK ^ 4)
  simpa using hstrip0.add (hL1.const_mul (4 * MK ^ 3))


end

end SymmetryPhysics.QFT2D.Phi42D
