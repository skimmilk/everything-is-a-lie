/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDCell
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDDirCov

/-!
# Discrete-to-Continuum Wick-Shift Sum Convergence and Rotated-Square `L^p` Bridges

Provides shared `L^p` pushforward and boundary-strip helpers on `dirSquare θ a L` together with
discrete-to-continuum convergence of Wick-shift sums:

1. `map_unitToDirSquare_restrict`, `ae_dirWickShift_eq_rotSquare`, `ae_dirGreen_eq_rotSquare`,
   `memLp_rotSquareWickShift_two`, `memLp_rotSquareDirichletGreen_four`.
2. `tendsto_mul_rpow_log_zero`, `volume_prod_sdiff_le`, `latticeDirichletGreenRegion_eq_zero_of_notMem`,
   `latticeScale_floor_mem_closedBall`.
3. `tendsto_latSum_wickShift_mul` and `tendsto_latSum_wickShift_sq`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Classical
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Shared Pushforward, `L^p`, and Boundary-Strip Helpers -/

theorem measurable_unitToDirSquare (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) :
    Measurable (unitToDirSquare θ a L) :=
  ((euclidIsomHomeomorph θ a).continuous.comp
    ((continuous_const.mul (continuous_fst.sub continuous_const)).prodMk
      (continuous_const.mul (continuous_snd.sub continuous_const)))).measurable

theorem measurable_dirSquareToUnit (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) :
    Measurable (dirSquareToUnit θ a L) := by
  unfold dirSquareToUnit
  have h1 : Continuous (fun x : ℝ × ℝ => rot2D (-θ) (x.1 - a.1, x.2 - a.2)) :=
    (rot2DHomeomorph (-θ)).continuous.comp ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const))
  exact (((continuous_fst.comp h1).div_const L).add continuous_const |>.prodMk
    (((continuous_snd.comp h1).div_const L).add continuous_const)).measurable

/-- Measurable equivalence `unitToDirSquare θ a L : ℝ² ≃ᵐ ℝ²` for `L > 0`. -/
def unitToDirSquareEquiv (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun := unitToDirSquare θ a L
  invFun := dirSquareToUnit θ a L
  left_inv := dirSquareToUnit_unitToDirSquare θ a hL.ne'
  right_inv := unitToDirSquare_dirSquareToUnit θ a hL.ne'
  measurable_toFun := ((euclidIsomHomeomorph θ a).continuous.comp
    ((continuous_const.mul (continuous_fst.sub continuous_const)).prodMk
      (continuous_const.mul (continuous_snd.sub continuous_const)))).measurable
  measurable_invFun := measurable_dirSquareToUnit θ a L

theorem unitToDirSquareEquiv_apply (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L) (u : ℝ × ℝ) :
    unitToDirSquareEquiv θ a hL u = unitToDirSquare θ a L u := rfl

theorem map_unitToDirSquare_restrict (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L) :
    Measure.map (unitToDirSquareEquiv θ a hL) (volume.restrict unitSquare) =
      ENNReal.ofReal (L ^ 2)⁻¹ • volume.restrict (dirSquare θ a L) := by
  let Φ := unitToDirSquareEquiv θ a hL
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply Φ.measurable hs, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    Measure.restrict_apply (Φ.measurable hs)]
  have h1 := integral_dirSquare_eq_unitSquare θ a hL (s.indicator (fun _ => (1 : ℝ)))
  rw [setIntegral_indicator hs, setIntegral_const, Measure.real_def, smul_eq_mul, mul_one] at h1
  have h2 : (fun u : ℝ × ℝ => s.indicator (fun _ => (1 : ℝ)) (unitToDirSquare θ a L u)) =
      (Φ ⁻¹' s).indicator (fun _ => (1 : ℝ)) := funext fun u => by
    change s.indicator (fun _ => (1 : ℝ)) (Φ u) = (Φ ⁻¹' s).indicator (fun _ => (1 : ℝ)) u
    by_cases hu : Φ u ∈ s <;> simp [hu]
  rw [h2, setIntegral_indicator (Φ.measurable hs), setIntegral_const, Measure.real_def, smul_eq_mul, mul_one] at h1
  have hfin1 : volume (s ∩ dirSquare θ a L) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by rw [volume_dirSquare θ a hL.le]; exact ENNReal.ofReal_lt_top)).ne
  have hfin2 : volume (Φ ⁻¹' s ∩ unitSquare) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by rw [volume_unitSquare]; exact ENNReal.one_lt_top)).ne
  rw [Set.inter_comm (dirSquare θ a L) s, Set.inter_comm unitSquare (Φ ⁻¹' s)] at h1
  rw [← ENNReal.ofReal_toReal hfin2, ← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [h1]; field_simp [hL.ne']

theorem map_unitToDirSquare_prod_restrict (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L) :
    Measure.map (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => (unitToDirSquare θ a L uv.1, unitToDirSquare θ a L uv.2))
      (volume.restrict (unitSquare ×ˢ unitSquare)) =
      ENNReal.ofReal (L ^ 4)⁻¹ • volume.restrict (dirSquare θ a L ×ˢ dirSquare θ a L) := by
  let Φ := unitToDirSquareEquiv θ a hL
  have hfun : (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => (unitToDirSquare θ a L uv.1, unitToDirSquare θ a L uv.2)) =
      Prod.map Φ Φ := funext fun _ => rfl
  rw [hfun, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    ← Measure.map_prod_map _ _ Φ.measurable Φ.measurable, map_unitToDirSquare_restrict θ a hL,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

theorem tendsto_mul_rpow_log_zero {p : ℕ} (hp : p ≤ 4) {δ : ℕ → ℝ}
    (hδ_pos : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => δ r * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ p) atTop (nhds 0) := by
  have hev : ∀ᶠ r in atTop, δ r * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ p ≤
      (9 : ℝ) ^ p * (δ r) ^ ((1 : ℝ) / 2) := by
    filter_upwards [hδ0.eventually (ge_mem_nhds zero_lt_one)] with r hr1
    have hδp := hδ_pos r
    have hge1 : (1 : ℝ) ≤ (δ r) ^ (-(1 : ℝ) / 8) := by
      rw [show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring, Real.rpow_neg hδp.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hδp _)).mpr (Real.rpow_le_one hδp.le hr1 (by norm_num))
    have hbase : 1 + 8 * (δ r) ^ (-(1 : ℝ) / 8) ≤ 9 * (δ r) ^ (-(1 : ℝ) / 8) := by linarith
    have hpow : (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ p ≤ (9 : ℝ) ^ p * (δ r) ^ (-(p : ℝ) / 8) := by
      calc (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ p
          ≤ (9 * (δ r) ^ (-(1 : ℝ) / 8)) ^ p := pow_le_pow_left₀ (by positivity) hbase p
        _ = (9 : ℝ) ^ p * ((δ r) ^ (-(1 : ℝ) / 8)) ^ p := mul_pow _ _ p
        _ = (9 : ℝ) ^ p * (δ r) ^ (-(p : ℝ) / 8) := by
            rw [← Real.rpow_natCast ((δ r) ^ _), ← Real.rpow_mul hδp.le]; congr 2; ring
    have hexp : δ r * (δ r) ^ (-(p : ℝ) / 8) ≤ (δ r) ^ ((1 : ℝ) / 2) := by
      rw [show δ r * (δ r) ^ (-(p : ℝ) / 8) = (δ r) ^ (1 + -(p : ℝ) / 8) by
        rw [Real.rpow_add hδp, Real.rpow_one]]
      refine Real.rpow_le_rpow_of_exponent_ge hδp hr1 ?_
      have hp4 : (p : ℝ) ≤ 4 := by exact_mod_cast hp
      linarith
    calc δ r * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ p
        ≤ δ r * ((9 : ℝ) ^ p * (δ r) ^ (-(p : ℝ) / 8)) := mul_le_mul_of_nonneg_left hpow hδp.le
      _ = (9 : ℝ) ^ p * (δ r * (δ r) ^ (-(p : ℝ) / 8)) := by ring
      _ ≤ (9 : ℝ) ^ p * (δ r) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hexp (by positivity)
  refine squeeze_zero' (Eventually.of_forall fun r => mul_nonneg (hδ_pos r).le (by positivity [hδ_pos r])) hev ?_
  have hlim := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp hδ0
  simp only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hlim
  simpa using hlim.const_mul ((9 : ℝ) ^ p)

theorem ae_dirWickShift_eq_rotSquare {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L) :
    ∀ᵐ x ∂(volume.restrict (dirSquare θ a L)),
      rotSquareWickShift m θ (dirSquareCorner θ a L) L x = dirWickShiftUnit (L * m) (dirSquareToUnit θ a L x) := by
  filter_upwards [ae_restrict_mem (isOpen_dirSquare θ a L).measurableSet] with x hx
  rw [← dirWickShift_eq_rotSquareWickShift hm θ a hL hx, dirWickShift, if_pos hx]

theorem ae_dirGreen_eq_rotSquare {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L) :
    ∀ᵐ xy ∂(volume.restrict (dirSquare θ a L ×ˢ dirSquare θ a L)),
      rotSquareDirichletGreen m θ (dirSquareCorner θ a L) L xy.1 xy.2 =
        dirGreenKernelUnit (L * m) (dirSquareToUnit θ a L xy.1) (dirSquareToUnit θ a L xy.2) := by
  have hae_ne : ∀ᵐ xy ∂(volume.restrict (dirSquare θ a L ×ˢ dirSquare θ a L)), xy.1.1 ≠ xy.2.1 := by
    have hzero : volume {xy : (ℝ × ℝ) × (ℝ × ℝ) | xy.1.1 = xy.2.1} = 0 := by
      have hmeas : MeasurableSet {xy : (ℝ × ℝ) × (ℝ × ℝ) | xy.1.1 = xy.2.1} :=
        measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
      have hsec : ∀ x : ℝ × ℝ, Prod.mk x ⁻¹' {xy : (ℝ × ℝ) × (ℝ × ℝ) | xy.1.1 = xy.2.1} = {x.1} ×ˢ Set.univ :=
        fun x => by ext y; simp [eq_comm]
      rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
      simp_rw [hsec, Measure.volume_eq_prod, Measure.prod_prod]; simp
    exact ae_restrict_of_ae (by rw [ae_iff]; simpa using hzero)
  filter_upwards [ae_restrict_mem ((isOpen_dirSquare θ a L).measurableSet.prod (isOpen_dirSquare θ a L).measurableSet),
    hae_ne] with xy hxy hne
  have hneq : xy.1 ≠ xy.2 := fun h => hne (congrArg Prod.fst h)
  rw [← dirGreenKernel_eq_rotSquareDirichletGreen hm θ a hL hxy.1 hxy.2 hneq, dirGreenKernel, if_pos ⟨hxy.1, hxy.2⟩]

theorem memLp_rotSquareWickShift_two {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L) :
    MemLp (rotSquareWickShift m θ (dirSquareCorner θ a L) L) 2 (volume.restrict (dirSquare θ a L)) := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hδ := dirWickShiftUnit_integrableOn_sq hLm
  let Φ := unitToDirSquareEquiv θ a hL
  have hmap := map_unitToDirSquare_restrict θ a hL
  have hmeas : Measurable (fun x : ℝ × ℝ => dirWickShiftUnit (L * m) (dirSquareToUnit θ a L x)) :=
    hδ.1.comp Φ.symm.measurable
  have hlint_eq : ∫⁻ x in dirSquare θ a L, ENNReal.ofReal ((dirWickShiftUnit (L * m) (dirSquareToUnit θ a L x)) ^ 2) =
      ENNReal.ofReal (L ^ 2) * ∫⁻ u in unitSquare, ENNReal.ofReal ((dirWickShiftUnit (L * m) u) ^ 2) := by
    have hfm : Measurable (fun x : ℝ × ℝ => ENNReal.ofReal ((dirWickShiftUnit (L * m) (dirSquareToUnit θ a L x)) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hmeas.pow_const 2)
    have h1 := lintegral_map hfm Φ.measurable (μ := volume.restrict unitSquare)
    rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
    have hcomp : (fun u : ℝ × ℝ => ENNReal.ofReal ((dirWickShiftUnit (L * m) (dirSquareToUnit θ a L (Φ u))) ^ 2)) =
        fun u => ENNReal.ofReal ((dirWickShiftUnit (L * m) u) ^ 2) := funext fun u => by
      change ENNReal.ofReal ((dirWickShiftUnit (L * m) (dirSquareToUnit θ a L (unitToDirSquare θ a L u))) ^ 2) = _
      rw [dirSquareToUnit_unitToDirSquare θ a hL.ne']
    rw [hcomp] at h1
    have hmul := congrArg (ENNReal.ofReal (L ^ 2) * ·) h1
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg L), mul_inv_cancel₀ (sq_pos_of_pos hL).ne',
      ENNReal.ofReal_one, one_mul] at hmul
    exact hmul
  have hint_unit : IntegrableOn (fun x => (dirWickShiftUnit (L * m) (dirSquareToUnit θ a L x)) ^ 2)
      (dirSquare θ a L) volume := by
    refine ⟨(hmeas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (∫⁻ x in dirSquare θ a L, ‖(dirWickShiftUnit (L * m) (dirSquareToUnit θ a L x)) ^ 2‖ₑ) =
        ∫⁻ x in dirSquare θ a L, ENNReal.ofReal ((dirWickShiftUnit (L * m) (dirSquareToUnit θ a L x)) ^ 2) from
      lintegral_congr fun _ => Real.enorm_eq_ofReal (sq_nonneg _), hlint_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hδ.2.2 (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hae : (fun x => dirWickShiftUnit (L * m) (dirSquareToUnit θ a L x)) =ᵐ[volume.restrict (dirSquare θ a L)]
      rotSquareWickShift m θ (dirSquareCorner θ a L) L :=
    (ae_dirWickShift_eq_rotSquare hm θ a hL).mono fun _ h => h.symm
  refine (memLp_two_iff_integrable_sq (hmeas.aestronglyMeasurable.congr hae)).mpr ?_
  exact hint_unit.congr (hae.mono fun x h => by dsimp only at h; dsimp only; rw [h])

private lemma memLp_dirGreenKernelUnit_four {m : ℝ} (hm : 0 < m) :
    MemLp (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirGreenKernelUnit m uv.1 uv.2) 4
      (volume.restrict (unitSquare ×ˢ unitSquare)) := by
  have hG4 := (tendsto_dirCov_L4 hm).2.1
  refine ⟨(measurable_dirGreenKernelUnit m).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  simp_rw [h4, Real.enorm_eq_ofReal_abs, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (abs_nonneg _),
    show ∀ t : ℝ, |t| ^ 4 = t ^ 4 from fun t => by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
  rw [← ofReal_integral_eq_lintegral_ofReal hG4 (Eventually.of_forall fun _ => by positivity)]
  exact ENNReal.ofReal_lt_top

private lemma measurable_dirGreenKernelUnit_comp (m θ : ℝ) (a : ℝ × ℝ) (L : ℝ) :
    Measurable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) =>
      dirGreenKernelUnit (L * m) (dirSquareToUnit θ a L xy.1) (dirSquareToUnit θ a L xy.2)) := by
  have h1 : Measurable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) =>
      (dirSquareToUnit θ a L xy.1, dirSquareToUnit θ a L xy.2)) :=
    ((measurable_dirSquareToUnit θ a L).comp measurable_fst).prodMk
      ((measurable_dirSquareToUnit θ a L).comp measurable_snd)
  have h2 := (measurable_dirGreenKernelUnit (L * m)).comp h1
  exact h2

theorem memLp_rotSquareDirichletGreen_four {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L) :
    MemLp (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => rotSquareDirichletGreen m θ (dirSquareCorner θ a L) L xy.1 xy.2) 4
      (volume.restrict (dirSquare θ a L ×ˢ dirSquare θ a L)) := by
  have hU := memLp_dirGreenKernelUnit_four (mul_pos hL hm)
  let g : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun uv => (unitToDirSquare θ a L uv.1, unitToDirSquare θ a L uv.2)
  have hgm : Measurable g :=
    ((measurable_unitToDirSquare θ a L).comp measurable_fst).prodMk ((measurable_unitToDirSquare θ a L).comp measurable_snd)
  have hmeas_G := measurable_dirGreenKernelUnit_comp m θ a L
  have hmap_mem : MemLp (fun xy : (ℝ × ℝ) × (ℝ × ℝ) =>
      dirGreenKernelUnit (L * m) (dirSquareToUnit θ a L xy.1) (dirSquareToUnit θ a L xy.2)) 4
      (Measure.map g (volume.restrict (unitSquare ×ˢ unitSquare))) := by
    rw [memLp_map_measure_iff hmeas_G.aestronglyMeasurable hgm.aemeasurable]
    have hcomp : ((fun xy : (ℝ × ℝ) × (ℝ × ℝ) =>
        dirGreenKernelUnit (L * m) (dirSquareToUnit θ a L xy.1) (dirSquareToUnit θ a L xy.2)) ∘ g) =
        fun uv => dirGreenKernelUnit (L * m) uv.1 uv.2 := funext fun uv => by
      dsimp only [Function.comp_apply, g]
      rw [dirSquareToUnit_unitToDirSquare θ a hL.ne', dirSquareToUnit_unitToDirSquare θ a hL.ne']
    rwa [hcomp]
  have hvol_eq : volume.restrict (dirSquare θ a L ×ˢ dirSquare θ a L) =
      ENNReal.ofReal (L ^ 4) • Measure.map g (volume.restrict (unitSquare ×ˢ unitSquare)) := by
    rw [map_unitToDirSquare_prod_restrict θ a hL, smul_smul, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity : L ^ 4 ≠ 0), ENNReal.ofReal_one, one_smul]
  have hdir_mem : MemLp (fun xy : (ℝ × ℝ) × (ℝ × ℝ) =>
      dirGreenKernelUnit (L * m) (dirSquareToUnit θ a L xy.1) (dirSquareToUnit θ a L xy.2)) 4
      (volume.restrict (dirSquare θ a L ×ˢ dirSquare θ a L)) := by
    rw [hvol_eq]
    exact hmap_mem.smul_measure ENNReal.ofReal_ne_top
  exact hdir_mem.ae_eq ((ae_dirGreen_eq_rotSquare hm θ a hL).mono fun _ h => h.symm)

theorem volume_prod_sdiff_le {A B : Set (ℝ × ℝ)} {vA vB vd : ℝ}
    (_hvA : 0 ≤ vA) (hvB : 0 ≤ vB) (hvd : 0 ≤ vd)
    (hA : volume A ≤ ENNReal.ofReal vA) (hB : volume B ≤ ENNReal.ofReal vB)
    (hd : volume (A \ B) ≤ ENNReal.ofReal vd) :
    volume ((A ×ˢ A) \ (B ×ˢ B)) ≤ ENNReal.ofReal ((vA + vB) * vd) := by
  have hsub : (A ×ˢ A) \ (B ×ˢ B) ⊆ ((A \ B) ×ˢ A) ∪ (B ×ˢ (A \ B)) := by
    rintro ⟨x, y⟩ ⟨⟨hxA, hyA⟩, hnot⟩
    by_cases hxB : x ∈ B
    · exact Or.inr ⟨hxB, hyA, fun hyB => hnot ⟨hxB, hyB⟩⟩
    · exact Or.inl ⟨⟨hxA, hxB⟩, hyA⟩
  calc volume ((A ×ˢ A) \ (B ×ˢ B))
      ≤ volume (((A \ B) ×ˢ A) ∪ (B ×ˢ (A \ B))) := measure_mono hsub
    _ ≤ volume ((A \ B) ×ˢ A) + volume (B ×ˢ (A \ B)) := measure_union_le _ _
    _ = volume (A \ B) * volume A + volume B * volume (A \ B) := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
    _ ≤ ENNReal.ofReal vd * ENNReal.ofReal vA + ENNReal.ofReal vB * ENNReal.ofReal vd :=
          add_le_add (mul_le_mul' hd hA) (mul_le_mul' hB hd)
    _ = ENNReal.ofReal ((vA + vB) * vd) := by
          rw [← ENNReal.ofReal_mul hvd, ← ENNReal.ofReal_mul hvB, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

theorem latticeDirichletGreenRegion_eq_zero_of_notMem {δ m : ℝ} {Ω : Set (ℝ × ℝ)} {z w : ℤ × ℤ}
    (h : z ∉ latticeSites δ Ω ∨ w ∉ latticeSites δ Ω) :
    latticeDirichletGreenRegion δ m Ω z w = 0 := by
  unfold latticeDirichletGreenRegion latticeDirichletGreen
  have h0 : ∀ n : ℕ, (4 + δ ^ 2 * m ^ 2)⁻¹ ^ (n + 1) * walkCount (latticeSites δ Ω) n z w = 0 := fun n => by
    have hw : walkCount (latticeSites δ Ω) n z w = 0 := by
      induction n generalizing z with
      | zero =>
        unfold walkCount
        rcases h with hz | hw
        · simp [hz]
        · by_cases hzw : z = w
          · subst hzw; simp [hw]
          · simp [hzw]
      | succ k ih =>
        unfold walkCount
        rcases h with hz | hw
        · simp [hz]
        · split_ifs
          · exact Finset.sum_eq_zero fun e _ => ih (Or.inr hw)
          · rfl
    rw [hw, mul_zero]
  simp_rw [h0]; exact tsum_zero

theorem latticeScale_floor_mem_closedBall {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {x : ℝ × ℝ} (hx : x ∈ Metric.closedBall (0 : ℝ × ℝ) R) :
    latticeScale δ (latticeFloor δ x) ∈ Metric.closedBall (0 : ℝ × ℝ) (R + 4) := by
  have hxR : dist x (0 : ℝ × ℝ) ≤ R := Metric.mem_closedBall.mp hx
  have h1 := euclidNorm2D_sub_latticeScale_floor_le hδ x
  have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq2 : Real.sqrt 2 * δ ≤ 2 := by nlinarith
  have hdist_fl : dist (latticeScale δ (latticeFloor δ x)) x ≤ 2 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le ?_ ?_
    · rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (by linarith [sq_nonneg (x.2 - (latticeScale δ (latticeFloor δ x)).2)])).trans (h1.trans hsq2)
    · rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (by linarith [sq_nonneg (x.1 - (latticeScale δ (latticeFloor δ x)).1)])).trans (h1.trans hsq2)
  exact Metric.mem_closedBall.mpr ((dist_triangle _ x _).trans (by linarith))

private lemma setIntegral_latCells_sub_dirSquare (θ : ℝ) (a : ℝ × ℝ) {L δ : ℝ} (hL : 0 < L)
    (hδ : 0 < δ) (hδL : δ ≤ L / 4) {F : ℝ × ℝ → ℝ} (hFm : Measurable F) {B : ℝ} (hB : 0 ≤ B)
    (hF_bd : ∀ x ∈ latCellUnion δ (latticeSites δ (dirSquare θ a L)) ∪ dirSquare θ a L, |F x| ≤ B) :
    |(∫ x in latCellUnion δ (latticeSites δ (dirSquare θ a L)), F x) - ∫ x in dirSquare θ a L, F x| ≤
      B * (16 * L * δ + 16 * δ ^ 2) := by
  let Ω := dirSquare θ a L
  let S := latCellUnion δ (latticeSites δ Ω)
  have hvol := volume_latCells_diff_rotSquare_le θ (dirSquareCorner θ a L) hL hδ hδL
  rw [← dirSquare_eq_rotSquare θ a L] at hvol
  have hΩfin : volume Ω ≠ ⊤ := by rw [volume_dirSquare θ a hL.le]; exact ENNReal.ofReal_ne_top
  have hfin_S : volume S ≠ ⊤ := by
    rw [show S = (S ∩ Ω) ∪ (S \ Ω) by ext x; by_cases h : x ∈ Ω <;> simp]
    exact (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr
      ⟨lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by rw [volume_dirSquare θ a hL.le]; exact ENNReal.ofReal_lt_top),
       lt_of_le_of_lt hvol.1 ENNReal.ofReal_lt_top⟩)).ne
  have hint_S : IntegrableOn F S volume :=
    (integrableOn_const (C := B) hfin_S).mono' hFm.aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_latCellUnion _ _)).mono fun x hx => by rw [Real.norm_eq_abs]; exact hF_bd x (Or.inl hx))
  have hint_Ω : IntegrableOn F Ω volume :=
    (integrableOn_const (C := B) hΩfin).mono' hFm.aestronglyMeasurable
      ((ae_restrict_mem (isOpen_dirSquare θ a L).measurableSet).mono fun x hx => by rw [Real.norm_eq_abs]; exact hF_bd x (Or.inr hx))
  have hsplitS : ∫ x in S, F x = (∫ x in S ∩ Ω, F x) + ∫ x in S \ Ω, F x := by
    rw [← setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)
      ((measurableSet_latCellUnion _ _).diff (isOpen_dirSquare θ a L).measurableSet)
      (hint_S.mono_set Set.inter_subset_left) (hint_S.mono_set Set.sdiff_subset), Set.inter_union_sdiff]
  have hsplitΩ : ∫ x in Ω, F x = (∫ x in S ∩ Ω, F x) + ∫ x in Ω \ S, F x := by
    rw [← setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1)
      ((isOpen_dirSquare θ a L).measurableSet.diff (measurableSet_latCellUnion _ _))
      (hint_Ω.mono_set Set.inter_subset_right) (hint_Ω.mono_set Set.sdiff_subset),
      Set.inter_comm S Ω, Set.inter_union_sdiff]
  rw [hsplitS, hsplitΩ, add_sub_add_left_eq_sub]
  have hb1 : |∫ x in S \ Ω, F x| ≤ B * (8 * L * δ + 16 * δ ^ 2) := by
    calc |∫ x in S \ Ω, F x| ≤ ∫ x in S \ Ω, |F x| := abs_integral_le_integral_abs
      _ ≤ ∫ _x in S \ Ω, B := setIntegral_mono_on (hint_S.mono_set Set.sdiff_subset).abs
          (integrableOn_const (lt_of_le_of_lt hvol.1 ENNReal.ofReal_lt_top).ne)
          ((measurableSet_latCellUnion _ _).diff (isOpen_dirSquare θ a L).measurableSet) fun x hx => hF_bd x (Or.inl hx.1)
      _ = B * (volume (S \ Ω)).toReal := by rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
      _ ≤ B * (8 * L * δ + 16 * δ ^ 2) := mul_le_mul_of_nonneg_left
          ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol.1).trans_eq (ENNReal.toReal_ofReal (by positivity))) hB
  have hb2 : |∫ x in Ω \ S, F x| ≤ B * (8 * L * δ) := by
    calc |∫ x in Ω \ S, F x| ≤ ∫ x in Ω \ S, |F x| := abs_integral_le_integral_abs
      _ ≤ ∫ _x in Ω \ S, B := setIntegral_mono_on (hint_Ω.mono_set Set.sdiff_subset).abs
          (integrableOn_const (lt_of_le_of_lt hvol.2 ENNReal.ofReal_lt_top).ne)
          ((isOpen_dirSquare θ a L).measurableSet.diff (measurableSet_latCellUnion _ _)) fun x hx => hF_bd x (Or.inr hx.1)
      _ = B * (volume (Ω \ S)).toReal := by rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
      _ ≤ B * (8 * L * δ) := mul_le_mul_of_nonneg_left
          ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol.2).trans_eq (ENNReal.toReal_ofReal (by positivity))) hB
  exact (abs_sub _ _).trans (by linarith)

/-! ### 2. Discrete-to-Continuum Wick-Shift Sum Convergence -/

/-- Convergence of `δ_r² ∑_{z ∈ Λ_r} w_r(z) * g(δ_r z) → L² ∫_U δC_unit(u) g(Φ⁻¹ u) du`. -/
theorem tendsto_latSum_wickShift_mul {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    {δ : ℕ → ℝ} (hδ_pos : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => (δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
        latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z * g (latticeScale (δ r) z))
      atTop (nhds (L ^ 2 * ∫ u in unitSquare, dirWickShiftUnit (L * m) u * g (unitToDirSquare θ a L u))) := by
  let c := dirSquareCorner θ a L
  let Ω := dirSquare θ a L
  have hΩ_eq : Ω = rotSquare θ c L := dirSquare_eq_rotSquare θ a L
  have hΩb : Bornology.IsBounded Ω := isBounded_dirSquare θ a L
  have hΩfin : volume Ω ≠ ⊤ := by rw [volume_dirSquare θ a hL.le]; exact ENNReal.ofReal_ne_top
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ × ℝ) (R + 4)).exists_bound_of_continuousOn hg.continuousOn
  set M0 : ℝ := max M 0
  have hM0_nn : 0 ≤ M0 := le_max_right _ _
  let w_r : ℕ → ℝ × ℝ → ℝ := fun r x =>
    latticeWickShift (δ r) m (latticeSites (δ r) Ω) (latticeFloor (δ r) x)
  let g_r : ℕ → ℝ × ℝ → ℝ := fun r x => g (latticeScale (δ r) (latticeFloor (δ r) x))
  let w_c : ℝ × ℝ → ℝ := rotSquareWickShift m θ c L
  have hmeas_fl : ∀ r, Measurable (latticeFloor (δ r)) := fun r =>
    (Int.measurable_floor.comp (measurable_fst.div_const _)).prodMk (Int.measurable_floor.comp (measurable_snd.div_const _))
  have hmeas_wr : ∀ r, Measurable (w_r r) := fun r =>
    (measurable_of_countable (latticeWickShift (δ r) m (latticeSites (δ r) Ω))).comp (hmeas_fl r)
  have hmeas_gr : ∀ r, Measurable (g_r r) := fun r =>
    hg.measurable.comp ((measurable_of_countable (latticeScale (δ r))).comp (hmeas_fl r))
  have hwc_mem : MemLp w_c 2 (volume.restrict Ω) := memLp_rotSquareWickShift_two hm θ a hL
  have hg_mem : MemLp g 2 (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
      (((hg.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ × ℝ) (R + 4))).mono_set
        (hR.trans (Metric.closedBall_subset_closedBall (by linarith))))
  have hwr_le : ∀ r x, 0 ≤ w_r r x ∧ w_r r x ≤ freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) := fun r x =>
    ⟨latticeWickShift_nonneg (hδ_pos r) hm _ _,
     (show latticeWickShift (δ r) m (latticeSites (δ r) Ω) (latticeFloor (δ r) x) ≤ freeLatticeGreen (δ r) m 0 by
       unfold latticeWickShift; linarith [latticeDirichletGreen_nonneg (hδ_pos r) hm (latticeSites (δ r) Ω) (latticeFloor (δ r) x) (latticeFloor (δ r) x)]).trans
       (freeLatticeGreen_zero_le_rpow (hδ_pos r) hm)⟩
  have hTarget_eq : L ^ 2 * ∫ u in unitSquare, dirWickShiftUnit (L * m) u * g (unitToDirSquare θ a L u) =
      ∫ x in Ω, w_c x * g x := by
    have hae : (fun x => w_c x * g x) =ᵐ[volume.restrict Ω] fun x => dirWickShiftUnit (L * m) (dirSquareToUnit θ a L x) * g x :=
      (ae_dirWickShift_eq_rotSquare hm θ a hL).mono fun x hx => by dsimp only [w_c]; rw [hx]
    rw [integral_congr_ae hae, integral_dirSquare_eq_unitSquare θ a hL]
    simp_rw [dirSquareToUnit_unitToDirSquare θ a hL.ne']
  rw [hTarget_eq]
  have hΩ_conv : Tendsto (fun r => ∫ x in Ω, w_r r x * g_r r x) atTop (nhds (∫ x in Ω, w_c x * g x)) := by
    have hw_L2 : Tendsto (fun r => ∫ x in Ω, (w_r r x - w_c x) ^ 2) atTop (nhds 0) := by
      have h := tendsto_latticeWickShift_rotSquare_L2 hm hL (θ := θ) (a := c) hδ_pos hδ0
      exact h.congr fun r => by simp_rw [← hΩ_eq, sq_abs]; rfl
    have hg_L2 : Tendsto (fun r => ∫ x in Ω, (g_r r x - g x) ^ 2) atTop (nhds 0) := by
      have hev : ∀ᶠ r in atTop, δ r ≤ 1 := hδ0.eventually (ge_mem_nhds zero_lt_one)
      have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * M0) ^ 2)
        (Eventually.of_forall fun r => (((hmeas_gr r).sub hg.measurable).pow_const 2).aestronglyMeasurable)
        (hev.mono fun r hr => (ae_restrict_mem (isOpen_dirSquare θ a L).measurableSet).mono fun x hx => by
          have hx_b := Metric.closedBall_subset_closedBall (by linarith : R ≤ R + 4) (hR hx)
          have hfl_b := latticeScale_floor_mem_closedBall (hδ_pos r) hr (hR hx)
          change ‖(g_r r x - g x) ^ 2‖ ≤ (2 * M0) ^ 2
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h1 : |g_r r x| ≤ M0 := (by simpa [Real.norm_eq_abs] using hM _ hfl_b : |g_r r x| ≤ M).trans (le_max_left _ _)
          have h2 : |g x| ≤ M0 := (by simpa [Real.norm_eq_abs] using hM _ hx_b : |g x| ≤ M).trans (le_max_left _ _)
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2)
        (integrableOn_const hΩfin) (Eventually.of_forall fun x => by
          simpa using ((hg.continuousAt.tendsto.comp (tendsto_latticeScale_floor hδ_pos hδ0 x)).sub_const (g x)).pow 2)
      simpa using hlim
    have hbd : ∀ᶠ r in atTop, |(∫ x in Ω, w_r r x * g_r r x) - ∫ x in Ω, w_c x * g x| ≤
        Real.sqrt (∫ x in Ω, (w_r r x - w_c x) ^ 2) * (M0 * L) +
          Real.sqrt (∫ x in Ω, (w_c x) ^ 2) * Real.sqrt (∫ x in Ω, (g_r r x - g x) ^ 2) := by
      filter_upwards [hδ0.eventually (ge_mem_nhds zero_lt_one)] with r hr1
      have hgr_le : ∀ᵐ x ∂(volume.restrict Ω), |g_r r x| ≤ M0 :=
        (ae_restrict_mem (isOpen_dirSquare θ a L).measurableSet).mono fun x hx =>
          (by simpa [Real.norm_eq_abs] using hM _ (latticeScale_floor_mem_closedBall (hδ_pos r) hr1 (hR hx)) : |g_r r x| ≤ M).trans (le_max_left _ _)
      have hwr_mem : MemLp (w_r r) 2 (volume.restrict Ω) :=
        (memLp_two_iff_integrable_sq (hmeas_wr r).aestronglyMeasurable).mpr
          ((integrableOn_const (C := (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))) ^ 2) hΩfin).mono'
            ((hmeas_wr r).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (hwr_le r x).1 (hwr_le r x).2 2))
      have hgr_mem : MemLp (g_r r) 2 (volume.restrict Ω) :=
        (memLp_two_iff_integrable_sq (hmeas_gr r).aestronglyMeasurable).mpr
          ((integrableOn_const (C := M0 ^ 2) hΩfin).mono' ((hmeas_gr r).pow_const 2).aestronglyMeasurable
            (hgr_le.mono fun x hx => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2))
      have hsplit : (∫ x in Ω, w_r r x * g_r r x) - ∫ x in Ω, w_c x * g x =
          (∫ x in Ω, (w_r r x - w_c x) * g_r r x) + ∫ x in Ω, w_c x * (g_r r x - g x) := by
        have h1 : Integrable (fun x => w_r r x * g_r r x) (volume.restrict Ω) := hwr_mem.integrable_mul hgr_mem
        have h2 : Integrable (fun x => w_c x * g_r r x) (volume.restrict Ω) := hwc_mem.integrable_mul hgr_mem
        have h3 : Integrable (fun x => w_c x * g x) (volume.restrict Ω) := hwc_mem.integrable_mul hg_mem
        rw [show (fun x => (w_r r x - w_c x) * g_r r x) = fun x => w_r r x * g_r r x - w_c x * g_r r x from funext fun _ => by ring,
          show (fun x => w_c x * (g_r r x - g x)) = fun x => w_c x * g_r r x - w_c x * g x from funext fun _ => by ring,
          integral_sub h1 h2, integral_sub h2 h3]; ring
      rw [hsplit]
      have hcs1 := abs_integral_mul_le_sqrt_mul_sqrt (hwr_mem.sub hwc_mem) hgr_mem
      have hcs2 := abs_integral_mul_le_sqrt_mul_sqrt hwc_mem (hgr_mem.sub hg_mem)
      have hgr_sq_le : Real.sqrt (∫ x in Ω, (g_r r x) ^ 2) ≤ M0 * L := by
        have h1 : ∫ x in Ω, (g_r r x) ^ 2 ≤ (M0 * L) ^ 2 := by
          calc ∫ x in Ω, (g_r r x) ^ 2
              ≤ ∫ _x in Ω, M0 ^ 2 := integral_mono_ae hgr_mem.integrable_sq (integrableOn_const hΩfin)
                  (hgr_le.mono fun x hx => by dsimp only; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
            _ = (M0 * L) ^ 2 := by
                rw [setIntegral_const, Measure.real_def, volume_dirSquare θ a hL.le,
                  ENNReal.toReal_ofReal (sq_nonneg L), smul_eq_mul]; ring
        exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (mul_nonneg hM0_nn hL.le))
      have h1' : |∫ x in Ω, (w_r r x - w_c x) * g_r r x| ≤ Real.sqrt (∫ x in Ω, (w_r r x - w_c x) ^ 2) * (M0 * L) :=
        hcs1.trans (mul_le_mul_of_nonneg_left hgr_sq_le (Real.sqrt_nonneg _))
      exact (abs_add_le _ _).trans (add_le_add h1' hcs2)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (hbd.mono fun r hr => by simpa [Real.norm_eq_abs] using hr) ?_
    simpa using ((hw_L2.sqrt).mul_const (M0 * L)).add ((hg_L2.sqrt).const_mul (Real.sqrt (∫ x in Ω, (w_c x) ^ 2)))
  have hdiff_zero : Tendsto (fun r => (δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) Ω,
        latticeWickShift (δ r) m (latticeSites (δ r) Ω) z * g (latticeScale (δ r) z) -
      ∫ x in Ω, w_r r x * g_r r x) atTop (nhds 0) := by
    let C0 : ℝ := M0 * freeGreenLogConst m * (16 * L + 16)
    have hbd : ∀ᶠ r in atTop, |(δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) Ω,
        latticeWickShift (δ r) m (latticeSites (δ r) Ω) z * g (latticeScale (δ r) z) -
      ∫ x in Ω, w_r r x * g_r r x| ≤ C0 * (δ r * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ 1) := by
      filter_upwards [hδ0.eventually (ge_mem_nhds (show 0 < min (L / 4) 1 by positivity))] with r hr
      have hrL : δ r ≤ L / 4 := hr.trans (min_le_left _ _)
      have hr1 : δ r ≤ 1 := hr.trans (min_le_right _ _)
      rw [mul_sum_eq_setIntegral_latCell (hδ_pos r) (latticeSites (δ r) Ω)]
      set W0 : ℝ := freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))
      have hW0_nn : 0 ≤ W0 := mul_nonneg (freeGreenLogConst_pos m).le (by positivity [hδ_pos r])
      have hstrip := setIntegral_latCells_sub_dirSquare θ a hL (hδ_pos r) hrL ((hmeas_wr r).mul (hmeas_gr r))
        (mul_nonneg hM0_nn hW0_nn) fun x hx => by
          change |w_r r x * g_r r x| ≤ M0 * W0
          rw [abs_mul, abs_of_nonneg (hwr_le r x).1, mul_comm M0 W0]
          have hball : latticeScale (δ r) (latticeFloor (δ r) x) ∈ Metric.closedBall (0 : ℝ × ℝ) (R + 4) := by
            rcases hx with hS | hΩ
            · exact Metric.closedBall_subset_closedBall (by linarith) (hR ((mem_latticeSites (hδ_pos r) hΩb).mp ((mem_latCellUnion_iff (hδ_pos r)).mp hS)))
            · exact latticeScale_floor_mem_closedBall (hδ_pos r) hr1 (hR hΩ)
          exact mul_le_mul (hwr_le r x).2 ((by simpa [Real.norm_eq_abs] using hM _ hball : |g_r r x| ≤ M).trans (le_max_left _ _)) (abs_nonneg _) hW0_nn
      have hsq : (δ r) ^ 2 ≤ δ r := by nlinarith [hδ_pos r]
      have hMW_nn : 0 ≤ M0 * W0 := mul_nonneg hM0_nn hW0_nn
      exact hstrip.trans ((mul_le_mul_of_nonneg_left (show 16 * L * δ r + 16 * (δ r) ^ 2 ≤ (16 * L + 16) * δ r by nlinarith) hMW_nn).trans_eq
        (by dsimp only [C0, W0]; ring))
    refine squeeze_zero_norm' hbd ?_
    simpa using (tendsto_mul_rpow_log_zero (by omega : 1 ≤ 4) hδ_pos hδ0).const_mul C0
  simpa using hdiff_zero.add hΩ_conv

/-- Convergence of `δ_r² ∑_{z ∈ Λ_r} w_r(z)² → L² ∫_U (dirWickShiftUnit (L * m) u)² du`. -/
theorem tendsto_latSum_wickShift_sq {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    {δ : ℕ → ℝ} (hδ_pos : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => (δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
        (latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z) ^ 2)
      atTop (nhds (L ^ 2 * ∫ u in unitSquare, (dirWickShiftUnit (L * m) u) ^ 2)) := by
  let c := dirSquareCorner θ a L
  let Ω := dirSquare θ a L
  have hΩ_eq : Ω = rotSquare θ c L := dirSquare_eq_rotSquare θ a L
  have hΩfin : volume Ω ≠ ⊤ := by rw [volume_dirSquare θ a hL.le]; exact ENNReal.ofReal_ne_top
  let w_r : ℕ → ℝ × ℝ → ℝ := fun r x =>
    latticeWickShift (δ r) m (latticeSites (δ r) Ω) (latticeFloor (δ r) x)
  let w_c : ℝ × ℝ → ℝ := rotSquareWickShift m θ c L
  have hmeas_wr : ∀ r, Measurable (w_r r) := fun r =>
    (measurable_of_countable (latticeWickShift (δ r) m (latticeSites (δ r) Ω))).comp
      ((Int.measurable_floor.comp (measurable_fst.div_const _)).prodMk (Int.measurable_floor.comp (measurable_snd.div_const _)))
  have hwc_mem : MemLp w_c 2 (volume.restrict Ω) := memLp_rotSquareWickShift_two hm θ a hL
  have hwr_le : ∀ r x, 0 ≤ w_r r x ∧ w_r r x ≤ freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) := fun r x =>
    ⟨latticeWickShift_nonneg (hδ_pos r) hm _ _,
     (show latticeWickShift (δ r) m (latticeSites (δ r) Ω) (latticeFloor (δ r) x) ≤ freeLatticeGreen (δ r) m 0 by
       unfold latticeWickShift; linarith [latticeDirichletGreen_nonneg (hδ_pos r) hm (latticeSites (δ r) Ω) (latticeFloor (δ r) x) (latticeFloor (δ r) x)]).trans
       (freeLatticeGreen_zero_le_rpow (hδ_pos r) hm)⟩
  have hTarget_eq : L ^ 2 * ∫ u in unitSquare, (dirWickShiftUnit (L * m) u) ^ 2 = ∫ x in Ω, (w_c x) ^ 2 := by
    have h2 : ∫ x in Ω, (w_c x) ^ 2 = ∫ x in Ω, (dirWickShiftUnit (L * m) (dirSquareToUnit θ a L x)) ^ 2 :=
      integral_congr_ae ((ae_dirWickShift_eq_rotSquare hm θ a hL).mono fun x hx => by dsimp only [w_c]; rw [hx])
    rw [h2, integral_dirSquare_eq_unitSquare θ a hL]
    simp_rw [dirSquareToUnit_unitToDirSquare θ a hL.ne']
  rw [hTarget_eq]
  have hΩ_conv : Tendsto (fun r => ∫ x in Ω, (w_r r x) ^ 2) atTop (nhds (∫ x in Ω, (w_c x) ^ 2)) := by
    have hw_L2 : Tendsto (fun r => ∫ x in Ω, (w_r r x - w_c x) ^ 2) atTop (nhds 0) := by
      have h := tendsto_latticeWickShift_rotSquare_L2 hm hL (θ := θ) (a := c) hδ_pos hδ0
      exact h.congr fun r => by simp_rw [← hΩ_eq, sq_abs]; rfl
    have hbd : ∀ r, |(∫ x in Ω, (w_r r x) ^ 2) - ∫ x in Ω, (w_c x) ^ 2| ≤
        (∫ x in Ω, (w_r r x - w_c x) ^ 2) + 2 * Real.sqrt (∫ x in Ω, (w_c x) ^ 2) * Real.sqrt (∫ x in Ω, (w_r r x - w_c x) ^ 2) := fun r => by
      have hwr_mem : MemLp (w_r r) 2 (volume.restrict Ω) :=
        (memLp_two_iff_integrable_sq (hmeas_wr r).aestronglyMeasurable).mpr
          ((integrableOn_const (C := (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))) ^ 2) hΩfin).mono'
            ((hmeas_wr r).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (hwr_le r x).1 (hwr_le r x).2 2))
      have hid : (∫ x in Ω, (w_r r x) ^ 2) - ∫ x in Ω, (w_c x) ^ 2 =
          (∫ x in Ω, (w_r r x - w_c x) ^ 2) + 2 * ∫ x in Ω, w_c x * (w_r r x - w_c x) := by
        have hi1 : Integrable (fun x => (w_r r x - w_c x) ^ 2) (volume.restrict Ω) := (hwr_mem.sub hwc_mem).integrable_sq
        have hi2 : Integrable (fun x => 2 * (w_c x * (w_r r x - w_c x))) (volume.restrict Ω) :=
          (hwc_mem.integrable_mul (hwr_mem.sub hwc_mem)).const_mul 2
        rw [← integral_const_mul, ← integral_add hi1 hi2, ← integral_sub hwr_mem.integrable_sq hwc_mem.integrable_sq]
        exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
      rw [hid]
      have hcs := abs_integral_mul_le_sqrt_mul_sqrt hwc_mem (hwr_mem.sub hwc_mem)
      dsimp only [Pi.sub_apply] at hcs
      have h1 : |∫ x in Ω, (w_r r x - w_c x) ^ 2| = ∫ x in Ω, (w_r r x - w_c x) ^ 2 :=
        abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)
      have h2 : |2 * ∫ x in Ω, w_c x * (w_r r x - w_c x)| = 2 * |∫ x in Ω, w_c x * (w_r r x - w_c x)| := by
        rw [abs_mul, abs_of_pos zero_lt_two]
      have htri := abs_add_le (∫ x in Ω, (w_r r x - w_c x) ^ 2) (2 * ∫ x in Ω, w_c x * (w_r r x - w_c x))
      rw [h1, h2] at htri
      linarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm (fun r => by simpa [Real.norm_eq_abs] using hbd r) ?_
    simpa using hw_L2.add ((hw_L2.sqrt).const_mul (2 * Real.sqrt (∫ x in Ω, (w_c x) ^ 2)))
  have hdiff_zero : Tendsto (fun r => (δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) Ω,
        (latticeWickShift (δ r) m (latticeSites (δ r) Ω) z) ^ 2 - ∫ x in Ω, (w_r r x) ^ 2) atTop (nhds 0) := by
    let C0 : ℝ := (freeGreenLogConst m) ^ 2 * (16 * L + 16)
    have hbd : ∀ᶠ r in atTop, |(δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) Ω,
        (latticeWickShift (δ r) m (latticeSites (δ r) Ω) z) ^ 2 - ∫ x in Ω, (w_r r x) ^ 2| ≤
        C0 * (δ r * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ 2) := by
      filter_upwards [hδ0.eventually (ge_mem_nhds (show 0 < min (L / 4) 1 by positivity))] with r hr
      have hrL : δ r ≤ L / 4 := hr.trans (min_le_left _ _)
      have hr1 : δ r ≤ 1 := hr.trans (min_le_right _ _)
      rw [mul_sum_eq_setIntegral_latCell (hδ_pos r) (latticeSites (δ r) Ω)]
      set W0 : ℝ := freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))
      have hstrip := setIntegral_latCells_sub_dirSquare θ a hL (hδ_pos r) hrL ((hmeas_wr r).pow_const 2) (sq_nonneg W0)
        fun x _ => by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hwr_le r x).1 (hwr_le r x).2 2
      have hsq : (δ r) ^ 2 ≤ δ r := by nlinarith [hδ_pos r]
      exact hstrip.trans ((mul_le_mul_of_nonneg_left (show 16 * L * δ r + 16 * (δ r) ^ 2 ≤ (16 * L + 16) * δ r by nlinarith) (sq_nonneg W0)).trans_eq
        (by dsimp only [C0, W0]; ring))
    refine squeeze_zero_norm' hbd ?_
    simpa using (tendsto_mul_rpow_log_zero (by omega : 2 ≤ 4) hδ_pos hδ0).const_mul C0
  simpa using hdiff_zero.add hΩ_conv

end

end SymmetryPhysics.QFT2D.Phi42D
