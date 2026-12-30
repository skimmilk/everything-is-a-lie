/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDBridgeSq

/-!
# Discrete Mode Projections and Mode Covariance Convergence

Constructs the discrete Dirichlet eigenmode projection kernels `latGreenProj`, cross-covariance
`latCrossCov`, mode covariance matrix `latModeCov`, and projected-field covariance `latProjCov` on
`dirSquare θ a L`, proving:

1. `abs_latGreenProj_le`, `abs_latCrossCov_le`, and `tendsto_latGreenProj_L4`: uniform bounds and
   `L⁴(Ω)` convergence `h_{r,k}(⌊x/δ_r⌋) → (dirEig (L * m) k)⁻¹ * sin2D k (Φ x)`.
2. `tendsto_latModeCov`: entrywise convergence of the `K² × K²` mode covariance matrix to
   `diag((gffEig (2 L m) k)⁻¹)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Classical
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- Discrete Dirichlet eigenmode projection kernel
`h_{δ, k}(z) = L⁻² δ² ∑_{u ∈ Λ_δ(Ω)} sin2D k (Φ(δ u)) G_{δ, Ω}(z, u)`. -/
def latGreenProj (δ m θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (k : ℤ × ℤ) (z : ℤ × ℤ) : ℝ :=
  (L ^ 2)⁻¹ * (δ ^ 2 * ∑ u ∈ latticeSites δ (dirSquare θ a L),
    sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale δ u)) *
      latticeDirichletGreenRegion δ m (dirSquare θ a L) z u)

/-- Discrete field-to-projected-field cross-covariance
`C_{δ, K}(z, w) = ∑_{k ∈ posBox2D K} sin2D k (Φ(δ w)) h_{δ, k}(z)`. -/
def latCrossCov (δ m θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (K : ℕ) (z w : ℤ × ℤ) : ℝ :=
  ∑ k ∈ posBox2D K, sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale δ w)) *
    latGreenProj δ m θ a L k z

/-- Discrete `K² × K²` mode-projection covariance entry `S_{δ}(k, l)`. -/
def latModeCov (δ m θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (k l : ℤ × ℤ) : ℝ :=
  (4 * L ^ 4)⁻¹ * (δ ^ 4 * ∑ z ∈ latticeSites δ (dirSquare θ a L),
    ∑ w ∈ latticeSites δ (dirSquare θ a L),
      sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale δ z)) *
      sin2D (l.1.toNat, l.2.toNat) (dirSquareToUnit θ a L (latticeScale δ w)) *
      latticeDirichletGreenRegion δ m (dirSquare θ a L) z w)

/-- Discrete projected-field covariance `C_{δ, K}^{proj}(z, w)`. -/
def latProjCov (δ m θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (K : ℕ) (z w : ℤ × ℤ) : ℝ :=
  ∑ k ∈ posBox2D K, ∑ l ∈ posBox2D K,
    4 * latModeCov δ m θ a L k l *
      (sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale δ z)) *
        sin2D (l.1.toNat, l.2.toNat) (dirSquareToUnit θ a L (latticeScale δ w)))

theorem continuous_dirSquareToUnit (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) : Continuous (dirSquareToUnit θ a L) := by
  unfold dirSquareToUnit
  have h1 : Continuous (fun x : ℝ × ℝ => rot2D (-θ) (x.1 - a.1, x.2 - a.2)) :=
    (rot2DHomeomorph (-θ)).continuous.comp ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const))
  exact (((continuous_fst.comp h1).div_const L).add continuous_const).prodMk
    (((continuous_snd.comp h1).div_const L).add continuous_const)

theorem abs_latGreenProj_le {δ m θ : ℝ} {a : ℝ × ℝ} {L : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (k z : ℤ × ℤ) :
    |latGreenProj δ m θ a L k z| ≤ 2 * (L ^ 2)⁻¹ * (m ^ 2)⁻¹ := by
  unfold latGreenProj
  rw [abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (sq_nonneg δ)]
  have hsum : |∑ u ∈ latticeSites δ (dirSquare θ a L),
      sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale δ u)) *
        latticeDirichletGreenRegion δ m (dirSquare θ a L) z u| ≤
      2 * ∑ u ∈ latticeSites δ (dirSquare θ a L), latticeDirichletGreenRegion δ m (dirSquare θ a L) z u := by
    calc |∑ u ∈ latticeSites δ (dirSquare θ a L), _|
        ≤ ∑ u ∈ latticeSites δ (dirSquare θ a L),
            |sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale δ u)) *
              latticeDirichletGreenRegion δ m (dirSquare θ a L) z u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ latticeSites δ (dirSquare θ a L), 2 * latticeDirichletGreenRegion δ m (dirSquare θ a L) z u :=
            Finset.sum_le_sum fun u _ => by
              have hnn : 0 ≤ latticeDirichletGreenRegion δ m (dirSquare θ a L) z u :=
                latticeDirichletGreen_nonneg hδ hm _ _ _
              rw [abs_mul, abs_of_nonneg hnn]
              exact mul_le_mul_of_nonneg_right (abs_sin2D_le _ _) hnn
      _ = 2 * ∑ u ∈ latticeSites δ (dirSquare θ a L), latticeDirichletGreenRegion δ m (dirSquare θ a L) z u :=
            (Finset.mul_sum _ _ _).symm
  have hrow := latticeDirichletGreen_sum_le hδ hm (latticeSites δ (dirSquare θ a L)) z
  calc (L ^ 2)⁻¹ * (δ ^ 2 * |∑ u ∈ latticeSites δ (dirSquare θ a L), _|)
      ≤ (L ^ 2)⁻¹ * (δ ^ 2 * (2 * ∑ u ∈ latticeSites δ (dirSquare θ a L), latticeDirichletGreenRegion δ m (dirSquare θ a L) z u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (sq_nonneg δ)) (by positivity)
    _ = 2 * (L ^ 2)⁻¹ * (δ ^ 2 * ∑ u ∈ latticeSites δ (dirSquare θ a L), latticeDirichletGreenRegion δ m (dirSquare θ a L) z u) := by ring
    _ ≤ 2 * (L ^ 2)⁻¹ * (m ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hrow (by positivity)

theorem abs_latCrossCov_le {δ m θ : ℝ} {a : ℝ × ℝ} {L : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (K : ℕ) (z w : ℤ × ℤ) :
    |latCrossCov δ m θ a L K z w| ≤ ((posBox2D K).card : ℝ) * (4 * (L ^ 2)⁻¹ * (m ^ 2)⁻¹) := by
  unfold latCrossCov
  calc |∑ k ∈ posBox2D K, _|
      ≤ ∑ k ∈ posBox2D K, |sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale δ w)) *
          latGreenProj δ m θ a L k z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ posBox2D K, (4 * (L ^ 2)⁻¹ * (m ^ 2)⁻¹) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          exact (mul_le_mul (abs_sin2D_le _ _) (abs_latGreenProj_le hδ hm k z) (abs_nonneg _) zero_le_two).trans_eq (by ring)
    _ = ((posBox2D K).card : ℝ) * (4 * (L ^ 2)⁻¹ * (m ^ 2)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- `L⁴(Ω)` convergence of `latGreenProj` to `(dirEig (L * m) k)⁻¹ * sin2D k (Φ x)`. -/
theorem tendsto_latGreenProj_L4 {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    (k : ℤ × ℤ) {δ : ℕ → ℝ} (hδ_pos : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => ∫ x in dirSquare θ a L,
        (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) x) -
          (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ *
            sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L x)) ^ 4) atTop (nhds 0) := by
  let c := dirSquareCorner θ a L
  let Ω := dirSquare θ a L
  have hΩ_eq : Ω = rotSquare θ c L := dirSquare_eq_rotSquare θ a L
  have hΩfin : volume Ω ≠ ⊤ := by rw [volume_dirSquare θ a hL.le]; exact ENNReal.ofReal_ne_top
  have hΩ2fin : volume (Ω ×ˢ Ω) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_dirSquare θ a hL.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hLm : 0 < L * m := mul_pos hL hm
  have hpow4 : ∀ t : ℝ, t ^ 4 = |t| ^ 4 := fun t => by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  let sk : ℝ × ℝ → ℝ := fun y => sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L y)
  have hsk_cont : Continuous sk := (continuous_sin2D _).comp (continuous_dirSquareToUnit θ a L)
  have hsk_le : ∀ y, |sk y| ≤ 2 := fun y => abs_sin2D_le _ _
  let G_r : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun r xy =>
    latticeDirichletGreenRegion (δ r) m Ω (latticeFloor (δ r) xy.1) (latticeFloor (δ r) xy.2)
  let G_c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun xy => rotSquareDirichletGreen m θ c L xy.1 xy.2
  let s_r : ℕ → ℝ × ℝ → ℝ := fun r y => sk (latticeScale (δ r) (latticeFloor (δ r) y))
  have hmeas_fl : ∀ r, Measurable (latticeFloor (δ r)) := fun r =>
    (Int.measurable_floor.comp (measurable_fst.div_const _)).prodMk (Int.measurable_floor.comp (measurable_snd.div_const _))
  have hmeas_Gr : ∀ r, Measurable (G_r r) := fun r =>
    (measurable_of_countable (Function.uncurry (latticeDirichletGreenRegion (δ r) m Ω))).comp
      (((hmeas_fl r).comp measurable_fst).prodMk ((hmeas_fl r).comp measurable_snd))
  have hmeas_sr : ∀ r, Measurable (s_r r) := fun r =>
    hsk_cont.measurable.comp ((measurable_of_countable (latticeScale (δ r))).comp (hmeas_fl r))
  have hGc4 : MemLp G_c 4 (volume.restrict (Ω ×ˢ Ω)) := memLp_rotSquareDirichletGreen_four hm θ a hL
  have hGr_le : ∀ r xy, 0 ≤ G_r r xy ∧ G_r r xy ≤ freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) := fun r xy =>
    ⟨latticeDirichletGreen_nonneg (hδ_pos r) hm _ _ _,
     ((latticeDirichletGreen_le_free (hδ_pos r) hm _ _ _).trans
       (freeLatticeGreen_le_diag (hδ_pos r) hm _)).trans (freeLatticeGreen_zero_le_rpow (hδ_pos r) hm)⟩
  -- For a.e. `x ∈ Ω`, `L⁻² ∫_{y ∈ Ω} sk y * G_c (x, y) dy = (dirEig (L*m) k)⁻¹ * sk x`.
  have hcont_eval : ∀ᵐ x ∂(volume.restrict Ω),
      (L ^ 2)⁻¹ * ∫ y in Ω, sk y * G_c (x, y) =
        (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ * sk x := by
    filter_upwards [ae_restrict_mem (isOpen_dirSquare θ a L).measurableSet] with x hx
    have hae_y : ∀ᵐ y ∂(volume.restrict Ω), sk y * G_c (x, y) =
        sk y * dirGreenKernelUnit (L * m) (dirSquareToUnit θ a L x) (dirSquareToUnit θ a L y) := by
      have hne : ∀ᵐ y ∂(volume.restrict Ω), y ≠ x := ae_restrict_of_ae (by rw [ae_iff]; simp)
      filter_upwards [ae_restrict_mem (isOpen_dirSquare θ a L).measurableSet, hne] with y hy hyx
      dsimp only [G_c]
      rw [← dirGreenKernel_eq_rotSquareDirichletGreen hm θ a hL hx hy hyx.symm, dirGreenKernel, if_pos ⟨hx, hy⟩]
    rw [integral_congr_ae hae_y, integral_dirSquare_eq_unitSquare θ a hL]
    simp_rw [sk, dirSquareToUnit_unitToDirSquare θ a hL.ne']
    rw [← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hL).ne', one_mul]
    simpa [mul_comm] using integral_dirGreenKernelUnit_mul_sin2D hLm (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L x)
  -- Jensen `L⁴` bound on `(∫_Ω f)⁴ ≤ L⁶ ∫_Ω f⁴`:
  have h_jensen4 : ∀ {f : ℝ × ℝ → ℝ}, MemLp f 4 (volume.restrict Ω) →
      (∫ y in Ω, f y) ^ 4 ≤ L ^ 6 * ∫ y in Ω, (f y) ^ 4 := fun {f} hf => by
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hΩfin⟩
    have hf2 : MemLp f 2 (volume.restrict Ω) := hf.mono_exponent (by norm_num)
    have h1 := abs_integral_mul_le_sqrt_mul_sqrt hf2 (memLp_const (1 : ℝ))
    simp_rw [mul_one, one_pow] at h1
    have hone : Real.sqrt (∫ _y in Ω, (1 : ℝ)) = L := by
      rw [setIntegral_const, Measure.real_def, volume_dirSquare θ a hL.le, ENNReal.toReal_ofReal (sq_nonneg L),
        smul_eq_mul, mul_one, Real.sqrt_sq hL.le]
    rw [hone] at h1
    have hsq1 : (∫ y in Ω, f y) ^ 2 ≤ (∫ y in Ω, (f y) ^ 2) * L ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at this; exact this
    have hf_sq2 : MemLp (fun y => (f y) ^ 2) 2 (volume.restrict Ω) := by
      refine (memLp_two_iff_integrable_sq (hf.1.pow 2)).mpr ?_
      exact (hf.integrable_norm_rpow (by norm_num) (by norm_num)).congr (Eventually.of_forall fun y => by
        change ‖f y‖ ^ (4 : ℝ≥0∞).toReal = ((f y) ^ 2) ^ 2
        rw [show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
          show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs])
    have h2 := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt hf_sq2 (memLp_const (1 : ℝ)))
    simp_rw [mul_one, one_pow, hone] at h2
    have hsq2 : (∫ y in Ω, (f y) ^ 2) ^ 2 ≤ (∫ y in Ω, (f y) ^ 4) * L ^ 2 := by
      have := pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) h2 2
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at this
      exact this.trans_eq (by congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => by ring))
    have h4a : (∫ y in Ω, f y) ^ 4 ≤ ((∫ y in Ω, (f y) ^ 2) * L ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hsq1 2
    calc (∫ y in Ω, f y) ^ 4
        ≤ (∫ y in Ω, (f y) ^ 2) ^ 2 * L ^ 4 := by rw [mul_pow] at h4a; linarith
      _ ≤ ((∫ y in Ω, (f y) ^ 4) * L ^ 2) * L ^ 4 := mul_le_mul_of_nonneg_right hsq2 (by positivity)
      _ = L ^ 6 * ∫ y in Ω, (f y) ^ 4 := by ring
  -- Joint `L⁴(Ω × Ω)` convergence of `s_r y * G_r(x, y) → sk y * G_c(x, y)`:
  have hprod_L4 : Tendsto (fun r => ∫ xy in Ω ×ˢ Ω, (s_r r xy.2 * G_r r xy - sk xy.2 * G_c xy) ^ 4) atTop (nhds 0) := by
    have hG_L4 : Tendsto (fun r => ∫ xy in Ω ×ˢ Ω, (G_r r xy - G_c xy) ^ 4) atTop (nhds 0) := by
      have h := tendsto_latticeDirichletGreen_rotSquare_L4 hm hL (θ := θ) (a := c) hδ_pos hδ0
      exact h.congr fun r => by
        simp_rw [← hΩ_eq, show ∀ t : ℝ, |t| ^ 4 = t ^ 4 from fun t => by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]; rfl
    have hs_G_L4 : Tendsto (fun r => ∫ xy in Ω ×ˢ Ω, ((s_r r xy.2 - sk xy.2) * G_c xy) ^ 4) atTop (nhds 0) := by
      have hGc4i : Integrable (fun xy => (G_c xy) ^ 4) (volume.restrict (Ω ×ˢ Ω)) :=
        (hGc4.integrable_norm_rpow (by norm_num) (by norm_num)).congr (Eventually.of_forall fun xy => by
          change ‖G_c xy‖ ^ (4 : ℝ≥0∞).toReal = (G_c xy) ^ 4
          rw [show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
            show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])
      have hlim := tendsto_integral_filter_of_dominated_convergence (fun xy => 256 * (G_c xy) ^ 4)
        (Eventually.of_forall fun r => (((((hmeas_sr r).comp measurable_snd).sub (hsk_cont.measurable.comp measurable_snd)).aestronglyMeasurable.mul hGc4.1).pow 4))
        (Eventually.of_forall fun r => Eventually.of_forall fun xy => by
          change ‖((s_r r xy.2 - sk xy.2) * G_c xy) ^ 4‖ ≤ 256 * (G_c xy) ^ 4
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
          have hs4 : (s_r r xy.2 - sk xy.2) ^ 4 ≤ 256 := by
            rw [hpow4]
            have h1 : |s_r r xy.2 - sk xy.2| ≤ 4 :=
              (abs_sub _ _).trans (by linarith [hsk_le (latticeScale (δ r) (latticeFloor (δ r) xy.2)), hsk_le xy.2])
            exact (pow_le_pow_left₀ (abs_nonneg _) h1 4).trans_eq (by norm_num)
          exact mul_le_mul_of_nonneg_right hs4 (by positivity))
        (hGc4i.const_mul 256)
        (Eventually.of_forall fun xy => by
          have h1 := hsk_cont.continuousAt.tendsto.comp (tendsto_latticeScale_floor hδ_pos hδ0 xy.2)
          simpa [s_r] using (((h1.sub_const (sk xy.2)).mul_const (G_c xy)).pow 4))
      simpa using hlim
    have hle : ∀ r, ∫ xy in Ω ×ˢ Ω, (s_r r xy.2 * G_r r xy - sk xy.2 * G_c xy) ^ 4 ≤
        128 * (∫ xy in Ω ×ˢ Ω, (G_r r xy - G_c xy) ^ 4) + 8 * ∫ xy in Ω ×ˢ Ω, ((s_r r xy.2 - sk xy.2) * G_c xy) ^ 4 := fun r => by
      have hGr4i : Integrable (fun xy => (G_r r xy) ^ 4) (volume.restrict (Ω ×ˢ Ω)) :=
        (integrableOn_const (C := (freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))) ^ 4) hΩ2fin).mono'
          ((hmeas_Gr r).pow_const 4).aestronglyMeasurable (Eventually.of_forall fun xy => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (hGr_le r xy).1 (hGr_le r xy).2 4)
      have hGc4i : Integrable (fun xy => (G_c xy) ^ 4) (volume.restrict (Ω ×ˢ Ω)) :=
        (hGc4.integrable_norm_rpow (by norm_num) (by norm_num)).congr (Eventually.of_forall fun xy => by
          change ‖G_c xy‖ ^ (4 : ℝ≥0∞).toReal = (G_c xy) ^ 4
          rw [show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
            show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])
      have hi1 : Integrable (fun xy => (G_r r xy - G_c xy) ^ 4) (volume.restrict (Ω ×ˢ Ω)) :=
        ((hGr4i.add hGc4i).const_mul 8).mono' (((hmeas_Gr r).aestronglyMeasurable.sub hGc4.1).pow 4)
          (Eventually.of_forall fun xy => by
            change ‖(G_r r xy - G_c xy) ^ 4‖ ≤ 8 * ((G_r r xy) ^ 4 + (G_c xy) ^ 4)
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), show (G_r r xy - G_c xy) ^ 4 = ((G_r r xy - G_c xy) ^ 2) ^ 2 by ring]
            have h1 : (G_r r xy - G_c xy) ^ 2 ≤ 2 * ((G_r r xy) ^ 2 + (G_c xy) ^ 2) := by nlinarith [sq_nonneg (G_r r xy + G_c xy)]
            have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
            nlinarith [sq_nonneg ((G_r r xy) ^ 2 - (G_c xy) ^ 2)])
      have hi2 : Integrable (fun xy => ((s_r r xy.2 - sk xy.2) * G_c xy) ^ 4) (volume.restrict (Ω ×ˢ Ω)) :=
        (hGc4i.const_mul 256).mono' (((((hmeas_sr r).comp measurable_snd).sub (hsk_cont.measurable.comp measurable_snd)).aestronglyMeasurable.mul hGc4.1).pow 4)
          (Eventually.of_forall fun xy => by
            change ‖((s_r r xy.2 - sk xy.2) * G_c xy) ^ 4‖ ≤ 256 * (G_c xy) ^ 4
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
            have hs4 : (s_r r xy.2 - sk xy.2) ^ 4 ≤ 256 := by
              rw [hpow4]
              have h1 : |s_r r xy.2 - sk xy.2| ≤ 4 :=
                (abs_sub _ _).trans (by linarith [hsk_le (latticeScale (δ r) (latticeFloor (δ r) xy.2)), hsk_le xy.2])
              exact (pow_le_pow_left₀ (abs_nonneg _) h1 4).trans_eq (by norm_num)
            exact mul_le_mul_of_nonneg_right hs4 (by positivity))
      have hiL : Integrable (fun xy => (s_r r xy.2 * G_r r xy - sk xy.2 * G_c xy) ^ 4) (volume.restrict (Ω ×ˢ Ω)) :=
        ((hi1.const_mul 128).add (hi2.const_mul 8)).mono'
          (((((hmeas_sr r).comp measurable_snd).mul (hmeas_Gr r)).aestronglyMeasurable.sub
            ((hsk_cont.measurable.comp measurable_snd).aestronglyMeasurable.mul hGc4.1)).pow 4)
          (Eventually.of_forall fun xy => by
            change ‖(s_r r xy.2 * G_r r xy - sk xy.2 * G_c xy) ^ 4‖ ≤ 128 * (G_r r xy - G_c xy) ^ 4 + 8 * ((s_r r xy.2 - sk xy.2) * G_c xy) ^ 4
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have hid : s_r r xy.2 * G_r r xy - sk xy.2 * G_c xy = s_r r xy.2 * (G_r r xy - G_c xy) + (s_r r xy.2 - sk xy.2) * G_c xy := by ring
            have h4 : ∀ u v : ℝ, (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := fun u v => by
              have h1 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
              have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
              have h3 : (u + v) ^ 4 = ((u + v) ^ 2) ^ 2 := by ring
              nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
            have hs4 : (s_r r xy.2) ^ 4 ≤ 16 := by
              rw [hpow4]
              exact (pow_le_pow_left₀ (abs_nonneg _) (hsk_le _) 4).trans_eq (by norm_num)
            rw [hid]
            calc (s_r r xy.2 * (G_r r xy - G_c xy) + (s_r r xy.2 - sk xy.2) * G_c xy) ^ 4
                ≤ 8 * ((s_r r xy.2 * (G_r r xy - G_c xy)) ^ 4 + ((s_r r xy.2 - sk xy.2) * G_c xy) ^ 4) := h4 _ _
              _ = 8 * ((s_r r xy.2) ^ 4 * (G_r r xy - G_c xy) ^ 4) + 8 * ((s_r r xy.2 - sk xy.2) * G_c xy) ^ 4 := by rw [mul_pow]; ring
              _ ≤ 8 * (16 * (G_r r xy - G_c xy) ^ 4) + 8 * ((s_r r xy.2 - sk xy.2) * G_c xy) ^ 4 := by
                  nlinarith [show (0 : ℝ) ≤ (G_r r xy - G_c xy) ^ 4 by positivity]
              _ = 128 * (G_r r xy - G_c xy) ^ 4 + 8 * ((s_r r xy.2 - sk xy.2) * G_c xy) ^ 4 := by ring)
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi1.const_mul 128) (hi2.const_mul 8)]
      exact integral_mono hiL ((hi1.const_mul 128).add (hi2.const_mul 8)) fun xy => by
        change (s_r r xy.2 * G_r r xy - sk xy.2 * G_c xy) ^ 4 ≤ 128 * (G_r r xy - G_c xy) ^ 4 + 8 * ((s_r r xy.2 - sk xy.2) * G_c xy) ^ 4
        have hid : s_r r xy.2 * G_r r xy - sk xy.2 * G_c xy = s_r r xy.2 * (G_r r xy - G_c xy) + (s_r r xy.2 - sk xy.2) * G_c xy := by ring
        have h4 : ∀ u v : ℝ, (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := fun u v => by
          have h1 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
          have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
          have h3 : (u + v) ^ 4 = ((u + v) ^ 2) ^ 2 := by ring
          nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
        have hs4 : (s_r r xy.2) ^ 4 ≤ 16 := by
          rw [hpow4]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hsk_le _) 4).trans_eq (by norm_num)
        rw [hid]
        calc (s_r r xy.2 * (G_r r xy - G_c xy) + (s_r r xy.2 - sk xy.2) * G_c xy) ^ 4
            ≤ 8 * ((s_r r xy.2 * (G_r r xy - G_c xy)) ^ 4 + ((s_r r xy.2 - sk xy.2) * G_c xy) ^ 4) := h4 _ _
          _ = 8 * ((s_r r xy.2) ^ 4 * (G_r r xy - G_c xy) ^ 4) + 8 * ((s_r r xy.2 - sk xy.2) * G_c xy) ^ 4 := by rw [mul_pow]; ring
          _ ≤ 8 * (16 * (G_r r xy - G_c xy) ^ 4) + 8 * ((s_r r xy.2 - sk xy.2) * G_c xy) ^ 4 := by
              nlinarith [show (0 : ℝ) ≤ (G_r r xy - G_c xy) ^ 4 by positivity]
          _ = 128 * (G_r r xy - G_c xy) ^ 4 + 8 * ((s_r r xy.2 - sk xy.2) * G_c xy) ^ 4 := by ring
    refine squeeze_zero (fun _ => integral_nonneg fun _ => by positivity) hle ?_
    simpa using (hG_L4.const_mul 128).add (hs_G_L4.const_mul 8)
  -- Final bound: split `latGreenProj` into `Ω` integral + uniform `S_r \ Ω` strip (`O(δ_r^(7/8))`).
  let B_strip : ℕ → ℝ := fun r =>
    (L ^ 2)⁻¹ * (2 * freeGreenLogConst m * ((8 * L + 16) * (δ r * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ 1)))
  have hmain_le : ∀ᶠ r in atTop, ∫ x in Ω,
      (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) x) -
        (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ * sk x) ^ 4 ≤
      8 * L ^ 2 * (B_strip r) ^ 4 +
        8 * (L ^ 2)⁻¹ * ∫ xy in Ω ×ˢ Ω, (s_r r xy.2 * G_r r xy - sk xy.2 * G_c xy) ^ 4 := by
    filter_upwards [hδ0.eventually (ge_mem_nhds (show 0 < min (L / 4) 1 by positivity))] with r hr
    have hrL : δ r ≤ L / 4 := hr.trans (min_le_left _ _)
    have hr1 : δ r ≤ 1 := hr.trans (min_le_right _ _)
    let S := latCellUnion (δ r) (latticeSites (δ r) Ω)
    have hvol := volume_latCells_diff_rotSquare_le θ c hL (hδ_pos r) hrL
    rw [← hΩ_eq] at hvol
    have hS_fin : volume S ≠ ⊤ := by
      rw [show S = (S ∩ Ω) ∪ (S \ Ω) by ext x; by_cases h : x ∈ Ω <;> simp]
      exact (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr
        ⟨lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by rw [volume_dirSquare θ a hL.le]; exact ENNReal.ofReal_lt_top),
         lt_of_le_of_lt hvol.1 ENNReal.ofReal_lt_top⟩)).ne
    set W0 : ℝ := freeGreenLogConst m * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8))
    have hW0_nn : 0 ≤ W0 := mul_nonneg (freeGreenLogConst_pos m).le (by positivity [hδ_pos r])
    have hstrip_pt : ∀ x : ℝ × ℝ,
        |latGreenProj (δ r) m θ a L k (latticeFloor (δ r) x) - (L ^ 2)⁻¹ * ∫ y in Ω, s_r r y * G_r r (x, y)| ≤ B_strip r := fun x => by
      have hcell : latGreenProj (δ r) m θ a L k (latticeFloor (δ r) x) =
          (L ^ 2)⁻¹ * ∫ y in S, s_r r y * G_r r (x, y) := by
        unfold latGreenProj
        rw [mul_sum_eq_setIntegral_latCell (hδ_pos r) (latticeSites (δ r) Ω)]
      rw [hcell, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      have hmeas_y : Measurable (fun y : ℝ × ℝ => s_r r y * G_r r (x, y)) :=
        (hmeas_sr r).mul ((hmeas_Gr r).comp (measurable_const.prodMk measurable_id))
      have hbd_y : ∀ y : ℝ × ℝ, |s_r r y * G_r r (x, y)| ≤ 2 * W0 := fun y => by
        rw [abs_mul, abs_of_nonneg (hGr_le r (x, y)).1]
        exact mul_le_mul (hsk_le _) (hGr_le r (x, y)).2 (hGr_le r (x, y)).1 zero_le_two
      have hint_S : IntegrableOn (fun y => s_r r y * G_r r (x, y)) S volume :=
        (integrableOn_const (C := 2 * W0) hS_fin).mono' hmeas_y.aestronglyMeasurable
          (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hbd_y y)
      have hzero_out : ∀ y ∈ Ω \ S, s_r r y * G_r r (x, y) = 0 := fun y hy => by
        have hnot : latticeFloor (δ r) y ∉ latticeSites (δ r) Ω := fun h => hy.2 ((mem_latCellUnion_iff (hδ_pos r)).mpr h)
        rw [show G_r r (x, y) = 0 from latticeDirichletGreenRegion_eq_zero_of_notMem (Or.inr hnot), mul_zero]
      have hΩ_eq_inter : ∫ y in Ω, s_r r y * G_r r (x, y) = ∫ y in S ∩ Ω, s_r r y * G_r r (x, y) := by
        have hint_out : IntegrableOn (fun y => s_r r y * G_r r (x, y)) (Ω \ S) volume :=
          (integrableOn_zero (μ := volume)).congr_fun (fun y hy => (hzero_out y hy).symm)
            ((isOpen_dirSquare θ a L).measurableSet.diff (measurableSet_latCellUnion _ _))
        conv_lhs => rw [← Set.inter_union_sdiff Ω S]
        rw [setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)
          ((isOpen_dirSquare θ a L).measurableSet.diff (measurableSet_latCellUnion _ _))
          (hint_S.mono_set Set.inter_subset_right) hint_out,
          setIntegral_eq_zero_of_forall_eq_zero hzero_out, add_zero, Set.inter_comm]
      have hS_split : ∫ y in S, s_r r y * G_r r (x, y) =
          (∫ y in S ∩ Ω, s_r r y * G_r r (x, y)) + ∫ y in S \ Ω, s_r r y * G_r r (x, y) := by
        conv_lhs => rw [← Set.inter_union_sdiff S Ω]
        exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)
          ((measurableSet_latCellUnion _ _).diff (isOpen_dirSquare θ a L).measurableSet)
          (hint_S.mono_set Set.inter_subset_left) (hint_S.mono_set Set.sdiff_subset)
      rw [hS_split, hΩ_eq_inter, add_sub_cancel_left]
      have hb1 : |∫ y in S \ Ω, s_r r y * G_r r (x, y)| ≤ (2 * W0) * (8 * L * δ r + 16 * (δ r) ^ 2) := by
        calc |∫ y in S \ Ω, _| ≤ ∫ y in S \ Ω, |s_r r y * G_r r (x, y)| := abs_integral_le_integral_abs
          _ ≤ ∫ _y in S \ Ω, 2 * W0 := setIntegral_mono_on (hint_S.mono_set Set.sdiff_subset).abs
              (integrableOn_const (lt_of_le_of_lt hvol.1 ENNReal.ofReal_lt_top).ne)
              ((measurableSet_latCellUnion _ _).diff (isOpen_dirSquare θ a L).measurableSet) fun y _ => hbd_y y
          _ = (2 * W0) * (volume (S \ Ω)).toReal := by rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
          _ ≤ (2 * W0) * (8 * L * δ r + 16 * (δ r) ^ 2) := mul_le_mul_of_nonneg_left
              ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol.1).trans_eq
                (ENNReal.toReal_ofReal (by positivity [hδ_pos r]))) (by positivity)
      have hsq : (δ r) ^ 2 ≤ δ r := by nlinarith [hδ_pos r]
      refine mul_le_mul_of_nonneg_left (hb1.trans ?_) (by positivity)
      calc (2 * W0) * (8 * L * δ r + 16 * (δ r) ^ 2)
          ≤ (2 * W0) * ((8 * L + 16) * δ r) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = 2 * freeGreenLogConst m * ((8 * L + 16) * (δ r * (1 + 8 * (δ r) ^ (-(1 : ℝ) / 8)) ^ 1)) := by dsimp only [W0]; ring
    -- Apply Fubini + Jensen on the interior `Ω × Ω` part:
    have hD_int : Integrable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => (s_r r xy.2 * G_r r xy - sk xy.2 * G_c xy) ^ 4)
        ((volume.restrict Ω).prod (volume.restrict Ω)) := by
      have hGc4i : Integrable (fun xy => (G_c xy) ^ 4) (volume.restrict (Ω ×ˢ Ω)) :=
        (hGc4.integrable_norm_rpow (by norm_num) (by norm_num)).congr (Eventually.of_forall fun xy => by
          change ‖G_c xy‖ ^ (4 : ℝ≥0∞).toReal = (G_c xy) ^ 4
          rw [show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
            show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])
      have hGr4i : Integrable (fun xy => (G_r r xy) ^ 4) (volume.restrict (Ω ×ˢ Ω)) :=
        (integrableOn_const (C := W0 ^ 4) hΩ2fin).mono' ((hmeas_Gr r).pow_const 4).aestronglyMeasurable
          (Eventually.of_forall fun xy => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (hGr_le r xy).1 (hGr_le r xy).2 4)
      have h1 : Integrable (fun xy => (s_r r xy.2 * G_r r xy - sk xy.2 * G_c xy) ^ 4) (volume.restrict (Ω ×ˢ Ω)) :=
        ((hGr4i.add hGc4i).const_mul 128).mono'
          (((((hmeas_sr r).comp measurable_snd).mul (hmeas_Gr r)).aestronglyMeasurable.sub
            ((hsk_cont.measurable.comp measurable_snd).aestronglyMeasurable.mul hGc4.1)).pow 4)
          (Eventually.of_forall fun xy => by
            change ‖(s_r r xy.2 * G_r r xy - sk xy.2 * G_c xy) ^ 4‖ ≤ 128 * ((G_r r xy) ^ 4 + (G_c xy) ^ 4)
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have h4 : ∀ u v : ℝ, (u - v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := fun u v => by
              have h1 : (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u + v)]
              have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
              have h3 : (u - v) ^ 4 = ((u - v) ^ 2) ^ 2 := by ring
              nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
            have hs1 : (s_r r xy.2) ^ 4 ≤ 16 := by
              rw [hpow4]
              exact (pow_le_pow_left₀ (abs_nonneg _) (hsk_le _) 4).trans_eq (by norm_num)
            have hs2 : (sk xy.2) ^ 4 ≤ 16 := by
              rw [hpow4]
              exact (pow_le_pow_left₀ (abs_nonneg _) (hsk_le _) 4).trans_eq (by norm_num)
            calc (s_r r xy.2 * G_r r xy - sk xy.2 * G_c xy) ^ 4
                ≤ 8 * ((s_r r xy.2 * G_r r xy) ^ 4 + (sk xy.2 * G_c xy) ^ 4) := h4 _ _
              _ = 8 * ((s_r r xy.2) ^ 4 * (G_r r xy) ^ 4 + (sk xy.2) ^ 4 * (G_c xy) ^ 4) := by rw [mul_pow, mul_pow]
              _ ≤ 8 * (16 * (G_r r xy) ^ 4 + 16 * (G_c xy) ^ 4) := by
                  nlinarith [show (0 : ℝ) ≤ (G_r r xy) ^ 4 by positivity, show (0 : ℝ) ≤ (G_c xy) ^ 4 by positivity]
              _ = 128 * ((G_r r xy) ^ 4 + (G_c xy) ^ 4) := by ring)
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
    have hsec_mem : ∀ᵐ x ∂(volume.restrict Ω),
        MemLp (fun y => s_r r y * G_r r (x, y) - sk y * G_c (x, y)) 4 (volume.restrict Ω) := by
      have hae_int := hD_int.prod_right_ae
      have hae_G := ae_dirGreen_eq_rotSquare hm θ a hL
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hae_G
      have hae_G_sec := Measure.ae_ae_of_ae_prod hae_G
      have hmeas_gu : Measurable (Function.uncurry (dirGreenKernelUnit (L * m))) :=
        measurable_dirGreenKernelUnit (L * m)
      have hae_meas : ∀ᵐ x ∂(volume.restrict Ω),
          AEStronglyMeasurable (fun y => s_r r y * G_r r (x, y) - sk y * G_c (x, y)) (volume.restrict Ω) := by
        filter_upwards [hae_G_sec] with x hxG
        have hm1 : Measurable (fun y => s_r r y * G_r r (x, y)) :=
          (hmeas_sr r).mul ((hmeas_Gr r).comp (measurable_const.prodMk measurable_id))
        have hm2 : Measurable (fun y => sk y * dirGreenKernelUnit (L * m) (dirSquareToUnit θ a L x) (dirSquareToUnit θ a L y)) := by
          have hp : Measurable (fun y => (dirSquareToUnit θ a L x, dirSquareToUnit θ a L y)) :=
            measurable_const.prodMk (measurable_dirSquareToUnit θ a L)
          have hg := hmeas_gu.comp hp
          exact hsk_cont.measurable.mul hg
        refine (hm1.sub hm2).aestronglyMeasurable.congr ?_
        filter_upwards [hxG] with y hy
        change s_r r y * G_r r (x, y) - sk y * dirGreenKernelUnit (L * m) (dirSquareToUnit θ a L x) (dirSquareToUnit θ a L y) =
          s_r r y * G_r r (x, y) - sk y * rotSquareDirichletGreen m θ (dirSquareCorner θ a L) L x y
        rw [hy]
      filter_upwards [hae_int, hae_meas] with x hx_int hx_m
      refine ⟨hx_m, ?_⟩
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
      have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
      simp_rw [h4, Real.enorm_eq_ofReal_abs, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (abs_nonneg _), ← hpow4]
      rw [← ofReal_integral_eq_lintegral_ofReal hx_int (Eventually.of_forall fun _ => by positivity)]
      exact ENNReal.ofReal_lt_top
    have hae_pt : ∀ᵐ x ∂(volume.restrict Ω),
        (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) x) - (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ * sk x) ^ 4 ≤
        8 * (B_strip r) ^ 4 + 8 * (L ^ 2)⁻¹ * ∫ y in Ω, (s_r r y * G_r r (x, y) - sk y * G_c (x, y)) ^ 4 := by
      filter_upwards [hcont_eval, hsec_mem] with x hx_ev hx_mem
      have hsub_int : (∫ y in Ω, s_r r y * G_r r (x, y)) - (∫ y in Ω, sk y * G_c (x, y)) =
          ∫ y in Ω, (s_r r y * G_r r (x, y) - sk y * G_c (x, y)) := by
        have hi_r : Integrable (fun y => s_r r y * G_r r (x, y)) (volume.restrict Ω) :=
          (integrableOn_const (C := 2 * W0) hΩfin).mono'
            ((hmeas_sr r).mul ((hmeas_Gr r).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
            (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hGr_le r (x, y)).1]; exact mul_le_mul (hsk_le _) (hGr_le r (x, y)).2 (hGr_le r (x, y)).1 zero_le_two)
        have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hΩfin⟩
        have hi_d : Integrable (fun y => s_r r y * G_r r (x, y) - sk y * G_c (x, y)) (volume.restrict Ω) :=
          hx_mem.integrable (by norm_num)
        have hi_c : Integrable (fun y => sk y * G_c (x, y)) (volume.restrict Ω) :=
          (hi_r.sub hi_d).congr (Eventually.of_forall fun y => by dsimp only [Pi.sub_apply]; ring)
        exact (integral_sub hi_r hi_c).symm
      have hid : latGreenProj (δ r) m θ a L k (latticeFloor (δ r) x) - (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ * sk x =
          (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) x) - (L ^ 2)⁻¹ * ∫ y in Ω, s_r r y * G_r r (x, y)) +
          (L ^ 2)⁻¹ * ∫ y in Ω, (s_r r y * G_r r (x, y) - sk y * G_c (x, y)) := by
        rw [← hx_ev, ← hsub_int]; ring
      have h4 : ∀ u v : ℝ, (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := fun u v => by
        have h1 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
        have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
        have h3 : (u + v) ^ 4 = ((u + v) ^ 2) ^ 2 := by ring
        nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
      have ht1 : (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) x) - (L ^ 2)⁻¹ * ∫ y in Ω, s_r r y * G_r r (x, y)) ^ 4 ≤ (B_strip r) ^ 4 := by
        rw [hpow4]
        exact pow_le_pow_left₀ (abs_nonneg _) (hstrip_pt x) 4
      have ht2 : ((L ^ 2)⁻¹ * ∫ y in Ω, (s_r r y * G_r r (x, y) - sk y * G_c (x, y))) ^ 4 ≤
          (L ^ 2)⁻¹ * ∫ y in Ω, (s_r r y * G_r r (x, y) - sk y * G_c (x, y)) ^ 4 := by
        rw [mul_pow]
        calc ((L ^ 2)⁻¹) ^ 4 * (∫ y in Ω, (s_r r y * G_r r (x, y) - sk y * G_c (x, y))) ^ 4
            ≤ ((L ^ 2)⁻¹) ^ 4 * (L ^ 6 * ∫ y in Ω, (s_r r y * G_r r (x, y) - sk y * G_c (x, y)) ^ 4) :=
              mul_le_mul_of_nonneg_left (h_jensen4 hx_mem) (by positivity)
          _ = (L ^ 2)⁻¹ * ∫ y in Ω, (s_r r y * G_r r (x, y) - sk y * G_c (x, y)) ^ 4 := by field_simp [hL.ne']
      rw [hid]; linarith [h4 (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) x) - (L ^ 2)⁻¹ * ∫ y in Ω, s_r r y * G_r r (x, y))
        ((L ^ 2)⁻¹ * ∫ y in Ω, (s_r r y * G_r r (x, y) - sk y * G_c (x, y)))]
    have hi_lhs : Integrable (fun x => (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) x) -
        (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ * sk x) ^ 4) (volume.restrict Ω) := by
      have hm_p : Measurable (fun x => latGreenProj (δ r) m θ a L k (latticeFloor (δ r) x)) :=
        (measurable_of_countable (latGreenProj (δ r) m θ a L k)).comp (hmeas_fl r)
      set Cbd := 2 * (L ^ 2)⁻¹ * (m ^ 2)⁻¹ + (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ * 2
      refine (integrableOn_const (C := Cbd ^ 4) hΩfin).mono'
        ((hm_p.sub (measurable_const.mul hsk_cont.measurable)).pow_const 4).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow4]
          have h1 := abs_latGreenProj_le (θ := θ) (a := a) (L := L) (hδ_pos r) hm k (latticeFloor (δ r) x)
          have h2 : |(dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ * sk x| ≤ (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ * 2 := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr (dirEig_pos hLm _))]
            exact mul_le_mul_of_nonneg_left (hsk_le x) (by positivity [dirEig_pos hLm (k.1.toNat, k.2.toNat)])
          have hle : |latGreenProj (δ r) m θ a L k (latticeFloor (δ r) x) -
              (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ * sk x| ≤ Cbd :=
            (abs_sub _ _).trans (by dsimp only [Cbd]; linarith)
          exact pow_le_pow_left₀ (abs_nonneg _) hle 4)
    have hi_rhs1 : Integrable (fun _ : ℝ × ℝ => 8 * (B_strip r) ^ 4) (volume.restrict Ω) :=
      integrableOn_const (C := 8 * (B_strip r) ^ 4) hΩfin
    have hi_rhs2 : Integrable (fun x => 8 * (L ^ 2)⁻¹ * ∫ y in Ω, (s_r r y * G_r r (x, y) - sk y * G_c (x, y)) ^ 4)
        (volume.restrict Ω) := (hD_int.integral_prod_left).const_mul (8 * (L ^ 2)⁻¹)
    calc ∫ x in Ω, (latGreenProj (δ r) m θ a L k (latticeFloor (δ r) x) - (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ * sk x) ^ 4
        ≤ ∫ x in Ω, (8 * (B_strip r) ^ 4 + 8 * (L ^ 2)⁻¹ * ∫ y in Ω, (s_r r y * G_r r (x, y) - sk y * G_c (x, y)) ^ 4) :=
          integral_mono_ae hi_lhs (hi_rhs1.add hi_rhs2) hae_pt
      _ = 8 * L ^ 2 * (B_strip r) ^ 4 + 8 * (L ^ 2)⁻¹ * ∫ xy in Ω ×ˢ Ω, (s_r r xy.2 * G_r r xy - sk xy.2 * G_c xy) ^ 4 := by
          rw [integral_add hi_rhs1 hi_rhs2, setIntegral_const, Measure.real_def, volume_dirSquare θ a hL.le,
            ENNReal.toReal_ofReal (sq_nonneg L), smul_eq_mul, integral_const_mul]
          have hfub : ∫ x in Ω, ∫ y in Ω, (s_r r y * G_r r (x, y) - sk y * G_c (x, y)) ^ 4 =
              ∫ xy in Ω ×ˢ Ω, (s_r r xy.2 * G_r r xy - sk xy.2 * G_c xy) ^ 4 := by
            rw [← integral_prod _ hD_int, Measure.prod_restrict, ← Measure.volume_eq_prod]
          rw [hfub]; ring
  have hB_zero : Tendsto B_strip atTop (nhds 0) := by
    simpa [B_strip] using (((tendsto_mul_rpow_log_zero (by omega : 1 ≤ 4) hδ_pos hδ0).const_mul (8 * L + 16)).const_mul
      (2 * freeGreenLogConst m)).const_mul (L ^ 2)⁻¹
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity) hmain_le ?_
  simpa using ((hB_zero.pow 4).const_mul (8 * L ^ 2)).add (hprod_L4.const_mul (8 * (L ^ 2)⁻¹))

/-- Entrywise convergence of the discrete `K² × K²` mode covariance matrix
`latModeCov (δ r) m θ a L k l → if k = l then (gffEig (2 * (L * m)) k)⁻¹ else 0`
for all `k, l ∈ posBox2D K`. -/
theorem tendsto_latModeCov {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    {K : ℕ} {k l : ℤ × ℤ} (hk : k ∈ posBox2D K) (hl : l ∈ posBox2D K)
    {δ : ℕ → ℝ} (hδ_pos : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => latModeCov (δ r) m θ a L k l) atTop
      (nhds (if k = l then (gffEig (2 * (L * m)) k)⁻¹ else 0)) := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hpow4 : ∀ t : ℝ, t ^ 4 = |t| ^ 4 := fun t => by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  have h1 := tendsto_latSum_green_mul hm θ a hL
    ((continuous_sin2D (k.1.toNat, k.2.toNat)).comp (continuous_dirSquareToUnit θ a L))
    ((continuous_sin2D (l.1.toNat, l.2.toNat)).comp (continuous_dirSquareToUnit θ a L)) hδ_pos hδ0
  have h2 := h1.const_mul (4 * L ^ 4)⁻¹
  have hlim_eq : (4 * L ^ 4)⁻¹ * (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
      sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (unitToDirSquare θ a L uv.1)) *
      sin2D (l.1.toNat, l.2.toNat) (dirSquareToUnit θ a L (unitToDirSquare θ a L uv.2)) *
      dirGreenKernelUnit (L * m) uv.1 uv.2) =
      if k = l then (gffEig (2 * (L * m)) k)⁻¹ else 0 := by
    simp_rw [dirSquareToUnit_unitToDirSquare θ a hL.ne']
    have hint : IntegrableOn (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
        sin2D (k.1.toNat, k.2.toNat) uv.1 * sin2D (l.1.toNat, l.2.toNat) uv.2 * dirGreenKernelUnit (L * m) uv.1 uv.2)
        (unitSquare ×ˢ unitSquare) volume := by
      have hG4 := (tendsto_dirCov_L4 hLm).2.1
      have hG2 : MemLp (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirGreenKernelUnit (L * m) uv.1 uv.2) 2 (volume.restrict (unitSquare ×ˢ unitSquare)) := by
        have hU : MemLp (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirGreenKernelUnit (L * m) uv.1 uv.2) 4 (volume.restrict (unitSquare ×ˢ unitSquare)) := by
          refine ⟨(measurable_dirGreenKernelUnit (L * m)).aestronglyMeasurable, ?_⟩
          rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
          have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
          simp_rw [h4, Real.enorm_eq_ofReal_abs, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (abs_nonneg _),
            show ∀ t : ℝ, |t| ^ 4 = t ^ 4 from fun t => by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
          rw [← ofReal_integral_eq_lintegral_ofReal hG4 (Eventually.of_forall fun _ => by positivity)]
          exact ENNReal.ofReal_lt_top
        have : IsFiniteMeasure (volume.restrict (unitSquare ×ˢ unitSquare)) :=
          ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare]; exact ENNReal.mul_lt_top ENNReal.one_lt_top ENNReal.one_lt_top⟩
        exact hU.mono_exponent (by norm_num)
      have hS2 : MemLp (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => sin2D (k.1.toNat, k.2.toNat) uv.1 * sin2D (l.1.toNat, l.2.toNat) uv.2)
          2 (volume.restrict (unitSquare ×ˢ unitSquare)) :=
        (memLp_two_iff_integrable_sq (((continuous_sin2D _).comp continuous_fst).mul ((continuous_sin2D _).comp continuous_snd)).aestronglyMeasurable).mpr
          ((((((continuous_sin2D _).comp continuous_fst).mul ((continuous_sin2D _).comp continuous_snd)).pow 2)).continuousOn.integrableOn_compact
            ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)))
      exact hS2.integrable_mul hG2
    unfold IntegrableOn at hint
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
    change (4 * L ^ 4)⁻¹ * (L ^ 4 * ∫ uv, _ ∂(volume.restrict (unitSquare ×ˢ unitSquare))) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hint]
    have hcomm : ∫ x in unitSquare, ∫ y in unitSquare,
        sin2D (k.1.toNat, k.2.toNat) x * sin2D (l.1.toNat, l.2.toNat) y * dirGreenKernelUnit (L * m) x y =
        ∫ x in unitSquare, ∫ y in unitSquare,
          dirGreenKernelUnit (L * m) x y * sin2D (k.1.toNat, k.2.toNat) x * sin2D (l.1.toNat, l.2.toNat) y :=
      integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun y => by ring))
    rw [hcomm, integral_dirGreenKernelUnit_mul_sin2D_sin2D hLm]
    simp only [posBox2D, Finset.mem_product, Finset.mem_Icc] at hk hl
    have hk1 : k.1.toNat ≠ 0 := by omega
    have hk2 : k.2.toNat ≠ 0 := by omega
    have heq_iff : ((k.1.toNat, k.2.toNat) = (l.1.toNat, l.2.toNat) ∧ k.1.toNat ≠ 0 ∧ k.2.toNat ≠ 0) ↔ k = l := by
      simp only [Prod.ext_iff]; omega
    rw [if_congr heq_iff rfl rfl]
    split_ifs with hkl
    · have heig : gffEig (2 * (L * m)) k = 4 * dirEig (L * m) (k.1.toNat, k.2.toNat) := by
        unfold gffEig dirEig neuEig
        have h1 : ((k.1.toNat : ℕ) : ℝ) = (k.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
        have h2 : ((k.2.toNat : ℕ) : ℝ) = (k.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [h1, h2]; ring
      rw [heig, mul_inv]; field_simp [hL.ne', (dirEig_pos hLm _).ne']
    · ring
  dsimp only [Function.comp_apply] at h2
  rwa [hlim_eq] at h2

end

end SymmetryPhysics.QFT2D.Phi42D
