/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletHalfNelson

/-!
# Continuum Half-Dirichlet `φ⁴₂` Probability Measure, Moments, and Schwinger Functions

Constructs the continuum Half-Dirichlet `φ⁴₂` probability measure `dirHDMeasure` and `n`-point
Schwinger functions `dirHDSchwinger` on every rotated and translated open square
`dirSquare θ a L = euclidIsom θ a '' (-L/2, L/2)²` (`L > 0`, `m > 0`, `lam ≥ 0`):

1. **Continuum Half-Dirichlet Measure (`dirHDPartition`, `dirHDMeasure`):**
   proves `0 < dirHDPartition`, `IsProbabilityMeasure (dirHDMeasure m hm L hL lam hlam)`, and
   `integral_dirHDMeasure_eq`.
2. **Continuum Smeared Dirichlet Field (`phiDirUnit`, `phiDirSquare`) and All-Order Moments:**
   proves `MemLp` of all finite orders via first-chaos hypercontractivity + Fatou, yielding
   exact integrability of every `n`-point product `∏ i, phiDirSquare ... (f i)` under
   `dirHDMeasure`, together with linearity (`dirHDSchwinger_update_sub`), permutation symmetry
   (`dirHDSchwinger_perm`), `n = 0` normalization (`dirHDSchwinger_zero`), and exact
   `ISO(2) = ℝ² ⋊ SO(2)` covariance (`dirHDSchwinger_euclidAct`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Classical
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Continuum Half-Dirichlet Partition Function and Probability Measure -/

/-- Continuum Half-Dirichlet `φ⁴₂` partition function on a square of side length `L > 0`:
`Z_L^{HD}(m, lam) = ∫ exp(-(L² lam) V_D^{HD}(L m)) ∂gffMeasure (2 L m)`. -/
def dirHDPartition (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L) (lam : ℝ) : ℝ :=
  ∫ ω, Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) (mul_pos hL hm) ω)
    ∂gffMeasure (2 * (L * m)) (by positivity)

theorem dirHDPartition_pos (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < dirHDPartition m hm L hL lam := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hint := (integrable_exp_neg_dirHDActionUnit (L * m) hLm (mul_nonneg (sq_nonneg L) hlam)).1
  rw [dirHDPartition, integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hint]
  have hsup : Function.support (fun ω => Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  rw [hsup, measure_univ]; exact zero_lt_one

/-- Continuum Half-Dirichlet `φ⁴₂` probability measure on a square of side length `L > 0`. -/
def dirHDMeasure (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L) (lam : ℝ) (_hlam : 0 ≤ lam) :
    Measure GFFSample :=
  (ENNReal.ofReal (dirHDPartition m hm L hL lam)⁻¹) •
    (gffMeasure (2 * (L * m)) (by positivity)).withDensity
      (fun ω => ENNReal.ofReal (Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) (mul_pos hL hm) ω)))

instance instIsProbabilityMeasure_dirHDMeasure (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L)
    (lam : ℝ) (hlam : 0 ≤ lam) : IsProbabilityMeasure (dirHDMeasure m hm L hL lam hlam) := by
  constructor
  have hLm : 0 < L * m := mul_pos hL hm
  rw [dirHDMeasure, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_dirHDActionUnit (L * m) hLm (mul_nonneg (sq_nonneg L) hlam)).1
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have hZ := dirHDPartition_pos m hm L hL hlam
  have hdef : (∫ ω, Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω)
      ∂gffMeasure (2 * (L * m)) (by positivity)) = dirHDPartition m hm L hL lam := rfl
  rw [hdef, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

theorem integral_dirHDMeasure_eq (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L)
    {lam : ℝ} (hlam : 0 ≤ lam) (F : GFFSample → ℝ) :
    ∫ ω, F ω ∂dirHDMeasure m hm L hL lam hlam =
      (dirHDPartition m hm L hL lam)⁻¹ *
        ∫ ω, Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) (mul_pos hL hm) ω) * F ω
          ∂gffMeasure (2 * (L * m)) (by positivity) := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hfm : Measurable (fun ω => ENNReal.ofReal (Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionUnit (L * m) hLm)))
  rw [dirHDMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (dirHDPartition_pos m hm L hL hlam).le),
    smul_eq_mul, integral_withDensity_eq_integral_toReal_smul hfm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem ae_dirHD_of_ae_gff (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L)
    {lam : ℝ} (hlam : 0 ≤ lam) {P : GFFSample → Prop}
    (h : ∀ᵐ ω ∂gffMeasure (2 * (L * m)) (by positivity), P ω) :
    ∀ᵐ ω ∂dirHDMeasure m hm L hL lam hlam, P ω := by
  have hLm : 0 < L * m := mul_pos hL hm
  rw [ae_iff, dirHDMeasure, Measure.smul_apply, smul_eq_mul]
  let ρ : GFFSample → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω))
  have h0 : (gffMeasure (2 * (L * m)) (by positivity)).withDensity ρ {ω | ¬P ω} = 0 :=
    withDensity_absolutelyContinuous _ ρ (ae_iff.mp h)
  change ENNReal.ofReal (dirHDPartition m hm L hL lam)⁻¹ *
      (gffMeasure (2 * (L * m)) (by positivity)).withDensity ρ {ω | ¬P ω} = 0
  rw [h0, mul_zero]

/-! ### 2. Continuum Smeared Dirichlet Field, All-Order Moments, and Schwinger Functions -/

theorem integrableOn_dirPullback (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (f : TestFnR2) :
    IntegrableOn (dirPullback θ a L f) unitSquare volume ∧
      IntegrableOn (fun y => (dirPullback θ a L f y) ^ 2) unitSquare volume :=
  ⟨(continuous_dirPullback θ a L f).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc),
   ((continuous_dirPullback θ a L f).pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)⟩

/-- Continuum smeared Dirichlet field `φ_D(g)` on `(0, 1)²` for `g ∈ L²([0, 1]²)`. -/
def phiDirUnit (m : ℝ) (hm : 0 < m) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : IntegrableOn g unitSquare volume) (hg_sq : IntegrableOn (fun x => (g x) ^ 2) unitSquare volume) :
    GFFSample → ℝ :=
  dirWickLimitRep m hm (by omega : 1 ≤ 1) hg_meas hg_int hg_sq

theorem phiDirUnit_congr {m : ℝ} {hm : 0 < m} {g₁ g₂ : ℝ × ℝ → ℝ} (heq : g₁ = g₂)
    (hm₁ : Measurable g₁) (hi₁ : IntegrableOn g₁ unitSquare volume) (hs₁ : IntegrableOn (fun x => (g₁ x) ^ 2) unitSquare volume)
    (hm₂ : Measurable g₂) (hi₂ : IntegrableOn g₂ unitSquare volume) (hs₂ : IntegrableOn (fun x => (g₂ x) ^ 2) unitSquare volume) :
    phiDirUnit m hm hm₁ hi₁ hs₁ = phiDirUnit m hm hm₂ hi₂ hs₂ := by
  subst heq; rfl

/-- Continuum smeared Dirichlet field `φ_{dirSquare θ a L}(f)` for `f : TestFnR2`. -/
def phiDirSquare (m : ℝ) (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (hL : 0 < L) (f : TestFnR2) :
    GFFSample → ℝ :=
  fun ω => L ^ 2 * phiDirUnit (L * m) (mul_pos hL hm) (measurable_dirPullback θ a L f)
    (integrableOn_dirPullback θ a L f).1 (integrableOn_dirPullback θ a L f).2 ω

theorem measurable_phiDirSquare (m : ℝ) (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (hL : 0 < L) (f : TestFnR2) :
    Measurable (phiDirSquare m hm θ a L hL f) :=
  measurable_const.mul (measurable_dirWickLimitRep _ _ _ _ _ _)

/-- First-chaos hypercontractivity + Fatou yields `MemLp` of all finite orders for `phiDirUnit`. -/
theorem memLp_phiDirUnit_all (m : ℝ) (hm : 0 < m) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : IntegrableOn g unitSquare volume) (hg_sq : IntegrableOn (fun x => (g x) ^ 2) unitSquare volume)
    (q : ℝ≥0∞) (hq : q ≠ ∞) :
    MemLp (phiDirUnit m hm hg_meas hg_int hg_sq) q (gffMeasure (2 * m) (by positivity)) := by
  have h2m : 0 < 2 * m := by positivity
  let μ := gffMeasure (2 * m) h2m
  let p : ℕ := max ⌈q.toReal⌉₊ 1
  have hp1 : 1 ≤ p := le_max_right _ _
  have hqp : q ≤ ((2 * p : ℕ) : ℝ≥0∞) := by
    have hq_eq : q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hq).symm
    rw [hq_eq, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by
      have h1 : q.toReal ≤ (⌈q.toReal⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈q.toReal⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_max_left ⌈q.toReal⌉₊ 1
      push_cast; linarith)
  refine MemLp.mono_exponent ?_ hqp
  have hlim := tendsto_dirWickLp m hm (by omega : 1 ≤ 1) hg_meas hg_int hg_sq
  obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) hlim).exists_seq_tendsto_ae
  have hL2_bd : ∃ V : ℝ, 0 ≤ V ∧ ∀ K : ℕ, ∫ ω, (dirWick m K 1 g ω) ^ 2 ∂μ ≤ V := by
    let V : ℝ := 2 * (∫ ω, (dirWick m 0 1 g ω) ^ 2 ∂μ) +
      2 * ((4 : ℝ) ^ 1 * wickConvConst (2 * m) 1 * (∫ x in unitSquare, (g x) ^ 2))
    refine ⟨V, add_nonneg (mul_nonneg zero_le_two (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (by positivity) (wickConvConst_nonneg (2 * m) h2m 1))
        (integral_nonneg fun _ => sq_nonneg _))), fun K => ?_⟩
    have htail := integral_dirWick_sub_sq_le m hm (Nat.zero_le K) (by omega : 1 ≤ 1) hg_meas hg_int hg_sq
    simp only [Nat.cast_zero, zero_add, inv_one, mul_one] at htail
    have hiK : Integrable (fun ω => (dirWick m K 1 g ω) ^ 2) μ := (memLp_dirWick m hm K 1 hg_int 2 (by simp)).integrable_sq
    have hi0 : Integrable (fun ω => (dirWick m 0 1 g ω) ^ 2) μ := (memLp_dirWick m hm 0 1 hg_int 2 (by simp)).integrable_sq
    have hid : Integrable (fun ω => (dirWick m K 1 g ω - dirWick m 0 1 g ω) ^ 2) μ :=
      ((memLp_dirWick m hm K 1 hg_int 2 (by simp)).sub (memLp_dirWick m hm 0 1 hg_int 2 (by simp))).integrable_sq
    have htri : ∫ ω, (dirWick m K 1 g ω) ^ 2 ∂μ ≤
        2 * ∫ ω, (dirWick m 0 1 g ω) ^ 2 ∂μ + 2 * ∫ ω, (dirWick m K 1 g ω - dirWick m 0 1 g ω) ^ 2 ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi0.const_mul 2) (hid.const_mul 2)]
      exact integral_mono hiK ((hi0.const_mul 2).add (hid.const_mul 2)) fun ω => by
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (dirWick m K 1 g ω - 2 * dirWick m 0 1 g ω)]
    dsimp only [V]; linarith
  obtain ⟨V, hV, hL2⟩ := hL2_bd
  have hmom_K : ∀ K : ℕ, ∫⁻ ω, ENNReal.ofReal ((dirWick m K 1 g ω) ^ (2 * p)) ∂μ ≤
      ENNReal.ofReal (((2 * (p : ℝ) - 1) ^ 1 * V) ^ p) := fun K => by
    have hpoly := isModePoly_dirWick m K 1 hg_int
    have hhc := gff_hypercontractivity_modePoly (2 * m) h2m (posBox2D K) 1 p hp1 hpoly
    have hi := memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_dirWick m hm K 1 hg_int) (2 * p) 1 (by simp))
    have hnn : ∀ ω, 0 ≤ (dirWick m K 1 g ω) ^ (2 * p) := fun ω => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn)]
    have hp1r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    exact ENNReal.ofReal_le_ofReal (hhc.trans (pow_le_pow_left₀
      (mul_nonneg (by linarith) (integral_nonneg fun _ => sq_nonneg _))
      (mul_le_mul_of_nonneg_left (hL2 K) (by linarith)) p))
  have hae_lim : ∀ᵐ ω ∂μ, Tendsto (fun r => dirWick m (ns r) 1 g ω) atTop (𝓝 (phiDirUnit m hm hg_meas hg_int hg_sq ω)) := by
    have hc : ∀ r, (dirWickLp m hm (ns r) 1 hg_int : GFFSample → ℝ) =ᵐ[μ] dirWick m (ns r) 1 g := fun r =>
      MemLp.coeFn_toLp (memLp_dirWick m hm (ns r) 1 hg_int 2 (by simp))
    filter_upwards [hns_ae, dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 1) hg_meas hg_int hg_sq, ae_all_iff.mpr hc] with ω h1 hr h2
    change Tendsto _ atTop (𝓝 (dirWickLimitRep m hm (by omega : 1 ≤ 1) hg_meas hg_int hg_sq ω))
    rw [hr]; exact h1.congr fun r => h2 r
  have hlint_le : ∫⁻ ω, ENNReal.ofReal ((phiDirUnit m hm hg_meas hg_int hg_sq ω) ^ (2 * p)) ∂μ ≤
      ENNReal.ofReal (((2 * (p : ℝ) - 1) ^ 1 * V) ^ p) := by
    have hlim_e : (fun ω => ENNReal.ofReal ((phiDirUnit m hm hg_meas hg_int hg_sq ω) ^ (2 * p))) =ᵐ[μ]
        fun ω => liminf (fun r => ENNReal.ofReal ((dirWick m (ns r) 1 g ω) ^ (2 * p))) atTop :=
      hae_lim.mono fun ω hω =>
        (((ENNReal.continuous_ofReal.comp (continuous_pow (2 * p))).continuousAt.tendsto.comp hω).liminf_eq).symm
    rw [lintegral_congr_ae hlim_e]
    refine (lintegral_liminf_le' fun r => (ENNReal.continuous_ofReal.measurable.comp
      ((memLp_dirWick m hm (ns r) 1 hg_int 2 (by simp)).1.measurable_mk.pow_const (2 * p))).aemeasurable.congr
      (((memLp_dirWick m hm (ns r) 1 hg_int 2 (by simp)).1.ae_eq_mk).symm.mono fun ω hω => by
        dsimp only [Function.comp_apply]; rw [hω])).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun r => hmom_K (ns r)))
  refine ⟨(measurable_dirWickLimitRep m hm (by omega : 1 ≤ 1) hg_meas hg_int hg_sq).aestronglyMeasurable, ?_⟩
  have h2p0 : ((2 * p : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * p ≠ 0)
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top h2p0 (ENNReal.natCast_ne_top (2 * p))]
  have heq : (fun ω => ‖phiDirUnit m hm hg_meas hg_int hg_sq ω‖ₑ ^ (((2 * p : ℕ) : ℝ≥0∞).toReal)) =
      fun ω => ENNReal.ofReal ((phiDirUnit m hm hg_meas hg_int hg_sq ω) ^ (2 * p)) := funext fun ω => by
    rw [ENNReal.toReal_natCast, Real.enorm_eq_ofReal_abs, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), pow_mul, sq_abs, ← pow_mul]
  rw [heq]
  exact hlint_le.trans_lt ENNReal.ofReal_lt_top

theorem integrable_prod_phiDirSquare_dirHDMeasure (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L)
    {lam : ℝ} (hlam : 0 ≤ lam) (θ : ℝ) (a : ℝ × ℝ) {n : ℕ} (f : Fin n → TestFnR2) :
    Integrable (fun ω => ∏ i : Fin n, phiDirSquare m hm θ a L hL (f i) ω)
      (dirHDMeasure m hm L hL lam hlam) := by
  have hLm : 0 < L * m := mul_pos hL hm
  let μ := gffMeasure (2 * (L * m)) (by positivity)
  have hne0 : ENNReal.ofReal (dirHDPartition m hm L hL lam)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (dirHDPartition_pos m hm L hL hlam))).ne'
  have hfm : Measurable (fun ω => ENNReal.ofReal (Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionUnit (L * m) hLm)))
  rw [dirHDMeasure, integrable_smul_measure hne0 ENNReal.ofReal_ne_top,
    integrable_withDensity_iff hfm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hprod_mem : ∀ s : Finset (Fin n), ∀ q : ℝ≥0∞, q ≠ ∞ →
      MemLp (fun ω => ∏ i ∈ s, phiDirSquare m hm θ a L hL (f i) ω) q μ := fun s => by
    induction s using Finset.induction_on with
    | empty => intro q _; simpa using memLp_const (1 : ℝ)
    | insert j s hj ih =>
      intro q hq; simp_rw [Finset.prod_insert hj]
      exact memLp_mul_of_all (fun r hr => (memLp_phiDirUnit_all (L * m) hLm _ _ _ r hr).const_mul (L ^ 2)) ih q hq
  have hexp_mem : MemLp (fun ω => Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω)) 2 μ := by
    have hexp_m : Measurable (fun ω => Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionUnit (L * m) hLm))
    refine (memLp_two_iff_integrable_sq hexp_m.aestronglyMeasurable).mpr ?_
    exact (integrable_exp_neg_dirHDActionUnit (L * m) hLm (by positivity : 0 ≤ 2 * (L ^ 2 * lam))).1.congr
      (Eventually.of_forall fun ω => by dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  exact (hexp_mem.integrable_mul (hprod_mem Finset.univ 2 (by simp))).congr (Eventually.of_forall fun ω => by
    dsimp only [Pi.mul_apply]; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm])

/-- **Continuum Half-Dirichlet `φ⁴₂` `n`-Point Schwinger Function** on `dirSquare θ a L`:
`S_{dirSquare θ a L}^{HD}(f₁, …, fₙ) = ∫ (∏_i φ_Ω(f_i)) dμ_Ω^{HD}`. -/
def dirHDSchwinger (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (hL : 0 < L) (n : ℕ) (f : Fin n → TestFnR2) : ℝ :=
  ∫ ω, (∏ i : Fin n, phiDirSquare m hm θ a L hL (f i) ω) ∂dirHDMeasure m hm L hL lam hlam

theorem dirHDSchwinger_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (hL : 0 < L) (f : Fin 0 → TestFnR2) :
    dirHDSchwinger m hm lam hlam θ a L hL 0 f = 1 := by
  simp [dirHDSchwinger]

theorem dirHDSchwinger_perm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (hL : 0 < L) {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → TestFnR2) :
    dirHDSchwinger m hm lam hlam θ a L hL n (f ∘ σ) = dirHDSchwinger m hm lam hlam θ a L hL n f := by
  unfold dirHDSchwinger; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  exact Equiv.prod_comp σ fun i => phiDirSquare m hm θ a L hL (f i) ω

/-- **Exact `ISO(2) = ℝ² ⋊ SO(2)` Covariance of Continuum Half-Dirichlet `φ⁴₂` Schwinger Functions:**
for EVERY mass `m > 0`, coupling `lam ≥ 0`, square `dirSquare θ₂ a₂ L`, rotation `θ₁ : ℝ`, and
translation `a₁ : ℝ × ℝ`,
`S_{euclidIsom θ₁ a₁ '' Ω}^{HD}(g^* f₁, …, g^* fₙ) = S_Ω^{HD}(f₁, …, fₙ)`. -/
theorem dirHDSchwinger_euclidAct (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (θ₁ θ₂ : ℝ) (a₁ a₂ : ℝ × ℝ) (L : ℝ) (hL : 0 < L) (n : ℕ) (f : Fin n → TestFnR2) :
    dirHDSchwinger m hm lam hlam (θ₁ + θ₂) (euclidIsom θ₁ a₁ a₂) L hL n (fun i => (f i).euclidAct θ₁ a₁) =
      dirHDSchwinger m hm lam hlam θ₂ a₂ L hL n f := by
  unfold dirHDSchwinger; congr 1; funext ω; refine Finset.prod_congr rfl fun i _ => ?_
  unfold phiDirSquare
  rw [phiDirUnit_congr (dirPullback_euclidAct θ₁ θ₂ a₁ a₂ L (f i))]

/-! ### 3. Exact Multilinearity (`f_i = g - h`) -/

theorem phiDirSquare_add_ae (m : ℝ) (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (hL : 0 < L) (f g : TestFnR2) :
    phiDirSquare m hm θ a L hL (f + g) =ᵐ[gffMeasure (2 * (L * m)) (by positivity)]
      fun ω => phiDirSquare m hm θ a L hL f ω + phiDirSquare m hm θ a L hL g ω := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hLp : dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) (measurable_dirPullback θ a L (f + g))
        (integrableOn_dirPullback θ a L (f + g)).1 (integrableOn_dirPullback θ a L (f + g)).2 =
      dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) (measurable_dirPullback θ a L f)
        (integrableOn_dirPullback θ a L f).1 (integrableOn_dirPullback θ a L f).2 +
      dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) (measurable_dirPullback θ a L g)
        (integrableOn_dirPullback θ a L g).1 (integrableOn_dirPullback θ a L g).2 := by
    refine tendsto_nhds_unique (tendsto_dirWickLp (L * m) hLm (by omega : 1 ≤ 1) _ _ _)
      (((tendsto_dirWickLp (L * m) hLm (by omega : 1 ≤ 1) _ _ _).add
        (tendsto_dirWickLp (L * m) hLm (by omega : 1 ≤ 1) _ _ _)).congr fun K => ?_)
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (dirWickLp (L * m) hLm K 1 (integrableOn_dirPullback θ a L f).1)
        (dirWickLp (L * m) hLm K 1 (integrableOn_dirPullback θ a L g).1),
      MemLp.coeFn_toLp (memLp_dirWick (L * m) hLm K 1 (integrableOn_dirPullback θ a L (f + g)).1 2 (by simp)),
      MemLp.coeFn_toLp (memLp_dirWick (L * m) hLm K 1 (integrableOn_dirPullback θ a L f).1 2 (by simp)),
      MemLp.coeFn_toLp (memLp_dirWick (L * m) hLm K 1 (integrableOn_dirPullback θ a L g).1 2 (by simp))] with ω hadd hfg hf hg
    dsimp only [dirWickLp] at hadd hfg hf hg ⊢; rw [hadd, Pi.add_apply, hf, hg, hfg]
    unfold dirWick
    have hphi_c : Continuous (phiDir K ω) :=
      continuous_finsetSum _ fun _ _ => (continuous_const.mul (continuous_sin2D _)).mul continuous_const
    have hif : IntegrableOn (fun x => wickPoly 1 (dirVar (L * m) K x) (phiDir K ω x) * dirPullback θ a L f x) unitSquare volume :=
      (hphi_c.mul (continuous_dirPullback θ a L f)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hig : IntegrableOn (fun x => wickPoly 1 (dirVar (L * m) K x) (phiDir K ω x) * dirPullback θ a L g x) unitSquare volume :=
      (hphi_c.mul (continuous_dirPullback θ a L g)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [← integral_add hif hig]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [dirPullback, wickPoly_one]; ring)
  filter_upwards [dirWickLimitRep_ae_eq (L * m) hLm (by omega : 1 ≤ 1) (measurable_dirPullback θ a L (f + g)) _ _,
    dirWickLimitRep_ae_eq (L * m) hLm (by omega : 1 ≤ 1) (measurable_dirPullback θ a L f) _ _,
    dirWickLimitRep_ae_eq (L * m) hLm (by omega : 1 ≤ 1) (measurable_dirPullback θ a L g) _ _,
    Lp.coeFn_add (dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) (measurable_dirPullback θ a L f) _ _)
      (dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) (measurable_dirPullback θ a L g) _ _)] with ω h1 h2 h3 h4
  unfold phiDirSquare phiDirUnit; rw [h1, hLp, h4, Pi.add_apply, ← h2, ← h3]; ring

theorem phiDirSquare_sub_ae (m : ℝ) (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (hL : 0 < L) (f g : TestFnR2) :
    phiDirSquare m hm θ a L hL (f - g) =ᵐ[gffMeasure (2 * (L * m)) (by positivity)]
      fun ω => phiDirSquare m hm θ a L hL f ω - phiDirSquare m hm θ a L hL g ω := by
  have h1 := phiDirSquare_add_ae m hm θ a L hL (f - g) g
  have hfg : (f - g) + g = f := by ext x; simp
  rw [hfg] at h1
  exact h1.mono fun ω hω => by linarith

/-- Exact multilinearity (`f_i = g - h`) of `dirHDSchwinger` in slot `i₀`. -/
theorem dirHDSchwinger_update_sub (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (hL : 0 < L) {n : ℕ} (f : Fin n → TestFnR2)
    (i₀ : Fin n) (g h : TestFnR2) :
    dirHDSchwinger m hm lam hlam θ a L hL n (Function.update f i₀ (g - h)) =
      dirHDSchwinger m hm lam hlam θ a L hL n (Function.update f i₀ g) -
        dirHDSchwinger m hm lam hlam θ a L hL n (Function.update f i₀ h) := by
  unfold dirHDSchwinger
  rw [← integral_sub (integrable_prod_phiDirSquare_dirHDMeasure m hm L hL hlam θ a _)
    (integrable_prod_phiDirSquare_dirHDMeasure m hm L hL hlam θ a _)]
  refine integral_congr_ae (ae_dirHD_of_ae_gff m hm L hL hlam ((phiDirSquare_sub_ae m hm θ a L hL g h).mono fun ω hω => ?_))
  have hsplit : ∀ u : TestFnR2, ∏ i : Fin n, phiDirSquare m hm θ a L hL (Function.update f i₀ u i) ω =
      phiDirSquare m hm θ a L hL u ω * ∏ i ∈ Finset.univ.erase i₀, phiDirSquare m hm θ a L hL (f i) ω := fun u => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
    congr 1; exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  dsimp only at hω ⊢
  rw [hsplit (g - h), hsplit g, hsplit h, hω]; ring

end

end SymmetryPhysics.QFT2D.Phi42D
