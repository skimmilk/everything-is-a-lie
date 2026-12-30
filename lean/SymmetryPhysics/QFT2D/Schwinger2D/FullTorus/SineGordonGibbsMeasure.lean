/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.SineGordonStability

/-!
# Continuum Subcritical (`β² < 4π`) Sine-Gordon Gibbs Probability Measure on `T²`

Constructs the continuum sine-Gordon Gibbs probability measure on the unit two-torus `T²`
for every mass `m > 0`, every subcritical frequency `β` with `0 ≤ β² < 4π`, and all real
couplings `μ, θ ∈ ℝ`.

Scope note: this construction covers the entire subcritical regime `β² < 4π`. The massive
Schwinger model sits at the critical Coleman point `β² = 4π`, where UV cutoff removal of the
continuum interaction remains open.

Main results:
1. **Continuum Interaction & Uniform `L²` Exponential Bound (`sineGordonContinuumAction`,
   `integral_exp_sineGordonHeatAction_le`, `integral_exp_sineGordonContinuumAction_le`):**
   passes the uniform UV bound of `exists_uniform_exp_moment_bound_sineGordon` through `N → ∞`
   and `δ → 0⁺` via subsequence a.e. convergence + Fatou's lemma, proving `exp(μ V_δ)` and
   `exp(μ V₀)` lie in `L²(gffMeasure m hm)` with a uniform `δ`-independent bound.
2. **`L¹` Convergence of Boltzmann Weights (`tendsto_L1_exp_sineGordonHeatAction`):**
   combines the elementary bound `|e^a - e^b| ≤ |a - b| (e^a + e^b)` with Cauchy–Schwarz and
   `L²` convergence `V_δ → V₀` to prove `∫ |exp(μ V_δ) - exp(μ V₀)| ∂gffMeasure → 0` as `δ → 0⁺`.
3. **Partition Function Positivity & Gibbs Measure (`sineGordonPartition`,
   `sineGordonPartition_pos`, `sineGordonGibbsMeasure`, `isProbabilityMeasure_sineGordonGibbsMeasure`):**
   proves `0 < Z_SG(m, β, μ, θ) < ∞` via Jensen's inequality (`Z_SG ≥ exp(μ E[V₀]) = exp(μ cos θ)`),
   constructs the normalized Gibbs probability measure
   `dμ_SG = Z_SG⁻¹ exp(μ V₀) dμ_GFF`, and proves convergence of expectations
   `∫ F dμ_{SG, δ} → ∫ F dμ_SG` for every bounded measurable observable `F`.
4. **Non-Vacuous Concrete Witness (`sineGordonGibbs_nonvacuity_check`):** at `m = 1, β = 1, μ = 1, θ = 0`
   (`β² = 1 < 4π`), proves `Z_SG ≥ exp 1 > 1` and verifies all measure and convergence properties.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Continuum Subcritical Action & Uniform `L²` Exponential Bounds via Fatou -/

/-- Continuum UV-removed (`δ → 0⁺`) sine-Gordon interaction in `L²(gffMeasure m hm)` for `β² < 4π`. -/
def sineGordonContinuumAction (m : ℝ) (hm : 0 < m) (β : ℝ) (hβ : β ^ 2 < 4 * Real.pi) (θ : ℝ) :
    Lp ℝ 2 (gffMeasure m hm) :=
  Classical.choose (tendsto_sineGordonHeatAction_L2_subcritical hm hβ θ)

theorem tendsto_sineGordonHeatAction_to_continuum {m : ℝ} (hm : 0 < m) {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) (θ : ℝ) :
    Tendsto (fun δ : ℝ => if hδ : 0 < δ then sineGordonHeatAction m hm δ hδ β θ else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sineGordonContinuumAction m hm β hβ θ)) :=
  (Classical.choose_spec (tendsto_sineGordonHeatAction_L2_subcritical hm hβ θ)).1

/-- Mean value bound for the real exponential: `|e^a - e^b| ≤ |a - b| * (e^a + e^b)`. -/
lemma abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
  have hle : ∀ x y : ℝ, x ≤ y → Real.exp y - Real.exp x ≤ (y - x) * Real.exp y := fun x y hxy => by
    have h1 : 1 - Real.exp (x - y) ≤ y - x := by linarith [Real.add_one_le_exp (x - y)]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos y).le
    have hl : (1 - Real.exp (x - y)) * Real.exp y = Real.exp y - Real.exp x := by
      rw [sub_mul, one_mul, ← Real.exp_add]; ring_nf
    linarith
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    calc Real.exp b - Real.exp a ≤ (b - a) * Real.exp b := hle a b hab
      _ ≤ (b - a) * (Real.exp a + Real.exp b) := by nlinarith [Real.exp_pos a]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
    calc Real.exp a - Real.exp b ≤ (a - b) * Real.exp a := hle b a hba
      _ ≤ (a - b) * (Real.exp a + Real.exp b) := by nlinarith [Real.exp_pos b]

/-- Passage of a uniform exponential moment bound across an `L²`-convergent sequence via Fatou's lemma. -/
private lemma exp_integral_le_of_tendsto_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → Lp ℝ 2 μ} {g : Lp ℝ 2 μ} {μ_c M : ℝ} (hM : 0 ≤ M)
    (htend : Tendsto f atTop (𝓝 g))
    (hbd : ∀ n : ℕ, ∫ ω, Real.exp (μ_c * (f n : α → ℝ) ω) ∂μ ≤ M)
    (hint : ∀ n : ℕ, Integrable (fun ω => Real.exp (μ_c * (f n : α → ℝ) ω)) μ) :
    Integrable (fun ω => Real.exp (μ_c * (g : α → ℝ) ω)) μ ∧
    ∫ ω, Real.exp (μ_c * (g : α → ℝ) ω) ∂μ ≤ M := by
  have h1 : TendstoInMeasure μ (fun n => (f n : α → ℝ)) atTop (g : α → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun n => (Lp.aestronglyMeasurable (f n))) (Lp.aestronglyMeasurable g)
      (by
        have h2 : Tendsto (fun n => ‖f n - g‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp htend
        have h3 : Tendsto (fun n => ENNReal.ofReal ‖f n - g‖) atTop (𝓝 0) := by
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h2
        refine h3.congr fun n => ?_
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        exact eLpNorm_congr_ae (Lp.coeFn_sub (f n) g))
  obtain ⟨ns, hns_mono, hns_ae⟩ := h1.exists_seq_tendsto_ae
  have hlin_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (μ_c * (g : α → ℝ) ω)) ∂μ ≤ ENNReal.ofReal M := by
    have hlim_ae : ∀ᵐ ω ∂μ,
        ENNReal.ofReal (Real.exp (μ_c * (g : α → ℝ) ω)) =
        Filter.liminf (fun k => ENNReal.ofReal (Real.exp (μ_c * (f (ns k) : α → ℝ) ω))) atTop := by
      filter_upwards [hns_ae] with ω hω
      exact ((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).tendsto _ |>.comp hω).liminf_eq.symm
    rw [lintegral_congr_ae hlim_ae]
    refine (MeasureTheory.lintegral_liminf_le' fun k =>
      (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).aemeasurable.comp_aemeasurable
        (Lp.aestronglyMeasurable (f (ns k))).aemeasurable).trans ?_
    refine Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
    change ∫⁻ ω, ENNReal.ofReal (Real.exp (μ_c * (f (ns k) : α → ℝ) ω)) ∂μ ≤ ENNReal.ofReal M
    rw [← ofReal_integral_eq_lintegral_ofReal (hint (ns k)) (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (hbd (ns k))
  have hg_meas : AEStronglyMeasurable (fun ω => Real.exp (μ_c * (g : α → ℝ) ω)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable g)
  have hg_int : Integrable (fun ω => Real.exp (μ_c * (g : α → ℝ) ω)) μ := by
    refine ⟨hg_meas, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hrew : ∀ ω, ENNReal.ofReal ‖Real.exp (μ_c * (g : α → ℝ) ω)‖ =
        ENNReal.ofReal (Real.exp (μ_c * (g : α → ℝ) ω)) := fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simp_rw [hrew]
    exact lt_of_le_of_lt hlin_le ENNReal.ofReal_lt_top
  refine ⟨hg_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le) hg_meas]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le).trans_eq (ENNReal.toReal_ofReal hM)

/-- Uniform exponential moment bound for the `N → ∞` heat-regulated interaction `sineGordonHeatAction`
for all `δ ∈ (0, 1]`, `β² < 4π`, and `μ, θ ∈ ℝ`. -/
theorem exists_uniform_exp_moment_bound_heatAction {m β : ℝ} (hm : 0 < m)
    (hβ : β ^ 2 < 4 * Real.pi) (μ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 → ∀ (θ : ℝ),
      Integrable (fun ω => Real.exp (μ * (sineGordonHeatAction m hm δ hδ β θ : GFFSample → ℝ) ω))
        (gffMeasure m hm) ∧
      ∫ ω, Real.exp (μ * (sineGordonHeatAction m hm δ hδ β θ : GFFSample → ℝ) ω)
        ∂gffMeasure m hm ≤ M := by
  obtain ⟨M, hM_pos, hM⟩ := exists_uniform_exp_moment_bound_sineGordon hm hβ μ
  refine ⟨M, hM_pos, fun δ hδ hδ1 θ => ?_⟩
  let f : ℕ → Lp ℝ 2 (gffMeasure m hm) := fun N =>
    (memLp_sineGordonHeatCutoff hm δ N β θ).toLp (sineGordonHeatCutoff m δ N β θ)
  have hbd : ∀ N : ℕ, Integrable (fun ω => Real.exp (μ * (f N : GFFSample → ℝ) ω)) (gffMeasure m hm) ∧
      ∫ ω, Real.exp (μ * (f N : GFFSample → ℝ) ω) ∂gffMeasure m hm ≤ M := fun N => by
    have hae := (memLp_sineGordonHeatCutoff hm δ N β θ).coeFn_toLp
    have hint_cut : Integrable (fun ω => Real.exp (μ * sineGordonHeatCutoff m δ N β θ ω)) (gffMeasure m hm) := by
      refine (integrable_const (Real.exp (|μ| * Real.exp (β ^ 2 / 2 * heatVar m δ N)))).mono'
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
          (memLp_sineGordonHeatCutoff hm δ N β θ).aestronglyMeasurable)
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg μ)
      have h1 := norm_integral_le_integral_norm (f := wickCosineHeat m δ N β θ ω) (μ := volume.restrict unitSquare)
      have h2 : ∫ x in unitSquare, ‖wickCosineHeat m δ N β θ ω x‖ ≤
          ∫ _x in unitSquare, Real.exp (β ^ 2 / 2 * heatVar m δ N) := by
        refine setIntegral_mono_on ?_ (integrableOn_const (by rw [volume_unitSquare]; simp))
          measurableSet_unitSquare fun x _ => ?_
        · have hcont : Continuous (fun x => ‖wickCosineHeat m δ N β θ ω x‖) := by
            refine Continuous.norm ?_
            unfold wickCosineHeat heatFieldCutoff
            refine continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul ?_).add continuous_const))
            refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
            unfold fourierBasis2D; split_ifs <;> fun_prop
          exact hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        · rw [Real.norm_eq_abs]; unfold wickCosineHeat; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      have hv : ∫ _x in unitSquare, Real.exp (β ^ 2 / 2 * heatVar m δ N) =
          Real.exp (β ^ 2 / 2 * heatVar m δ N) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_unitSquare]; simp
      simpa [sineGordonHeatCutoff, Real.norm_eq_abs] using h1.trans (h2.trans_eq hv)
    have hcongr : (fun ω => Real.exp (μ * sineGordonHeatCutoff m δ N β θ ω)) =ᵐ[gffMeasure m hm]
        fun ω => Real.exp (μ * (f N : GFFSample → ℝ) ω) :=
      hae.mono fun ω hω => by simp [f, hω]
    exact ⟨hint_cut.congr hcongr, (integral_congr_ae hcongr.symm).le.trans (hM δ hδ hδ1 N θ)⟩
  exact exp_integral_le_of_tendsto_L2 hM_pos.le (tendsto_sineGordonHeatCutoff_toLp hm hδ β θ)
    (fun N => (hbd N).2) (fun N => (hbd N).1)

/-- Uniform exponential moment integrability of the continuum UV-removed interaction `V₀` for `β² < 4π`. -/
theorem integrable_exp_sineGordonContinuumAction {m β : ℝ} (hm : 0 < m)
    (hβ : β ^ 2 < 4 * Real.pi) (μ θ : ℝ) :
    Integrable (fun ω => Real.exp (μ * (sineGordonContinuumAction m hm β hβ θ : GFFSample → ℝ) ω))
      (gffMeasure m hm) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_uniform_exp_moment_bound_heatAction hm hβ μ
  let δn : ℕ → ℝ := fun n => 1 / ((n + 1 : ℕ) : ℝ)
  have hδn_pos : ∀ n : ℕ, 0 < δn n := fun n => by dsimp [δn]; positivity
  have hδn_le1 : ∀ n : ℕ, δn n ≤ 1 := fun n => by
    dsimp [δn]; rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos n
  have hδn_lim : Tendsto δn atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [δn] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Eventually.of_forall hδn_pos)
  have hseq_lim : Tendsto (fun n : ℕ => sineGordonHeatAction m hm (δn n) (hδn_pos n) β θ)
      atTop (nhds (sineGordonContinuumAction m hm β hβ θ)) := by
    have h := (tendsto_sineGordonHeatAction_to_continuum hm hβ θ).comp hδn_lim
    refine h.congr fun n => ?_; simp [hδn_pos n]
  exact (exp_integral_le_of_tendsto_L2 hM_pos.le hseq_lim
    (fun n => (hM (δn n) (hδn_pos n) (hδn_le1 n) θ).2)
    (fun n => (hM (δn n) (hδn_pos n) (hδn_le1 n) θ).1)).1

/-! ### 2. `L¹` Convergence of Boltzmann Weights & Partition Function Positivity -/

/-- **`L¹(gffMeasure m hm)` Convergence of Sine-Gordon Boltzmann Weights (`δ → 0⁺`):**
for every `m > 0`, `β² < 4π`, and `μ, θ ∈ ℝ`,
`∫ |exp(μ V_δ) - exp(μ V₀)| ∂gffMeasure m hm → 0` as `δ → 0⁺`. -/
theorem tendsto_L1_exp_sineGordonHeatAction {m β : ℝ} (hm : 0 < m)
    (hβ : β ^ 2 < 4 * Real.pi) (μ θ : ℝ) :
    Tendsto (fun δ : ℝ => if hδ : 0 < δ then
      ∫ ω, |Real.exp (μ * (sineGordonHeatAction m hm δ hδ β θ : GFFSample → ℝ) ω) -
            Real.exp (μ * (sineGordonContinuumAction m hm β hβ θ : GFFSample → ℝ) ω)|
        ∂gffMeasure m hm else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  let P := gffMeasure m hm
  let V₀ := sineGordonContinuumAction m hm β hβ θ
  obtain ⟨M2, hM2_pos, hM2⟩ := exists_uniform_exp_moment_bound_heatAction hm hβ (2 * μ)
  have hV0_2int := integrable_exp_sineGordonContinuumAction hm hβ (2 * μ) θ
  let B_exp : ℝ := Real.sqrt M2 + Real.sqrt (∫ ω, Real.exp ((2 * μ) * (V₀ : GFFSample → ℝ) ω) ∂P)
  have hB_nn : 0 ≤ B_exp := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hL2_lim : Tendsto (fun δ : ℝ => ‖(if hδ : 0 < δ then sineGordonHeatAction m hm δ hδ β θ else 0) - V₀‖)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_sineGordonHeatAction_to_continuum hm hβ θ)
  have hupper : Tendsto (fun δ : ℝ => |μ| * B_exp *
      ‖(if hδ : 0 < δ then sineGordonHeatAction m hm δ hδ β θ else 0) - V₀‖)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa using hL2_lim.const_mul (|μ| * B_exp)
  refine squeeze_zero' ?_ ?_ hupper
  · exact eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => by
      rw [dif_pos hδ]; exact integral_nonneg fun _ => abs_nonneg _
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ ⟨hδ, hδ1⟩
    rw [dif_pos hδ, dif_pos hδ]
    let Vδ := sineGordonHeatAction m hm δ hδ β θ
    have hVδ_1int := (exists_uniform_exp_moment_bound_heatAction hm hβ μ).choose_spec.2 δ hδ hδ1.le θ |>.1
    have hV0_1int := integrable_exp_sineGordonContinuumAction hm hβ μ θ
    have hVδ_2 := hM2 δ hδ hδ1.le θ
    have hmem_exp : ∀ (W : Lp ℝ 2 P),
        Integrable (fun ω => Real.exp ((2 * μ) * (W : GFFSample → ℝ) ω)) P →
        MemLp (fun ω => Real.exp (μ * (W : GFFSample → ℝ) ω)) 2 P ∧
        ∫ ω, (Real.exp (μ * (W : GFFSample → ℝ) ω)) ^ 2 ∂P =
          ∫ ω, Real.exp ((2 * μ) * (W : GFFSample → ℝ) ω) ∂P := fun W hW2 => by
      have hsq : ∀ ω, (Real.exp (μ * (W : GFFSample → ℝ) ω)) ^ 2 =
          Real.exp ((2 * μ) * (W : GFFSample → ℝ) ω) := fun ω => by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hmeas : AEStronglyMeasurable (fun ω => Real.exp (μ * (W : GFFSample → ℝ) ω)) P :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable W)
      have hmem2 : MemLp (fun ω => Real.exp (μ * (W : GFFSample → ℝ) ω)) 2 P := by
        rw [memLp_two_iff_integrable_sq hmeas]
        exact hW2.congr (Eventually.of_forall fun ω => (hsq ω).symm)
      exact ⟨hmem2, integral_congr_ae (Eventually.of_forall hsq)⟩
    have hEδ := hmem_exp Vδ hVδ_2.1
    have hE0 := hmem_exp V₀ hV0_2int
    have hcs : ∀ (f g : GFFSample → ℝ), MemLp f 2 P → MemLp g 2 P →
        Integrable (fun ω => |f ω| * |g ω|) P ∧
        ∫ ω, |f ω| * |g ω| ∂P ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂P) := fun f g hf hg => by
      have hint_fg : Integrable (fun ω => |f ω| * |g ω|) P := hf.abs.integrable_mul hg.abs
      refine ⟨hint_fg, ?_⟩
      have hf2 : MemLp (fun ω => |f ω|) (ENNReal.ofReal 2) P := by
        rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]; exact hf.abs
      have hg2 : MemLp (fun ω => |g ω|) (ENNReal.ofReal 2) P := by
        rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]; exact hg.abs
      have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := (2 : ℝ)) (q := (2 : ℝ))
        Real.HolderConjugate.two_two (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall fun _ => abs_nonneg _) hf2 hg2
      simpa only [Real.sqrt_eq_rpow, one_div, Real.rpow_two, sq_abs] using hhold
    have hdiff_mem : MemLp (fun ω => (Vδ : GFFSample → ℝ) ω - (V₀ : GFFSample → ℝ) ω) 2 P :=
      (Lp.memLp Vδ).sub (Lp.memLp V₀)
    have hdiff_norm : Real.sqrt (∫ ω, ((Vδ : GFFSample → ℝ) ω - (V₀ : GFFSample → ℝ) ω) ^ 2 ∂P) = ‖Vδ - V₀‖ := by
      have hsq : ∫ ω, ((Vδ : GFFSample → ℝ) ω - (V₀ : GFFSample → ℝ) ω) ^ 2 ∂P = ‖Vδ - V₀‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub Vδ V₀] with ω hω
        rw [hω, RCLike.inner_apply, conj_trivial, sq]; simp
      rw [hsq, Real.sqrt_sq (norm_nonneg _)]
    have hcs1 := hcs _ _ hdiff_mem hEδ.1
    have hcs2 := hcs _ _ hdiff_mem hE0.1
    have hpt : ∀ ω, |Real.exp (μ * (Vδ : GFFSample → ℝ) ω) - Real.exp (μ * (V₀ : GFFSample → ℝ) ω)| ≤
        |μ| * (|(Vδ : GFFSample → ℝ) ω - (V₀ : GFFSample → ℝ) ω| * |Real.exp (μ * (Vδ : GFFSample → ℝ) ω)| +
               |(Vδ : GFFSample → ℝ) ω - (V₀ : GFFSample → ℝ) ω| * |Real.exp (μ * (V₀ : GFFSample → ℝ) ω)|) := fun ω => by
      have h1 := abs_exp_sub_exp_le (μ * (Vδ : GFFSample → ℝ) ω) (μ * (V₀ : GFFSample → ℝ) ω)
      rw [← mul_sub, abs_mul] at h1
      rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      linarith
    have hint_lhs : Integrable (fun ω => |Real.exp (μ * (Vδ : GFFSample → ℝ) ω) -
        Real.exp (μ * (V₀ : GFFSample → ℝ) ω)|) P := (hVδ_1int.sub hV0_1int).abs
    calc ∫ ω, |Real.exp (μ * (Vδ : GFFSample → ℝ) ω) - Real.exp (μ * (V₀ : GFFSample → ℝ) ω)| ∂P
        ≤ ∫ ω, |μ| * (|(Vδ : GFFSample → ℝ) ω - (V₀ : GFFSample → ℝ) ω| * |Real.exp (μ * (Vδ : GFFSample → ℝ) ω)| +
            |(Vδ : GFFSample → ℝ) ω - (V₀ : GFFSample → ℝ) ω| * |Real.exp (μ * (V₀ : GFFSample → ℝ) ω)|) ∂P :=
          integral_mono hint_lhs ((hcs1.1.add hcs2.1).const_mul |μ|) hpt
      _ = |μ| * ((∫ ω, |(Vδ : GFFSample → ℝ) ω - (V₀ : GFFSample → ℝ) ω| * |Real.exp (μ * (Vδ : GFFSample → ℝ) ω)| ∂P) +
            ∫ ω, |(Vδ : GFFSample → ℝ) ω - (V₀ : GFFSample → ℝ) ω| * |Real.exp (μ * (V₀ : GFFSample → ℝ) ω)| ∂P) := by
          rw [integral_const_mul, integral_add hcs1.1 hcs2.1]
      _ ≤ |μ| * (‖Vδ - V₀‖ * Real.sqrt M2 +
            ‖Vδ - V₀‖ * Real.sqrt (∫ ω, Real.exp ((2 * μ) * (V₀ : GFFSample → ℝ) ω) ∂P)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (abs_nonneg μ)
          · exact hcs1.2.trans (by
              rw [hdiff_norm, hEδ.2]
              exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVδ_2.2) (norm_nonneg _))
          · exact hcs2.2.trans_eq (by rw [hdiff_norm, hE0.2])
      _ = |μ| * B_exp * ‖Vδ - V₀‖ := by dsimp [B_exp]; ring

/-- Expectation of the heat-regulated interaction `E[sineGordonHeatCutoff m δ N β θ] = cos θ`. -/
theorem integral_sineGordonHeatCutoff {m : ℝ} (hm : 0 < m) (δ : ℝ) (N : ℕ) (β θ : ℝ) :
    ∫ ω, sineGordonHeatCutoff m δ N β θ ω ∂gffMeasure m hm = Real.cos θ := by
  let P := gffMeasure m hm
  have hpt : ∀ x : ℝ × ℝ, ∫ ω, wickCosineHeat m δ N β θ ω x ∂P = Real.cos θ := fun x => by
    have hcf := integral_cexp_linear_heatFieldCutoff hm δ N (fun _ : Fin 1 => x) (fun _ => β)
    have hre := congrArg Complex.re
      (show ∫ ω, Complex.exp (Complex.I * ((β * heatFieldCutoff m δ N ω x + θ : ℝ) : ℂ)) ∂P =
          ((Real.exp (-(1 / 2) * (β ^ 2 * heatVar m δ N)) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by
        have hrew : ∀ ω, Complex.exp (Complex.I * ((β * heatFieldCutoff m δ N ω x + θ : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (θ : ℂ)) *
              Complex.exp (Complex.I * ((∑ i : Fin 1, β * heatFieldCutoff m δ N ω x : ℝ) : ℂ)) := fun ω => by
          rw [← Complex.exp_add]; congr 1; simp; ring
        simp_rw [hrew]; rw [integral_const_mul, hcf]
        have hcov : ∑ i : Fin 1, ∑ j : Fin 1, β * β * heatCov m δ N x x = β ^ 2 * heatVar m δ N := by
          simp [heatCov_diag_eq_heatVar, sq]
        rw [hcov]; ring)
    have hcos_eq : ∫ ω, Real.cos (β * heatFieldCutoff m δ N ω x + θ) ∂P =
        Real.exp (-(1 / 2) * (β ^ 2 * heatVar m δ N)) * Real.cos θ := by
      have hmeas_hf : Measurable (fun ω : GFFSample => heatFieldCutoff m δ N ω x) := by
        unfold heatFieldCutoff
        exact Finset.measurable_sum _ fun k _ =>
          ((measurable_const.mul (measurable_pi_apply k)).mul measurable_const)
      have hint_c : Integrable (fun ω => Complex.exp (Complex.I * ((β * heatFieldCutoff m δ N ω x + θ : ℝ) : ℂ))) P :=
        (integrable_const (1 : ℝ)).mono'
          (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            ((measurable_const.mul hmeas_hf).add measurable_const)))).aestronglyMeasurable
          (Eventually.of_forall fun ω => by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
      have hre_l : (∫ ω, Complex.exp (Complex.I * ((β * heatFieldCutoff m δ N ω x + θ : ℝ) : ℂ)) ∂P).re =
          ∫ ω, Real.cos (β * heatFieldCutoff m δ N ω x + θ) ∂P := by
        rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_c]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [Complex.reCLM_apply, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      have hre_r : (((Real.exp (-(1 / 2) * (β ^ 2 * heatVar m δ N)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ))).re =
          Real.exp (-(1 / 2) * (β ^ 2 * heatVar m δ N)) * Real.cos θ := by
        rw [mul_comm Complex.I, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      linarith [hre_l, hre_r, hre]
    unfold wickCosineHeat
    rw [integral_const_mul, hcos_eq, ← mul_assoc, ← Real.exp_add]
    have h0 : β ^ 2 / 2 * heatVar m δ N + -(1 / 2) * (β ^ 2 * heatVar m δ N) = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  have hjoint : Integrable (fun p : GFFSample × (ℝ × ℝ) => wickCosineHeat m δ N β θ p.1 p.2)
      (P.prod (volume.restrict unitSquare)) := by
    have hmeas : Measurable (fun p : GFFSample × (ℝ × ℝ) => wickCosineHeat m δ N β θ p.1 p.2) := by
      unfold wickCosineHeat heatFieldCutoff
      refine measurable_const.mul (Real.continuous_cos.measurable.comp ((measurable_const.mul ?_).add measurable_const))
      refine Finset.measurable_sum _ fun k _ =>
        (measurable_const.mul ((measurable_pi_apply k).comp measurable_fst)).mul
          ((by unfold fourierBasis2D; split_ifs <;> fun_prop : Continuous (fourierBasis2D k)).measurable.comp measurable_snd)
    have : IsFiniteMeasure (volume.restrict unitSquare) := by
      constructor; rw [Measure.restrict_apply_univ, volume_unitSquare]; exact ENNReal.one_lt_top
    exact (integrable_const (Real.exp (β ^ 2 / 2 * heatVar m δ N))).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]; unfold wickCosineHeat; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le)
  unfold sineGordonHeatCutoff
  rw [MeasureTheory.integral_integral_swap hjoint]
  rw [show (fun x => ∫ ω, wickCosineHeat m δ N β θ ω x ∂P) = fun _ => Real.cos θ from funext hpt]
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_unitSquare, ENNReal.toReal_one, one_mul]

/-- Exact GFF expectation of the continuum subcritical sine-Gordon interaction: `E[V₀] = cos θ`. -/
theorem integral_sineGordonContinuumAction {m β : ℝ} (hm : 0 < m)
    (hβ : β ^ 2 < 4 * Real.pi) (θ : ℝ) :
    ∫ ω, (sineGordonContinuumAction m hm β hβ θ : GFFSample → ℝ) ω ∂gffMeasure m hm = Real.cos θ := by
  let P := gffMeasure m hm
  have h1 : ∀ (δ : ℝ) (hδ : 0 < δ),
      ∫ ω, (sineGordonHeatAction m hm δ hδ β θ : GFFSample → ℝ) ω ∂P = Real.cos θ := fun δ hδ => by
    have hlim_L1 : Tendsto (fun N : ℕ => ∫ ω, ((memLp_sineGordonHeatCutoff hm δ N β θ).toLp
        (sineGordonHeatCutoff m δ N β θ) : GFFSample → ℝ) ω ∂P) atTop
        (𝓝 (∫ ω, (sineGordonHeatAction m hm δ hδ β θ : GFFSample → ℝ) ω ∂P)) := by
      have h := tendsto_sineGordonHeatCutoff_toLp hm hδ β θ
      have hcont : Continuous (fun f : Lp ℝ 2 P => inner ℝ (Lp.const 2 P (1 : ℝ)) f) :=
        continuous_const.inner continuous_id
      have hev : ∀ f : Lp ℝ 2 P, inner ℝ (Lp.const 2 P (1 : ℝ)) f = ∫ ω, (f : GFFSample → ℝ) ω ∂P := fun f => by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_const (p := 2) P (1 : ℝ)] with ω hω
        rw [hω]; simp [RCLike.inner_apply, conj_trivial]
      simpa only [Function.comp_def, hev] using (hcont.tendsto _).comp h
    have hconst : ∀ N : ℕ, ∫ ω, ((memLp_sineGordonHeatCutoff hm δ N β θ).toLp
        (sineGordonHeatCutoff m δ N β θ) : GFFSample → ℝ) ω ∂P = Real.cos θ := fun N => by
      rw [integral_congr_ae (memLp_sineGordonHeatCutoff hm δ N β θ).coeFn_toLp]
      exact integral_sineGordonHeatCutoff hm δ N β θ
    simp_rw [hconst] at hlim_L1
    exact tendsto_nhds_unique hlim_L1 tendsto_const_nhds
  have hlim_δ : Tendsto (fun δ : ℝ => ∫ ω, ((if hδ : 0 < δ then sineGordonHeatAction m hm δ hδ β θ else 0 : Lp ℝ 2 P) : GFFSample → ℝ) ω ∂P)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ ω, (sineGordonContinuumAction m hm β hβ θ : GFFSample → ℝ) ω ∂P)) := by
    have hcont : Continuous (fun f : Lp ℝ 2 P => inner ℝ (Lp.const 2 P (1 : ℝ)) f) :=
      continuous_const.inner continuous_id
    have hev : ∀ f : Lp ℝ 2 P, inner ℝ (Lp.const 2 P (1 : ℝ)) f = ∫ ω, (f : GFFSample → ℝ) ω ∂P := fun f => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const (p := 2) P (1 : ℝ)] with ω hω
      rw [hω]; simp [RCLike.inner_apply, conj_trivial]
    simpa only [Function.comp_def, hev] using (hcont.tendsto _).comp (tendsto_sineGordonHeatAction_to_continuum hm hβ θ)
  have hev_const : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∫ ω, ((if hδ : 0 < δ then sineGordonHeatAction m hm δ hδ β θ else 0 : Lp ℝ 2 P) : GFFSample → ℝ) ω ∂P =
        Real.cos θ :=
    eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => by rw [dif_pos hδ]; exact h1 δ hδ
  exact tendsto_nhds_unique hlim_δ (tendsto_const_nhds.congr' (hev_const.mono fun _ h => h.symm))

/-! ### 3. Continuum Subcritical Sine-Gordon Partition Function & Gibbs Probability Measure -/

/-- Continuum subcritical sine-Gordon partition function `Z_SG(m, β, μ, θ) = E_GFF[exp(μ V₀)]`. -/
def sineGordonPartition (m : ℝ) (hm : 0 < m) (β : ℝ) (hβ : β ^ 2 < 4 * Real.pi) (μ θ : ℝ) : ℝ :=
  ∫ ω, Real.exp (μ * (sineGordonContinuumAction m hm β hβ θ : GFFSample → ℝ) ω) ∂gffMeasure m hm

/-- Jensen lower bound on the continuum partition function: `exp(μ cos θ) ≤ Z_SG(m, β, μ, θ)`. -/
theorem exp_mul_cos_le_sineGordonPartition {m β : ℝ} (hm : 0 < m)
    (hβ : β ^ 2 < 4 * Real.pi) (μ θ : ℝ) :
    Real.exp (μ * Real.cos θ) ≤ sineGordonPartition m hm β hβ μ θ := by
  let P := gffMeasure m hm
  have hlin_int : Integrable (fun ω => μ * (sineGordonContinuumAction m hm β hβ θ : GFFSample → ℝ) ω) P :=
    ((Lp.memLp _).integrable one_le_two).const_mul μ
  have hjen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => trivial) hlin_int
    (integrable_exp_sineGordonContinuumAction hm hβ μ θ)
  rw [integral_const_mul, integral_sineGordonContinuumAction hm hβ θ] at hjen
  exact hjen

theorem sineGordonPartition_pos {m β : ℝ} (hm : 0 < m) (hβ : β ^ 2 < 4 * Real.pi) (μ θ : ℝ) :
    0 < sineGordonPartition m hm β hβ μ θ :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_mul_cos_le_sineGordonPartition hm hβ μ θ)

/-- Convergence of the heat-regulated partition function `Z_δ → Z_SG` as `δ → 0⁺`. -/
theorem tendsto_sineGordonPartition {m β : ℝ} (hm : 0 < m) (hβ : β ^ 2 < 4 * Real.pi) (μ θ : ℝ) :
    Tendsto (fun δ : ℝ => if hδ : 0 < δ then
      ∫ ω, Real.exp (μ * (sineGordonHeatAction m hm δ hδ β θ : GFFSample → ℝ) ω) ∂gffMeasure m hm else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (sineGordonPartition m hm β hβ μ θ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_L1_exp_sineGordonHeatAction hm hβ μ θ)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ ⟨hδ, hδ1⟩
  rw [dif_pos hδ, dif_pos hδ, Real.dist_eq]
  have h1 := (exists_uniform_exp_moment_bound_heatAction hm hβ μ).choose_spec.2 δ hδ hδ1.le θ |>.1
  have h2 := integrable_exp_sineGordonContinuumAction hm hβ μ θ
  unfold sineGordonPartition
  rw [← integral_sub h1 h2]
  simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (f := fun ω => Real.exp (μ * (sineGordonHeatAction m hm δ hδ β θ : GFFSample → ℝ) ω) -
      Real.exp (μ * (sineGordonContinuumAction m hm β hβ θ : GFFSample → ℝ) ω))

/-- **Continuum Subcritical (`β² < 4π`) Sine-Gordon Gibbs Probability Measure on `T²`:**
`dμ_SG = Z_SG⁻¹ · exp(μ V₀) · dμ_GFF`. -/
def sineGordonGibbsMeasure (m : ℝ) (hm : 0 < m) (β : ℝ) (hβ : β ^ 2 < 4 * Real.pi) (μ θ : ℝ) :
    Measure GFFSample :=
  (gffMeasure m hm).withDensity fun ω =>
    ENNReal.ofReal ((sineGordonPartition m hm β hβ μ θ)⁻¹ *
      Real.exp (μ * (sineGordonContinuumAction m hm β hβ θ : GFFSample → ℝ) ω))

/-- Heat-kernel regulated (`δ > 0`) sine-Gordon Gibbs probability measure on `T²`. -/
def sineGordonHeatGibbsMeasure (m : ℝ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) (β μ θ : ℝ) :
    Measure GFFSample :=
  let Zδ := ∫ ω, Real.exp (μ * (sineGordonHeatAction m hm δ hδ β θ : GFFSample → ℝ) ω) ∂gffMeasure m hm
  (gffMeasure m hm).withDensity fun ω =>
    ENNReal.ofReal (Zδ⁻¹ * Real.exp (μ * (sineGordonHeatAction m hm δ hδ β θ : GFFSample → ℝ) ω))

theorem isProbabilityMeasure_sineGordonGibbsMeasure {m β : ℝ} (hm : 0 < m)
    (hβ : β ^ 2 < 4 * Real.pi) (μ θ : ℝ) :
    IsProbabilityMeasure (sineGordonGibbsMeasure m hm β hβ μ θ) := by
  constructor
  unfold sineGordonGibbsMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hZ := sineGordonPartition_pos hm hβ μ θ
  have hint := (integrable_exp_sineGordonContinuumAction hm hβ μ θ).const_mul (sineGordonPartition m hm β hβ μ θ)⁻¹
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le),
    integral_const_mul, show (∫ ω, Real.exp (μ * (sineGordonContinuumAction m hm β hβ θ : GFFSample → ℝ) ω)
      ∂gffMeasure m hm) = sineGordonPartition m hm β hβ μ θ from rfl,
    inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

theorem integral_sineGordonGibbsMeasure {m β : ℝ} (hm : 0 < m)
    (hβ : β ^ 2 < 4 * Real.pi) (μ θ : ℝ) (F : GFFSample → ℝ) :
    ∫ ω, F ω ∂sineGordonGibbsMeasure m hm β hβ μ θ =
      (sineGordonPartition m hm β hβ μ θ)⁻¹ *
        ∫ ω, Real.exp (μ * (sineGordonContinuumAction m hm β hβ θ : GFFSample → ℝ) ω) * F ω
          ∂gffMeasure m hm := by
  unfold sineGordonGibbsMeasure
  have hZ := sineGordonPartition_pos hm hβ μ θ
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal ((sineGordonPartition m hm β hβ μ θ)⁻¹ *
      Real.exp (μ * (sineGordonContinuumAction m hm β hβ θ : GFFSample → ℝ) ω))) (gffMeasure m hm) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))).aemeasurable.comp_aemeasurable
      (Lp.aestronglyMeasurable _).aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le), smul_eq_mul, mul_assoc]

/-- **Convergence of Sine-Gordon Expectations (`δ → 0⁺`) for Every Bounded Measurable Observable `F`:**
for every `m > 0`, `β² < 4π`, `μ, θ ∈ ℝ`, and every bounded measurable `F : GFFSample → ℝ`,
`∫ F ∂sineGordonHeatGibbsMeasure m hm δ hδ β μ θ → ∫ F ∂sineGordonGibbsMeasure m hm β hβ μ θ`. -/
theorem tendsto_integral_sineGordonHeatGibbsMeasure {m β : ℝ} (hm : 0 < m)
    (hβ : β ^ 2 < 4 * Real.pi) (μ θ : ℝ) {F : GFFSample → ℝ}
    (hF_meas : Measurable F) {B : ℝ} (hF_bd : ∀ ω, |F ω| ≤ B) :
    Tendsto (fun δ : ℝ => if hδ : 0 < δ then
      ∫ ω, F ω ∂sineGordonHeatGibbsMeasure m hm δ hδ β μ θ else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∫ ω, F ω ∂sineGordonGibbsMeasure m hm β hβ μ θ)) := by
  let P := gffMeasure m hm
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hF_bd (fun _ => 0))
  have hZ_lim := tendsto_sineGordonPartition hm hβ μ θ
  have hZ_pos := sineGordonPartition_pos hm hβ μ θ
  have hnum_lim : Tendsto (fun δ : ℝ => if hδ : 0 < δ then
      ∫ ω, Real.exp (μ * (sineGordonHeatAction m hm δ hδ β θ : GFFSample → ℝ) ω) * F ω ∂P else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∫ ω, Real.exp (μ * (sineGordonContinuumAction m hm β hβ θ : GFFSample → ℝ) ω) * F ω ∂P)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      ((tendsto_L1_exp_sineGordonHeatAction hm hβ μ θ).const_mul B |>.trans (by simp))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ ⟨hδ, hδ1⟩
    rw [dif_pos hδ, dif_pos hδ, Real.dist_eq]
    have h1 := (exists_uniform_exp_moment_bound_heatAction hm hβ μ).choose_spec.2 δ hδ hδ1.le θ |>.1
    have h2 := integrable_exp_sineGordonContinuumAction hm hβ μ θ
    have h1F : Integrable (fun ω => Real.exp (μ * (sineGordonHeatAction m hm δ hδ β θ : GFFSample → ℝ) ω) * F ω) P :=
      (h1.const_mul B).mono' (h1.aestronglyMeasurable.mul hF_meas.aestronglyMeasurable)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm B]
          exact mul_le_mul_of_nonneg_left (hF_bd ω) (Real.exp_pos _).le)
    have h2F : Integrable (fun ω => Real.exp (μ * (sineGordonContinuumAction m hm β hβ θ : GFFSample → ℝ) ω) * F ω) P :=
      (h2.const_mul B).mono' (h2.aestronglyMeasurable.mul hF_meas.aestronglyMeasurable)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm B]
          exact mul_le_mul_of_nonneg_left (hF_bd ω) (Real.exp_pos _).le)
    rw [← integral_sub h1F h2F, ← integral_const_mul, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono ((h1F.sub h2F).norm) ((h1.sub h2).abs.const_mul B) fun ω => ?_
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hF_bd ω) (abs_nonneg _)
  have hprod_lim := (hZ_lim.inv₀ hZ_pos.ne').mul hnum_lim
  rw [integral_sineGordonGibbsMeasure hm hβ μ θ F]
  refine hprod_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    hZ_lim.eventually (lt_mem_nhds hZ_pos)] with δ ⟨hδ, hδ1⟩ hZδ_pos
  rw [dif_pos hδ] at hZδ_pos
  rw [dif_pos hδ, dif_pos hδ, dif_pos hδ]
  unfold sineGordonHeatGibbsMeasure
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal
      ((∫ ω', Real.exp (μ * (sineGordonHeatAction m hm δ hδ β θ : GFFSample → ℝ) ω') ∂P)⁻¹ *
        Real.exp (μ * (sineGordonHeatAction m hm δ hδ β θ : GFFSample → ℝ) ω))) P :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))).aemeasurable.comp_aemeasurable
      (Lp.aestronglyMeasurable _).aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).symm
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hZδ_pos.le) (Real.exp_pos _).le), smul_eq_mul, mul_assoc]

/-! ### 4. Concrete Subcritical Non-Vacuous Witness (`m = 1, β = 1, μ = 1, θ = 0`) -/

/-- Concrete non-vacuous witness of the continuum subcritical (`β² < 4π`) sine-Gordon Gibbs
probability measure on `T²` at `m = 1, β = 1, μ = 1, θ = 0`, establishing `Z_SG ≥ exp 1 > 1`
and `IsProbabilityMeasure`. -/
theorem sineGordonGibbs_nonvacuity_check :
    ∃ (hβ : (1 : ℝ) ^ 2 < 4 * Real.pi),
      1 < Real.exp 1 ∧
      Real.exp 1 ≤ sineGordonPartition 1 zero_lt_one 1 hβ 1 0 ∧
      IsProbabilityMeasure (sineGordonGibbsMeasure 1 zero_lt_one 1 hβ 1 0) := by
  have hβ : (1 : ℝ) ^ 2 < 4 * Real.pi := by linarith [Real.two_le_pi]
  refine ⟨hβ, Real.one_lt_exp_iff.mpr zero_lt_one, ?_,
    isProbabilityMeasure_sineGordonGibbsMeasure zero_lt_one hβ 1 0⟩
  simpa using exp_mul_cos_le_sineGordonPartition zero_lt_one hβ 1 0

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
