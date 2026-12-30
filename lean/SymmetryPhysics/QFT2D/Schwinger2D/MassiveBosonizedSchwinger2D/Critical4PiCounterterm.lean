/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi.CriticalThreshold4Pi
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation.MassiveQED2PerturbationMaster

/-!
# Critical `β² = 4π` `L²`-Divergence Boundary and Vacuum-Energy Counterterm

Characterizes why the massive Schwinger bosonization point `β = colemanBeta = 2√π` (`β² = 4π`)
lies strictly outside the subcritical `β² < 4π` continuum measure construction of
`SubcriticalSineGordonMeasure.lean`, and constructs the explicit `θ`-independent vacuum-energy
counterterm for the second-order free energy:

1. **Strict exclusion from the subcritical `β² < 4π` regime (`colemanBeta_not_subcritical`,
   `critical_4pi_L2_breakdown_summary`):** proves `¬ (colemanBeta ^ 2 < 4 * π)` and packages the
   logarithmic `L²` divergence of both the mode-cutoff interaction (`Ω(log N) → +∞`) and the
   heat-kernel interaction (`Ω(-log δ) → +∞`), showing normal ordering alone is insufficient at
   `β² = 4π`.
2. **Matching `O(log(1/δ))` UV upper bound (`integral_exp_four_pi_unitGreenHeat_le_log`):**
   establishes the two-sided `Θ(log(1/δ))` scaling of the bare `β² = 4π` second-order kernel
   `∫_{T² × T²} exp(4π unitGreenHeat m δ x y) dx dy`.
3. **Explicit `θ`-independent vacuum-energy counterterm (`criticalSecondOrderFreeEnergyBare`,
   `criticalVacEnergyCounterterm`, `criticalSecondOrderFreeEnergyRen`,
   `tendsto_criticalSecondOrderFreeEnergyRen`):** proves that adding the strictly `θ`-independent
   vacuum-energy counterterm `δ E_vac(m, μ, δ) = (1/4) μ² ∫_{T² × T²} exp(4π G_{m, δ})` cancels
   the logarithmic UV divergence completely, so the renormalized second-order free energy converges
   as `δ → 0⁺` to the exact finite continuum limit
   `-(1/4) μ² cos(2θ) ∫_{T² × T²} exp(-4π G_{m, 0})`, with strictly positive finite `θ`-difference
   `(1/2) μ² sin² θ ∫_{T² × T²} exp(-4π G_{m, 0})` (matching the `sin² θ` angular structure and
   `(1/π) log(1/(m_γ ε))` UV divergence of infinite-volume `QED₂` in `MassiveQED2PerturbationMaster`).

**Scope boundary:**
- A Gibbs measure with a fixed UV cutoff `δ > 0` (or `N < ∞`) is **NOT** the continuum `β² = 4π`
  theory.
- Constructing the full non-perturbative UV-cutoff-removed bosonic probability measure at
  `β² = 4π` remains open.
- Exact non-perturbative equality between a continuum `β² = 4π` bosonic theory and the massive
  fermionic Schwinger model (`QED₂` at finite `m_f > 0`) is a separate open statement.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi
open SymmetryPhysics.QFT2D.Schwinger2D.MassiveQED2Perturbation

noncomputable section

/-! ### 1. Strict Exclusion of `β² = 4π` from the Subcritical Regime & Bare `L²` Divergence -/

/-- The massive Schwinger bosonization coupling `β = colemanBeta = 2√π` sits strictly outside
the subcritical `β² < 4π` regime. -/
theorem colemanBeta_not_subcritical : ¬ (colemanBeta ^ 2 < 4 * Real.pi) := by
  rw [colemanBeta_sq]; exact lt_irrefl _

/-- Bare second-order perturbative free-energy contribution on `T²` at `β = colemanBeta = 2√π`,
coupling `μ`, mass `m > 0`, UV cutoff `δ > 0`, and vacuum angle `θ`:
`F^{(2)}_{bare}(m, μ, δ, θ) = -(1/2) μ² 𝔼[V_δ(θ)²] = -(1/2) μ² sineGordonHeatKernelInt m δ (2√π) θ`. -/
def criticalSecondOrderFreeEnergyBare (m μ δ θ : ℝ) : ℝ :=
  -(1 / 2) * μ ^ 2 * sineGordonHeatKernelInt m δ colemanBeta θ

/-- Explicit `θ`-independent vacuum-energy counterterm at `β² = 4π`:
`δ E_vac(m, μ, δ) = (1/4) μ² ∫_{T² × T²} exp(4π unitGreenHeat m δ x y) dx dy`. -/
def criticalVacEnergyCounterterm (m μ δ : ℝ) : ℝ :=
  (1 / 4) * μ ^ 2 * ∫ p in unitSquare ×ˢ unitSquare, Real.exp (4 * Real.pi * unitGreenHeat m δ p.1 p.2)

/-- Counterterm-subtracted (UV-renormalized) second-order free energy at `β² = 4π`:
`F^{(2)}_{ren}(m, μ, δ, θ) = F^{(2)}_{bare}(m, μ, δ, θ) + δ E_vac(m, μ, δ)`. -/
def criticalSecondOrderFreeEnergyRen (m μ δ θ : ℝ) : ℝ :=
  criticalSecondOrderFreeEnergyBare m μ δ θ + criticalVacEnergyCounterterm m μ δ

/-- Continuum (`δ = 0`) finite limit of the counterterm-subtracted second-order free energy at `β² = 4π`. -/
def criticalSecondOrderFreeEnergyCont (m μ θ : ℝ) : ℝ :=
  -(1 / 4) * μ ^ 2 * Real.cos (2 * θ) *
    ∫ p in unitSquare ×ˢ unitSquare, Real.exp (-(4 * Real.pi * unitGreenHeat m 0 p.1 p.2))

/-- Exact `T²` negative-exponential integral `I_-(m) = ∫_{T² × T²} exp(-4π G_{m, 0}(x, y)) dx dy`. -/
def criticalNegExpIntegral (m : ℝ) : ℝ :=
  ∫ p in unitSquare ×ˢ unitSquare, Real.exp (-(4 * Real.pi * unitGreenHeat m 0 p.1 p.2))

/-- The bare second-order free energy equals `-(1/2) μ² ‖sineGordonHeatAction‖²` at `β = 2√π`. -/
theorem criticalSecondOrderFreeEnergyBare_eq_norm_sq {m : ℝ} (hm : 0 < m) (μ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    criticalSecondOrderFreeEnergyBare m μ δ θ =
      -(1 / 2) * μ ^ 2 * ‖sineGordonHeatAction m hm δ hδ colemanBeta θ‖ ^ 2 := by
  unfold criticalSecondOrderFreeEnergyBare
  rw [← real_inner_self_eq_norm_sq, inner_sineGordonHeatAction hm hδ hδ colemanBeta θ,
    show (δ + δ) / 2 = δ by ring]

/-- The bare second-order free energy at `β² = 4π` diverges to `-∞` as `δ → 0⁺` for every `μ ≠ 0`. -/
theorem tendsto_criticalSecondOrderFreeEnergyBare_atBot {m μ : ℝ} (hm : 0 < m) (hμ : μ ≠ 0) (θ : ℝ) :
    Tendsto (fun δ : ℝ => criticalSecondOrderFreeEnergyBare m μ δ θ)
      (nhdsWithin 0 (Set.Ioi 0)) atBot := by
  have hnorm := tendsto_critical_4pi_heatAction_norm_sq_atTop hm θ
  have hneg : -(1 / 2 : ℝ) * μ ^ 2 < 0 := by nlinarith [sq_pos_of_ne_zero hμ]
  have hbot : Tendsto (fun δ : ℝ => (-(1 / 2) * μ ^ 2) *
      (if hδ : 0 < δ then ‖sineGordonHeatAction m hm δ hδ colemanBeta θ‖ ^ 2 else 0))
      (nhdsWithin 0 (Set.Ioi 0)) atBot :=
    hnorm.const_mul_atTop_of_neg hneg
  refine hbot.congr' (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => ?_)
  rw [dif_pos hδ, ← criticalSecondOrderFreeEnergyBare_eq_norm_sq hm μ hδ θ]

/-- The vacuum-energy counterterm `criticalVacEnergyCounterterm m μ δ` diverges logarithmically to
`+∞` as `δ → 0⁺` for every `m > 0`, `μ ≠ 0`, with explicit `Ω(-log δ)` lower bound. -/
theorem criticalVacEnergyCounterterm_log_lower {m μ δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hδ16 : δ < 1 / 16) :
    (1 / 64) * μ ^ 2 * Real.exp (-(m ^ 2 + 1 / 4)) * (-Real.log δ - 2 * Real.log 4) ≤
      criticalVacEnergyCounterterm m μ δ := by
  unfold criticalVacEnergyCounterterm
  have hlog := integral_exp_four_pi_unitGreenHeat_ge_log hm hδ hδ16
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (1 / 4) * μ ^ 2)
  linarith

/-! ### 2. Exact Cancellation and Finite Continuum UV Limit of the Counterterm-Subtracted Free Energy -/

/-- For every `δ > 0`, adding the strictly `θ`-independent counterterm cancels the UV-divergent
`exp(+4π G_{m, δ})` integral identically. -/
theorem criticalSecondOrderFreeEnergyRen_eq {m : ℝ} (hm : 0 < m) (μ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (θ : ℝ) :
    criticalSecondOrderFreeEnergyRen m μ δ θ =
      -(1 / 4) * μ ^ 2 * Real.cos (2 * θ) *
        ∫ p in unitSquare ×ˢ unitSquare, Real.exp (-(4 * Real.pi * unitGreenHeat m δ p.1 p.2)) := by
  unfold criticalSecondOrderFreeEnergyRen criticalSecondOrderFreeEnergyBare criticalVacEnergyCounterterm
    sineGordonHeatKernelInt
  rw [colemanBeta_sq]
  have hcomp : IsCompact (unitSquare ×ˢ unitSquare) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have hp : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp (4 * Real.pi * unitGreenHeat m δ p.1 p.2))
      (unitSquare ×ˢ unitSquare) volume :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_unitGreenHeat hm hδ))).continuousOn.integrableOn_compact hcomp
  have hn : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      Real.cos (2 * θ) * Real.exp (-(4 * Real.pi * unitGreenHeat m δ p.1 p.2)))
      (unitSquare ×ˢ unitSquare) volume :=
    (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_unitGreenHeat hm hδ)).neg))).continuousOn.integrableOn_compact hcomp
  rw [integral_add hp hn, integral_const_mul]; ring

/-- **UV Convergence of the Counterterm-Subtracted Second-Order Free Energy at `β² = 4π`:**
as `δ → 0⁺`, `F^{(2)}_{ren}(m, μ, δ, θ)` converges to the exact finite continuum limit
`F^{(2)}_{cont}(m, μ, θ) = -(1/4) μ² cos(2θ) ∫_{T² × T²} exp(-4π G_{m, 0}(x, y)) dx dy`. -/
theorem tendsto_criticalSecondOrderFreeEnergyRen {m : ℝ} (hm : 0 < m) (μ θ : ℝ) :
    Tendsto (fun δ : ℝ => criticalSecondOrderFreeEnergyRen m μ δ θ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (criticalSecondOrderFreeEnergyCont m μ θ)) := by
  have hneg := tendsto_integral_exp_neg_beta_sq_unitGreenHeat hm colemanBeta
  simp only [colemanBeta_sq] at hneg
  have hlim := hneg.const_mul (-(1 / 4) * μ ^ 2 * Real.cos (2 * θ))
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => ?_)
  exact (criticalSecondOrderFreeEnergyRen_eq hm μ hδ θ).symm

/-- Exact `sin² θ` dependence of the `θ`-difference of the continuum renormalized second-order
free energy at `β² = 4π` on `T²`:
`F^{(2)}_{cont}(m, μ, θ) - F^{(2)}_{cont}(m, μ, 0) = (1/2) μ² sin² θ · I_-(m)`. -/
theorem criticalSecondOrderFreeEnergyCont_sub_zero (m μ θ : ℝ) :
    criticalSecondOrderFreeEnergyCont m μ θ - criticalSecondOrderFreeEnergyCont m μ 0 =
      (1 / 2) * μ ^ 2 * Real.sin θ ^ 2 * criticalNegExpIntegral m := by
  unfold criticalSecondOrderFreeEnergyCont criticalNegExpIntegral
  have hcos : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    linear_combination Real.cos_two_mul' θ + Real.cos_sq_add_sin_sq θ
  rw [hcos, mul_zero, Real.cos_zero]; ring

/-- Strict positivity of the continuum negative-exponential integral `I_-(m) > 0` for every `m > 0`. -/
theorem criticalNegExpIntegral_pos {m : ℝ} (hm : 0 < m) : 0 < criticalNegExpIntegral m := by
  unfold criticalNegExpIntegral
  have hvol : volume (unitSquare ×ˢ unitSquare) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_unitSquare, mul_one]
  have hint : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      Real.exp (-(4 * Real.pi * unitGreenHeat m 0 p.1 p.2))) (unitSquare ×ˢ unitSquare) volume :=
    (integrableOn_const (C := (1 : ℝ)) (by rw [hvol]; exact ENNReal.one_ne_top)).mono'
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_unitGreenHeat_zero m)).neg)).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (unitGreenHeat_nonneg m 0 p.1 p.2))))
  let A : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 8) ×ˢ Set.Icc (0 : ℝ) (1 / 8)
  let B : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) (5 / 8) ×ˢ Set.Icc (1 / 2 : ℝ) (5 / 8)
  have hAB_sub : A ×ˢ B ⊆ unitSquare ×ˢ unitSquare := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    exact ⟨⟨⟨by linarith [hx1.1], by linarith [hx1.2]⟩, ⟨by linarith [hx2.1], by linarith [hx2.2]⟩⟩,
           ⟨⟨by linarith [hy1.1], by linarith [hy1.2]⟩, ⟨by linarith [hy2.1], by linarith [hy2.2]⟩⟩⟩
  have hAB_dist : ∀ p ∈ A ×ˢ B, (1 / 4 : ℝ) ≤ physTorusDist 1 p.1 p.2 := by
    rintro ⟨x, y⟩ ⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩
    have hd1 : 1 / 4 ≤ torusDist1D (x.1 - y.1) := by
      have hdiff : x.1 - y.1 ∈ Set.Icc (-(5 / 8) : ℝ) (-(3 / 8)) := ⟨by linarith [hx1.1, hy1.2], by linarith [hx1.2, hy1.1]⟩
      unfold torusDist1D
      rcases le_or_gt (round (x.1 - y.1)) (-1 : ℤ) with hk | hk
      · have hk' : (round (x.1 - y.1) : ℝ) ≤ -1 := by exact_mod_cast hk
        exact le_trans (by linarith [hdiff.1]) (le_abs_self _)
      · have hk' : (0 : ℝ) ≤ (round (x.1 - y.1) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ round (x.1 - y.1) by omega)
        exact le_trans (by linarith [hdiff.2]) (neg_le_abs _)
    have hsq := physTorusDist_sq 1 x y
    rw [Nat.cast_one, one_mul, one_mul] at hsq
    have hpos := physTorusDist_nonneg 1 x y
    by_contra hlt
    have hlt' : physTorusDist 1 x y < 1 / 4 := lt_of_not_ge hlt
    nlinarith [sq_nonneg (torusDist1D (x.2 - y.2))]
  have hvolAB : (0 : ℝ≥0∞) < volume (A ×ˢ B) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    have hA : volume A = ENNReal.ofReal (1 / 8) * ENNReal.ofReal (1 / 8) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
    have hB : volume B = ENNReal.ofReal (1 / 8) * ENNReal.ofReal (1 / 8) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
    rw [hA, hB]; positivity
  have hAB_meas : MeasurableSet (A ×ˢ B) :=
    (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc)
  set c_low : ℝ := Real.exp (-(4 * Real.pi * (-(1 / (2 * Real.pi)) * Real.log (1 / 4) + greenLogConst m)))
  have hclow_pos : 0 < c_low := Real.exp_pos _
  have hlow_AB : ∀ p ∈ A ×ˢ B, c_low ≤ Real.exp (-(4 * Real.pi * unitGreenHeat m 0 p.1 p.2)) := fun p hp => by
    have hd_ge : (1 / 4 : ℝ) ≤ physTorusDist 1 p.1 p.2 := hAB_dist p hp
    have hd_pos : 0 < physTorusDist 1 p.1 p.2 := lt_of_lt_of_le (by norm_num) hd_ge
    have hgb := unitGreenHeat_log_bound hm (le_refl 0) hd_pos
    have hlog : Real.log (1 / 4) ≤ Real.log (physTorusDist 1 p.1 p.2) := Real.log_le_log (by norm_num) hd_ge
    have hgb2 : unitGreenHeat m 0 p.1 p.2 ≤ -(1 / (2 * Real.pi)) * Real.log (1 / 4) + greenLogConst m := by
      have hneg := mul_le_mul_of_nonpos_left hlog (show -(1 / (2 * Real.pi)) ≤ 0 by
        exact neg_nonpos.mpr (by positivity))
      linarith
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hint_sub := setIntegral_mono_set hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (Eventually.of_forall hAB_sub)
  have hfin : volume (A ×ˢ B) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hvol]; exact ENNReal.one_ne_top) (measure_mono hAB_sub)
  have hconst_int : IntegrableOn (fun _ : (ℝ × ℝ) × (ℝ × ℝ) => c_low) (A ×ˢ B) volume :=
    integrableOn_const hfin
  have hmono := setIntegral_mono_on hconst_int (hint.mono_set hAB_sub) hAB_meas hlow_AB
  rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hmono
  have hreal_pos : 0 < (volume (A ×ˢ B)).toReal := ENNReal.toReal_pos hvolAB.ne' hfin
  exact lt_of_lt_of_le (mul_pos hreal_pos hclow_pos) (hmono.trans hint_sub)

/-! ### 3. Unified Critical `β² = 4π` Boundary & Infinite-Volume `QED₂` Matching Package -/

/-- **Part B Master Theorem — Critical `β² = 4π` Boundary, Vacuum-Energy Counterterm, & Infinite-Volume
`QED₂` Matching:**
for every `m > 0`, coupling `μ ≠ 0`, gauge coupling `e ≠ 0`, and vacuum angle `θ ∈ ℝ`:
1. `β = colemanBeta = 2√π` lies strictly outside the subcritical `β² < 4π` regime (`¬ (β² < 4π)`),
   with logarithmic `L²` divergence as `N → ∞` (`Ω(log N) → +∞`) and as `δ → 0⁺` (`Ω(-log δ) → +∞`),
   and bare second-order free energy diverging to `-∞`.
2. Adding the strictly `θ`-independent vacuum-energy counterterm `criticalVacEnergyCounterterm m μ δ`
   yields a UV-finite renormalized second-order free energy converging as `δ → 0⁺` to
   `criticalSecondOrderFreeEnergyCont m μ θ`, with exact positive `sin² θ` difference
   `(1/2) μ² sin² θ · I_-(m)` (`I_-(m) > 0`).
3. Matches the infinite-volume `QED₂` perturbative UV structure in `MassiveQED2PerturbationMaster`:
   `(1/π) log(1 / (m_γ δ)) + O(1)` bare divergence and UV-finite, `e`-independent Adam chiral
   susceptibility difference `chiralSusceptibilityDiff e θ = adamUniversalConstant * sin² θ`. -/
theorem critical_4pi_counterterm_summary {m μ e : ℝ} (hm : 0 < m) (hμ : μ ≠ 0) (he : e ≠ 0) (θ : ℝ) :
    ¬ (colemanBeta ^ 2 < 4 * Real.pi) ∧
    Tendsto (fun N : ℕ => ∫ ω, (sineGordonActionCutoff m N colemanBeta θ ω) ^ 2 ∂gffMeasure m hm)
      atTop atTop ∧
    Tendsto (fun δ : ℝ => if hδ : 0 < δ then ‖sineGordonHeatAction m hm δ hδ colemanBeta θ‖ ^ 2 else 0)
      (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    Tendsto (fun δ : ℝ => criticalSecondOrderFreeEnergyBare m μ δ θ) (nhdsWithin 0 (Set.Ioi 0)) atBot ∧
    Tendsto (fun δ : ℝ => criticalSecondOrderFreeEnergyRen m μ δ θ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (criticalSecondOrderFreeEnergyCont m μ θ)) ∧
    criticalSecondOrderFreeEnergyCont m μ θ - criticalSecondOrderFreeEnergyCont m μ 0 =
      (1 / 2) * μ ^ 2 * Real.sin θ ^ 2 * criticalNegExpIntegral m ∧
    0 < criticalNegExpIntegral m ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / schwingerMass e →
      |(∫ x in uvCutoffSet δ, infVolScalarConnectedTwoPt e θ x) -
          (1 / Real.pi) * Real.log (1 / (schwingerMass e * δ))| ≤ C) ∧
    chiralSusceptibilityDiff e θ = adamUniversalConstant * Real.sin θ ^ 2 :=
  ⟨colemanBeta_not_subcritical,
   tendsto_critical_4pi_modeCutoff_L2_atTop hm θ,
   tendsto_critical_4pi_heatAction_norm_sq_atTop hm θ,
   tendsto_criticalSecondOrderFreeEnergyBare_atBot hm hμ θ,
   tendsto_criticalSecondOrderFreeEnergyRen hm μ θ,
   criticalSecondOrderFreeEnergyCont_sub_zero m μ θ,
   criticalNegExpIntegral_pos hm,
   exists_bound_uvCutoff_integral_sub_log he θ,
   chiralSusceptibilityDiff_eq he θ⟩

/-- Non-vacuity witness for Part B (`m = 1, μ = 1, e = 1, θ = π/2`): verifies strict positivity of
the continuum `θ`-difference `F^{(2)}_{cont}(π/2) - F^{(2)}_{cont}(0) > 0` alongside bare UV
divergence. -/
theorem critical_4pi_counterterm_witness :
    ¬ (colemanBeta ^ 2 < 4 * Real.pi) ∧
    0 < criticalSecondOrderFreeEnergyCont 1 1 (Real.pi / 2) -
        criticalSecondOrderFreeEnergyCont 1 1 0 ∧
    0 < chiralSusceptibilityDiff 1 (Real.pi / 2) := by
  refine ⟨colemanBeta_not_subcritical, ?_, ?_⟩
  · rw [criticalSecondOrderFreeEnergyCont_sub_zero, Real.sin_pi_div_two]
    have hpos := criticalNegExpIntegral_pos zero_lt_one
    linarith
  · exact massiveQED2Perturbation_nonvacuity_benchmarks.2.2.2.2.2.1

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
