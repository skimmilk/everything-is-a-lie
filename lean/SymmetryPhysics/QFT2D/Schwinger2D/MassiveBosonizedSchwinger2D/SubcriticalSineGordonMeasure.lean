/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.SubcriticalUniformExpBound

/-!
# Continuum Subcritical (`0 < β² < 4π`) 2D Massive Sine-Gordon Measure on `T²`

Constructs the UV-cutoff-removed continuum 2D massive sine-Gordon probability measure on `T²`
for every mass `m > 0`, subcritical coupling `β` with `β² < 4π`, coupling `g ∈ ℝ`, and vacuum
angle `θ ∈ ℝ`:

1. **Continuum exponential integrability (`integrable_exp_sineGordonContAction`):** passes the
   uniform exponential moment bound of `SubcriticalUniformExpBound` to the continuum `L²` limit
   `V₀ = sineGordonContAction m hm β hβ θ` via Fatou's lemma.
2. **Continuum `L^p` convergence (`tendsto_exp_sineGordonHeatAction_Lp`):** proves
   `exp(g V_δ) → exp(g V₀)` in `L^p(gffMeasure m hm)` as `δ → 0⁺` for every `1 ≤ p < ∞`.
3. **Partition function and probability measure (`massiveSineGordonZ`,
   `massiveSineGordonMeasure`):** establishes `0 < Z₀ = E[exp(g V₀)] < ∞`, constructs the
   UV-cutoff-removed continuum probability measure `Z₀⁻¹ exp(g V₀) dμ_{GFF}`, and proves
   `δ → 0⁺` convergence of expectations of all bounded measurable observables.

**Scope boundary:** This construction covers strictly subcritical `β² < 4π`. At the massive
Schwinger bosonization threshold `β² = 4π` (`colemanBeta = 2√π`), normal ordering alone fails
to control the `L²` norm (see `Critical4PiCounterterm.lean`), so this module does not construct
a UV-cutoff-removed continuum measure at `β² = 4π`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.QFT2D.Schwinger2D

noncomputable section

/-- UV-cutoff-removed continuum 2D massive sine-Gordon interaction `V₀ ∈ L²(gffMeasure m hm)`
for `β² < 4π`. -/
def sineGordonContAction (m : ℝ) (hm : 0 < m) (β : ℝ) (hβ : β ^ 2 < 4 * Real.pi) (θ : ℝ) :
    Lp ℝ 2 (gffMeasure m hm) :=
  Classical.choose (tendsto_sineGordonHeatAction_L2_subcritical hm hβ θ)

theorem tendsto_sineGordonContAction {m : ℝ} (hm : 0 < m) {β : ℝ} (hβ : β ^ 2 < 4 * Real.pi) (θ : ℝ) :
    Tendsto (fun δ : ℝ => if hδ : 0 < δ then sineGordonHeatAction m hm δ hδ β θ else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sineGordonContAction m hm β hβ θ)) :=
  (Classical.choose_spec (tendsto_sineGordonHeatAction_L2_subcritical hm hβ θ)).1

theorem norm_sq_sineGordonContAction {m : ℝ} (hm : 0 < m) {β : ℝ} (hβ : β ^ 2 < 4 * Real.pi) (θ : ℝ) :
    ‖sineGordonContAction m hm β hβ θ‖ ^ 2 = sineGordonHeatKernelInt m 0 β θ :=
  (Classical.choose_spec (tendsto_sineGordonHeatAction_L2_subcritical hm hβ θ)).2

/-- Continuum exponential integrability of `exp(g V₀)` for every `m > 0`, `β² < 4π`, `g ∈ ℝ`, `θ ∈ ℝ`. -/
theorem integrable_exp_sineGordonContAction {m : ℝ} (hm : 0 < m) {β : ℝ} (hβ : β ^ 2 < 4 * Real.pi)
    (g θ : ℝ) :
    Integrable (fun ω : GFFSample => Real.exp (g * sineGordonContAction m hm β hβ θ ω)) (gffMeasure m hm) := by
  let μ := gffMeasure m hm
  obtain ⟨M, _, hM⟩ := exists_uniform_exp_bound_sineGordonHeatAction hm hβ g θ
  let δs : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hδs_pos : ∀ k : ℕ, 0 < δs k := fun k => by positivity
  have hδs_lim : Tendsto δs atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall hδs_pos⟩
  have hL2_seq : Tendsto (fun k : ℕ => sineGordonHeatAction m hm (δs k) (hδs_pos k) β θ)
      atTop (nhds (sineGordonContAction m hm β hβ θ)) := by
    have hcomp := (tendsto_sineGordonContAction hm hβ θ).comp hδs_lim
    exact hcomp.congr fun k => by dsimp [Function.comp_apply]; rw [dif_pos (hδs_pos k)]
  have hmeas_conv : TendstoInMeasure μ (fun k => (sineGordonHeatAction m hm (δs k) (hδs_pos k) β θ : GFFSample → ℝ))
      atTop (sineGordonContAction m hm β hβ θ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun k => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    have hd := hL2_seq.dist (tendsto_const_nhds (x := sineGordonContAction m hm β hβ θ))
    rw [dist_self] at hd
    have hnorm : Tendsto (fun k : ℕ => ENNReal.ofReal ‖sineGordonHeatAction m hm (δs k) (hδs_pos k) β θ -
        sineGordonContAction m hm β hβ θ‖) atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa only [dist_eq_norm] using hd)
    refine hnorm.congr fun k => ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  obtain ⟨φ, _, hφ_ae⟩ := hmeas_conv.exists_seq_tendsto_ae
  have hfatou : ∫⁻ ω, ENNReal.ofReal (Real.exp (g * sineGordonContAction m hm β hβ θ ω)) ∂μ ≤ ENNReal.ofReal M := by
    have hae_lim : ∀ᵐ ω ∂μ, ENNReal.ofReal (Real.exp (g * sineGordonContAction m hm β hβ θ ω)) =
        Filter.liminf (fun k => ENNReal.ofReal (Real.exp (g * sineGordonHeatAction m hm (δs (φ k)) (hδs_pos (φ k)) β θ ω))) atTop :=
      hφ_ae.mono fun ω hω => (((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp
        (hω.const_mul g)).liminf_eq.symm
    rw [lintegral_congr_ae hae_lim]
    refine (lintegral_liminf_le' fun k =>
      (ENNReal.continuous_ofReal.comp Real.continuous_exp).measurable.comp_aemeasurable
        ((Lp.aestronglyMeasurable _).aemeasurable.const_mul g)).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.of_forall fun k => ?_).frequently
    obtain ⟨hint_k, hle_k⟩ := hM (hδs_pos (φ k))
    simp only [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hle_k
  refine ⟨Real.continuous_exp.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable _).const_mul g), ?_⟩
  rw [HasFiniteIntegral]
  have hfin_eq : ∫⁻ ω, ‖Real.exp (g * sineGordonContAction m hm β hβ θ ω)‖ₑ ∂μ =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (g * sineGordonContAction m hm β hβ θ ω)) ∂μ :=
    lintegral_congr fun ω => Real.enorm_eq_ofReal (Real.exp_pos _).le
  rw [hfin_eq]
  exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top

private lemma abs_exp_sub_exp_le {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |Real.exp a - Real.exp b| ≤ Real.exp B * |a - b| := by
  have h1 : ∀ {x y : ℝ}, x ≤ y → y ≤ B → Real.exp y - Real.exp x ≤ Real.exp B * (y - x) := fun {x y} hxy hyB => by
    have hlow : 1 + (x - y) ≤ Real.exp (x - y) := by linarith [Real.add_one_le_exp (x - y)]
    have hsub : Real.exp y - Real.exp x = Real.exp y * (1 - Real.exp (x - y)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    have hle1 : Real.exp y * (1 - Real.exp (x - y)) ≤ Real.exp y * (y - x) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos y).le
    rw [hsub]; exact hle1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hyB) (by linarith))
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h1 hab ((le_abs_self b).trans hb)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h1 hba ((le_abs_self a).trans ha)

private lemma rpow_abs_sub_exp_le_sum {p : ℝ} (hp : 0 < p) (a b : ℝ) :
    |Real.exp a - Real.exp b| ^ p ≤ (2 : ℝ) ^ p * (Real.exp (p * a) + Real.exp (p * b)) := by
  have hab : |Real.exp a - Real.exp b| ≤ 2 * max (Real.exp a) (Real.exp b) := by
    have h1 := abs_sub (Real.exp a) (Real.exp b)
    rw [abs_of_pos (Real.exp_pos a), abs_of_pos (Real.exp_pos b)] at h1
    linarith [le_max_left (Real.exp a) (Real.exp b), le_max_right (Real.exp a) (Real.exp b)]
  have hpow : (max (Real.exp a) (Real.exp b)) ^ p ≤ Real.exp (p * a) + Real.exp (p * b) := by
    rcases le_total (Real.exp a) (Real.exp b) with h | h
    · rw [max_eq_right h, ← Real.exp_mul, mul_comm b p]; linarith [Real.exp_pos (p * a)]
    · rw [max_eq_left h, ← Real.exp_mul, mul_comm a p]; linarith [Real.exp_pos (p * b)]
  calc |Real.exp a - Real.exp b| ^ p
      ≤ (2 * max (Real.exp a) (Real.exp b)) ^ p := Real.rpow_le_rpow (abs_nonneg _) hab hp.le
    _ = (2 : ℝ) ^ p * (max (Real.exp a) (Real.exp b)) ^ p :=
        Real.mul_rpow zero_le_two (le_max_of_le_left (Real.exp_pos a).le)
    _ ≤ (2 : ℝ) ^ p * (Real.exp (p * a) + Real.exp (p * b)) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg zero_le_two p)

private lemma rpow_abs_exp_sub_le_young {p t R η : ℝ} (hp : 0 < p) (ht : 0 < t)
    (hR : 0 < R) (hη : 0 < η) (g a b : ℝ) :
    let u := |Real.exp (g * a) - Real.exp (g * b)| ^ p
    u ≤ (|g| * Real.exp (|g| * (R + η)) * η) ^ p +
      (t / 2) * u ^ 2 + (1 / (2 * t)) * (b ^ 2 / R ^ 2 + (a - b) ^ 2 / η ^ 2) := by
  intro u
  by_cases hgood : |a - b| ≤ η ∧ |b| ≤ R
  · have ha_bd : |g * a| ≤ |g| * (R + η) := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg g)
      have htri := abs_sub_abs_le_abs_sub a b; linarith [hgood.1, hgood.2]
    have hb_bd : |g * b| ≤ |g| * (R + η) := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left (by linarith [hgood.2]) (abs_nonneg g)
    have hlip : |Real.exp (g * a) - Real.exp (g * b)| ≤ |g| * Real.exp (|g| * (R + η)) * η := by
      have h1 := abs_exp_sub_exp_le ha_bd hb_bd
      rw [← mul_sub, abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left hgood.1 (mul_nonneg (Real.exp_pos (|g| * (R + η))).le (abs_nonneg g))
      linarith
    have hup : u ≤ (|g| * Real.exp (|g| * (R + η)) * η) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) hlip hp.le
    have hrest : 0 ≤ (t / 2) * u ^ 2 + (1 / (2 * t)) * (b ^ 2 / R ^ 2 + (a - b) ^ 2 / η ^ 2) := by positivity
    linarith
  · have hyoung : u ≤ (t / 2) * u ^ 2 + 1 / (2 * t) := by
      have hsq : 0 ≤ (t * u - 1) ^ 2 := sq_nonneg _
      have hmul : 2 * t * u ≤ t ^ 2 * u ^ 2 + 1 := by linarith
      have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ 2 * t by positivity)
      have hL : 2 * t * u / (2 * t) = u := by field_simp [ht.ne']
      have hR' : (t ^ 2 * u ^ 2 + 1) / (2 * t) = (t / 2) * u ^ 2 + 1 / (2 * t) := by field_simp [ht.ne']
      linarith
    have hge1 : 1 ≤ b ^ 2 / R ^ 2 + (a - b) ^ 2 / η ^ 2 := by
      rw [not_and_or, not_le, not_le] at hgood
      rcases hgood with h1 | h2
      · have h1sq : η ^ 2 ≤ (a - b) ^ 2 := by nlinarith [sq_abs (a - b)]
        have h1d : 1 ≤ (a - b) ^ 2 / η ^ 2 := (one_le_div (sq_pos_of_pos hη)).mpr h1sq
        linarith [div_nonneg (sq_nonneg b) (sq_nonneg R)]
      · have h2sq : R ^ 2 ≤ b ^ 2 := by nlinarith [sq_abs b]
        have h2d : 1 ≤ b ^ 2 / R ^ 2 := (one_le_div (sq_pos_of_pos hR)).mpr h2sq
        linarith [div_nonneg (sq_nonneg (a - b)) (sq_nonneg η)]
    have h2 : 1 / (2 * t) ≤ (1 / (2 * t)) * (b ^ 2 / R ^ 2 + (a - b) ^ 2 / η ^ 2) := by
      nlinarith [show 0 < 1 / (2 * t) by positivity]
    have h3 : 0 ≤ (|g| * Real.exp (|g| * (R + η)) * η) ^ p := by positivity
    linarith

private lemma integral_rpow_abs_exp_sub_le {μ : Measure GFFSample} [IsProbabilityMeasure μ]
    {g p t R η C₂ : ℝ} (hp : 0 < p) (ht : 0 < t) (hR : 0 < R) (hη : 0 < η)
    {Vδ V₀ : Lp ℝ 2 μ}
    (hint_δ_2p : Integrable (fun ω => Real.exp ((2 * p * g) * Vδ ω)) μ)
    (hint_0_2p : Integrable (fun ω => Real.exp ((2 * p * g) * V₀ ω)) μ)
    (hC₂ : (2 : ℝ) ^ (2 * p) * (∫ ω, Real.exp ((2 * p * g) * Vδ ω) ∂μ +
        ∫ ω, Real.exp ((2 * p * g) * V₀ ω) ∂μ) ≤ C₂) :
    ∫ ω : GFFSample, |Real.exp (g * Vδ ω) - Real.exp (g * V₀ ω)| ^ p ∂μ ≤
      (|g| * Real.exp (|g| * (R + η)) * η) ^ p + (t / 2) * C₂ +
      (1 / (2 * t)) * ((∫ ω, (V₀ ω) ^ 2 ∂μ) / R ^ 2 + (dist Vδ V₀ ^ 2) / η ^ 2) := by
  have h2p_pos : 0 < 2 * p := by linarith
  have hV₀_sq_int : Integrable (fun ω => (V₀ ω) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp V₀).integrable_sq
  have hnorm_sq_eq : ∫ ω, (Vδ ω - V₀ ω) ^ 2 ∂μ = dist Vδ V₀ ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub Vδ V₀] with ω hsub
    simp only [Pi.sub_apply] at hsub
    rw [hsub, RCLike.inner_apply, conj_trivial, sq]
  have hdiff_sq_int : Integrable (fun ω => (Vδ ω - V₀ ω) ^ 2) μ := by
    have hsq_m : Integrable (fun ω => ((Vδ - V₀ : Lp ℝ 2 μ) ω) ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (Vδ - V₀)).integrable_sq
    exact hsq_m.congr ((Lp.coeFn_sub Vδ V₀).mono fun ω hsub => by simp only [Pi.sub_apply] at hsub; dsimp only; rw [hsub])
  let u : GFFSample → ℝ := fun ω => |Real.exp (g * Vδ ω) - Real.exp (g * V₀ ω)| ^ p
  have hu_nn : ∀ ω, 0 ≤ u ω := fun ω => Real.rpow_nonneg (abs_nonneg _) p
  have hu_meas : AEStronglyMeasurable u μ :=
    (Continuous.rpow_const (continuous_abs) fun _ => Or.inr hp.le).comp_aestronglyMeasurable
      ((Real.continuous_exp.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable Vδ).const_mul g)).sub
        (Real.continuous_exp.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable V₀).const_mul g)))
  have hu2_le : ∀ ω, (u ω) ^ 2 ≤ (2 : ℝ) ^ (2 * p) *
      (Real.exp ((2 * p * g) * Vδ ω) + Real.exp ((2 * p * g) * V₀ ω)) := fun ω => by
    have hsq : (u ω) ^ 2 = |Real.exp (g * Vδ ω) - Real.exp (g * V₀ ω)| ^ (2 * p) := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1; push_cast; ring
    rw [hsq]; simpa only [mul_assoc] using rpow_abs_sub_exp_le_sum h2p_pos (g * Vδ ω) (g * V₀ ω)
  have hu2_int : Integrable (fun ω => (u ω) ^ 2) μ :=
    ((hint_δ_2p.add hint_0_2p).const_mul ((2 : ℝ) ^ (2 * p))).mono' (hu_meas.pow 2)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hu2_le ω)
  have hu2_bd : ∫ ω, (u ω) ^ 2 ∂μ ≤ C₂ := by
    calc ∫ ω, (u ω) ^ 2 ∂μ
        ≤ ∫ ω, (2 : ℝ) ^ (2 * p) * (Real.exp ((2 * p * g) * Vδ ω) + Real.exp ((2 * p * g) * V₀ ω)) ∂μ :=
          integral_mono hu2_int ((hint_δ_2p.add hint_0_2p).const_mul _) hu2_le
      _ = (2 : ℝ) ^ (2 * p) * (∫ ω, Real.exp ((2 * p * g) * Vδ ω) ∂μ + ∫ ω, Real.exp ((2 * p * g) * V₀ ω) ∂μ) := by
          rw [integral_const_mul, integral_add hint_δ_2p hint_0_2p]
      _ ≤ C₂ := hC₂
  have hpt : ∀ ω : GFFSample, u ω ≤ (|g| * Real.exp (|g| * (R + η)) * η) ^ p +
      (t / 2) * (u ω) ^ 2 + (1 / (2 * t)) * ((V₀ ω) ^ 2 / R ^ 2 + (Vδ ω - V₀ ω) ^ 2 / η ^ 2) := fun ω =>
    rpow_abs_exp_sub_le_young hp ht hR hη g (Vδ ω) (V₀ ω)
  have hdom_int : Integrable (fun ω => (|g| * Real.exp (|g| * (R + η)) * η) ^ p +
      (t / 2) * (u ω) ^ 2 + (1 / (2 * t)) * ((V₀ ω) ^ 2 / R ^ 2 + (Vδ ω - V₀ ω) ^ 2 / η ^ 2)) μ :=
    ((integrable_const _).add (hu2_int.const_mul _)).add
      (((hV₀_sq_int.div_const _).add (hdiff_sq_int.div_const _)).const_mul _)
  have hu_int : Integrable u μ := hdom_int.mono' hu_meas
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn ω)]; exact hpt ω)
  have hmono := integral_mono hu_int hdom_int hpt
  have hsum_dom : ∫ ω, ((|g| * Real.exp (|g| * (R + η)) * η) ^ p +
      (t / 2) * (u ω) ^ 2 + (1 / (2 * t)) * ((V₀ ω) ^ 2 / R ^ 2 + (Vδ ω - V₀ ω) ^ 2 / η ^ 2)) ∂μ =
      (|g| * Real.exp (|g| * (R + η)) * η) ^ p + (t / 2) * (∫ ω, (u ω) ^ 2 ∂μ) +
        (1 / (2 * t)) * ((∫ ω, (V₀ ω) ^ 2 ∂μ) / R ^ 2 + (dist Vδ V₀ ^ 2) / η ^ 2) := by
    have ha1 : Integrable (fun ω => (|g| * Real.exp (|g| * (R + η)) * η) ^ p + (t / 2) * (u ω) ^ 2) μ :=
      (integrable_const _).add (hu2_int.const_mul _)
    have ha2 : Integrable (fun ω => (1 / (2 * t)) * ((V₀ ω) ^ 2 / R ^ 2 + (Vδ ω - V₀ ω) ^ 2 / η ^ 2)) μ :=
      ((hV₀_sq_int.div_const _).add (hdiff_sq_int.div_const _)).const_mul _
    rw [integral_add ha1 ha2, integral_add (integrable_const _) (hu2_int.const_mul _),
      integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul, integral_const_mul,
      integral_add (hV₀_sq_int.div_const _) (hdiff_sq_int.div_const _),
      integral_div, integral_div, hnorm_sq_eq]
  rw [hsum_dom] at hmono
  have ht_mul := mul_le_mul_of_nonneg_left hu2_bd (by positivity : (0 : ℝ) ≤ t / 2)
  exact hmono.trans (by linarith)

/-- **Continuum `L^p` Convergence (`1 ≤ p < ∞`):**
as `δ → 0⁺`, `exp(g V_δ) → exp(g V₀)` in `L^p(gffMeasure m hm)` for every `1 ≤ p < ∞`. -/
theorem tendsto_exp_sineGordonHeatAction_Lp {m : ℝ} (hm : 0 < m) {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) (g θ : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun δ : ℝ => if hδ : 0 < δ then
        ∫ ω : GFFSample, |Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) -
          Real.exp (g * sineGordonContAction m hm β hβ θ ω)| ^ p ∂gffMeasure m hm
        else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let μ := gffMeasure m hm
  let V₀ := sineGordonContAction m hm β hβ θ
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := exists_uniform_exp_bound_sineGordonHeatAction hm hβ (2 * p * g) θ
  have hint_0_2p : Integrable (fun ω => Real.exp ((2 * p * g) * V₀ ω)) μ :=
    integrable_exp_sineGordonContAction hm hβ (2 * p * g) θ
  set C₂ : ℝ := (2 : ℝ) ^ (2 * p) * (M₂ + ∫ ω, Real.exp ((2 * p * g) * V₀ ω) ∂μ)
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (add_nonneg hM₂_pos.le (integral_nonneg fun _ => (Real.exp_pos _).le))
  have hV₀_sq_nn : 0 ≤ ∫ ω, (V₀ ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  set t : ℝ := ε / (4 * (C₂ + 1))
  have ht_pos : 0 < t := by positivity
  set R : ℝ := Real.sqrt (((∫ ω, (V₀ ω) ^ 2 ∂μ) + 1) / (2 * t * (ε / 4))) + 1
  have hR_pos : 0 < R := by positivity
  have hR_bd : (1 / (2 * t)) * ((∫ ω, (V₀ ω) ^ 2 ∂μ) / R ^ 2) < ε / 4 := by
    have hR2 : ((∫ ω, (V₀ ω) ^ 2 ∂μ) + 1) / (2 * t * (ε / 4)) < R ^ 2 := by
      have hsq := Real.sq_sqrt (show 0 ≤ ((∫ ω, (V₀ ω) ^ 2 ∂μ) + 1) / (2 * t * (ε / 4)) by positivity)
      nlinarith [Real.sqrt_nonneg (((∫ ω, (V₀ ω) ^ 2 ∂μ) + 1) / (2 * t * (ε / 4)))]
    have hdiv : (∫ ω, (V₀ ω) ^ 2 ∂μ) / R ^ 2 < 2 * t * (ε / 4) := by
      rw [div_lt_iff₀ (sq_pos_of_pos hR_pos)]
      have hmul := (div_lt_iff₀ (show 0 < 2 * t * (ε / 4) by positivity)).mp hR2
      linarith
    calc (1 / (2 * t)) * ((∫ ω, (V₀ ω) ^ 2 ∂μ) / R ^ 2)
        < (1 / (2 * t)) * (2 * t * (ε / 4)) := mul_lt_mul_of_pos_left hdiv (by positivity)
      _ = ε / 4 := by field_simp [ht_pos.ne']
  set K_lip : ℝ := |g| * Real.exp (|g| * (R + 1)) + 1
  have hKlip_pos : 0 < K_lip := by positivity
  set η : ℝ := min 1 ((ε / 4) ^ (1 / p) / (2 * K_lip))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos (Real.rpow_pos_of_pos (by positivity) _) (by positivity))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_bd : (|g| * Real.exp (|g| * (R + η)) * η) ^ p < ε / 4 := by
    have h1 : |g| * Real.exp (|g| * (R + η)) * η < (ε / 4) ^ (1 / p) := by
      have hle_K : |g| * Real.exp (|g| * (R + η)) < K_lip := by
        have hex : Real.exp (|g| * (R + η)) ≤ Real.exp (|g| * (R + 1)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg g))
        have hmul := mul_le_mul_of_nonneg_left hex (abs_nonneg g)
        dsimp only [K_lip]; linarith
      calc |g| * Real.exp (|g| * (R + η)) * η
          < K_lip * η := mul_lt_mul_of_pos_right hle_K hη_pos
        _ ≤ K_lip * ((ε / 4) ^ (1 / p) / (2 * K_lip)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hKlip_pos.le
        _ = (ε / 4) ^ (1 / p) / 2 := by field_simp [hKlip_pos.ne']
        _ < (ε / 4) ^ (1 / p) := half_lt_self (Real.rpow_pos_of_pos (by positivity) _)
    calc (|g| * Real.exp (|g| * (R + η)) * η) ^ p
        < ((ε / 4) ^ (1 / p)) ^ p := Real.rpow_lt_rpow (by positivity) h1 hp_pos
      _ = ε / 4 := by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hnorm_lim := (tendsto_sineGordonContAction hm hβ θ).dist (tendsto_const_nhds (x := V₀))
  rw [dist_self] at hnorm_lim
  have hsq_lim : Tendsto (fun δ : ℝ => dist (if hδ : 0 < δ then sineGordonHeatAction m hm δ hδ β θ else 0) V₀ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [zero_pow two_ne_zero] using hnorm_lim.pow 2
  have hev_small := Metric.tendsto_nhds.mp hsq_lim (2 * t * η ^ 2 * (ε / 4)) (by positivity)
  filter_upwards [hev_small, self_mem_nhdsWithin] with δ hδ_sm (hδ : 0 < δ)
  simp only [dif_pos hδ, Real.dist_eq, sub_zero]
  set Vδ := sineGordonHeatAction m hm δ hδ β θ
  have hδ_sq_lt : dist Vδ V₀ ^ 2 < 2 * t * η ^ 2 * (ε / 4) := by
    rw [dif_pos hδ, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hδ_sm; exact hδ_sm
  obtain ⟨hint_δ_2p, hle_δ_2p⟩ := hM₂ hδ
  have hC₂_δ : (2 : ℝ) ^ (2 * p) * (∫ ω, Real.exp ((2 * p * g) * Vδ ω) ∂μ +
      ∫ ω, Real.exp ((2 * p * g) * V₀ ω) ∂μ) ≤ C₂ :=
    mul_le_mul_of_nonneg_left (add_le_add hle_δ_2p le_rfl) (Real.rpow_nonneg zero_le_two _)
  have hint_le := integral_rpow_abs_exp_sub_le hp_pos ht_pos hR_pos hη_pos hint_δ_2p hint_0_2p hC₂_δ
  have ht_bd : (t / 2) * C₂ < ε / 4 := by
    calc (t / 2) * C₂ = (ε / 8) * (C₂ / (C₂ + 1)) := by dsimp only [t]; field_simp [show C₂ + 1 ≠ 0 by linarith]; ring
      _ < (ε / 8) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith)) (by positivity)
      _ < ε / 4 := by linarith
  have hη_term : (1 / (2 * t)) * (dist Vδ V₀ ^ 2 / η ^ 2) < ε / 4 := by
    have h1 : dist Vδ V₀ ^ 2 / η ^ 2 < 2 * t * (ε / 4) := by rw [div_lt_iff₀ (sq_pos_of_pos hη_pos)]; linarith
    calc (1 / (2 * t)) * (dist Vδ V₀ ^ 2 / η ^ 2)
        < (1 / (2 * t)) * (2 * t * (ε / 4)) := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = ε / 4 := by field_simp [ht_pos.ne']
  rw [abs_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p)]
  linarith

/-- Continuum 2D massive sine-Gordon partition function `Z₀ = E[exp(g V₀)]` on `T²`. -/
def massiveSineGordonZ (m : ℝ) (hm : 0 < m) (β : ℝ) (hβ : β ^ 2 < 4 * Real.pi) (g θ : ℝ) : ℝ :=
  ∫ ω : GFFSample, Real.exp (g * sineGordonContAction m hm β hβ θ ω) ∂gffMeasure m hm

/-- Strict positivity of the continuum partition function `Z₀ > 0`. -/
theorem massiveSineGordonZ_pos {m : ℝ} (hm : 0 < m) {β : ℝ} (hβ : β ^ 2 < 4 * Real.pi) (g θ : ℝ) :
    0 < massiveSineGordonZ m hm β hβ g θ := by
  let μ := gffMeasure m hm
  have hint_V : Integrable (fun ω : GFFSample => g * sineGordonContAction m hm β hβ θ ω) μ :=
    ((Lp.memLp _).integrable one_le_two).const_mul g
  have hint_exp := integrable_exp_sineGordonContAction hm hβ g θ
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) hint_V hint_exp
  exact lt_of_lt_of_le (Real.exp_pos _) hj

/-- Convergence of the heat-regularized partition function `Z_δ → Z₀` as `δ → 0⁺`. -/
theorem tendsto_massiveSineGordonZ {m : ℝ} (hm : 0 < m) {β : ℝ} (hβ : β ^ 2 < 4 * Real.pi) (g θ : ℝ) :
    Tendsto (fun δ : ℝ => if hδ : 0 < δ then
        ∫ ω : GFFSample, Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) ∂gffMeasure m hm
        else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (massiveSineGordonZ m hm β hβ g θ)) := by
  have hL1 := tendsto_exp_sineGordonHeatAction_Lp hm hβ g θ (p := 1) le_rfl
  obtain ⟨_, _, hM⟩ := exists_uniform_exp_bound_sineGordonHeatAction hm hβ g θ
  rw [Metric.tendsto_nhds] at hL1 ⊢
  intro ε hε
  filter_upwards [hL1 ε hε, self_mem_nhdsWithin] with δ hδ_sm (hδ : 0 < δ)
  simp only [dif_pos hδ, Real.dist_eq] at hδ_sm ⊢
  have hsub : ∫ ω, Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) ∂gffMeasure m hm -
      massiveSineGordonZ m hm β hβ g θ =
      ∫ ω, (Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) -
        Real.exp (g * sineGordonContAction m hm β hβ θ ω)) ∂gffMeasure m hm :=
    (integral_sub (hM hδ).1 (integrable_exp_sineGordonContAction hm hβ g θ)).symm
  rw [hsub]
  have htri : |∫ ω, (Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) -
      Real.exp (g * sineGordonContAction m hm β hβ θ ω)) ∂gffMeasure m hm| ≤
      ∫ ω, |Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) -
        Real.exp (g * sineGordonContAction m hm β hβ θ ω)| ∂gffMeasure m hm := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun ω => Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) -
        Real.exp (g * sineGordonContAction m hm β hβ θ ω))
  simp only [Real.rpow_one, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hδ_sm
  exact htri.trans_lt hδ_sm

/-- **Continuum 2D Massive Sine-Gordon Gibbs Probability Measure on `T²` (`β² < 4π`):**
`dμ_{SG}(m, β, g, θ) = Z₀⁻¹ exp(g V₀) dμ_{GFF}(m)`. -/
def massiveSineGordonMeasure (m : ℝ) (hm : 0 < m) (β : ℝ) (hβ : β ^ 2 < 4 * Real.pi)
    (g θ : ℝ) : Measure GFFSample :=
  (gffMeasure m hm).withDensity (fun ω =>
    ENNReal.ofReal (Real.exp (g * sineGordonContAction m hm β hβ θ ω) / massiveSineGordonZ m hm β hβ g θ))

instance isProbabilityMeasure_massiveSineGordonMeasure {m : ℝ} (hm : 0 < m) {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) (g θ : ℝ) :
    IsProbabilityMeasure (massiveSineGordonMeasure m hm β hβ g θ) := by
  refine ⟨?_⟩; unfold massiveSineGordonMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hZ := massiveSineGordonZ_pos hm hβ g θ
  have hint := (integrable_exp_sineGordonContAction hm hβ g θ).div_const (massiveSineGordonZ m hm β hβ g θ)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun ω => div_nonneg (Real.exp_pos _).le hZ.le),
    integral_div]
  change ENNReal.ofReal (massiveSineGordonZ m hm β hβ g θ / massiveSineGordonZ m hm β hβ g θ) = 1
  rw [div_self hZ.ne', ENNReal.ofReal_one]

/-- Heat-regularized 2D massive sine-Gordon probability measure at UV cutoff `δ > 0`. -/
def massiveSineGordonHeatMeasure (m : ℝ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) (β g θ : ℝ) :
    Measure GFFSample :=
  (gffMeasure m hm).withDensity (fun ω =>
    ENNReal.ofReal (Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) /
      ∫ ω', Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω') ∂gffMeasure m hm))

/-- Convergence of expectations of all bounded measurable observables `F : GFFSample → ℝ`
from the UV-regularized measure (`δ > 0`) to the continuum measure `massiveSineGordonMeasure`. -/
theorem tendsto_integral_massiveSineGordonHeatMeasure {m : ℝ} (hm : 0 < m) {β : ℝ}
    (hβ : β ^ 2 < 4 * Real.pi) (g θ : ℝ) {F : GFFSample → ℝ} (hF_meas : Measurable F)
    {C : ℝ} (hF_bd : ∀ ω, |F ω| ≤ C) :
    Tendsto (fun δ : ℝ => if hδ : 0 < δ then
        ∫ ω, F ω ∂massiveSineGordonHeatMeasure m hm δ hδ β g θ else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ ω, F ω ∂massiveSineGordonMeasure m hm β hβ g θ)) := by
  let μ := gffMeasure m hm
  have hZ₀_pos := massiveSineGordonZ_pos hm hβ g θ
  have hC_nn : 0 ≤ C := (abs_nonneg (F 0)).trans (hF_bd 0)
  obtain ⟨_, _, hM⟩ := exists_uniform_exp_bound_sineGordonHeatAction hm hβ g θ
  have hL1 := tendsto_exp_sineGordonHeatAction_Lp hm hβ g θ (p := 1) le_rfl
  have hnum_lim : Tendsto (fun δ : ℝ => if hδ : 0 < δ then
      ∫ ω, (Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) * F ω) ∂μ else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ ω, (Real.exp (g * sineGordonContAction m hm β hβ θ ω) * F ω) ∂μ)) := by
    rw [Metric.tendsto_nhds] at hL1 ⊢
    intro ε hε
    filter_upwards [hL1 (ε / (C + 1)) (by positivity), self_mem_nhdsWithin] with δ hδ_sm (hδ : 0 < δ)
    simp only [dif_pos hδ, Real.dist_eq, Real.rpow_one, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hδ_sm ⊢
    have hint1 : Integrable (fun ω => Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) * F ω) μ :=
      ((hM hδ).1.const_mul C).mono' ((hM hδ).1.aestronglyMeasurable.mul hF_meas.aestronglyMeasurable)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
          exact mul_le_mul_of_nonneg_left (hF_bd ω) (Real.exp_pos _).le)
    have hint0 : Integrable (fun ω => Real.exp (g * sineGordonContAction m hm β hβ θ ω) * F ω) μ :=
      ((integrable_exp_sineGordonContAction hm hβ g θ).const_mul C).mono'
        ((integrable_exp_sineGordonContAction hm hβ g θ).aestronglyMeasurable.mul hF_meas.aestronglyMeasurable)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
          exact mul_le_mul_of_nonneg_left (hF_bd ω) (Real.exp_pos _).le)
    rw [← integral_sub hint1 hint0]
    have htri0 : |∫ ω, (Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) * F ω -
        Real.exp (g * sineGordonContAction m hm β hβ θ ω) * F ω) ∂μ| ≤
        ∫ ω, |Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) * F ω -
          Real.exp (g * sineGordonContAction m hm β hβ θ ω) * F ω| ∂μ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun ω => Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) * F ω -
          Real.exp (g * sineGordonContAction m hm β hβ θ ω) * F ω)
    have htri : |∫ ω, (Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) * F ω -
        Real.exp (g * sineGordonContAction m hm β hβ θ ω) * F ω) ∂μ| ≤
        (∫ ω, |Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) -
          Real.exp (g * sineGordonContAction m hm β hβ θ ω)| ∂μ) * C := by
      rw [← integral_mul_const]
      refine htri0.trans (integral_mono (hint1.sub hint0).abs
        ((((hM hδ).1.sub (integrable_exp_sineGordonContAction hm hβ g θ)).abs).mul_const C) fun ω => ?_)
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hF_bd ω) (abs_nonneg _)
    calc _ ≤ (∫ ω, |Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) -
            Real.exp (g * sineGordonContAction m hm β hβ θ ω)| ∂μ) * C := htri
      _ ≤ (ε / (C + 1)) * C := mul_le_mul_of_nonneg_right hδ_sm.le hC_nn
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < C + 1)]; nlinarith
  have hdiv_lim := hnum_lim.div (tendsto_massiveSineGordonZ hm hβ g θ) hZ₀_pos.ne'
  have hrhs_eq : (∫ ω, Real.exp (g * sineGordonContAction m hm β hβ θ ω) * F ω ∂μ) /
      massiveSineGordonZ m hm β hβ g θ = ∫ ω, F ω ∂massiveSineGordonMeasure m hm β hβ g θ := by
    unfold massiveSineGordonMeasure
    let d0 : GFFSample → ℝ≥0∞ := fun ω => ENNReal.ofReal
      (Real.exp (g * sineGordonContAction m hm β hβ θ ω) / massiveSineGordonZ m hm β hβ g θ)
    have hd0_am : AEMeasurable d0 μ :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (((Real.continuous_exp.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable _).const_mul g)).aemeasurable).div_const _)
    change _ = ∫ ω, F ω ∂(μ.withDensity d0)
    rw [integral_withDensity_eq_integral_toReal_smul₀ hd0_am
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only [d0]
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ₀_pos.le), smul_eq_mul, div_mul_eq_mul_div]
  rw [hrhs_eq] at hdiv_lim
  refine hdiv_lim.congr' (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => ?_)
  dsimp only [Pi.div_apply]; rw [dif_pos hδ, dif_pos hδ, dif_pos hδ]
  have hZδ_pos : 0 < ∫ ω', Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω') ∂μ := by
    have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ => Set.mem_univ _)
      (((Lp.memLp _).integrable one_le_two).const_mul g) (hM hδ).1
    exact lt_of_lt_of_le (Real.exp_pos _) hj
  unfold massiveSineGordonHeatMeasure
  let dδ : GFFSample → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω) /
      ∫ ω', Real.exp (g * sineGordonHeatAction m hm δ hδ β θ ω') ∂μ)
  have hdδ_am : AEMeasurable dδ μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (((Real.continuous_exp.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable _).const_mul g)).aemeasurable).div_const _)
  change _ = ∫ ω, F ω ∂(μ.withDensity dδ)
  rw [integral_withDensity_eq_integral_toReal_smul₀ hdδ_am
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only [dδ]
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZδ_pos.le), smul_eq_mul, div_mul_eq_mul_div]

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
