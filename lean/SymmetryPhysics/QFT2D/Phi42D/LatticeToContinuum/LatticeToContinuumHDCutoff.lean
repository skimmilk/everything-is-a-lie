/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletHalfMeasure

/-!
# Continuum UV-Cutoff Moment Convergence for Half-Dirichlet `φ⁴₂`

Proves `tendsto_dirHD_cutoff_num`: for every mass `m > 0`, side length `L > 0`, coupling `lam ≥ 0`,
rotation `θ`, center `a`, and test functions `f : Fin n → TestFnR2`,
`∫ (∏_i L² dirWick (L m) K 1 (dirPullback θ a L (f i))) * exp(-L² lam dirHDActionCutoff (L m) K)`
converges to the continuum Half-Dirichlet numerator
`∫ (∏_i phiDirSquare m hm θ a L hL (f i)) * exp(-L² lam dirHDActionUnit (L m))` as `K → ∞`
(and at `n = 0` yields convergence of the UV-cutoff partition function to `dirHDPartition`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Classical
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- `L²` Cauchy–Schwarz inequality: `|∫ f * g ∂μ| ≤ √(∫ f² ∂μ) * √(∫ g² ∂μ)`. -/
theorem abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have hA_nn : 0 ≤ ∫ x, (f x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hB_nn : 0 ≤ ∫ x, (g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hfg_abs : Integrable (fun x => |f x| * |g x|) μ := by
    simpa [abs_mul] using (hf.integrable_mul hg).abs
  have hC_nn : 0 ≤ ∫ x, |f x| * |g x| ∂μ := integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x, (f x) ^ 2 ∂μ) - 2 * t * (∫ x, |f x| * |g x| ∂μ) + ∫ x, (g x) ^ 2 ∂μ := fun t => by
    have h1 : Integrable (fun x => t ^ 2 * (f x) ^ 2) μ := hf.integrable_sq.const_mul (t ^ 2)
    have h2 : Integrable (fun x => 2 * t * (|f x| * |g x|)) μ := hfg_abs.const_mul (2 * t)
    have h12 : Integrable (fun x => t ^ 2 * (f x) ^ 2 - 2 * t * (|f x| * |g x|)) μ := h1.sub h2
    have h3 : Integrable (fun x => (g x) ^ 2) μ := hg.integrable_sq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h1 h2, ← integral_add h12 h3]
    refine integral_nonneg fun x => ?_
    change 0 ≤ t ^ 2 * (f x) ^ 2 - 2 * t * (|f x| * |g x|) + (g x) ^ 2
    have hsq : (t * |f x| - |g x|) ^ 2 = t ^ 2 * (f x) ^ 2 - 2 * t * (|f x| * |g x|) + (g x) ^ 2 := by
      have : |f x| ^ 2 = (f x) ^ 2 := sq_abs (f x)
      have : |g x| ^ 2 = (g x) ^ 2 := sq_abs (g x)
      nlinarith
    linarith [sq_nonneg (t * |f x| - |g x|)]
  have hC2 : (∫ x, |f x| * |g x| ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
    by_cases hA : ∫ x, (f x) ^ 2 ∂μ = 0
    · by_contra hgt; push Not at hgt
      rw [hA, zero_mul] at hgt
      have hC_pos : 0 < ∫ x, |f x| * |g x| ∂μ := by nlinarith [sq_nonneg (∫ x, |f x| * |g x| ∂μ)]
      have hq := hquad (((∫ x, (g x) ^ 2 ∂μ) + 1) / (2 * ∫ x, |f x| * |g x| ∂μ))
      rw [hA, mul_zero, zero_sub] at hq
      have hcan : 2 * (((∫ x, (g x) ^ 2 ∂μ) + 1) / (2 * ∫ x, |f x| * |g x| ∂μ)) * ∫ x, |f x| * |g x| ∂μ =
          (∫ x, (g x) ^ 2 ∂μ) + 1 := by field_simp [hC_pos.ne']
      linarith
    · have hA_pos : 0 < ∫ x, (f x) ^ 2 ∂μ := lt_of_le_of_ne hA_nn (Ne.symm hA)
      have hq := hquad ((∫ x, |f x| * |g x| ∂μ) / (∫ x, (f x) ^ 2 ∂μ))
      have hmul := mul_nonneg hq hA_pos.le
      have hrew : (((∫ x, |f x| * |g x| ∂μ) / (∫ x, (f x) ^ 2 ∂μ)) ^ 2 * (∫ x, (f x) ^ 2 ∂μ) -
          2 * ((∫ x, |f x| * |g x| ∂μ) / (∫ x, (f x) ^ 2 ∂μ)) * (∫ x, |f x| * |g x| ∂μ) +
          (∫ x, (g x) ^ 2 ∂μ)) * (∫ x, (f x) ^ 2 ∂μ) =
          (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) - (∫ x, |f x| * |g x| ∂μ) ^ 2 := by
        field_simp [hA_pos.ne']; ring
      linarith
  calc |∫ x, f x * g x ∂μ|
      ≤ ∫ x, |f x * g x| ∂μ := abs_integral_le_integral_abs
    _ = ∫ x, |f x| * |g x| ∂μ := integral_congr_ae (Eventually.of_forall fun _ => abs_mul _ _)
    _ ≤ Real.sqrt ((∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ)) := by
        rw [← Real.sqrt_sq hC_nn]; exact Real.sqrt_le_sqrt hC2
    _ = Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := Real.sqrt_mul hA_nn _

/-- Elementary exponential Lipschitz inequality:
`|exp(-α a) - exp(-α b)| ≤ α * (exp(-α a) + exp(-α b)) * |a - b|` for `α ≥ 0`. -/
theorem abs_exp_neg_sub_exp_neg_le {α : ℝ} (hα : 0 ≤ α) (a b : ℝ) :
    |Real.exp (-α * a) - Real.exp (-α * b)| ≤ α * (Real.exp (-α * a) + Real.exp (-α * b)) * |a - b| := by
  have h1 : ∀ u v : ℝ, u ≤ v → Real.exp v - Real.exp u ≤ (Real.exp u + Real.exp v) * (v - u) := fun u v huv => by
    have hle : Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (-(v - u))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have h2 : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
    have h3 : Real.exp v * (1 - Real.exp (-(v - u))) ≤ Real.exp v * (v - u) :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos v).le
    nlinarith [Real.exp_pos u]
  rcases le_total (-α * a) (-α * b) with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    calc Real.exp (-α * b) - Real.exp (-α * a)
        ≤ (Real.exp (-α * a) + Real.exp (-α * b)) * ((-α * b) - (-α * a)) := h1 _ _ h
      _ = α * (Real.exp (-α * a) + Real.exp (-α * b)) * (a - b) := by ring
      _ ≤ α * (Real.exp (-α * a) + Real.exp (-α * b)) * |a - b| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity [Real.exp_pos (-α * a), Real.exp_pos (-α * b)])
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    calc Real.exp (-α * a) - Real.exp (-α * b)
        ≤ (Real.exp (-α * b) + Real.exp (-α * a)) * ((-α * a) - (-α * b)) := h1 _ _ h
      _ = α * (Real.exp (-α * a) + Real.exp (-α * b)) * (b - a) := by ring
      _ ≤ α * (Real.exp (-α * a) + Real.exp (-α * b)) * |a - b| := by
          rw [abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity [Real.exp_pos (-α * a), Real.exp_pos (-α * b)])

private lemma tendsto_dirWick_one_Lp (m : ℝ) (hm : 0 < m) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : IntegrableOn g unitSquare volume) (hg_sq : IntegrableOn (fun x => (g x) ^ 2) unitSquare volume)
    {p : ℕ} (hp : 1 ≤ p) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ K : ℕ, ∫ ω, (dirWick m K 1 g ω) ^ (2 * p) ∂gffMeasure (2 * m) (by positivity) ≤ M) ∧
    Tendsto (fun K : ℕ => ∫ ω, (dirWick m K 1 g ω - phiDirUnit m hm hg_meas hg_int hg_sq ω) ^ (2 * p)
      ∂gffMeasure (2 * m) (by positivity)) atTop (nhds 0) := by
  have h2m : 0 < 2 * m := by positivity
  let μ := gffMeasure (2 * m) h2m
  have hlim := tendsto_dirWickLp m hm (by omega : 1 ≤ 1) hg_meas hg_int hg_sq
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) hlim).exists_seq_tendsto_ae
  have hae_lim : ∀ᵐ ω ∂μ, Tendsto (fun r => dirWick m (ns r) 1 g ω) atTop (nhds (phiDirUnit m hm hg_meas hg_int hg_sq ω)) := by
    have hc : ∀ r, (dirWickLp m hm (ns r) 1 hg_int : GFFSample → ℝ) =ᵐ[μ] dirWick m (ns r) 1 g := fun r =>
      MemLp.coeFn_toLp (memLp_dirWick m hm (ns r) 1 hg_int 2 (by simp))
    filter_upwards [hns_ae, dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 1) hg_meas hg_int hg_sq, ae_all_iff.mpr hc] with ω h1 hr h2
    change Tendsto _ atTop (nhds (dirWickLimitRep m hm (by omega : 1 ≤ 1) hg_meas hg_int hg_sq ω))
    rw [hr]; exact h1.congr fun r => h2 r
  set Cg : ℝ := (4 : ℝ) ^ 1 * wickConvConst (2 * m) 1 * ∫ x in unitSquare, (g x) ^ 2
  have hCg_nn : 0 ≤ Cg := mul_nonneg (mul_nonneg (by positivity) (wickConvConst_nonneg (2 * m) h2m 1))
    (integral_nonneg fun _ => sq_nonneg _)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hdiff_2p : ∀ {K₁ K₂ : ℕ}, K₁ ≤ K₂ →
      ∫ ω, (dirWick m K₂ 1 g ω - dirWick m K₁ 1 g ω) ^ (2 * p) ∂μ ≤
        ((2 * (p : ℝ) - 1) ^ 1 * (Cg * ((K₁ : ℝ) + 1)⁻¹)) ^ p := fun {K₁ K₂} hK => by
    have hpoly : IsModePoly (posBox2D K₂) 1 (fun ω => dirWick m K₂ 1 g ω - dirWick m K₁ 1 g ω) := by
      have h2 := isModePoly_dirWick m K₂ 1 hg_int
      have h1 := isModePoly_mono_set (posBox2D_mono hK) (isModePoly_dirWick m K₁ 1 hg_int)
      simpa [sub_eq_add_neg, neg_mul] using isModePoly_linear_comb 1 (-1) h2 h1
    have hhc := gff_hypercontractivity_modePoly (2 * m) h2m (posBox2D K₂) 1 p hp hpoly
    have hL2 := integral_dirWick_sub_sq_le m hm hK (by omega : 1 ≤ 1) hg_meas hg_int hg_sq
    exact hhc.trans (pow_le_pow_left₀ (mul_nonneg (by linarith) (integral_nonneg fun _ => sq_nonneg _))
      (mul_le_mul_of_nonneg_left hL2 (by linarith)) p)
  have htail_K : ∀ K : ℕ, ∫ ω, (dirWick m K 1 g ω - phiDirUnit m hm hg_meas hg_int hg_sq ω) ^ (2 * p) ∂μ ≤
      ((2 * (p : ℝ) - 1) ^ 1 * (Cg * ((K : ℝ) + 1)⁻¹)) ^ p := fun K => by
    set B : ℝ := ((2 * (p : ℝ) - 1) ^ 1 * (Cg * ((K : ℝ) + 1)⁻¹)) ^ p
    have hB_nn : 0 ≤ B := by dsimp [B]; exact pow_nonneg (mul_nonneg (by linarith) (mul_nonneg hCg_nn (by positivity))) p
    have hint : Integrable (fun ω => (dirWick m K 1 g ω - phiDirUnit m hm hg_meas hg_int hg_sq ω) ^ (2 * p)) μ :=
      memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all
        (fun q hq => (memLp_dirWick m hm K 1 hg_int q hq).sub (memLp_phiDirUnit_all m hm hg_meas hg_int hg_sq q hq))
        (2 * p) 1 (by simp))
    have hnn : ∀ ω, 0 ≤ (dirWick m K 1 g ω - phiDirUnit m hm hg_meas hg_int hg_sq ω) ^ (2 * p) := fun ω => by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p
    have hlint : ∫⁻ ω, ENNReal.ofReal ((dirWick m K 1 g ω - phiDirUnit m hm hg_meas hg_int hg_sq ω) ^ (2 * p)) ∂μ ≤
        ENNReal.ofReal B := by
      have hae_e : (fun ω => ENNReal.ofReal ((dirWick m K 1 g ω - phiDirUnit m hm hg_meas hg_int hg_sq ω) ^ (2 * p))) =ᵐ[μ]
          fun ω => liminf (fun r => ENNReal.ofReal ((dirWick m (ns r) 1 g ω - dirWick m K 1 g ω) ^ (2 * p))) atTop :=
        hae_lim.mono fun ω hω => by
          have hpow : Tendsto (fun r => (dirWick m (ns r) 1 g ω - dirWick m K 1 g ω) ^ (2 * p)) atTop
              (nhds ((dirWick m K 1 g ω - phiDirUnit m hm hg_meas hg_int hg_sq ω) ^ (2 * p))) := by
            have := (hω.sub_const (dirWick m K 1 g ω)).pow (2 * p)
            rwa [show (phiDirUnit m hm hg_meas hg_int hg_sq ω - dirWick m K 1 g ω) ^ (2 * p) =
              (dirWick m K 1 g ω - phiDirUnit m hm hg_meas hg_int hg_sq ω) ^ (2 * p) by
                rw [pow_mul, pow_mul, show (phiDirUnit m hm hg_meas hg_int hg_sq ω - dirWick m K 1 g ω) ^ 2 =
                  (dirWick m K 1 g ω - phiDirUnit m hm hg_meas hg_int hg_sq ω) ^ 2 by ring]] at this
          exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow).liminf_eq).symm
      rw [lintegral_congr_ae hae_e]
      refine (lintegral_liminf_le' fun r => (ENNReal.measurable_ofReal.comp
        ((((memLp_dirWick m hm (ns r) 1 hg_int 2 (by simp)).sub (memLp_dirWick m hm K 1 hg_int 2 (by simp))).1.measurable_mk.pow_const (2 * p)))).aemeasurable.congr
        ((((memLp_dirWick m hm (ns r) 1 hg_int 2 (by simp)).sub (memLp_dirWick m hm K 1 hg_int 2 (by simp))).1.ae_eq_mk).symm.mono fun ω hω => by
          dsimp only [Function.comp_apply, Pi.sub_apply] at hω ⊢; rw [hω])).trans ?_
      refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
      filter_upwards [hns_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop K)] with r hr
      have hi_r : Integrable (fun ω => (dirWick m (ns r) 1 g ω - dirWick m K 1 g ω) ^ (2 * p)) μ :=
        memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all
          (fun q hq => (memLp_dirWick m hm (ns r) 1 hg_int q hq).sub (memLp_dirWick m hm K 1 hg_int q hq)) (2 * p) 1 (by simp))
      rw [← ofReal_integral_eq_lintegral_ofReal hi_r (Eventually.of_forall fun ω => by dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p)]
      exact ENNReal.ofReal_le_ofReal (hdiff_2p hr)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hlint
  have hunif : ∃ M : ℝ, 0 ≤ M ∧ ∀ K : ℕ, ∫ ω, (dirWick m K 1 g ω) ^ (2 * p) ∂μ ≤ M := by
    let M : ℝ := (2 : ℝ) ^ (2 * p) * (((2 * (p : ℝ) - 1) ^ 1 * Cg) ^ p +
      ∫ ω, (phiDirUnit m hm hg_meas hg_int hg_sq ω) ^ (2 * p) ∂μ)
    have hphi_int : Integrable (fun ω => (phiDirUnit m hm hg_meas hg_int hg_sq ω) ^ (2 * p)) μ :=
      memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_phiDirUnit_all m hm hg_meas hg_int hg_sq) (2 * p) 1 (by simp))
    have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (add_nonneg (pow_nonneg (mul_nonneg (by linarith) hCg_nn) p)
      (integral_nonneg fun _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p))
    refine ⟨M, hM_nn, fun K => ?_⟩
    have hiK : Integrable (fun ω => (dirWick m K 1 g ω) ^ (2 * p)) μ :=
      memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_dirWick m hm K 1 hg_int) (2 * p) 1 (by simp))
    have hid : Integrable (fun ω => (dirWick m K 1 g ω - phiDirUnit m hm hg_meas hg_int hg_sq ω) ^ (2 * p)) μ :=
      memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all
        (fun q hq => (memLp_dirWick m hm K 1 hg_int q hq).sub (memLp_phiDirUnit_all m hm hg_meas hg_int hg_sq q hq)) (2 * p) 1 (by simp))
    have hpow_le : ∀ a b : ℝ, (a + b) ^ (2 * p) ≤ (2 : ℝ) ^ (2 * p) * (a ^ (2 * p) + b ^ (2 * p)) := fun a b => by
      have ha : |a + b| ≤ 2 * max |a| |b| := by linarith [abs_add_le a b, le_max_left |a| |b|, le_max_right |a| |b|]
      have h1 : (a + b) ^ (2 * p) = |a + b| ^ (2 * p) := by rw [pow_mul, pow_mul, sq_abs]
      rw [h1]
      calc |a + b| ^ (2 * p) ≤ (2 * max |a| |b|) ^ (2 * p) := pow_le_pow_left₀ (abs_nonneg _) ha (2 * p)
        _ = (2 : ℝ) ^ (2 * p) * (max |a| |b|) ^ (2 * p) := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ (2 * p) * (|a| ^ (2 * p) + |b| ^ (2 * p)) := mul_le_mul_of_nonneg_left (by
            rcases le_total |a| |b| with h | h
            · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg a) (2 * p)]
            · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg b) (2 * p)]) (by positivity)
        _ = (2 : ℝ) ^ (2 * p) * (a ^ (2 * p) + b ^ (2 * p)) := by simp_rw [pow_mul, sq_abs]
    have hle1 : ∫ ω, (dirWick m K 1 g ω) ^ (2 * p) ∂μ ≤
        (2 : ℝ) ^ (2 * p) * ((∫ ω, (dirWick m K 1 g ω - phiDirUnit m hm hg_meas hg_int hg_sq ω) ^ (2 * p) ∂μ) +
          ∫ ω, (phiDirUnit m hm hg_meas hg_int hg_sq ω) ^ (2 * p) ∂μ) := by
      rw [← integral_add hid hphi_int, ← integral_const_mul]
      exact integral_mono hiK ((hid.add hphi_int).const_mul _) fun ω => by
        simpa [sub_add_cancel] using hpow_le (dirWick m K 1 g ω - phiDirUnit m hm hg_meas hg_int hg_sq ω)
          (phiDirUnit m hm hg_meas hg_int hg_sq ω)
    have hinv1 : ((K : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) K])
    have htail1 : ((2 * (p : ℝ) - 1) ^ 1 * (Cg * ((K : ℝ) + 1)⁻¹)) ^ p ≤ ((2 * (p : ℝ) - 1) ^ 1 * Cg) ^ p :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (mul_nonneg hCg_nn (by positivity)))
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hCg_nn hinv1) (by linarith)) p
    have htail2 := (htail_K K).trans htail1
    dsimp only [M]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * p)]
  refine ⟨hunif, squeeze_zero (fun _ => integral_nonneg fun _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p) htail_K ?_⟩
  have h0 : Tendsto (fun K : ℕ => ((2 * (p : ℝ) - 1) ^ 1 * (Cg * ((K : ℝ) + 1)⁻¹)) ^ p) atTop (nhds ((0 : ℝ) ^ p)) := by
    have h1 := ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul Cg).const_mul ((2 * (p : ℝ) - 1) ^ 1)
    simpa [Function.comp_def, mul_zero] using h1.pow p
  simpa [zero_pow (by omega : p ≠ 0)] using h0

/-- Continuum UV-cutoff moment convergence:
`∫ (∏_i L² dirWick (L m) K 1 (dirPullback θ a L (f i))) * exp(-L² lam dirHDActionCutoff (L m) K)
→ ∫ (∏_i phiDirSquare m hm θ a L hL (f i)) * exp(-L² lam dirHDActionUnit (L m))`. -/
theorem tendsto_dirHD_cutoff_num (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L)
    {lam : ℝ} (hlam : 0 ≤ lam) (θ : ℝ) (a : ℝ × ℝ) (n : ℕ) (f : Fin n → TestFnR2) :
    Tendsto (fun K : ℕ =>
      ∫ ω, (∏ i : Fin n, L ^ 2 * dirWick (L * m) K 1 (dirPullback θ a L (f i)) ω) *
          Real.exp (-(L ^ 2 * lam) * dirHDActionCutoff (L * m) K ω)
        ∂gffMeasure (2 * (L * m)) (by positivity))
      atTop
      (nhds (∫ ω, (∏ i : Fin n, phiDirSquare m hm θ a L hL (f i) ω) *
          Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) (mul_pos hL hm) ω)
        ∂gffMeasure (2 * (L * m)) (by positivity))) := by
  have hLm : 0 < L * m := mul_pos hL hm
  have h2Lm : 0 < 2 * (L * m) := by positivity
  let μ := gffMeasure (2 * (L * m)) h2Lm
  set α : ℝ := L ^ 2 * lam
  have hα : 0 ≤ α := mul_nonneg (sq_nonneg L) hlam
  let aK : ℕ → Fin n → GFFSample → ℝ := fun K i ω => L ^ 2 * dirWick (L * m) K 1 (dirPullback θ a L (f i)) ω
  let b : Fin n → GFFSample → ℝ := fun i ω => phiDirSquare m hm θ a L hL (f i) ω
  have haK_mem : ∀ K i (q : ℝ≥0∞), q ≠ ∞ → MemLp (aK K i) q μ := fun K i q hq =>
    (memLp_dirWick (L * m) hLm K 1 (integrableOn_dirPullback θ a L (f i)).1 q hq).const_mul (L ^ 2)
  have hb_mem : ∀ i (q : ℝ≥0∞), q ≠ ∞ → MemLp (b i) q μ := fun i q hq =>
    (memLp_phiDirUnit_all (L * m) hLm (measurable_dirPullback θ a L (f i))
      (integrableOn_dirPullback θ a L (f i)).1 (integrableOn_dirPullback θ a L (f i)).2 q hq).const_mul (L ^ 2)
  have haK_prod_mem : ∀ (s : Finset (Fin n)) (K : ℕ) (q : ℝ≥0∞), q ≠ ∞ → MemLp (fun ω => ∏ i ∈ s, aK K i ω) q μ := fun s K => by
    induction s using Finset.induction_on with
    | empty => intro q _; simpa using memLp_const (1 : ℝ)
    | insert r t hr iht =>
      intro q hq; simp_rw [Finset.prod_insert hr]; exact memLp_mul_of_all (haK_mem K r) iht q hq
  have hb_prod_mem : ∀ (s : Finset (Fin n)) (q : ℝ≥0∞), q ≠ ∞ → MemLp (fun ω => ∏ i ∈ s, b i ω) q μ := fun s => by
    induction s using Finset.induction_on with
    | empty => intro q _; simpa using memLp_const (1 : ℝ)
    | insert r t hr iht =>
      intro q hq; simp_rw [Finset.prod_insert hr]; exact memLp_mul_of_all (hb_mem r) iht q hq
  have hprod_conv : ∀ s : Finset (Fin n), ∀ p : ℕ, 1 ≤ p →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ K : ℕ, ∫ ω, (∏ i ∈ s, aK K i ω) ^ (2 * p) ∂μ ≤ M) ∧
      Tendsto (fun K : ℕ => ∫ ω, ((∏ i ∈ s, aK K i ω) - (∏ i ∈ s, b i ω)) ^ (2 * p) ∂μ) atTop (nhds 0) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro p _
      refine ⟨⟨1, zero_le_one, fun _ => by simp [μ]⟩, ?_⟩
      simp [sub_self, zero_pow (by omega : 2 * p ≠ 0)]
    | @insert j s hj ih =>
      intro p hp
      obtain ⟨⟨Ms, _, hMs⟩, hih_lim⟩ := ih (2 * p) (by omega)
      obtain ⟨⟨Mj, _, hMj⟩, hj_lim⟩ := tendsto_dirWick_one_Lp (L * m) hLm (measurable_dirPullback θ a L (f j))
        (integrableOn_dirPullback θ a L (f j)).1 (integrableOn_dirPullback θ a L (f j)).2 (p := 2 * p) (by omega)
      have hAj_2p : ∀ K, ∫ ω, (aK K j ω) ^ (2 * (2 * p)) ∂μ ≤ (L ^ 2) ^ (2 * (2 * p)) * Mj := fun K => by
        simp_rw [aK, mul_pow]; rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hMj K) (by positivity)
      have hAj_diff : Tendsto (fun K => ∫ ω, (aK K j ω - b j ω) ^ (2 * (2 * p)) ∂μ) atTop (nhds 0) := by
        have heq : ∀ K, ∫ ω, (aK K j ω - b j ω) ^ (2 * (2 * p)) ∂μ = (L ^ 2) ^ (2 * (2 * p)) *
            ∫ ω, (dirWick (L * m) K 1 (dirPullback θ a L (f j)) ω -
              phiDirUnit (L * m) hLm (measurable_dirPullback θ a L (f j))
                (integrableOn_dirPullback θ a L (f j)).1 (integrableOn_dirPullback θ a L (f j)).2 ω) ^ (2 * (2 * p)) ∂μ := fun K => by
          rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          dsimp only [aK, b, phiDirSquare]; rw [← mul_sub, mul_pow]
        simp_rw [heq]; simpa using hj_lim.const_mul ((L ^ 2) ^ (2 * (2 * p)))
      have hunif_ins : ∃ M : ℝ, 0 ≤ M ∧ ∀ K : ℕ, ∫ ω, (∏ i ∈ insert j s, aK K i ω) ^ (2 * p) ∂μ ≤ M := by
        refine ⟨Real.sqrt ((L ^ 2) ^ (2 * (2 * p)) * Mj) * Real.sqrt Ms, mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), fun K => ?_⟩
        simp_rw [Finset.prod_insert hj, mul_pow]
        have hm1 : MemLp (fun ω => (aK K j ω) ^ (2 * p)) 2 μ := memLp_pow_of_memLp_all (haK_mem K j) (2 * p) 2 (by simp)
        have hm2 : MemLp (fun ω => (∏ i ∈ s, aK K i ω) ^ (2 * p)) 2 μ := memLp_pow_of_memLp_all (haK_prod_mem s K) (2 * p) 2 (by simp)
        have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt hm1 hm2)
        have hsq1 : ∫ ω, ((aK K j ω) ^ (2 * p)) ^ 2 ∂μ = ∫ ω, (aK K j ω) ^ (2 * (2 * p)) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [← pow_mul]; ring_nf)
        have hsq2 : ∫ ω, ((∏ i ∈ s, aK K i ω) ^ (2 * p)) ^ 2 ∂μ = ∫ ω, (∏ i ∈ s, aK K i ω) ^ (2 * (2 * p)) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [← pow_mul]; ring_nf)
        rw [hsq1, hsq2] at hcs
        exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (hAj_2p K)) (Real.sqrt_le_sqrt (hMs K)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      refine ⟨hunif_ins, ?_⟩
      have hbd_ins : ∀ K : ℕ, ∫ ω, ((∏ i ∈ insert j s, aK K i ω) - (∏ i ∈ insert j s, b i ω)) ^ (2 * p) ∂μ ≤
          (2 : ℝ) ^ (2 * p) * (Real.sqrt (∫ ω, (aK K j ω - b j ω) ^ (2 * (2 * p)) ∂μ) * Real.sqrt Ms +
            Real.sqrt (∫ ω, (b j ω) ^ (2 * (2 * p)) ∂μ) *
              Real.sqrt (∫ ω, ((∏ i ∈ s, aK K i ω) - (∏ i ∈ s, b i ω)) ^ (2 * (2 * p)) ∂μ)) := fun K => by
        have hpow_add : ∀ u v : ℝ, (u + v) ^ (2 * p) ≤ (2 : ℝ) ^ (2 * p) * (u ^ (2 * p) + v ^ (2 * p)) := fun u v => by
          have hu : |u + v| ≤ 2 * max |u| |v| := by linarith [abs_add_le u v, le_max_left |u| |v|, le_max_right |u| |v|]
          rw [show (u + v) ^ (2 * p) = |u + v| ^ (2 * p) by rw [pow_mul, pow_mul, sq_abs]]
          calc |u + v| ^ (2 * p) ≤ (2 * max |u| |v|) ^ (2 * p) := pow_le_pow_left₀ (abs_nonneg _) hu (2 * p)
            _ = (2 : ℝ) ^ (2 * p) * (max |u| |v|) ^ (2 * p) := mul_pow _ _ _
            _ ≤ (2 : ℝ) ^ (2 * p) * (|u| ^ (2 * p) + |v| ^ (2 * p)) := mul_le_mul_of_nonneg_left (by
                rcases le_total |u| |v| with h | h
                · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg u) (2 * p)]
                · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg v) (2 * p)]) (by positivity)
            _ = (2 : ℝ) ^ (2 * p) * (u ^ (2 * p) + v ^ (2 * p)) := by simp_rw [pow_mul, sq_abs]
        have hm_d1 : MemLp (fun ω => (aK K j ω - b j ω) ^ (2 * p)) 2 μ :=
          memLp_pow_of_memLp_all (fun q hq => (haK_mem K j q hq).sub (hb_mem j q hq)) (2 * p) 2 (by simp)
        have hm_p1 : MemLp (fun ω => (∏ i ∈ s, aK K i ω) ^ (2 * p)) 2 μ := memLp_pow_of_memLp_all (haK_prod_mem s K) (2 * p) 2 (by simp)
        have hm_b1 : MemLp (fun ω => (b j ω) ^ (2 * p)) 2 μ := memLp_pow_of_memLp_all (hb_mem j) (2 * p) 2 (by simp)
        have hm_d2 : MemLp (fun ω => ((∏ i ∈ s, aK K i ω) - (∏ i ∈ s, b i ω)) ^ (2 * p)) 2 μ :=
          memLp_pow_of_memLp_all (fun q hq => (haK_prod_mem s K q hq).sub (hb_prod_mem s q hq)) (2 * p) 2 (by simp)
        have hi_lhs : Integrable (fun ω => ((∏ i ∈ insert j s, aK K i ω) - (∏ i ∈ insert j s, b i ω)) ^ (2 * p)) μ :=
          memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (fun q hq => by
            simp_rw [Finset.prod_insert hj]
            exact (memLp_mul_of_all (haK_mem K j) (haK_prod_mem s K) q hq).sub (memLp_mul_of_all (hb_mem j) (hb_prod_mem s) q hq)) (2 * p) 1 (by simp))
        have hi1 : Integrable (fun ω => (aK K j ω - b j ω) ^ (2 * p) * (∏ i ∈ s, aK K i ω) ^ (2 * p)) μ := hm_d1.integrable_mul hm_p1
        have hi2 : Integrable (fun ω => (b j ω) ^ (2 * p) * ((∏ i ∈ s, aK K i ω) - (∏ i ∈ s, b i ω)) ^ (2 * p)) μ := hm_b1.integrable_mul hm_d2
        have hstep1 : ∫ ω, ((∏ i ∈ insert j s, aK K i ω) - (∏ i ∈ insert j s, b i ω)) ^ (2 * p) ∂μ ≤
            (2 : ℝ) ^ (2 * p) * ((∫ ω, (aK K j ω - b j ω) ^ (2 * p) * (∏ i ∈ s, aK K i ω) ^ (2 * p) ∂μ) +
              ∫ ω, (b j ω) ^ (2 * p) * ((∏ i ∈ s, aK K i ω) - (∏ i ∈ s, b i ω)) ^ (2 * p) ∂μ) := by
          rw [← integral_add hi1 hi2, ← integral_const_mul]
          refine integral_mono hi_lhs ((hi1.add hi2).const_mul _) fun ω => ?_
          rw [Finset.prod_insert hj, Finset.prod_insert hj]
          have htele : aK K j ω * (∏ i ∈ s, aK K i ω) - b j ω * (∏ i ∈ s, b i ω) =
              (aK K j ω - b j ω) * (∏ i ∈ s, aK K i ω) + b j ω * ((∏ i ∈ s, aK K i ω) - (∏ i ∈ s, b i ω)) := by ring
          rw [htele]; simpa [mul_pow] using hpow_add ((aK K j ω - b j ω) * (∏ i ∈ s, aK K i ω))
            (b j ω * ((∏ i ∈ s, aK K i ω) - (∏ i ∈ s, b i ω)))
        have hcs1 := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt hm_d1 hm_p1)
        have hcs2 := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt hm_b1 hm_d2)
        have h4p : ∀ (F : GFFSample → ℝ), ∫ ω, (F ω ^ (2 * p)) ^ 2 ∂μ = ∫ ω, F ω ^ (2 * (2 * p)) ∂μ := fun F =>
          integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [← pow_mul]; ring_nf)
        rw [h4p, h4p] at hcs1 hcs2
        exact hstep1.trans (mul_le_mul_of_nonneg_left (add_le_add
          (hcs1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hMs K)) (Real.sqrt_nonneg _))) hcs2) (by positivity))
      refine squeeze_zero (fun _ => integral_nonneg fun _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p) hbd_ins ?_
      simpa using (((hAj_diff.sqrt).mul_const (Real.sqrt Ms)).add ((hih_lim.sqrt).const_mul _)).const_mul ((2 : ℝ) ^ (2 * p))
  have hone : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) unitSquare volume :=
    integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have hsq1 : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ) ^ 2) unitSquare volume :=
    integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have hδ := dirWickShiftUnit_integrableOn_sq hLm
  have hV_L2 : Tendsto (fun K : ℕ => ∫ ω, (dirHDActionCutoff (L * m) K ω - dirHDActionUnit (L * m) hLm ω) ^ 2 ∂μ) atTop (nhds 0) := by
    have hL2_of_Lp : ∀ (d : ℕ) (hd : 1 ≤ d) {g : ℝ × ℝ → ℝ} (hgm : Measurable g) (hgi : IntegrableOn g unitSquare volume)
        (hgs : IntegrableOn (fun x => (g x) ^ 2) unitSquare volume),
        Tendsto (fun K : ℕ => ∫ ω, (dirWick (L * m) K d g ω - dirWickLimitRep (L * m) hLm hd hgm hgi hgs ω) ^ 2 ∂μ) atTop (nhds 0) := by
      intro d hd g hgm hgi hgs
      have hlp := tendsto_dirWickLp (L * m) hLm hd hgm hgi hgs
      rw [tendsto_iff_norm_sub_tendsto_zero] at hlp
      have hsq := hlp.pow 2; simp only [zero_pow two_ne_zero] at hsq
      refine hsq.congr fun K => ?_
      have hdiff_ae : ⇑(dirWickLp (L * m) hLm K d hgi - dirWickLimit (L * m) hLm hd hgm hgi hgs) =ᵐ[μ]
          fun ω => dirWick (L * m) K d g ω - dirWickLimitRep (L * m) hLm hd hgm hgi hgs ω := by
        filter_upwards [Lp.coeFn_sub (dirWickLp (L * m) hLm K d hgi) (dirWickLimit (L * m) hLm hd hgm hgi hgs),
          MemLp.coeFn_toLp (memLp_dirWick (L * m) hLm K d hgi 2 (by simp)),
          dirWickLimitRep_ae_eq (L * m) hLm hd hgm hgi hgs] with ω h1 h2 h3
        rw [h1, Pi.sub_apply, ← h3]; congr 1
      have hmem_d : MemLp (fun ω => dirWick (L * m) K d g ω - dirWickLimitRep (L * m) hLm hd hgm hgi hgs ω) 2 μ :=
        (Lp.memLp (dirWickLp (L * m) hLm K d hgi - dirWickLimit (L * m) hLm hd hgm hgi hgs)).ae_eq hdiff_ae
      rw [Lp.norm_def, eLpNorm_congr_ae hdiff_ae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2r, one_div, ← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
      norm_num
      have heq_l : ∫⁻ ω, ‖dirWick (L * m) K d g ω - dirWickLimitRep (L * m) hLm hd hgm hgi hgs ω‖ₑ ^ (2 : ℕ) ∂μ =
          ENNReal.ofReal (∫ ω, (dirWick (L * m) K d g ω - dirWickLimitRep (L * m) hLm hd hgm hgi hgs ω) ^ 2 ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hmem_d.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)]
        exact lintegral_congr fun ω => by rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      exact (congrArg ENNReal.toReal heq_l).trans (ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _))
    have h4 := hL2_of_Lp 4 (by omega) measurable_const hone hsq1
    have h2 := hL2_of_Lp 2 (by omega) hδ.1 hδ.2.1 hδ.2.2
    have hbd : ∀ K, ∫ ω, (dirHDActionCutoff (L * m) K ω - dirHDActionUnit (L * m) hLm ω) ^ 2 ∂μ ≤
        2 * (∫ ω, (dirWick (L * m) K 4 (fun _ => 1) ω -
              dirWickLimitRep (L * m) hLm (by omega : 1 ≤ 4) measurable_const hone hsq1 ω) ^ 2 ∂μ) +
        72 * (∫ ω, (dirWick (L * m) K 2 (dirWickShiftUnit (L * m)) ω -
              dirWickLimitRep (L * m) hLm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2 ω) ^ 2 ∂μ) := fun K => by
      have hm4 : MemLp (fun ω => dirWick (L * m) K 4 (fun _ => 1) ω -
          dirWickLimitRep (L * m) hLm (by omega : 1 ≤ 4) measurable_const hone hsq1 ω) 2 μ :=
        (memLp_dirWick (L * m) hLm K 4 hone 2 (by simp)).sub
          ((Lp.memLp _).ae_eq (dirWickLimitRep_ae_eq (L * m) hLm (by omega : 1 ≤ 4) measurable_const hone hsq1).symm)
      have hm2 : MemLp (fun ω => dirWick (L * m) K 2 (dirWickShiftUnit (L * m)) ω -
          dirWickLimitRep (L * m) hLm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2 ω) 2 μ :=
        (memLp_dirWick (L * m) hLm K 2 hδ.2.1 2 (by simp)).sub
          ((Lp.memLp _).ae_eq (dirWickLimitRep_ae_eq (L * m) hLm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2).symm)
      have hdiff_eq : ∀ ω, dirHDActionCutoff (L * m) K ω - dirHDActionUnit (L * m) hLm ω =
          (dirWick (L * m) K 4 (fun _ => 1) ω -
            dirWickLimitRep (L * m) hLm (by omega : 1 ≤ 4) measurable_const hone hsq1 ω) -
          6 * (dirWick (L * m) K 2 (dirWickShiftUnit (L * m)) ω -
            dirWickLimitRep (L * m) hLm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2 ω) := fun ω => by
        unfold dirHDActionCutoff dirHDActionUnit; ring
      simp_rw [hdiff_eq]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hm4.integrable_sq.const_mul 2) (hm2.integrable_sq.const_mul 72)]
      refine integral_mono ((hm4.sub (hm2.const_mul 6)).integrable_sq)
        ((hm4.integrable_sq.const_mul 2).add (hm2.integrable_sq.const_mul 72)) fun ω => ?_
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg ((dirWick (L * m) K 4 (fun _ => 1) ω -
          dirWickLimitRep (L * m) hLm (by omega : 1 ≤ 4) measurable_const hone hsq1 ω) +
        6 * (dirWick (L * m) K 2 (dirWickShiftUnit (L * m)) ω -
          dirWickLimitRep (L * m) hLm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2 ω))]
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hbd ?_
    simpa using (h4.const_mul 2).add (h2.const_mul 72)
  let XK : ℕ → GFFSample → ℝ := fun K ω => ∏ i : Fin n, aK K i ω
  let X : GFFSample → ℝ := fun ω => ∏ i : Fin n, b i ω
  let EK : ℕ → GFFSample → ℝ := fun K ω => Real.exp (-α * dirHDActionCutoff (L * m) K ω)
  let E : GFFSample → ℝ := fun ω => Real.exp (-α * dirHDActionUnit (L * m) hLm ω)
  have hXK_mem : ∀ K (q : ℝ≥0∞), q ≠ ∞ → MemLp (XK K) q μ := fun K => by
    suffices ∀ s : Finset (Fin n), ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun ω => ∏ i ∈ s, aK K i ω) q μ from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => intro q _; simpa using memLp_const (1 : ℝ)
    | insert j s hj ih => intro q hq; simp_rw [Finset.prod_insert hj]; exact memLp_mul_of_all (haK_mem K j) ih q hq
  have hX_mem : ∀ (q : ℝ≥0∞), q ≠ ∞ → MemLp X q μ := by
    suffices ∀ s : Finset (Fin n), ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun ω => ∏ i ∈ s, b i ω) q μ from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => intro q _; simpa using memLp_const (1 : ℝ)
    | insert j s hj ih => intro q hq; simp_rw [Finset.prod_insert hj]; exact memLp_mul_of_all (hb_mem j) ih q hq
  have hEK_mem : ∀ K (c : ℕ), 1 ≤ c → MemLp (fun ω => (EK K ω) ^ c) 2 μ := fun K c _ => by
    have hm : Measurable (fun ω => (EK K ω) ^ c) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionCutoff (L * m) hLm K))).pow_const c
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
    exact (integrable_exp_neg_dirHDActionCutoff_uniform (L * m) hLm K (by positivity : 0 ≤ (2 * c : ℝ) * α)).1.congr
      (Eventually.of_forall fun ω => by dsimp only [EK]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have hE_mem : ∀ (c : ℕ), 1 ≤ c → MemLp (fun ω => (E ω) ^ c) 2 μ := fun c _ => by
    have hm : Measurable (fun ω => (E ω) ^ c) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionUnit (L * m) hLm))).pow_const c
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
    exact (integrable_exp_neg_dirHDActionUnit (L * m) hLm (by positivity : 0 ≤ (2 * c : ℝ) * α)).1.congr
      (Eventually.of_forall fun ω => by dsimp only [E]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have hEK2_le : ∀ K, ∫ ω, (EK K ω) ^ 2 ∂μ ≤ dirHDExpBound (L * m) (2 * α) := fun K =>
    (integrable_exp_neg_dirHDActionCutoff_uniform (L * m) hLm K (by positivity : 0 ≤ 2 * α)).2.trans_eq'
      (integral_congr_ae (Eventually.of_forall fun ω => by dsimp only [EK]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring))
  have hEK4_le : ∀ K, ∫ ω, (EK K ω) ^ 4 ∂μ ≤ dirHDExpBound (L * m) (4 * α) := fun K =>
    (integrable_exp_neg_dirHDActionCutoff_uniform (L * m) hLm K (by positivity : 0 ≤ 4 * α)).2.trans_eq'
      (integral_congr_ae (Eventually.of_forall fun ω => by dsimp only [EK]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring))
  have hE4_le : ∫ ω, (E ω) ^ 4 ∂μ ≤ dirHDExpBound (L * m) (4 * α) :=
    (integrable_exp_neg_dirHDActionUnit (L * m) hLm (by positivity : 0 ≤ 4 * α)).2.trans_eq'
      (integral_congr_ae (Eventually.of_forall fun ω => by dsimp only [E]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring))
  have hX_lim := (hprod_conv Finset.univ 1 le_rfl).2
  have hdiff_le : ∀ K, |∫ ω, XK K ω * EK K ω ∂μ - ∫ ω, X ω * E ω ∂μ| ≤
      Real.sqrt (∫ ω, (XK K ω - X ω) ^ 2 ∂μ) * Real.sqrt (dirHDExpBound (L * m) (2 * α)) +
      α * (Real.sqrt (Real.sqrt (∫ ω, (X ω) ^ 4 ∂μ) * Real.sqrt (16 * dirHDExpBound (L * m) (4 * α))) *
        Real.sqrt (∫ ω, (dirHDActionCutoff (L * m) K ω - dirHDActionUnit (L * m) hLm ω) ^ 2 ∂μ)) := fun K => by
    have h1 : Integrable (fun ω => XK K ω * EK K ω) μ := (hXK_mem K 2 (by simp)).integrable_mul (by simpa using hEK_mem K 1 le_rfl)
    have h2 : Integrable (fun ω => X ω * E ω) μ := (hX_mem 2 (by simp)).integrable_mul (by simpa using hE_mem 1 le_rfl)
    have h12 : Integrable (fun ω => X ω * EK K ω) μ := (hX_mem 2 (by simp)).integrable_mul (by simpa using hEK_mem K 1 le_rfl)
    rw [← integral_sub h1 h2]
    have hsplit : (fun ω => XK K ω * EK K ω - X ω * E ω) =
        fun ω => (XK K ω - X ω) * EK K ω + X ω * (EK K ω - E ω) := funext fun _ => by ring
    have ha1 : Integrable (fun ω => (XK K ω - X ω) * EK K ω) μ := (h1.sub h12).congr (Eventually.of_forall fun _ => by dsimp; ring)
    have ha2 : Integrable (fun ω => X ω * (EK K ω - E ω)) μ := (h12.sub h2).congr (Eventually.of_forall fun _ => by dsimp; ring)
    rw [hsplit, integral_add ha1 ha2]
    have hT1 : |∫ ω, (XK K ω - X ω) * EK K ω ∂μ| ≤
        Real.sqrt (∫ ω, (XK K ω - X ω) ^ 2 ∂μ) * Real.sqrt (dirHDExpBound (L * m) (2 * α)) :=
      (abs_integral_mul_le_sqrt_mul_sqrt ((hXK_mem K 2 (by simp)).sub (hX_mem 2 (by simp))) (by simpa using hEK_mem K 1 le_rfl)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hEK2_le K)) (Real.sqrt_nonneg _))
    have hmX2 : MemLp (fun ω => (X ω) ^ 2) 2 μ := memLp_pow_of_memLp_all hX_mem 2 2 (by simp)
    have hmE2 : MemLp (fun ω => (EK K ω + E ω) ^ 2) 2 μ := by
      have hmE_sum : Measurable (fun ω => (EK K ω + E ω) ^ 2) :=
        ((Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionCutoff (L * m) hLm K))).add
          (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionUnit (L * m) hLm)))).pow_const 2
      refine (memLp_two_iff_integrable_sq hmE_sum.aestronglyMeasurable).mpr ?_
      refine ((((hEK_mem K 2 (by omega)).integrable_sq).add ((hE_mem 2 (by omega)).integrable_sq)).const_mul 8).mono'
        (hmE_sum.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          change ((EK K ω + E ω) ^ 2) ^ 2 ≤ 8 * (((EK K ω) ^ 2) ^ 2 + ((E ω) ^ 2) ^ 2)
          have hsq : (EK K ω + E ω) ^ 2 ≤ 2 * ((EK K ω) ^ 2 + (E ω) ^ 2) := by nlinarith [sq_nonneg (EK K ω - E ω)]
          have h4 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
          nlinarith [sq_nonneg ((EK K ω) ^ 2 - (E ω) ^ 2)])
    have hXE_mem : MemLp (fun ω => |X ω| * (EK K ω + E ω)) 2 μ := by
      have hmXE : AEStronglyMeasurable (fun ω => |X ω| * (EK K ω + E ω)) μ :=
        (hX_mem 2 (by simp)).1.norm.mul
          ((Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionCutoff (L * m) hLm K))).add
            (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionUnit (L * m) hLm)))).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq hmXE).mpr ?_
      exact (hmX2.integrable_mul hmE2).congr (Eventually.of_forall fun ω => by
        change (X ω) ^ 2 * (EK K ω + E ω) ^ 2 = (|X ω| * (EK K ω + E ω)) ^ 2; rw [mul_pow, sq_abs])
    have hV_mem : MemLp (fun ω => |dirHDActionCutoff (L * m) K ω - dirHDActionUnit (L * m) hLm ω|) 2 μ := by
      have hm4 : MemLp (fun ω => dirWick (L * m) K 4 (fun _ => 1) ω -
          dirWickLimitRep (L * m) hLm (by omega : 1 ≤ 4) measurable_const hone hsq1 ω) 2 μ :=
        (memLp_dirWick (L * m) hLm K 4 hone 2 (by simp)).sub
          ((Lp.memLp _).ae_eq (dirWickLimitRep_ae_eq (L * m) hLm (by omega : 1 ≤ 4) measurable_const hone hsq1).symm)
      have hm2 : MemLp (fun ω => dirWick (L * m) K 2 (dirWickShiftUnit (L * m)) ω -
          dirWickLimitRep (L * m) hLm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2 ω) 2 μ :=
        (memLp_dirWick (L * m) hLm K 2 hδ.2.1 2 (by simp)).sub
          ((Lp.memLp _).ae_eq (dirWickLimitRep_ae_eq (L * m) hLm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2).symm)
      exact ((hm4.sub (hm2.const_mul 6)).norm).ae_eq (Eventually.of_forall fun ω => by
        change ‖(dirWick (L * m) K 4 (fun _ => 1) ω -
            dirWickLimitRep (L * m) hLm (by omega : 1 ≤ 4) measurable_const hone hsq1 ω) -
          6 * (dirWick (L * m) K 2 (dirWickShiftUnit (L * m)) ω -
            dirWickLimitRep (L * m) hLm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2 ω)‖ =
          |dirHDActionCutoff (L * m) K ω - dirHDActionUnit (L * m) hLm ω|
        rw [Real.norm_eq_abs]; unfold dirHDActionCutoff dirHDActionUnit; congr 1; ring)
    have hT2_1 : |∫ ω, X ω * (EK K ω - E ω) ∂μ| ≤
        α * ∫ ω, (|X ω| * (EK K ω + E ω)) * |dirHDActionCutoff (L * m) K ω - dirHDActionUnit (L * m) hLm ω| ∂μ := by
      rw [← integral_const_mul]
      refine (abs_integral_le_integral_abs).trans (integral_mono ((h12.sub h2 |>.congr (Eventually.of_forall fun _ => by dsimp; ring)).abs)
        ((hXE_mem.integrable_mul hV_mem).const_mul α) fun ω => ?_)
      rw [abs_mul]
      have hexp := abs_exp_neg_sub_exp_neg_le hα (dirHDActionCutoff (L * m) K ω) (dirHDActionUnit (L * m) hLm ω)
      have := mul_le_mul_of_nonneg_left hexp (abs_nonneg (X ω)); linarith
    have hT2_2 := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt hXE_mem hV_mem)
    have hXE_sq : ∫ ω, (|X ω| * (EK K ω + E ω)) ^ 2 ∂μ ≤
        Real.sqrt (∫ ω, (X ω) ^ 4 ∂μ) * Real.sqrt (16 * dirHDExpBound (L * m) (4 * α)) := by
      rw [show (fun ω => (|X ω| * (EK K ω + E ω)) ^ 2) = fun ω => (X ω) ^ 2 * (EK K ω + E ω) ^ 2 from funext fun _ => by rw [mul_pow, sq_abs]]
      have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt hmX2 hmE2)
      have hx4 : ∫ ω, ((X ω) ^ 2) ^ 2 ∂μ = ∫ ω, (X ω) ^ 4 ∂μ := integral_congr_ae (Eventually.of_forall fun _ => by ring)
      have he4 : ∫ ω, ((EK K ω + E ω) ^ 2) ^ 2 ∂μ ≤ 16 * dirHDExpBound (L * m) (4 * α) := by
        have hle := integral_mono hmE2.integrable_sq ((((hEK_mem K 2 (by omega)).integrable_sq).add ((hE_mem 2 (by omega)).integrable_sq)).const_mul 8) fun ω => by
          change ((EK K ω + E ω) ^ 2) ^ 2 ≤ 8 * (((EK K ω) ^ 2) ^ 2 + ((E ω) ^ 2) ^ 2)
          have hsq : (EK K ω + E ω) ^ 2 ≤ 2 * ((EK K ω) ^ 2 + (E ω) ^ 2) := by nlinarith [sq_nonneg (EK K ω - E ω)]
          have h4 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
          nlinarith [sq_nonneg ((EK K ω) ^ 2 - (E ω) ^ 2)]
        rw [integral_const_mul] at hle
        have hadd_i : ∫ a, ((fun x => (EK K x ^ 2) ^ 2) + fun x => (E x ^ 2) ^ 2) a ∂μ =
            (∫ ω, ((EK K ω) ^ 2) ^ 2 ∂μ) + ∫ ω, ((E ω) ^ 2) ^ 2 ∂μ :=
          integral_add (hEK_mem K 2 (by omega)).integrable_sq (hE_mem 2 (by omega)).integrable_sq
        rw [hadd_i] at hle
        have h4k : ∫ ω, ((EK K ω) ^ 2) ^ 2 ∂μ = ∫ ω, (EK K ω) ^ 4 ∂μ := integral_congr_ae (Eventually.of_forall fun _ => by ring)
        have h4e : ∫ ω, ((E ω) ^ 2) ^ 2 ∂μ = ∫ ω, (E ω) ^ 4 ∂μ := integral_congr_ae (Eventually.of_forall fun _ => by ring)
        rw [h4k, h4e] at hle; linarith [hEK4_le K, hE4_le]
      rw [hx4] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he4) (Real.sqrt_nonneg _))
    have hV_sq : ∫ ω, |dirHDActionCutoff (L * m) K ω - dirHDActionUnit (L * m) hLm ω| ^ 2 ∂μ =
        ∫ ω, (dirHDActionCutoff (L * m) K ω - dirHDActionUnit (L * m) hLm ω) ^ 2 ∂μ :=
      integral_congr_ae (Eventually.of_forall fun _ => sq_abs _)
    rw [hV_sq] at hT2_2
    have hT2 : |∫ ω, X ω * (EK K ω - E ω) ∂μ| ≤
        α * (Real.sqrt (Real.sqrt (∫ ω, (X ω) ^ 4 ∂μ) * Real.sqrt (16 * dirHDExpBound (L * m) (4 * α))) *
          Real.sqrt (∫ ω, (dirHDActionCutoff (L * m) K ω - dirHDActionUnit (L * m) hLm ω) ^ 2 ∂μ)) :=
      hT2_1.trans (mul_le_mul_of_nonneg_left (hT2_2.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hXE_sq)
        (Real.sqrt_nonneg _))) hα)
    exact (abs_add_le _ _).trans (add_le_add hT1 hT2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun K => by simpa [Real.norm_eq_abs, XK, X, EK, E, α] using hdiff_le K) ?_
  simpa [XK, X] using (((hX_lim.congr fun K => by congr 1).sqrt).mul_const _).add
    (((hV_L2.sqrt).const_mul _).const_mul α)

end

end SymmetryPhysics.QFT2D.Phi42D
