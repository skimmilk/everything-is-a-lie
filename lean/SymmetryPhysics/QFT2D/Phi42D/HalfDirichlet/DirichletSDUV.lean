/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletIBPCutoff
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.QuadWickUV

/-!
# Continuum UV `L^{2q}` Convergence for Half-Dirichlet Wick Powers and Boltzmann Weights

Proves the `L^{2q}` UV convergence theorems needed to pass `dirHD_cutoff_stein_summed`
(`DirichletIBPCutoff`) to the continuum UV limit `K → ∞`:

1. **Uniform `L²` bound (`integral_dirWick_sq_le`):**
   `E[(dirWick m K d f)²] ≤ 4^d wickConvConst (2 m) d ∫ f²` for `d ≥ 1` and `f ∈ L²([0, 1]²)`.
2. **General `L^{2q}` Wick convergence (`tendsto_dirWick_pow2q`, `tendsto_dirWick_one_pow_pow2q`):**
   hypercontractivity + Fatou yield `L^{2q}` convergence for all `d ≥ 1`, `q ≥ 1`, `f ∈ L²([0, 1]²)`,
   and for all powers `(dirWick m K 1 f)^r → (phiDirUnit m hm f)^r`.
3. **Half-Dirichlet Boltzmann-weight `L^{2q}` convergence (`tendsto_dirHDActionCutoff_exp_pow2q`):**
   `∫ (exp(-α V_{D, K}^{HD}) - exp(-α V_D^{HD}))^(2 q) → 0` for all `α ≥ 0`, `q ≥ 1`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Measurability, Uniform `L²` Bound, and `L^{2q}` Convergence of `dirWick` -/

theorem measurable_dirWick_posBox2D (m : ℝ) (K d : ℕ) {f : ℝ × ℝ → ℝ}
    (hf_int : IntegrableOn f unitSquare volume) :
    Measurable (dirWick m K d f) := by
  obtain ⟨I, c, _, he⟩ := isModePoly_dirWick m K d hf_int
  rw [show dirWick m K d f = fun ω => ∑ α ∈ I, c α * ∏ k : posBox2D K, (ω k.1) ^ (α k) from funext he]
  exact Finset.measurable_sum I fun β _ =>
    measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const (β k))

private lemma wickPoly_zero_zero {d : ℕ} (hd : 1 ≤ d) : wickPoly d 0 0 = 0 := by
  match d with
  | 0 => omega
  | 1 => simp [wickPoly]
  | n + 2 => simp [wickPoly]

private lemma dirWick_zero_cutoff (m : ℝ) {d : ℕ} (hd : 1 ≤ d) (f : ℝ × ℝ → ℝ) (ω : GFFSample) :
    dirWick m 0 d f ω = 0 := by
  have hbox0 : posBox2D 0 = ∅ := by ext ⟨a, b⟩; simp [posBox2D]
  unfold dirWick
  have h0 : ∀ x, wickPoly d (dirVar m 0 x) (phiDir 0 ω x) * f x = 0 := fun x => by
    have hv : dirVar m 0 x = 0 := by unfold dirVar dirCov; rw [hbox0]; simp
    have hp : phiDir 0 ω x = 0 := by unfold phiDir linMode; rw [hbox0]; simp
    rw [hv, hp, wickPoly_zero_zero hd, zero_mul]
  simp [h0]

/-- Uniform `L²` bound on `dirWick m K d f` in terms of `∫ f²` for every `d ≥ 1` and `f ∈ L²([0, 1]²)`. -/
theorem integral_dirWick_sq_le (m : ℝ) (hm : 0 < m) (K : ℕ) {d : ℕ} (hd : 1 ≤ d)
    {f : ℝ × ℝ → ℝ} (hf_m : Measurable f) (hf_int : IntegrableOn f unitSquare volume)
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) unitSquare volume) :
    ∫ ω, (dirWick m K d f ω) ^ 2 ∂gffMeasure (2 * m) (by positivity) ≤
      (4 : ℝ) ^ d * wickConvConst (2 * m) d * ∫ x in unitSquare, (f x) ^ 2 := by
  have h := integral_dirWick_sub_sq_le m hm (Nat.zero_le K) hd hf_m hf_int hf_sq
  simpa [dirWick_zero_cutoff m hd] using h

/-- Hypercontractivity `L^{2q}` tail bound between `dirWick m K n f` and its continuum `L²` limit. -/
theorem gff_hypercontractivity_dirWick_sub_limit (m : ℝ) (hm : 0 < m) (K : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (q : ℕ) (hq : 1 ≤ q)
    {f : ℝ × ℝ → ℝ} (hf_m : Measurable f) (hf_int : IntegrableOn f unitSquare volume)
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) unitSquare volume)
    {W₀ : GFFSample → ℝ} (hW₀_m : Measurable W₀)
    (hW₀_ae : W₀ =ᵐ[gffMeasure (2 * m) (by positivity)]
      (dirWickLimit m hm hn hf_m hf_int hf_sq : GFFSample → ℝ)) :
    Integrable (fun ω => (W₀ ω - dirWick m K n f ω) ^ (2 * q)) (gffMeasure (2 * m) (by positivity)) ∧
    ∫ ω, (W₀ ω - dirWick m K n f ω) ^ (2 * q) ∂gffMeasure (2 * m) (by positivity) ≤
      ((2 * (q : ℝ) - 1) ^ n * ((4 : ℝ) ^ n * wickConvConst (2 * m) n *
        (∫ x in unitSquare, (f x) ^ 2) * ((K : ℝ) + 1)⁻¹)) ^ q := by
  have h2m : 0 < 2 * m := by positivity
  let μ := gffMeasure (2 * m) h2m
  set B : ℝ := ((2 * (q : ℝ) - 1) ^ n * ((4 : ℝ) ^ n * wickConvConst (2 * m) n *
      (∫ x in unitSquare, (f x) ^ 2) * ((K : ℝ) + 1)⁻¹)) ^ q
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hB_nn : 0 ≤ B := pow_nonneg (mul_nonneg (pow_nonneg (by linarith) n)
    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (wickConvConst_nonneg (2 * m) h2m n))
      (integral_nonneg fun _ => sq_nonneg _)) (by positivity))) q
  obtain ⟨ns, hns_m, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2)
    (tendsto_dirWickLp m hm hn hf_m hf_int hf_sq)).exists_seq_tendsto_ae
  have hcoe : ∀ r, (dirWickLp m hm (ns r) n hf_int : GFFSample → ℝ) =ᵐ[μ] dirWick m (ns r) n f := fun r =>
    MemLp.coeFn_toLp (memLp_dirWick m hm (ns r) n hf_int 2 (by simp))
  have hae_lim : ∀ᵐ ω ∂μ, Tendsto (fun r => (dirWick m (ns r) n f ω - dirWick m K n f ω) ^ (2 * q))
      atTop (𝓝 ((W₀ ω - dirWick m K n f ω) ^ (2 * q))) := by
    filter_upwards [hns_ae, hW₀_ae, ae_all_iff.mpr hcoe] with ω hlim hW0 hc
    have h1 : Tendsto (fun r => dirWick m (ns r) n f ω) atTop (𝓝 (W₀ ω)) := by
      rw [hW0]; exact hlim.congr fun r => hc r
    exact (h1.sub tendsto_const_nhds).pow (2 * q)
  have hlint_le : ∫⁻ ω, ENNReal.ofReal ((W₀ ω - dirWick m K n f ω) ^ (2 * q)) ∂μ ≤ ENNReal.ofReal B := by
    have hlim_e : (fun ω => ENNReal.ofReal ((W₀ ω - dirWick m K n f ω) ^ (2 * q))) =ᵐ[μ]
        fun ω => liminf (fun r => ENNReal.ofReal ((dirWick m (ns r) n f ω - dirWick m K n f ω) ^ (2 * q))) atTop :=
      hae_lim.mono fun ω hω =>
        ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω).liminf_eq).symm
    rw [lintegral_congr_ae hlim_e]
    refine (lintegral_liminf_le' fun r => (ENNReal.measurable_ofReal.comp
      (((measurable_dirWick_posBox2D m (ns r) n hf_int).sub
        (measurable_dirWick_posBox2D m K n hf_int)).pow_const (2 * q))).aemeasurable).trans ?_
    refine liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_)
    filter_upwards [hns_m.tendsto_atTop.eventually (eventually_ge_atTop K)] with r hr
    have hpoly : IsModePoly (posBox2D (ns r)) n (fun ω => dirWick m (ns r) n f ω - dirWick m K n f ω) := by
      simpa [sub_eq_add_neg] using isModePoly_linear_comb 1 (-1) (isModePoly_dirWick m (ns r) n hf_int)
        (isModePoly_mono_set (posBox2D_mono hr) (isModePoly_dirWick m K n hf_int))
    have hhc := gff_hypercontractivity_modePoly (2 * m) h2m (posBox2D (ns r)) n q hq hpoly
    have hL2 := integral_dirWick_sub_sq_le m hm hr hn hf_m hf_int hf_sq
    have hdiff_int : Integrable (fun ω => (dirWick m (ns r) n f ω - dirWick m K n f ω) ^ (2 * q)) μ :=
      memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (fun s hs =>
        (memLp_dirWick m hm (ns r) n hf_int s hs).sub (memLp_dirWick m hm K n hf_int s hs)) (2 * q) 1 (by simp))
    change ∫⁻ ω, ENNReal.ofReal ((dirWick m (ns r) n f ω - dirWick m K n f ω) ^ (2 * q)) ∂μ ≤ ENNReal.ofReal B
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int (Eventually.of_forall fun ω => by dsimp only; rw [pow_mul]; positivity)]
    refine ENNReal.ofReal_le_ofReal (hhc.trans (pow_le_pow_left₀
      (mul_nonneg (pow_nonneg (by linarith) n) (integral_nonneg fun _ => sq_nonneg _))
      (mul_le_mul_of_nonneg_left hL2 (pow_nonneg (by linarith) n)) q))
  have hint : Integrable (fun ω => (W₀ ω - dirWick m K n f ω) ^ (2 * q)) μ := by
    refine ⟨((hW₀_m.sub (measurable_dirWick_posBox2D m K n hf_int)).pow_const (2 * q)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (∫⁻ ω, ‖(W₀ ω - dirWick m K n f ω) ^ (2 * q)‖ₑ ∂μ) =
        ∫⁻ ω, ENNReal.ofReal ((W₀ ω - dirWick m K n f ω) ^ (2 * q)) ∂μ from
      lintegral_congr fun _ => Real.enorm_eq_ofReal (by rw [pow_mul]; positivity)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => by dsimp only; rw [pow_mul]; positivity)] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hlint_le

/-- General `L^{2q}` UV convergence and integrability of continuum smeared Dirichlet Wick powers (`n ≥ 1`, `q ≥ 1`). -/
theorem tendsto_dirWick_pow2q (m : ℝ) (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) (q : ℕ) (hq : 1 ≤ q)
    {f : ℝ × ℝ → ℝ} (hf_m : Measurable f) (hf_int : IntegrableOn f unitSquare volume)
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) unitSquare volume)
    {W₀ : GFFSample → ℝ} (hW₀_m : Measurable W₀)
    (hW₀_ae : W₀ =ᵐ[gffMeasure (2 * m) (by positivity)]
      (dirWickLimit m hm hn hf_m hf_int hf_sq : GFFSample → ℝ)) :
    Integrable (fun ω => (W₀ ω) ^ (2 * q)) (gffMeasure (2 * m) (by positivity)) ∧
    Tendsto (fun K => ∫ ω, (dirWick m K n f ω - W₀ ω) ^ (2 * q) ∂gffMeasure (2 * m) (by positivity))
      atTop (nhds 0) := by
  have h2m : 0 < 2 * m := by positivity
  have hhc := fun K => gff_hypercontractivity_dirWick_sub_limit m hm K hn q hq hf_m hf_int hf_sq hW₀_m hW₀_ae
  have hL_int : Integrable (fun ω => (W₀ ω) ^ (2 * q)) (gffMeasure (2 * m) h2m) := by
    simpa [dirWick_zero_cutoff m hn] using (hhc 0).1
  refine ⟨hL_int, ?_⟩
  have hev : ∀ K, (fun ω => (dirWick m K n f ω - W₀ ω) ^ (2 * q)) =
      fun ω => (W₀ ω - dirWick m K n f ω) ^ (2 * q) := fun K => funext fun ω => by
    rw [pow_mul, pow_mul, show (dirWick m K n f ω - W₀ ω) ^ 2 = (W₀ ω - dirWick m K n f ω) ^ 2 by ring]
  simp_rw [hev]
  refine squeeze_zero (fun _ => integral_nonneg fun _ => by rw [pow_mul]; positivity) (fun K => (hhc K).2) ?_
  have hinv : Tendsto (fun K : ℕ => ((K : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hinner := ((hinv.const_mul ((4 : ℝ) ^ n * wickConvConst (2 * m) n * ∫ x in unitSquare, (f x) ^ 2)).const_mul
    ((2 * (q : ℝ) - 1) ^ n)).pow q
  have h0 : (((2 * (q : ℝ) - 1) ^ n * ((4 : ℝ) ^ n * wickConvConst (2 * m) n * (∫ x in unitSquare, (f x) ^ 2) * 0)) ^ q) = 0 := by
    simp [zero_pow (by omega : q ≠ 0)]
  rw [h0] at hinner; exact hinner.congr fun K => by ring

/-- `L^{2q}` UV convergence of all integer powers `(dirWick m K 1 f)^r → (phiDirUnit m hm f)^r`. -/
theorem tendsto_dirWick_one_pow_pow2q (m : ℝ) (hm : 0 < m)
    {f : ℝ × ℝ → ℝ} (hf_m : Measurable f) (hf_int : IntegrableOn f unitSquare volume)
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) unitSquare volume) :
    ∀ (r q : ℕ), 1 ≤ q →
      Integrable (fun ω => ((phiDirUnit m hm hf_m hf_int hf_sq ω) ^ r) ^ (2 * q)) (gffMeasure (2 * m) (by positivity)) ∧
      Tendsto (fun K => ∫ ω, ((dirWick m K 1 f ω) ^ r - (phiDirUnit m hm hf_m hf_int hf_sq ω) ^ r) ^ (2 * q)
        ∂gffMeasure (2 * m) (by positivity)) atTop (nhds 0) := by
  have h2m : 0 < 2 * m := by positivity
  let μ := gffMeasure (2 * m) h2m
  let φ := phiDirUnit m hm hf_m hf_int hf_sq
  have hφ_m : Measurable φ := measurable_dirWickLimitRep m hm (by omega : 1 ≤ 1) hf_m hf_int hf_sq
  intro r
  induction r with
  | zero =>
    intro q hq
    refine ⟨by simp, ?_⟩
    simp [zero_pow (by omega : 2 * q ≠ 0)]
  | succ r ih =>
    intro q hq
    have h1 := tendsto_dirWick_pow2q m hm (by omega : 1 ≤ 1) (2 * q) (by omega) hf_m hf_int hf_sq hφ_m
      (dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 1) hf_m hf_int hf_sq)
    have hr := ih (2 * q) (by omega)
    have hA4q : ∀ K, Integrable (fun ω => ((dirWick m K 1 f ω) ^ r) ^ (4 * q)) μ := fun K =>
      memLp_one_iff_integrable.mp ((memLp_pow_of_memLp_all (memLp_dirWick m hm K 1 hf_int) (r * (4 * q)) 1 (by simp)).ae_eq
        (Eventually.of_forall fun ω => by dsimp only; rw [pow_mul]))
    have hB4q : ∀ K, Integrable (fun ω => (dirWick m K 1 f ω) ^ (4 * q)) μ := fun K =>
      memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_dirWick m hm K 1 hf_int) (4 * q) 1 (by simp))
    have hmul := tendsto_L2q_mul_of_L4q (μ := μ) q
      (fun K => (measurable_dirWick_posBox2D m K 1 hf_int).pow_const r) (hφ_m.pow_const r)
      (fun K => measurable_dirWick_posBox2D m K 1 hf_int) hφ_m
      hA4q (by simpa [show 2 * (2 * q) = 4 * q by omega] using hr.1)
      hB4q (by simpa [show 2 * (2 * q) = 4 * q by omega] using h1.1)
      (by simpa [show 2 * (2 * q) = 4 * q by omega] using hr.2)
      (by simpa [show 2 * (2 * q) = 4 * q by omega] using h1.2)
    have hint_succ : Integrable (fun ω => (φ ω ^ (r + 1)) ^ (2 * q)) μ := by
      have hprod := integrable_mul_of_sq' ((hφ_m.pow_const r).pow_const (2 * q)) (hφ_m.pow_const (2 * q))
        (by simpa [← pow_mul, show r * (2 * q) * 2 = r * (2 * (2 * q)) by ring] using hr.1)
        (by simpa [← pow_mul, show 2 * q * 2 = 2 * (2 * q) by ring] using h1.1)
      exact hprod.congr (Eventually.of_forall fun ω => by dsimp only; rw [pow_succ, mul_pow])
    exact ⟨hint_succ, by simpa only [pow_succ] using hmul⟩

/-! ### 2. `L^{2q}` Convergence of Half-Dirichlet Boltzmann Weights -/

private lemma abs_exp_sub_le (a b : ℝ) : |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
  have hle : ∀ x y : ℝ, x ≤ y → Real.exp y - Real.exp x ≤ (y - x) * (Real.exp x + Real.exp y) := fun x y hxy => by
    have h1 : 1 + (x - y) ≤ Real.exp (x - y) := by linarith [Real.add_one_le_exp (x - y)]
    have h2 : Real.exp y * (1 + (x - y)) ≤ Real.exp x := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos y).le
      rwa [← Real.exp_add, add_sub_cancel] at hmul
    nlinarith [Real.exp_pos x, Real.exp_pos y]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]; exact hle a b hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba), add_comm (Real.exp a)]; exact hle b a hba

/-- **`L^{2q}` UV convergence of Half-Dirichlet Boltzmann weights `e^{-α V_{D, K}^{HD}} → e^{-α V_D^{HD}}`**
for every `m > 0`, `α ≥ 0`, and `q ≥ 1`. -/
theorem tendsto_dirHDActionCutoff_exp_pow2q (m : ℝ) (hm : 0 < m) {α : ℝ} (hα : 0 ≤ α)
    (q : ℕ) (hq : 1 ≤ q) :
    Tendsto (fun K => ∫ ω, (Real.exp (-α * dirHDActionCutoff m K ω) - Real.exp (-α * dirHDActionUnit m hm ω)) ^ (2 * q)
      ∂gffMeasure (2 * m) (by positivity)) atTop (nhds 0) := by
  have h2m : 0 < 2 * m := by positivity
  let μ := gffMeasure (2 * m) h2m
  have hδ := dirWickShiftUnit_integrableOn_sq hm
  have h1i : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) unitSquare volume :=
    integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have h1s : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ) ^ 2) unitSquare volume :=
    integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have h4 := tendsto_dirWick_pow2q m hm (by omega : 1 ≤ 4) (2 * q) (by omega) measurable_const h1i h1s
    (measurable_dirWickLimitRep m hm (by omega : 1 ≤ 4) measurable_const h1i h1s)
    (dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 4) measurable_const h1i h1s)
  have h2 := tendsto_dirWick_pow2q m hm (by omega : 1 ≤ 2) (2 * q) (by omega) hδ.1 hδ.2.1 hδ.2.2
    (measurable_dirWickLimitRep m hm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2)
    (dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2)
  let c4 : ℝ := (2 : ℝ) ^ (4 * q)
  have hV_int_and_bd : ∀ K,
      Integrable (fun ω => (dirHDActionCutoff m K ω - dirHDActionUnit m hm ω) ^ (4 * q)) μ ∧
      ∫ ω, (dirHDActionCutoff m K ω - dirHDActionUnit m hm ω) ^ (4 * q) ∂μ ≤
        c4 * (∫ ω, (dirWick m K 4 (fun _ => 1) ω - dirWickLimitRep m hm (by omega : 1 ≤ 4) measurable_const h1i h1s ω) ^ (4 * q) ∂μ) +
        c4 * (6 : ℝ) ^ (4 * q) * (∫ ω, (dirWick m K 2 (dirWickShiftUnit m) ω -
          dirWickLimitRep m hm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2 ω) ^ (4 * q) ∂μ) := fun K => by
    have hi4 : Integrable (fun ω => (dirWick m K 4 (fun _ => 1) ω -
        dirWickLimitRep m hm (by omega : 1 ≤ 4) measurable_const h1i h1s ω) ^ (4 * q)) μ := by
      simpa [show 2 * (2 * q) = 4 * q by omega] using integrable_sub_pow_even (2 * q)
        (measurable_dirWick_posBox2D m K 4 h1i) (measurable_dirWickLimitRep m hm (by omega : 1 ≤ 4) measurable_const h1i h1s)
        (memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_dirWick m hm K 4 h1i) (2 * (2 * q)) 1 (by simp))) h4.1
    have hi2 : Integrable (fun ω => (dirWick m K 2 (dirWickShiftUnit m) ω -
        dirWickLimitRep m hm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2 ω) ^ (4 * q)) μ := by
      simpa [show 2 * (2 * q) = 4 * q by omega] using integrable_sub_pow_even (2 * q)
        (measurable_dirWick_posBox2D m K 2 hδ.2.1) (measurable_dirWickLimitRep m hm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2)
        (memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_dirWick m hm K 2 hδ.2.1) (2 * (2 * q)) 1 (by simp))) h2.1
    have hpt : ∀ ω, (dirHDActionCutoff m K ω - dirHDActionUnit m hm ω) ^ (4 * q) ≤
        c4 * (dirWick m K 4 (fun _ => 1) ω - dirWickLimitRep m hm (by omega : 1 ≤ 4) measurable_const h1i h1s ω) ^ (4 * q) +
        c4 * (6 : ℝ) ^ (4 * q) * (dirWick m K 2 (dirWickShiftUnit m) ω -
          dirWickLimitRep m hm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2 ω) ^ (4 * q) := fun ω => by
      have hrew : dirHDActionCutoff m K ω - dirHDActionUnit m hm ω =
          (dirWick m K 4 (fun _ => 1) ω - dirWickLimitRep m hm (by omega : 1 ≤ 4) measurable_const h1i h1s ω) -
          6 * (dirWick m K 2 (dirWickShiftUnit m) ω - dirWickLimitRep m hm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2 ω) := by
        unfold dirHDActionCutoff dirHDActionUnit; ring
      rw [hrew, show (4 * q : ℕ) = 2 * (2 * q) by omega]
      have hsub := sub_pow_even_le (2 * q)
        (dirWick m K 4 (fun _ => 1) ω - dirWickLimitRep m hm (by omega : 1 ≤ 4) measurable_const h1i h1s ω)
        (6 * (dirWick m K 2 (dirWickShiftUnit m) ω - dirWickLimitRep m hm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2 ω))
      rw [mul_pow, mul_add] at hsub; dsimp only [c4]; rw [show (4 * q : ℕ) = 2 * (2 * q) by omega]; linarith
    have hi4' := hi4.const_mul c4
    have hi2' := hi2.const_mul (c4 * (6 : ℝ) ^ (4 * q))
    have hlhs : Integrable (fun ω => (dirHDActionCutoff m K ω - dirHDActionUnit m hm ω) ^ (4 * q)) μ :=
      (hi4'.add hi2').mono'
        (((measurable_dirHDActionCutoff m hm K).sub (measurable_dirHDActionUnit m hm)).pow_const (4 * q)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          have hnn : 0 ≤ (dirHDActionCutoff m K ω - dirHDActionUnit m hm ω) ^ (4 * q) := by
            rw [show 4 * q = 2 * (2 * q) by omega, pow_mul]; positivity
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]; dsimp only [Pi.add_apply]; exact hpt ω)
    refine ⟨hlhs, ?_⟩
    have hmono := integral_mono hlhs (hi4'.add hi2') fun ω => by dsimp only [Pi.add_apply]; exact hpt ω
    have hadd := integral_add hi4' hi2'
    simp only [Pi.add_apply, integral_const_mul] at hadd hmono
    linarith
  have hV_lim : Tendsto (fun K => ∫ ω, (dirHDActionCutoff m K ω - dirHDActionUnit m hm ω) ^ (4 * q) ∂μ) atTop (nhds 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => by rw [show 4 * q = 2 * (2 * q) by omega, pow_mul]; positivity)
      (fun K => (hV_int_and_bd K).2) ?_
    have h4' : Tendsto (fun K => ∫ ω, (dirWick m K 4 (fun _ => 1) ω -
        dirWickLimitRep m hm (by omega : 1 ≤ 4) measurable_const h1i h1s ω) ^ (4 * q) ∂μ) atTop (nhds 0) := by
      simpa [show 2 * (2 * q) = 4 * q by omega] using h4.2
    have h2' : Tendsto (fun K => ∫ ω, (dirWick m K 2 (dirWickShiftUnit m) ω -
        dirWickLimitRep m hm (by omega : 1 ≤ 2) hδ.1 hδ.2.1 hδ.2.2 ω) ^ (4 * q) ∂μ) atTop (nhds 0) := by
      simpa [show 2 * (2 * q) = 4 * q by omega] using h2.2
    simpa [mul_zero, add_zero] using (h4'.const_mul c4).add (h2'.const_mul (c4 * (6 : ℝ) ^ (4 * q)))
  let C_e : ℝ := (2 : ℝ) ^ (4 * q) * (2 * dirHDExpBound m (4 * (q : ℝ) * α))
  have heven : ∀ t : ℝ, |t| ^ (2 * q) = t ^ (2 * q) := fun t => by rw [pow_mul, sq_abs, ← pow_mul]
  have hbd : ∀ K, ∫ ω, (Real.exp (-α * dirHDActionCutoff m K ω) - Real.exp (-α * dirHDActionUnit m hm ω)) ^ (2 * q) ∂μ ≤
      α ^ (2 * q) * Real.sqrt C_e * Real.sqrt (∫ ω, (dirHDActionCutoff m K ω - dirHDActionUnit m hm ω) ^ (4 * q) ∂μ) := fun K => by
    have hE_K_hi := integrable_exp_neg_dirHDActionCutoff_uniform m hm K (α := 4 * (q : ℝ) * α) (by positivity)
    have hE_U_hi := integrable_exp_neg_dirHDActionUnit m hm (α := 4 * (q : ℝ) * α) (by positivity)
    have hV_int := (hV_int_and_bd K).1
    let A : GFFSample → ℝ := fun ω => (dirHDActionCutoff m K ω - dirHDActionUnit m hm ω) ^ (2 * q)
    let B : GFFSample → ℝ := fun ω => (Real.exp (-α * dirHDActionCutoff m K ω) + Real.exp (-α * dirHDActionUnit m hm ω)) ^ (2 * q)
    have hAm : Measurable A := ((measurable_dirHDActionCutoff m hm K).sub (measurable_dirHDActionUnit m hm)).pow_const (2 * q)
    have hBm : Measurable B := ((Real.continuous_exp.measurable.comp ((measurable_dirHDActionCutoff m hm K).const_mul (-α))).add
      (Real.continuous_exp.measurable.comp ((measurable_dirHDActionUnit m hm).const_mul (-α)))).pow_const (2 * q)
    have hA2 : Integrable (fun ω => (A ω) ^ 2) μ :=
      hV_int.congr (Eventually.of_forall fun ω => by dsimp only [A]; rw [← pow_mul]; congr 1; omega)
    have hB_sq_pt : ∀ ω, (B ω) ^ 2 ≤ (2 : ℝ) ^ (4 * q) *
        (Real.exp (-(4 * (q : ℝ) * α) * dirHDActionCutoff m K ω) + Real.exp (-(4 * (q : ℝ) * α) * dirHDActionUnit m hm ω)) := fun ω => by
      have he : ∀ x : ℝ, (Real.exp (-α * x)) ^ (4 * q) = Real.exp (-(4 * (q : ℝ) * α) * x) := fun x => by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hB2_eq : (B ω) ^ 2 = (Real.exp (-α * dirHDActionCutoff m K ω) + Real.exp (-α * dirHDActionUnit m hm ω)) ^ (4 * q) := by
        dsimp only [B]; rw [← pow_mul]; congr 1; omega
      rw [hB2_eq]
      have hadd := add_pow_even_le (2 * q) (Real.exp (-α * dirHDActionCutoff m K ω)) (Real.exp (-α * dirHDActionUnit m hm ω))
      rwa [show 2 * (2 * q) = 4 * q by omega, he, he] at hadd
    have hB2 : Integrable (fun ω => (B ω) ^ 2) μ :=
      ((hE_K_hi.1.add hE_U_hi.1).const_mul ((2 : ℝ) ^ (4 * q))).mono' (hBm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hB_sq_pt ω)
    have hB2_le : ∫ ω, (B ω) ^ 2 ∂μ ≤ C_e := by
      have h1 := integral_mono hB2 ((hE_K_hi.1.add hE_U_hi.1).const_mul ((2 : ℝ) ^ (4 * q))) hB_sq_pt
      have hadd := integral_add hE_K_hi.1 hE_U_hi.1
      rw [integral_const_mul] at h1
      dsimp only [Pi.add_apply] at h1 hadd
      dsimp only [C_e]; nlinarith [hE_K_hi.2, hE_U_hi.2, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (4 * q)]
    have hAB := integrable_mul_of_sq' hAm hBm hA2 hB2
    have hpt : ∀ ω, (Real.exp (-α * dirHDActionCutoff m K ω) - Real.exp (-α * dirHDActionUnit m hm ω)) ^ (2 * q) ≤
        α ^ (2 * q) * (A ω * B ω) := fun ω => by
      have h1 := abs_exp_sub_le (-α * dirHDActionCutoff m K ω) (-α * dirHDActionUnit m hm ω)
      rw [show -α * dirHDActionCutoff m K ω - -α * dirHDActionUnit m hm ω =
        -α * (dirHDActionCutoff m K ω - dirHDActionUnit m hm ω) by ring, abs_mul, abs_neg, abs_of_nonneg hα] at h1
      have hp := pow_le_pow_left₀ (abs_nonneg _) h1 (2 * q)
      rw [mul_pow, mul_pow, heven, heven] at hp
      dsimp only [A, B]; linarith
    have hlhs : Integrable (fun ω => (Real.exp (-α * dirHDActionCutoff m K ω) - Real.exp (-α * dirHDActionUnit m hm ω)) ^ (2 * q)) μ :=
      (hAB.const_mul (α ^ (2 * q))).mono'
        (((Real.continuous_exp.measurable.comp ((measurable_dirHDActionCutoff m hm K).const_mul (-α))).sub
          (Real.continuous_exp.measurable.comp ((measurable_dirHDActionUnit m hm).const_mul (-α)))).pow_const (2 * q)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          have hnn : 0 ≤ (Real.exp (-α * dirHDActionCutoff m K ω) - Real.exp (-α * dirHDActionUnit m hm ω)) ^ (2 * q) := by
            rw [pow_mul]; positivity
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hpt ω)
    have hmono := integral_mono hlhs (hAB.const_mul (α ^ (2 * q))) hpt
    rw [integral_const_mul] at hmono
    have hcs := integral_mul_cauchy_schwarz hAm hBm hA2 hB2
    have hAB_nn : 0 ≤ ∫ ω, A ω * B ω ∂μ := integral_nonneg fun ω => by dsimp only [A, B]; rw [pow_mul, pow_mul]; positivity
    have hsqrt : ∫ ω, A ω * B ω ∂μ ≤ Real.sqrt (∫ ω, (A ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (B ω) ^ 2 ∂μ) := by
      rw [← Real.sqrt_sq hAB_nn, ← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
      exact Real.sqrt_le_sqrt hcs
    have hA2_eq : ∫ ω, (A ω) ^ 2 ∂μ = ∫ ω, (dirHDActionCutoff m K ω - dirHDActionUnit m hm ω) ^ (4 * q) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω => by dsimp only [A]; rw [← pow_mul]; congr 1; omega)
    rw [hA2_eq] at hsqrt
    calc ∫ ω, (Real.exp (-α * dirHDActionCutoff m K ω) - Real.exp (-α * dirHDActionUnit m hm ω)) ^ (2 * q) ∂μ
        ≤ α ^ (2 * q) * ∫ ω, A ω * B ω ∂μ := hmono
      _ ≤ α ^ (2 * q) * (Real.sqrt (∫ ω, (dirHDActionCutoff m K ω - dirHDActionUnit m hm ω) ^ (4 * q) ∂μ) * Real.sqrt C_e) :=
          mul_le_mul_of_nonneg_left (hsqrt.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB2_le) (Real.sqrt_nonneg _))) (by positivity)
      _ = _ := by ring
  refine squeeze_zero (fun _ => integral_nonneg fun _ => by rw [pow_mul]; positivity) hbd ?_
  have hs : Tendsto (fun K => Real.sqrt (∫ ω, (dirHDActionCutoff m K ω - dirHDActionUnit m hm ω) ^ (4 * q) ∂μ)) atTop (nhds 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hV_lim
  simpa [mul_zero] using hs.const_mul (α ^ (2 * q) * Real.sqrt C_e)

end

end SymmetryPhysics.QFT2D.Phi42D
