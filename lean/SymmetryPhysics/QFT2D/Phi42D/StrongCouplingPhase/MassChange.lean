/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.GFFVarDiff
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.GaussianConditioning

/-!
# Exact Continuum Mass-Change Identity for Double-Well `φ⁴₂` Measures

Proves the exact continuum mass-change identity for 2D periodic double-well `φ⁴₂` measures:

1. **Parseval & Wick Variance Shift (`wickAction_two_eq_sum`, `dwActionCutoff_mass_shift`):**
   expresses `wickAction m N 2` as `∑_{k ∈ box2D N} (ω k² - (gffEig m k)⁻¹)` and tracks the
   exact Wick-reordering shift between two GFF masses `0 < m₁ ≤ m₂`.
2. **Exact Continuum Mass-Change Identity (`dwMeasure_mass_change`):** proves
   `dwMeasure m₁ lam b₁ c₁ = dwMeasure m₂ lam (b₁ + 6 * lam * gffVarDiff m₁ m₂ + (m₂² - m₁²) / 2) c₂`
   as an exact equality of continuum probability measures on `GFFSample`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Parseval for `wickAction m N 2` and Wick Variance-Shift Identities -/

/-- Exact Parseval identity for the UV-cutoff quadratic Wick action. -/
theorem wickAction_two_eq_sum (m : ℝ) (N : ℕ) (ω : GFFSample) :
    wickAction m N 2 ω = ∑ k ∈ box2D N, ((ω k) ^ 2 - (gffEig m k)⁻¹) := by
  unfold wickAction wickSmeared
  have hcont : Continuous fun x : ℝ × ℝ => (gffCutoff N ω x) ^ 2 :=
    (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k)).pow 2
  have hsq_int : IntegrableOn (fun x : ℝ × ℝ => (gffCutoff N ω x) ^ 2) unitSquare volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hsq : ∫ x in unitSquare, (gffCutoff N ω x) ^ 2 = ∑ k ∈ box2D N, (ω k) ^ 2 := by
    have hrew : (fun x : ℝ × ℝ => (gffCutoff N ω x) ^ 2) = fun x =>
        ∑ k ∈ box2D N, ∑ l ∈ box2D N, (ω k * ω l) * (fourierBasis2D k x * fourierBasis2D l x) := funext fun x => by
      unfold gffCutoff; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hint_kl : ∀ k l, IntegrableOn (fun x => (ω k * ω l) * (fourierBasis2D k x * fourierBasis2D l x)) unitSquare volume := fun k l =>
      (continuous_const.mul ((continuous_fourierBasis2D k).mul (continuous_fourierBasis2D l))).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [hrew, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_kl k l]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_finsetSum _ fun l _ => hint_kl k l]
    simp_rw [integral_const_mul, integral_unitSquare_fourierBasis2D_mul]
    rw [Finset.sum_eq_single k (fun l _ hlk => by rw [if_neg (Ne.symm hlk), mul_zero]) (fun h => absurd hk h),
      if_pos rfl, mul_one, sq]
  simp only [mul_one, wickPoly_two]
  have hsub := integral_sub hsq_int (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top) :
    IntegrableOn (fun _ : ℝ × ℝ => gffVar m N) unitSquare volume)
  rw [hsub, hsq, setIntegral_const, Measure.real_def, volume_unitSquare, ENNReal.toReal_one,
    smul_eq_mul, one_mul, gffVar, Finset.sum_sub_distrib]

theorem wickPoly_two_add_var (v δ t : ℝ) : wickPoly 2 (v + δ) t = wickPoly 2 v t - δ := by
  rw [wickPoly_two, wickPoly_two]; ring

theorem wickPoly_four_add_var (v δ t : ℝ) :
    wickPoly 4 (v + δ) t = wickPoly 4 v t - 6 * δ * wickPoly 2 v t + 3 * δ ^ 2 := by
  rw [wickPoly_four, wickPoly_four, wickPoly_two]; ring

/-- Exact finite-cutoff Wick variance-shift identity for `dwActionCutoff`. -/
theorem dwActionCutoff_mass_shift (m₁ m₂ : ℝ) (N : ℕ) (lam b₁ c₁ : ℝ) (ω : GFFSample) :
    let δN := gffVar m₁ N - gffVar m₂ N
    dwActionCutoff m₁ N lam b₁ c₁ ω - (m₂ ^ 2 - m₁ ^ 2) / 2 * wickAction m₂ N 2 ω =
      dwActionCutoff m₂ N lam (b₁ + 6 * lam * δN + (m₂ ^ 2 - m₁ ^ 2) / 2)
        (c₁ + 3 * lam * δN ^ 2 + b₁ * δN) ω := by
  intro δN
  have hv : gffVar m₁ N = gffVar m₂ N + δN := by dsimp [δN]; ring
  have hcont : ∀ d v, Continuous fun x : ℝ × ℝ => wickPoly d v (gffCutoff N ω x) := fun d v =>
    (continuous_wickPoly d v).comp (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k))
  have hint : ∀ d v, IntegrableOn (fun x => wickPoly d v (gffCutoff N ω x)) unitSquare volume := fun d v =>
    (hcont d v).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h4 : wickAction m₁ N 4 ω = wickAction m₂ N 4 ω - 6 * δN * wickAction m₂ N 2 ω + 3 * δN ^ 2 := by
    unfold wickAction wickSmeared; simp only [mul_one, hv, wickPoly_four_add_var]
    have h42 : IntegrableOn (fun x => wickPoly 4 (gffVar m₂ N) (gffCutoff N ω x) -
        6 * δN * wickPoly 2 (gffVar m₂ N) (gffCutoff N ω x)) unitSquare volume :=
      (hint 4 _).sub ((hint 2 _).const_mul _)
    have hadd := integral_add h42 (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top) :
      IntegrableOn (fun _ : ℝ × ℝ => 3 * δN ^ 2) unitSquare volume)
    have hsub := integral_sub (hint 4 (gffVar m₂ N)) ((hint 2 (gffVar m₂ N)).const_mul (6 * δN))
    rw [hadd, hsub, integral_const_mul, setIntegral_const, Measure.real_def, volume_unitSquare,
      ENNReal.toReal_one, smul_eq_mul, one_mul]
  have h2 : wickAction m₁ N 2 ω = wickAction m₂ N 2 ω - δN := by
    unfold wickAction wickSmeared; simp only [mul_one, hv, wickPoly_two_add_var]
    have hsub := integral_sub (hint 2 (gffVar m₂ N)) (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top) :
      IntegrableOn (fun _ : ℝ × ℝ => δN) unitSquare volume)
    rw [hsub, setIntegral_const, Measure.real_def, volume_unitSquare, ENNReal.toReal_one, smul_eq_mul, one_mul]
  unfold dwActionCutoff; rw [h4, h2]; ring

/-! ### 2. Cylinder-Set Extensionality and Exact Continuum Mass-Change Identity -/

/-- Cylinder-set extensionality for probability measures on `GFFSample = (ℤ × ℤ) → ℝ`. -/
theorem measure_gffSample_ext_of_pi {μ₁ μ₂ : Measure GFFSample}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ (I : Finset (ℤ × ℤ)) (s : ℤ × ℤ → Set ℝ), (∀ k ∈ I, MeasurableSet (s k)) →
      μ₁ (Set.pi (I : Set (ℤ × ℤ)) s) = μ₂ (Set.pi (I : Set (ℤ × ℤ)) s)) :
    μ₁ = μ₂ := by
  let C : Set (Set GFFSample) :=
    {A | ∃ (I : Finset (ℤ × ℤ)) (s : ℤ × ℤ → Set ℝ), (∀ k ∈ I, MeasurableSet (s k)) ∧ A = Set.pi (I : Set (ℤ × ℤ)) s}
  have hpi : IsPiSystem C := by
    rintro _ ⟨I₁, s₁, hs₁, rfl⟩ _ ⟨I₂, s₂, hs₂, rfl⟩ _
    refine ⟨I₁ ∪ I₂, fun k => (if k ∈ I₁ then s₁ k else Set.univ) ∩ (if k ∈ I₂ then s₂ k else Set.univ),
      fun k _ => MeasurableSet.inter (by split_ifs with h1; exact hs₁ k h1; exact MeasurableSet.univ)
        (by split_ifs with h2; exact hs₂ k h2; exact MeasurableSet.univ), ?_⟩
    ext ω; simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ k _ => ⟨by split_ifs with hk; exact h1 k hk; trivial, by split_ifs with hk; exact h2 k hk; trivial⟩,
      fun h12 => ⟨fun k hk => by simpa [hk] using (h12 k (Or.inl hk)).1, fun k hk => by simpa [hk] using (h12 k (Or.inr hk)).2⟩⟩
  have hgen : (inferInstance : MeasurableSpace GFFSample) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨I, s, hs, hA⟩ => hA ▸ MeasurableSet.pi I.countable_toSet hs)
    refine iSup_le fun k => ?_
    rintro _ ⟨t, ht, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom (show (fun ω : GFFSample => ω k) ⁻¹' t ∈ C from
      ⟨{k}, fun _ => t, fun _ _ => ht, by ext ω; simp⟩)
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ) hgen hpi (Set.iUnion_const _)
    (fun _ => ⟨∅, fun _ => Set.univ, fun _ h => absurd h (Finset.notMem_empty _), by ext ω; simp⟩) (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨I, s, hs, rfl⟩; exact h I s hs

/-- **Exact Continuum Mass-Change Identity for `dwMeasure`:**
for any `0 < m₁ ≤ m₂`, `lam > 0`, and `b₁, c₁, c₂ : ℝ`, changing the reference GFF mass from
`m₁` to `m₂` yields the exact same probability measure on `GFFSample` with shifted quadratic
coefficient `b₂ = b₁ + 6 * lam * gffVarDiff m₁ m₂ + (m₂² - m₁²) / 2`. -/
theorem dwMeasure_mass_change {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hle : m₁ ≤ m₂)
    {lam : ℝ} (hlam : 0 < lam) (b₁ c₁ c₂ : ℝ) :
    dwMeasure m₁ hm₁ lam hlam b₁ c₁ =
      dwMeasure m₂ hm₂ lam hlam (b₁ + 6 * lam * gffVarDiff m₁ m₂ + (m₂ ^ 2 - m₁ ^ 2) / 2) c₂ := by
  set b_lo : ℝ := b₁ + (m₂ ^ 2 - m₁ ^ 2) / 2
  set b₂ : ℝ := b₁ + 6 * lam * gffVarDiff m₁ m₂ + (m₂ ^ 2 - m₁ ^ 2) / 2
  set bN : ℕ → ℝ := fun N => b₁ + 6 * lam * (gffVar m₁ N - gffVar m₂ N) + (m₂ ^ 2 - m₁ ^ 2) / 2
  have hbN_lo : ∀ N, b_lo ≤ bN N := fun N => by
    dsimp [b_lo, bN]; linarith [mul_nonneg (by positivity : 0 ≤ 6 * lam) (gffVar_sub_nonneg hm₁ hm₂ hle N)]
  have hbN_hi : ∀ N, bN N ≤ b₂ := fun N => by
    dsimp [b₂, bN]; linarith [mul_le_mul_of_nonneg_left (gffVar_sub_le_gffVarDiff hm₁ hm₂ hle N) (by positivity : 0 ≤ 6 * lam)]
  -- Step 1: Finite-N Radon–Nikodym equality on bounded observables depending only on `box2D N`
  have hfin_eq : ∀ (N : ℕ) (F : GFFSample → ℝ), Measurable F → (∀ ω, |F ω| ≤ 1) →
      (∀ ω₁ ω₂, (∀ k ∈ box2D N, ω₁ k = ω₂ k) → F ω₁ = F ω₂) →
      ∫ ω, F ω ∂dwMeasureCutoff m₁ hm₁ N lam hlam b₁ c₁ =
        ∫ ω, F ω ∂dwMeasureCutoff m₂ hm₂ N lam hlam (bN N) c₂ := fun N F hF_m hF_bd hF_dep => by
    let B := box2D N
    let ext0 : (B → ℝ) → GFFSample := fun z k => if hk : k ∈ B then z ⟨k, hk⟩ else 0
    have hext_m : Measurable ext0 := measurable_pi_lambda _ fun k => by
      dsimp only [ext0]; split_ifs with hk; exact measurable_pi_apply (⟨k, hk⟩ : B); exact measurable_const
    have hact_ext : ∀ (m b c : ℝ) (ω : GFFSample),
        dwActionCutoff m N lam b c ω = dwActionCutoff m N lam b c (ext0 (Finset.restrict B ω)) := fun m b c ω => by
      have hcut : ∀ x, gffCutoff N ω x = gffCutoff N (ext0 (Finset.restrict B ω)) x := fun x =>
        Finset.sum_congr rfl fun k hk => by dsimp only [ext0]; rw [dif_pos hk]; rfl
      unfold dwActionCutoff wickAction wickSmeared; simp_rw [hcut]
    let ρ : ℤ × ℤ → ℝ → ℝ := fun k x =>
      Real.sqrt (gffEig m₂ k / gffEig m₁ k) * Real.exp (-((m₂ ^ 2 - m₁ ^ 2) / 2) * x ^ 2)
    have hρ_pos : ∀ k x, 0 < ρ k x := fun k x =>
      mul_pos (Real.sqrt_pos.mpr (div_pos (gffEig_pos hm₂ k) (gffEig_pos hm₁ k))) (Real.exp_pos _)
    have hρ_le : ∀ k x, ρ k x ≤ Real.sqrt (gffEig m₂ k / gffEig m₁ k) := fun k x => by
      have hm21 : 0 ≤ (m₂ ^ 2 - m₁ ^ 2) / 2 := by nlinarith
      have hexp : Real.exp (-((m₂ ^ 2 - m₁ ^ 2) / 2) * x ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hexp
    have hρ_meas : ∀ k, Measurable (ρ k) := fun k =>
      measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const 2)))
    have hpdf_1d : ∀ k x, gaussianPDFReal 0 (gffModeVar m₂ hm₂ k) x =
        ρ k x * gaussianPDFReal 0 (gffModeVar m₁ hm₁ k) x := fun k x => by
      rw [gaussianPDFReal_def, gaussianPDFReal_def]
      have hv1 : (gffModeVar m₁ hm₁ k : ℝ) = (gffEig m₁ k)⁻¹ := rfl
      have hv2 : (gffModeVar m₂ hm₂ k : ℝ) = (gffEig m₂ k)⁻¹ := rfl
      rw [hv1, hv2]; simp only [sub_zero]
      have he1 := gffEig_pos hm₁ k; have he2 := gffEig_pos hm₂ k
      have hsq : (Real.sqrt (2 * Real.pi * (gffEig m₂ k)⁻¹))⁻¹ =
          Real.sqrt (gffEig m₂ k / gffEig m₁ k) * (Real.sqrt (2 * Real.pi * (gffEig m₁ k)⁻¹))⁻¹ := by
        have hinv : ∀ a : ℝ, 0 < a → (Real.sqrt (2 * Real.pi * a⁻¹))⁻¹ = Real.sqrt a / Real.sqrt (2 * Real.pi) := fun a ha => by
          rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_inv, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
        rw [hinv _ he2, hinv _ he1, Real.sqrt_div he2.le]
        field_simp [(Real.sqrt_pos.mpr he1).ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
      have hexp : Real.exp (-x ^ 2 / (2 * (gffEig m₂ k)⁻¹)) =
          Real.exp (-((m₂ ^ 2 - m₁ ^ 2) / 2) * x ^ 2) * Real.exp (-x ^ 2 / (2 * (gffEig m₁ k)⁻¹)) := by
        rw [← Real.exp_add]; congr 1
        have hdiff : gffEig m₂ k - gffEig m₁ k = m₂ ^ 2 - m₁ ^ 2 := by unfold gffEig; ring
        field_simp [he1.ne', he2.ne']; nlinarith
      dsimp only [ρ]; rw [hsq, hexp]; ring
    have hgauss_1d : ∀ k, gaussianReal 0 (gffModeVar m₂ hm₂ k) =
        (gaussianReal 0 (gffModeVar m₁ hm₁ k)).withDensity (fun x => ENNReal.ofReal (ρ k x)) := fun k => by
      ext s hs
      have hρ_enn : Measurable (fun x : ℝ => ENNReal.ofReal (ρ k x)) := ENNReal.measurable_ofReal.comp (hρ_meas k)
      rw [gaussianReal_of_var_ne_zero 0 (gffModeVar_pos hm₂ k).ne',
        gaussianReal_of_var_ne_zero 0 (gffModeVar_pos hm₁ k).ne',
        withDensity_apply _ hs, withDensity_apply _ hs,
        ← lintegral_indicator hs, ← lintegral_indicator hs,
        lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 (gffModeVar m₁ hm₁ k))
          (hρ_enn.indicator hs)]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ s
      · dsimp only [Pi.mul_apply]
        simp only [Set.indicator_of_mem hx, gaussianPDF, hpdf_1d k x,
          ENNReal.ofReal_mul (hρ_pos k x).le, mul_comm]
      · simp [hx]
    let μ₁B : Measure (B → ℝ) := Measure.pi fun k : B => gaussianReal 0 (gffModeVar m₁ hm₁ k.1)
    let μ₂B : Measure (B → ℝ) := Measure.pi fun k : B => gaussianReal 0 (gffModeVar m₂ hm₂ k.1)
    have hprod_wd : μ₂B = μ₁B.withDensity (fun z => ENNReal.ofReal (∏ k : B, ρ k.1 (z k))) := by
      dsimp only [μ₂B]; refine (Measure.pi_eq fun s hs => ?_)
      rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
      have hind : ∀ z : B → ℝ,
          (Set.univ.pi s).indicator (fun z => ENNReal.ofReal (∏ k : B, ρ k.1 (z k))) z =
          ENNReal.ofReal (∏ k : B, (s k).indicator (ρ k.1) (z k)) := fun z => by
        by_cases hz : z ∈ Set.univ.pi s
        · rw [Set.indicator_of_mem hz]; congr 1
          exact Finset.prod_congr rfl fun k _ => (Set.indicator_of_mem (hz k (Set.mem_univ k)) _).symm
        · rw [Set.indicator_of_notMem hz]
          simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hz
          obtain ⟨k₀, hk₀⟩ := hz
          rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ _), ENNReal.ofReal_zero]
      simp_rw [hind]
      have hnn : ∀ z : B → ℝ, 0 ≤ ∏ k : B, (s k).indicator (ρ k.1) (z k) := fun z =>
        Finset.prod_nonneg fun k _ => Set.indicator_nonneg (fun x _ => (hρ_pos k.1 x).le) _
      have hint_prod : Integrable (fun z : B → ℝ => ∏ k : B, (s k).indicator (ρ k.1) (z k)) μ₁B :=
        Integrable.of_bound
          (Finset.measurable_prod _ fun k _ => ((hρ_meas k.1).indicator (hs k)).comp (measurable_pi_apply k)).aestronglyMeasurable
          (∏ k : B, Real.sqrt (gffEig m₂ k.1 / gffEig m₁ k.1))
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hnn z)]
            exact Finset.prod_le_prod (fun k _ => Set.indicator_nonneg (fun x _ => (hρ_pos k.1 x).le) _) fun k _ => by
              by_cases h : z k ∈ s k
              · rw [Set.indicator_of_mem h]; exact hρ_le k.1 (z k)
              · rw [Set.indicator_of_notMem h]; exact Real.sqrt_nonneg _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_prod (Eventually.of_forall hnn),
        integral_fintype_prod_eq_prod (E := fun _ => ℝ) (f := fun (k : B) (x : ℝ) => (s k).indicator (ρ k.1) x),
        ENNReal.ofReal_prod_of_nonneg fun k _ => integral_nonneg fun x => Set.indicator_nonneg (fun y _ => (hρ_pos k.1 y).le) _]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hint_k : Integrable ((s k).indicator (ρ k.1)) (gaussianReal 0 (gffModeVar m₁ hm₁ k.1)) :=
        Integrable.of_bound ((hρ_meas k.1).indicator (hs k)).aestronglyMeasurable
          (Real.sqrt (gffEig m₂ k.1 / gffEig m₁ k.1))
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun y _ => (hρ_pos k.1 y).le) _)]
            by_cases h : x ∈ s k
            · rw [Set.indicator_of_mem h]; exact hρ_le k.1 x
            · rw [Set.indicator_of_notMem h]; exact Real.sqrt_nonneg _)
      rw [ofReal_integral_eq_lintegral_ofReal hint_k (Eventually.of_forall fun x => Set.indicator_nonneg (fun y _ => (hρ_pos k.1 y).le) _)]
      have h1 : ∀ x, ENNReal.ofReal ((s k).indicator (ρ k.1) x) = (s k).indicator (fun y => ENNReal.ofReal (ρ k.1 y)) x := fun x => by
        by_cases h : x ∈ s k <;> simp [h]
      simp_rw [h1]; rw [lintegral_indicator (hs k), ← withDensity_apply _ (hs k), ← hgauss_1d k.1]
    let C_inv : ℝ := (∏ k ∈ B, Real.sqrt (gffEig m₂ k / gffEig m₁ k)) *
      Real.exp (-((m₂ ^ 2 - m₁ ^ 2) / 2) * gffVar m₂ N +
        (c₁ + 3 * lam * (gffVar m₁ N - gffVar m₂ N) ^ 2 + b₁ * (gffVar m₁ N - gffVar m₂ N)) - c₂)
    have hC_pos : 0 < C_inv := mul_pos (Finset.prod_pos fun k _ =>
      Real.sqrt_pos.mpr (div_pos (gffEig_pos hm₂ k) (gffEig_pos hm₁ k))) (Real.exp_pos _)
    have hnum_eq : ∀ (G : GFFSample → ℝ), Measurable G → (∀ ω, |G ω| ≤ 1) →
        (∀ ω₁ ω₂, (∀ k ∈ B, ω₁ k = ω₂ k) → G ω₁ = G ω₂) →
        ∫ ω, Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) * G ω ∂gffMeasure m₂ hm₂ =
          C_inv * ∫ ω, Real.exp (-dwActionCutoff m₁ N lam b₁ c₁ ω) * G ω ∂gffMeasure m₁ hm₁ := fun G hG_m _ hG_dep => by
      let H₁ : (B → ℝ) → ℝ := fun z => Real.exp (-dwActionCutoff m₁ N lam b₁ c₁ (ext0 z)) * G (ext0 z)
      let H₂ : (B → ℝ) → ℝ := fun z => Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ (ext0 z)) * G (ext0 z)
      have hH1_m : Measurable H₁ := (Real.continuous_exp.measurable.comp ((measurable_dwActionCutoff m₁ N lam b₁ c₁).comp hext_m).neg).mul (hG_m.comp hext_m)
      have hH2_m : Measurable H₂ := (Real.continuous_exp.measurable.comp ((measurable_dwActionCutoff m₂ N lam (bN N) c₂).comp hext_m).neg).mul (hG_m.comp hext_m)
      have hmap1 : (gffMeasure m₁ hm₁).map (Finset.restrict B) = μ₁B := by
        simpa [gffMeasure, μ₁B] using Measure.infinitePi_map_restrict (I := B) (μ := fun k => gaussianReal 0 (gffModeVar m₁ hm₁ k))
      have hmap2 : (gffMeasure m₂ hm₂).map (Finset.restrict B) = μ₂B := by
        simpa [gffMeasure, μ₂B] using Measure.infinitePi_map_restrict (I := B) (μ := fun k => gaussianReal 0 (gffModeVar m₂ hm₂ k))
      have hL : ∫ ω, Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) * G ω ∂gffMeasure m₂ hm₂ = ∫ z, H₂ z ∂μ₂B := by
        rw [← hmap2, integral_map (Finset.measurable_restrict B).aemeasurable hH2_m.aestronglyMeasurable]
        exact integral_congr_ae (Eventually.of_forall fun ω => by
          dsimp only [H₂]; rw [hact_ext m₂ (bN N) c₂ ω]; congr 1
          exact hG_dep ω _ fun k hk => by dsimp only [ext0]; rw [dif_pos hk]; rfl)
      have hR : ∫ ω, Real.exp (-dwActionCutoff m₁ N lam b₁ c₁ ω) * G ω ∂gffMeasure m₁ hm₁ = ∫ z, H₁ z ∂μ₁B := by
        rw [← hmap1, integral_map (Finset.measurable_restrict B).aemeasurable hH1_m.aestronglyMeasurable]
        exact integral_congr_ae (Eventually.of_forall fun ω => by
          dsimp only [H₁]; rw [hact_ext m₁ b₁ c₁ ω]; congr 1
          exact hG_dep ω _ fun k hk => by dsimp only [ext0]; rw [dif_pos hk]; rfl)
      have hρ_prod_m : Measurable (fun z : B → ℝ => ENNReal.ofReal (∏ k : B, ρ k.1 (z k))) :=
        ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun k _ => (hρ_meas k.1).comp (measurable_pi_apply k))
      rw [hL, hR, hprod_wd, integral_withDensity_eq_integral_toReal_smul hρ_prod_m
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun k _ => (hρ_pos k.1 (z k)).le), smul_eq_mul]
      have hprod_ρ : (∏ k : B, ρ k.1 (z k)) =
          (∏ k ∈ B, Real.sqrt (gffEig m₂ k / gffEig m₁ k)) *
          Real.exp (-((m₂ ^ 2 - m₁ ^ 2) / 2) * (wickAction m₂ N 2 (ext0 z) + gffVar m₂ N)) := by
        dsimp only [ρ]; rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.univ_eq_attach,
          Finset.prod_attach B (fun k => Real.sqrt (gffEig m₂ k / gffEig m₁ k))]
        congr 2; rw [wickAction_two_eq_sum, gffVar, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_attach B]
        exact Finset.sum_congr rfl fun k _ => by simp only [ext0, dif_pos k.2]; ring
      dsimp only [H₁, H₂]; rw [hprod_ρ]
      have hsh := dwActionCutoff_mass_shift m₁ m₂ N lam b₁ c₁ (ext0 z)
      have hexp_eq : Real.exp (-((m₂ ^ 2 - m₁ ^ 2) / 2) * (wickAction m₂ N 2 (ext0 z) + gffVar m₂ N)) *
          Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ (ext0 z)) =
          Real.exp (-((m₂ ^ 2 - m₁ ^ 2) / 2) * gffVar m₂ N +
            (c₁ + 3 * lam * (gffVar m₁ N - gffVar m₂ N) ^ 2 + b₁ * (gffVar m₁ N - gffVar m₂ N)) - c₂) *
          Real.exp (-dwActionCutoff m₁ N lam b₁ c₁ (ext0 z)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        dsimp only [bN, dwActionCutoff] at hsh ⊢; linarith
      dsimp only [C_inv]
      linear_combination (∏ k ∈ B, Real.sqrt (gffEig m₂ k / gffEig m₁ k)) * G (ext0 z) * hexp_eq
    rw [integral_dwMeasureCutoff_eq, integral_dwMeasureCutoff_eq, dwPartitionCutoff, dwPartitionCutoff]
    have hnum := hnum_eq F hF_m hF_bd hF_dep
    have hden := hnum_eq (fun _ => 1) measurable_const (fun _ => by norm_num) (fun _ _ _ => rfl)
    simp only [mul_one] at hden
    rw [hnum, hden]; field_simp [hC_pos.ne']
  -- Step 2: Uniform L¹ convergence of `exp (-dwActionCutoff m₂ N lam (bN N) c₂) → exp (-dwAction m₂ hm₂ lam b₂ c₂)`
  have hbN_lim : Tendsto bN atTop (nhds b₂) :=
    ((tendsto_const_nhds.add ((tendsto_gffVar_sub hm₁ hm₂ hle).const_mul (6 * lam))).add tendsto_const_nhds)
  have hL1_shift : Tendsto (fun N => ∫ ω, |Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) -
      Real.exp (-dwActionCutoff m₂ N lam b₂ c₂ ω)| ∂gffMeasure m₂ hm₂) atTop (nhds 0) := by
    have habs_exp : ∀ x y : ℝ, |Real.exp x - Real.exp y| ≤ |x - y| * (Real.exp x + Real.exp y) := by
      have hle' : ∀ u v : ℝ, u ≤ v → Real.exp v - Real.exp u ≤ (v - u) * (Real.exp u + Real.exp v) := fun u v huv => by
        rw [show Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) by rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]]
        nlinarith [Real.exp_pos u, Real.exp_pos v, Real.add_one_le_exp (u - v)]
      intro x y; rcases le_total x y with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)), neg_sub, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact hle' x y h
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h), add_comm (Real.exp x)]; exact hle' y x h
    set C_W : ℝ := 2 * ∫ ω, (wickQuadActionRep m₂ hm₂ ω) ^ 2 ∂gffMeasure m₂ hm₂ + 2 * wickConvConst m₂ 2
    set C_E : ℝ := 4 * (nelsonExpBound (dwLogConst m₂ lam b_lo c₂) (dwTailConst m₂ lam b_lo) 2 +
      2 * nelsonExpBound (dwLogConst m₂ lam b₂ c₂) (dwTailConst m₂ lam b₂) 2)
    have hbd_N : ∀ N, ∫ ω, |Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) -
        Real.exp (-dwActionCutoff m₂ N lam b₂ c₂ ω)| ∂gffMeasure m₂ hm₂ ≤
        |b₂ - bN N| * (Real.sqrt C_W * Real.sqrt C_E) := fun N => by
      have hmn : MemLp (wickAction m₂ N 2) 2 (gffMeasure m₂ hm₂) :=
        memLp_wickSmeared m₂ hm₂ N 2 measurable_const zero_le_one (fun _ _ => by simp) 2 (by simp)
      have hW2_le : ∫ ω, (wickAction m₂ N 2 ω) ^ 2 ∂gffMeasure m₂ hm₂ ≤ C_W := by
        have hlim_sub := norm_sq_wickSmearedLp_sub_limit_le m₂ hm₂ N (by omega : 1 ≤ 2) (f := fun _ => (1 : ℝ)) measurable_const zero_le_one (fun _ _ => by norm_num)
        rw [show ∫ _x in unitSquare, ((1 : ℝ) ^ 2) = 1 by simp [Measure.real_def], mul_one] at hlim_sub
        have hdiff_le : ∫ ω, (wickAction m₂ N 2 ω - wickQuadActionRep m₂ hm₂ ω) ^ 2 ∂gffMeasure m₂ hm₂ ≤ wickConvConst m₂ 2 := by
          have heq : ∫ ω, (wickAction m₂ N 2 ω - wickQuadActionRep m₂ hm₂ ω) ^ 2 ∂gffMeasure m₂ hm₂ =
              ‖wickSmearedLp m₂ hm₂ N 2 (f := fun _ => (1 : ℝ)) measurable_const zero_le_one (fun _ _ => by norm_num) -
                wickSmearedLimit m₂ hm₂ (by omega : 1 ≤ 2) (f := fun _ => (1 : ℝ)) measurable_const zero_le_one (fun _ _ => by norm_num)‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub
                (wickSmearedLp m₂ hm₂ N 2 (f := fun _ => (1 : ℝ)) measurable_const zero_le_one (fun _ _ => by norm_num))
                (wickSmearedLimit m₂ hm₂ (by omega : 1 ≤ 2) (f := fun _ => (1 : ℝ)) measurable_const zero_le_one (fun _ _ => by norm_num)),
              (memLp_wickSmeared m₂ hm₂ N 2 (f := fun _ => (1 : ℝ)) measurable_const zero_le_one (fun _ _ => by norm_num) 2 (by simp)).coeFn_toLp,
              wickQuadActionRep_ae_eq m₂ hm₂] with ω ha hb hc
            rw [ha, Pi.sub_apply]; dsimp only [wickSmearedLp] at hb ⊢
            rw [hb, hc, RCLike.inner_apply, conj_trivial, sq]; rfl
          rw [heq]; exact hlim_sub.trans (mul_le_of_le_one_right (wickConvConst_nonneg m₂ hm₂ 2)
            (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])))
        have hmq : MemLp (wickQuadActionRep m₂ hm₂) 2 (gffMeasure m₂ hm₂) := (Lp.memLp _).ae_eq (wickQuadActionRep_ae_eq m₂ hm₂).symm
        have htri : ∫ ω, (wickAction m₂ N 2 ω) ^ 2 ∂gffMeasure m₂ hm₂ ≤
            2 * ∫ ω, (wickQuadActionRep m₂ hm₂ ω) ^ 2 ∂gffMeasure m₂ hm₂ +
            2 * ∫ ω, (wickAction m₂ N 2 ω - wickQuadActionRep m₂ hm₂ ω) ^ 2 ∂gffMeasure m₂ hm₂ := by
          have hi1 : Integrable (fun ω => 2 * (wickQuadActionRep m₂ hm₂ ω) ^ 2) (gffMeasure m₂ hm₂) := hmq.integrable_sq.const_mul 2
          have hi2 : Integrable (fun ω => 2 * (wickAction m₂ N 2 ω - wickQuadActionRep m₂ hm₂ ω) ^ 2) (gffMeasure m₂ hm₂) :=
            (hmn.sub hmq).integrable_sq.const_mul 2
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
          exact integral_mono hmn.integrable_sq (hi1.add hi2) fun ω => by
            dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (wickAction m₂ N 2 ω - 2 * wickQuadActionRep m₂ hm₂ ω)]
        dsimp only [C_W]; linarith
      have hexp_lo := integrable_exp_neg_dwActionCutoff_uniform m₂ hm₂ N hlam b_lo c₂ (α := 2) (by norm_num)
      have hexp_hi := integrable_exp_neg_dwActionCutoff_uniform m₂ hm₂ N hlam b₂ c₂ (α := 2) (by norm_num)
      have hconv_pt : ∀ ω, (Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) + Real.exp (-dwActionCutoff m₂ N lam b₂ c₂ ω)) ^ 2 ≤
          4 * (Real.exp (-(2 : ℝ) * dwActionCutoff m₂ N lam b_lo c₂ ω) + 2 * Real.exp (-(2 : ℝ) * dwActionCutoff m₂ N lam b₂ c₂ ω)) := fun ω => by
        have h1 : Real.exp (-(2 : ℝ) * dwActionCutoff m₂ N lam (bN N) c₂ ω) ≤
            Real.exp (-(2 : ℝ) * dwActionCutoff m₂ N lam b_lo c₂ ω) + Real.exp (-(2 : ℝ) * dwActionCutoff m₂ N lam b₂ c₂ ω) := by
          rcases le_total 0 (wickAction m₂ N 2 ω) with hw | hw
          · exact (Real.exp_le_exp.mpr (by unfold dwActionCutoff; nlinarith [hbN_hi N])).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
          · exact (Real.exp_le_exp.mpr (by unfold dwActionCutoff; nlinarith [hbN_lo N])).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
        have hsq : ∀ x : ℝ, (Real.exp (-x)) ^ 2 = Real.exp (-(2 : ℝ) * x) := fun x => by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have ha := Real.exp_pos (-dwActionCutoff m₂ N lam (bN N) c₂ ω)
        have hb := Real.exp_pos (-dwActionCutoff m₂ N lam b₂ c₂ ω)
        nlinarith [sq_nonneg (Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) - Real.exp (-dwActionCutoff m₂ N lam b₂ c₂ ω)),
          hsq (dwActionCutoff m₂ N lam (bN N) c₂ ω), hsq (dwActionCutoff m₂ N lam b₂ c₂ ω)]
      have hS_meas : Measurable fun ω => Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) + Real.exp (-dwActionCutoff m₂ N lam b₂ c₂ ω) :=
        (Real.continuous_exp.measurable.comp (measurable_dwActionCutoff m₂ N lam (bN N) c₂).neg).add
          (Real.continuous_exp.measurable.comp (measurable_dwActionCutoff m₂ N lam b₂ c₂).neg)
      have hS_L2 : MemLp (fun ω => Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) + Real.exp (-dwActionCutoff m₂ N lam b₂ c₂ ω)) 2 (gffMeasure m₂ hm₂) :=
        (memLp_two_iff_integrable_sq hS_meas.aestronglyMeasurable).mpr
          (((hexp_lo.1.add (hexp_hi.1.const_mul 2)).const_mul 4).mono' (hS_meas.pow_const 2).aestronglyMeasurable
            (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hconv_pt ω))
      have hS_sq : ∫ ω, (Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) + Real.exp (-dwActionCutoff m₂ N lam b₂ c₂ ω)) ^ 2 ∂gffMeasure m₂ hm₂ ≤ C_E :=
        (integral_mono hS_L2.integrable_sq ((hexp_lo.1.add (hexp_hi.1.const_mul 2)).const_mul 4) hconv_pt).trans (by
          rw [integral_const_mul]; dsimp only [Pi.add_apply]; rw [integral_add hexp_lo.1 (hexp_hi.1.const_mul 2), integral_const_mul]
          dsimp only [C_E]; linarith [hexp_lo.2, hexp_hi.2])
      have hpt : ∀ ω, |Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) - Real.exp (-dwActionCutoff m₂ N lam b₂ c₂ ω)| ≤
          |b₂ - bN N| * (|wickAction m₂ N 2 ω| * (Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) + Real.exp (-dwActionCutoff m₂ N lam b₂ c₂ ω))) := fun ω => by
        have h1 := habs_exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) (-dwActionCutoff m₂ N lam b₂ c₂ ω)
        rw [show -dwActionCutoff m₂ N lam (bN N) c₂ ω - -dwActionCutoff m₂ N lam b₂ c₂ ω =
            -(b₂ - bN N) * wickAction m₂ N 2 ω by unfold dwActionCutoff; ring,
          abs_mul, abs_neg] at h1
        linarith [h1]
      have hcs : ∫ ω, |wickAction m₂ N 2 ω| * (Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) + Real.exp (-dwActionCutoff m₂ N lam b₂ c₂ ω)) ∂gffMeasure m₂ hm₂ ≤
          Real.sqrt C_W * Real.sqrt C_E := by
        have hinner := abs_real_inner_le_norm (hmn.norm.toLp _) (hS_L2.toLp _)
        rw [show inner ℝ (hmn.norm.toLp _) (hS_L2.toLp _) = ∫ ω, |wickAction m₂ N 2 ω| *
              (Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) + Real.exp (-dwActionCutoff m₂ N lam b₂ c₂ ω)) ∂gffMeasure m₂ hm₂ by
            rw [L2.inner_def]; refine integral_congr_ae ?_
            filter_upwards [hmn.norm.coeFn_toLp, hS_L2.coeFn_toLp] with ω h1 h2; rw [h1, h2, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, mul_comm],
          show ‖hmn.norm.toLp _‖ = Real.sqrt (∫ ω, (wickAction m₂ N 2 ω) ^ 2 ∂gffMeasure m₂ hm₂) by
            rw [norm_eq_sqrt_real_inner, L2.inner_def]; congr 1; refine integral_congr_ae ?_
            filter_upwards [hmn.norm.coeFn_toLp] with ω h1; rw [h1, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, ← sq, sq_abs],
          show ‖hS_L2.toLp _‖ = Real.sqrt (∫ ω, (Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) + Real.exp (-dwActionCutoff m₂ N lam b₂ c₂ ω)) ^ 2 ∂gffMeasure m₂ hm₂) by
            rw [norm_eq_sqrt_real_inner, L2.inner_def]; congr 1; refine integral_congr_ae ?_
            filter_upwards [hS_L2.coeFn_toLp] with ω h1; rw [h1, RCLike.inner_apply, conj_trivial, sq]] at hinner
        exact ((le_abs_self _).trans hinner).trans (mul_le_mul (Real.sqrt_le_sqrt hW2_le) (Real.sqrt_le_sqrt hS_sq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hint_prod : Integrable (fun ω => |wickAction m₂ N 2 ω| *
          (Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) + Real.exp (-dwActionCutoff m₂ N lam b₂ c₂ ω))) (gffMeasure m₂ hm₂) :=
        (hmn.norm.integrable_mul hS_L2).congr (Eventually.of_forall fun ω => by simp [Real.norm_eq_abs])
      have hint_lhs : Integrable (fun ω => |Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) -
          Real.exp (-dwActionCutoff m₂ N lam b₂ c₂ ω)|) (gffMeasure m₂ hm₂) :=
        (hint_prod.const_mul |b₂ - bN N|).mono'
          (((Real.continuous_exp.measurable.comp (measurable_dwActionCutoff m₂ N lam (bN N) c₂).neg).sub
            (Real.continuous_exp.measurable.comp (measurable_dwActionCutoff m₂ N lam b₂ c₂).neg)).abs).aestronglyMeasurable
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_abs]; exact hpt ω)
      exact (integral_mono hint_lhs (hint_prod.const_mul |b₂ - bN N|) hpt).trans
        (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hcs (abs_nonneg _))
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) hbd_N ?_
    simpa [sub_self, abs_zero, zero_mul] using ((tendsto_const_nhds (x := b₂)).sub hbN_lim).abs.mul_const (Real.sqrt C_W * Real.sqrt C_E)
  have hL1_tot : Tendsto (fun N => ∫ ω, |Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) -
      Real.exp (-dwAction m₂ hm₂ lam b₂ c₂ ω)| ∂gffMeasure m₂ hm₂) atTop (nhds 0) := by
    have hL1_b2 := tendsto_integral_abs_exp_neg_dwAction_sub_pow m₂ hm₂ hlam b₂ c₂ 1 le_rfl
    simp_rw [pow_one] at hL1_b2
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun N => ?_) (by simpa using hL1_shift.add hL1_b2)
    have hA : Integrable (fun ω => Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω)) (gffMeasure m₂ hm₂) := by
      simpa using (integrable_exp_neg_dwActionCutoff_uniform m₂ hm₂ N hlam (bN N) c₂ zero_le_one).1
    have hB : Integrable (fun ω => Real.exp (-dwActionCutoff m₂ N lam b₂ c₂ ω)) (gffMeasure m₂ hm₂) := by
      simpa using (integrable_exp_neg_dwActionCutoff_uniform m₂ hm₂ N hlam b₂ c₂ zero_le_one).1
    have hC : Integrable (fun ω => Real.exp (-dwAction m₂ hm₂ lam b₂ c₂ ω)) (gffMeasure m₂ hm₂) := by
      simpa using (integrable_exp_neg_dwAction m₂ hm₂ hlam b₂ c₂ zero_le_one).1
    have hi1 : Integrable (fun ω => |Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) - Real.exp (-dwActionCutoff m₂ N lam b₂ c₂ ω)|) (gffMeasure m₂ hm₂) := (hA.sub hB).abs
    have hi2 : Integrable (fun ω => |Real.exp (-dwActionCutoff m₂ N lam b₂ c₂ ω) - Real.exp (-dwAction m₂ hm₂ lam b₂ c₂ ω)|) (gffMeasure m₂ hm₂) := (hB.sub hC).abs
    have hi0 : Integrable (fun ω => |Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) - Real.exp (-dwAction m₂ hm₂ lam b₂ c₂ ω)|) (gffMeasure m₂ hm₂) := (hA.sub hC).abs
    rw [← integral_add hi1 hi2]
    exact integral_mono hi0 (hi1.add hi2) fun ω => abs_sub_le _ _ _
  -- Step 3: Conclude cylinder-set equality and measure extensionality
  refine measure_gffSample_ext_of_pi fun I s hs => ?_
  let A : Set GFFSample := Set.pi (I : Set (ℤ × ℤ)) s
  have hA_m : MeasurableSet A := MeasurableSet.pi I.countable_toSet hs
  let F : GFFSample → ℝ := A.indicator (fun _ => 1)
  have hF_m : Measurable F := measurable_const.indicator hA_m
  have hF_bd : ∀ ω, |F ω| ≤ 1 := fun ω => by dsimp [F]; by_cases h : ω ∈ A <;> simp [h]
  have hlim1 := tendsto_integral_dwMeasureCutoff m₁ hm₁ hlam b₁ c₁ hF_m hF_bd
  have hlim2 : Tendsto (fun N => ∫ ω, F ω ∂dwMeasureCutoff m₂ hm₂ N lam hlam (bN N) c₂) atTop
      (nhds (∫ ω, F ω ∂dwMeasure m₂ hm₂ lam hlam b₂ c₂)) := by
    simp_rw [integral_dwMeasureCutoff_eq, integral_dwMeasure_eq]
    have hZ_lim : Tendsto (fun N => dwPartitionCutoff m₂ hm₂ N lam (bN N) c₂) atTop (nhds (dwPartition m₂ hm₂ lam b₂ c₂)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hL1_tot
      have hiN : Integrable (fun ω => Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω)) (gffMeasure m₂ hm₂) := by
        simpa using (integrable_exp_neg_dwActionCutoff_uniform m₂ hm₂ N hlam (bN N) c₂ zero_le_one).1
      have hiL : Integrable (fun ω => Real.exp (-dwAction m₂ hm₂ lam b₂ c₂ ω)) (gffMeasure m₂ hm₂) := by
        simpa using (integrable_exp_neg_dwAction m₂ hm₂ hlam b₂ c₂ zero_le_one).1
      rw [Real.norm_eq_abs, dwPartitionCutoff, dwPartition, ← integral_sub hiN hiL]; exact abs_integral_le_integral_abs
    have hnum_lim : Tendsto (fun N => ∫ ω, Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) * F ω ∂gffMeasure m₂ hm₂) atTop
        (nhds (∫ ω, Real.exp (-dwAction m₂ hm₂ lam b₂ c₂ ω) * F ω ∂gffMeasure m₂ hm₂)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hL1_tot
      have hiN0 : Integrable (fun ω => Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω)) (gffMeasure m₂ hm₂) := by
        simpa using (integrable_exp_neg_dwActionCutoff_uniform m₂ hm₂ N hlam (bN N) c₂ zero_le_one).1
      have hiL0 : Integrable (fun ω => Real.exp (-dwAction m₂ hm₂ lam b₂ c₂ ω)) (gffMeasure m₂ hm₂) := by
        simpa using (integrable_exp_neg_dwAction m₂ hm₂ hlam b₂ c₂ zero_le_one).1
      have hiN : Integrable (fun ω => Real.exp (-dwActionCutoff m₂ N lam (bN N) c₂ ω) * F ω) (gffMeasure m₂ hm₂) :=
        hiN0.mono' ((Real.continuous_exp.measurable.comp (measurable_dwActionCutoff m₂ N lam (bN N) c₂).neg).mul hF_m).aestronglyMeasurable
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_of_le_one_right (Real.exp_pos _).le (hF_bd ω))
      have hiL : Integrable (fun ω => Real.exp (-dwAction m₂ hm₂ lam b₂ c₂ ω) * F ω) (gffMeasure m₂ hm₂) :=
        hiL0.mono' ((Real.continuous_exp.measurable.comp (measurable_dwAction m₂ hm₂ lam b₂ c₂).neg).mul hF_m).aestronglyMeasurable
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_of_le_one_right (Real.exp_pos _).le (hF_bd ω))
      rw [Real.norm_eq_abs, ← integral_sub hiN hiL]
      exact abs_integral_le_integral_abs.trans (integral_mono (hiN.sub hiL).abs (hiN0.sub hiL0).abs fun ω => by
        rw [← sub_mul, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hF_bd ω))
    exact (hZ_lim.inv₀ (dwPartition_pos m₂ hm₂ hlam b₂ c₂).ne').mul hnum_lim
  let N₀ : ℕ := I.sup fun k => max k.1.natAbs k.2.natAbs
  have hev : (fun N => ∫ ω, F ω ∂dwMeasureCutoff m₁ hm₁ N lam hlam b₁ c₁) =ᶠ[atTop]
      fun N => ∫ ω, F ω ∂dwMeasureCutoff m₂ hm₂ N lam hlam (bN N) c₂ :=
    (eventually_ge_atTop N₀).mono fun N hN => hfin_eq N F hF_m hF_bd fun ω₁ ω₂ heq => by
      have hmem : ω₁ ∈ A ↔ ω₂ ∈ A := by
        simp only [A, Set.mem_pi, Finset.mem_coe]
        refine forall₂_congr fun k hk => ?_
        have hkb : k ∈ box2D N := by
          have hle' : max k.1.natAbs k.2.natAbs ≤ N := (Finset.le_sup (f := fun j : ℤ × ℤ => max j.1.natAbs j.2.natAbs) hk).trans hN
          simp only [box2D, Finset.mem_product, Finset.mem_Icc]
          have h1 : k.1.natAbs ≤ N := le_trans (le_max_left _ _) hle'
          have h2 : k.2.natAbs ≤ N := le_trans (le_max_right _ _) hle'
          omega
        rw [heq k hkb]
      dsimp only [F]; by_cases h1 : ω₁ ∈ A
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hmem.mp h1)]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hmem.mpr h1)]
  have hint_eq := tendsto_nhds_unique (hlim1.congr' hev) hlim2
  simp only [F, integral_indicator hA_m, setIntegral_const, Measure.real_def, smul_eq_mul, mul_one] at hint_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hint_eq

end

end SymmetryPhysics.QFT2D.Phi42D
