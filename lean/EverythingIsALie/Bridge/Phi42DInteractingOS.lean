/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DMollification
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Interacting 2D Euclidean `φ⁴₂` Osterwalder–Schrader Reflection Positivity

Establishes exact Osterwalder–Schrader reflection positivity for the interacting 2D Euclidean
`φ⁴₂` theory on `T² = [0, 1]²` for every mass `m > 0` and every coupling `lam ≥ 0`:

1. **Half-space Wick action splitting (`wickActionPosRep`, `wickActionLimitRep_ae_split`):**
   proves `V = V_+ + Θ(V_+)` almost everywhere under `gffMeasure m hm`.
2. **Positive-time `L²`-closure membership (`wickActionPosRep_inPosTimeL2Closure`):**
   constructs the Hilbert-space Bochner integral `J_{N, δ} = ∫_{Q_δ} :φ_{N,δ}^4(x): dx` in
   `Lp ℝ 2 (gffMeasure m hm)`, proves `J_{N, δ} ∈ Kᗮᗮ = K` (the closed positive-time subspace)
   via `ContinuousLinearMap.integral_comp_comm`, and bounds `‖J_{N, δ} - V_{+, N}‖₂² → O((N+1)⁻¹)`
   via `inner_wickMoll_eq`, `inner_wickMoll_wickSmeared_eq`, and `integral_rectCov_pow4_sub_le`.
3. **Interacting `φ⁴₂` OS reflection positivity (`phi4_2d_os_reflection_positivity_unnorm`):**
   proves `exp (-lam * V_+) ∈ InPosTimeL2Closure` via Nelson's `L^p` integrability and Lipschitz
   truncation, then absorbs `exp (-lam * V_+)` into any bounded `F ∈ InPosTimeL2Closure`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Half-Space Wick Action `V_+` and Time-Reflection Splitting `V = V_+ + Θ(V_+)` -/

/-- Canonical measurable representative of the positive-time half-space Wick action
`V_+ = ∫_{[0,1/2]×[0,1]} :φ⁴(x): dx`. -/
def wickActionPosRep (m : ℝ) (hm : 0 < m) : GFFSample → ℝ :=
  wickSmearedLimitRep m hm measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)
theorem measurable_wickActionPosRep (m : ℝ) (hm : 0 < m) : Measurable (wickActionPosRep m hm) :=
  measurable_wickSmearedLimitRep m hm measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)
theorem wickActionPosRep_ae_eq (m : ℝ) (hm : 0 < m) :
    wickActionPosRep m hm =ᵐ[gffMeasure m hm]
      (wickSmearedLimit m hm (by omega : 1 ≤ 4) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) : GFFSample → ℝ) :=
  wickSmearedLimitRep_ae_eq m hm measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)
theorem memLp_wickActionPosRep (m : ℝ) (hm : 0 < m) : MemLp (wickActionPosRep m hm) 2 (gffMeasure m hm) :=
  (Lp.memLp _).ae_eq (wickActionPosRep_ae_eq m hm).symm

/-- **Exact time-reflection splitting of the continuum `φ⁴₂` interaction:**
`V = V_+ + V_+ ∘ Θ` almost everywhere under `gffMeasure m hm`. -/
theorem wickActionLimitRep_ae_split (m : ℝ) (hm : 0 < m) :
    wickActionLimitRep m hm =ᵐ[gffMeasure m hm]
      fun ω => wickActionPosRep m hm ω + wickActionPosRep m hm (gffTimeReflect ω) := by
  have htr_meas : Measurable timeReflect := (measurable_const.sub measurable_fst).prodMk measurable_snd
  have hsplit_N : ∀ N ω, wickAction m N 4 ω =
      wickSmeared m N 4 posHalfInd ω + wickSmeared m N 4 posHalfInd (gffTimeReflect ω) := fun N ω => by
    rw [wickSmeared_timeReflect m N 4 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)]
    unfold wickAction wickSmeared
    have hcont : Continuous (fun x : ℝ × ℝ => wickPoly 4 (gffVar m N) (gffCutoff N ω x)) :=
      (continuous_wickPoly 4 _).comp (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k))
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hcont.continuousOn
    have hint : ∀ (g : ℝ × ℝ → ℝ), Measurable g → (∀ x, |g x| ≤ 1) →
        IntegrableOn (fun x => wickPoly 4 (gffVar m N) (gffCutoff N ω x) * g x) unitSquare volume := fun g hg hbd =>
      (integrableOn_const (C := max C 0) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        (hcont.measurable.mul hg).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hbd x)).trans ((by simpa [Real.norm_eq_abs] using hC x hx : |_| ≤ C).trans (le_max_left _ _)))
    rw [← integral_add (hint posHalfInd measurable_posHalfInd abs_posHalfInd_le)
      (hint (fun x => posHalfInd (timeReflect x)) (measurable_posHalfInd.comp htr_meas) (fun x => abs_posHalfInd_le _))]
    have hzero : volume {x : ℝ × ℝ | x.1 = (1 / 2 : ℝ)} = 0 := by
      rw [show {x : ℝ × ℝ | x.1 = (1 / 2 : ℝ)} = {(1 / 2 : ℝ)} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_unitSquare,
      ae_restrict_of_ae (by rw [ae_iff]; simpa using hzero : ∀ᵐ x : ℝ × ℝ, x.1 ≠ (1 / 2 : ℝ))] with x hx hne
    rw [← mul_add, mul_one]; unfold posHalfInd timeReflect
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : x ∈ posHalfSquare := ⟨⟨hx.1.1, hlt.le⟩, hx.2⟩
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (fun h : (1 - x.1, x.2) ∈ posHalfSquare => by linarith [h.1.2])]; norm_num
    · have h2 : (1 - x.1, x.2) ∈ posHalfSquare := ⟨⟨by linarith [hx.1.2], by linarith⟩, hx.2⟩
      rw [Set.indicator_of_notMem (fun h : x ∈ posHalfSquare => by linarith [h.1.2]), Set.indicator_of_mem h2]; norm_num
  have hmem_pos := memLp_wickActionPosRep m hm
  have hmem_tr : MemLp (fun ω => wickActionPosRep m hm (gffTimeReflect ω)) 2 (gffMeasure m hm) :=
    hmem_pos.comp_measurePreserving (measurePreserving_gffTimeReflect m hm)
  have hL2_pos : Tendsto (fun N => ∫ ω, (wickSmeared m N 4 posHalfInd ω - wickActionPosRep m hm ω) ^ 2 ∂gffMeasure m hm)
      atTop (nhds 0) := by
    have heq : ∀ N, ∫ ω, (wickSmeared m N 4 posHalfInd ω - wickActionPosRep m hm ω) ^ 2 ∂gffMeasure m hm =
        ‖wickSmearedLp m hm N 4 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) -
          wickSmearedLimit m hm (by omega : 1 ≤ 4) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)‖ ^ 2 := fun N => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (wickSmearedLp m hm N 4 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x))
          (wickSmearedLimit m hm (by omega : 1 ≤ 4) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)),
        MemLp.coeFn_toLp (memLp_wickSmeared m hm N 4 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) 2 (by simp)),
        wickActionPosRep_ae_eq m hm] with ω hsub ha hb
      rw [hsub, Pi.sub_apply]; dsimp only [wickSmearedLp]; rw [ha, hb, RCLike.inner_apply, conj_trivial, sq]
    simp_rw [heq]
    simpa [sub_self] using (((tendsto_wickSmearedLp m hm (by omega : 1 ≤ 4) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)).sub
      (tendsto_const_nhds (x := wickSmearedLimit m hm (by omega : 1 ≤ 4) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)))).norm).pow 2
  have hmem_sum : MemLp (fun ω => wickActionPosRep m hm ω + wickActionPosRep m hm (gffTimeReflect ω)) 2 (gffMeasure m hm) :=
    hmem_pos.add hmem_tr
  have hL2_sum : Tendsto (fun N => wickActionLp m hm N 4) atTop
      (nhds (hmem_sum.toLp (fun ω => wickActionPosRep m hm ω + wickActionPosRep m hm (gffTimeReflect ω)))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL2_pos (ε ^ 2 / 4) (by positivity)
    refine ⟨N₀, fun N hN => ?_⟩; rw [dist_eq_norm]
    have hsq : ‖wickActionLp m hm N 4 - hmem_sum.toLp _‖ ^ 2 ≤
        4 * ∫ ω, (wickSmeared m N 4 posHalfInd ω - wickActionPosRep m hm ω) ^ 2 ∂gffMeasure m hm := by
      have heq : ‖wickActionLp m hm N 4 - hmem_sum.toLp _‖ ^ 2 =
          ∫ ω, (wickAction m N 4 ω - (wickActionPosRep m hm ω + wickActionPosRep m hm (gffTimeReflect ω))) ^ 2 ∂gffMeasure m hm := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (wickActionLp m hm N 4) (hmem_sum.toLp _),
          MemLp.coeFn_toLp (memLp_wickSmeared m hm N 4 (f := fun _ => (1 : ℝ)) measurable_const zero_le_one (fun _ _ => by norm_num) 2 (by simp)),
          hmem_sum.coeFn_toLp] with ω hsub ha hb
        rw [hsub, Pi.sub_apply]; dsimp only [wickActionLp, wickSmearedLp] at ha ⊢
        rw [ha, hb, RCLike.inner_apply, conj_trivial, sq]
        have hws1 : wickSmeared m N 4 (fun _ => 1) ω = wickAction m N 4 ω := by unfold wickAction wickSmeared; simp
        rw [hws1]
      rw [heq]
      have hws_m := memLp_wickSmeared m hm N 4 measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x) 2 (by simp)
      have hi1 : Integrable (fun ω => (wickSmeared m N 4 posHalfInd ω - wickActionPosRep m hm ω) ^ 2) (gffMeasure m hm) :=
        (hws_m.sub hmem_pos).integrable_sq
      have hi2 : Integrable (fun ω => (wickSmeared m N 4 posHalfInd (gffTimeReflect ω) - wickActionPosRep m hm (gffTimeReflect ω)) ^ 2) (gffMeasure m hm) :=
        ((hws_m.comp_measurePreserving (measurePreserving_gffTimeReflect m hm)).sub hmem_tr).integrable_sq
      have hi0 : Integrable (fun ω => (wickAction m N 4 ω - (wickActionPosRep m hm ω + wickActionPosRep m hm (gffTimeReflect ω))) ^ 2) (gffMeasure m hm) :=
        ((memLp_wickSmeared m hm N 4 measurable_const zero_le_one (fun _ _ => by simp) 2 (by simp)).sub hmem_sum).integrable_sq
      have htr_eq := integral_gffTimeReflect m hm (fun ω => (wickSmeared m N 4 posHalfInd ω - wickActionPosRep m hm ω) ^ 2)
      calc _ ≤ ∫ ω, 2 * ((wickSmeared m N 4 posHalfInd ω - wickActionPosRep m hm ω) ^ 2 +
                (wickSmeared m N 4 posHalfInd (gffTimeReflect ω) - wickActionPosRep m hm (gffTimeReflect ω)) ^ 2) ∂gffMeasure m hm :=
              integral_mono hi0 ((hi1.add hi2).const_mul 2) fun ω => by
                rw [hsplit_N N ω]
                nlinarith [sq_nonneg ((wickSmeared m N 4 posHalfInd ω - wickActionPosRep m hm ω) -
                  (wickSmeared m N 4 posHalfInd (gffTimeReflect ω) - wickActionPosRep m hm (gffTimeReflect ω)))]
        _ = 4 * ∫ ω, (wickSmeared m N 4 posHalfInd ω - wickActionPosRep m hm ω) ^ 2 ∂gffMeasure m hm := by
              rw [integral_const_mul, integral_add hi1 hi2, htr_eq]; ring
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
    nlinarith [norm_nonneg (wickActionLp m hm N 4 - hmem_sum.toLp _)]
  have hEq := tendsto_nhds_unique (tendsto_wickActionLp m hm (by omega : 1 ≤ 4)) hL2_sum
  exact (wickActionLimitRep_ae_eq m hm).trans ((by rw [hEq] : _ =ᵐ[gffMeasure m hm] _).trans hmem_sum.coeFn_toLp)

/-! ### 2. Closed Positive-Time Subspace `K` and `V_+ ∈ InPosTimeL2Closure` -/

private lemma posTimeSubmodule (m : ℝ) (hm : 0 < m) :
    ∃ K : Submodule ℝ (Lp ℝ 2 (gffMeasure m hm)),
      IsClosed (K : Set (Lp ℝ 2 (gffMeasure m hm))) ∧
      ∀ v : Lp ℝ 2 (gffMeasure m hm), v ∈ K ↔ InPosTimeL2Closure m hm (v : GFFSample → ℝ) := by
  have hlift : ∀ {u : Lp ℝ 2 (gffMeasure m hm)} {g : GFFSample → ℝ},
      (u : GFFSample → ℝ) =ᵐ[gffMeasure m hm] g → InPosTimeL2Closure m hm g → InPosTimeL2Closure m hm (u : GFFSample → ℝ) :=
    fun {u g} hae hg => ⟨Lp.memLp u, fun ε hε => by
      obtain ⟨H, hT, hlt⟩ := hg.2 ε hε
      have heq : ∫ ω, ((u : GFFSample → ℝ) ω - H ω) ^ 2 ∂gffMeasure m hm = ∫ ω, (g ω - H ω) ^ 2 ∂gffMeasure m hm :=
        integral_congr_ae (hae.mono fun ω hω => by dsimp only; rw [hω])
      exact ⟨H, hT, by rwa [heq]⟩⟩
  let K : Submodule ℝ (Lp ℝ 2 (gffMeasure m hm)) :=
    { carrier := {v | InPosTimeL2Closure m hm (v : GFFSample → ℝ)}
      zero_mem' := hlift (Lp.coeFn_zero ℝ 2 (gffMeasure m hm)) (inPosTimeL2Closure_of_trig m hm (isPosTimeTrig_const m hm 0))
      add_mem' := fun hu hv => hlift (Lp.coeFn_add _ _) (inPosTimeL2Closure_add m hm hu hv)
      smul_mem' := fun a {u} hu => hlift ((Lp.coeFn_smul a u).mono fun _ h => by simpa [Pi.smul_apply, smul_eq_mul] using h)
        (inPosTimeL2Closure_smul m hm a hu) }
  refine ⟨K, isClosed_iff_forall_filter.mpr fun v l _ hl hlim => ?_, fun _ => Iff.rfl⟩
  refine inPosTimeL2Closure_of_approx m hm (Lp.memLp v) fun ε hε => ?_
  obtain ⟨u, hu_dist, hu_mem⟩ := (Filter.Eventually.and (hlim (Metric.ball_mem_nhds v hε)) (Filter.le_principal_iff.mp hl)).exists
  refine ⟨(u : GFFSample → ℝ), hu_mem, ?_⟩
  have hsq : ∫ ω, ((v : GFFSample → ℝ) ω - (u : GFFSample → ℝ) ω) ^ 2 ∂gffMeasure m hm = ‖v - u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae ((Lp.coeFn_sub v u).mono fun ω hω => by dsimp only; rw [hω, Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq])
  rw [hsq, ← dist_eq_norm, dist_comm]; exact pow_lt_pow_left₀ hu_dist dist_nonneg (by norm_num)

private lemma setIntegral_prod_compact {A B : Set (ℝ × ℝ)} (hA : IsCompact A) (hB : IsCompact B)
    {F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} (hF : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => F p.1 p.2) :
    ∫ x in A, ∫ y in B, F x y = ∫ p in A ×ˢ B, F p.1 p.2 := by
  rw [Measure.volume_eq_prod]
  exact (setIntegral_prod (fun p : (ℝ × ℝ) × (ℝ × ℝ) => F p.1 p.2) (by
    rw [← Measure.volume_eq_prod]; exact hF.continuousOn.integrableOn_compact (hA.prod hB))).symm

private lemma strip_term_norm_le (m : ℝ) (hm : 0 < m) (N : ℕ) (x y : ℝ × ℝ) (k₁ : ℤ) :
    ‖∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹ *
      Real.cos (2 * Real.pi * ((k₁ : ℝ) * (x.1 - y.1) + (k₂ : ℝ) * (x.2 - y.2)))‖ ≤
      ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹ := by
  rw [Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k₂ _ => ?_)
  have hinv := inv_nonneg.mpr (gffEig_pos hm (k₁, k₂)).le
  rw [abs_mul, abs_of_nonneg hinv]; exact mul_le_of_le_one_right hinv (Real.abs_cos_le_one _)

private lemma continuous_stripCov (m : ℝ) (hm : 0 < m) (N : ℕ) :
    Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => stripCov m N p.1 p.2) :=
  continuous_tsum (fun k₁ => continuous_finsetSum _ fun k₂ _ => by fun_prop) (summable_strip_k1 m hm N)
    fun k₁ p => strip_term_norm_le m hm N p.1 p.2 k₁

private lemma continuous_mollCov (m : ℝ) (hm : 0 < m) (N : ℕ) (δ : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => mollCov m N δ p.1 p.2) :=
  continuous_tsum (fun k₁ => continuous_finsetSum _ fun k₂ _ => by fun_prop) (summable_strip_k1 m hm N)
    fun k₁ p => moll_term_norm_le m hm N δ p.1 p.2 k₁

private lemma volume_posHalfSquare_prod_ne_top : volume (posHalfSquare ×ˢ posHalfSquare) ≠ ∞ := by
  have h1 : volume posHalfSquare ≠ ∞ := by
    rw [posHalfSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_ne_top h1 h1

private lemma strip_cov_sub_le (m : ℝ) (hm : 0 < m) (N : ℕ) :
    (24 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (stripCov m N x y) ^ 4) -
      (24 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (gffCov m N x y) ^ 4) ≤
      wickConvConst m 4 * (∫ x in unitSquare, (posHalfInd x) ^ 2) * ((N : ℝ) + 1)⁻¹ := by
  set B := ∑' k₁ : ℤ, ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹
  have hrect_cont : ∀ K, Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (rectCov m (N + K) N p.1 p.2) ^ 4) := fun K =>
    (continuous_finsetSum _ fun k _ => by fun_prop).pow 4
  have hrect_bd : ∀ K x y, |(rectCov m (N + K) N x y) ^ 4| ≤ B ^ 4 := fun K x y => by
    rw [abs_pow]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4; unfold rectCov; rw [Finset.sum_product]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k₁ _ => by
      simpa [Real.norm_eq_abs] using strip_term_norm_le m hm N x y k₁)).trans
      ((summable_strip_k1 m hm N).sum_le_tsum _ fun _ _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (gffEig_pos hm _).le)
  have hpt : ∀ x y : ℝ × ℝ, Tendsto (fun K : ℕ => (rectCov m (N + K) N x y) ^ 4) atTop (nhds ((stripCov m N x y) ^ 4)) := fun x y =>
    (((tendsto_sum_Icc_of_summable (Summable.of_norm_bounded (f := fun k₁ : ℤ => ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹ *
      Real.cos (2 * Real.pi * ((k₁ : ℝ) * (x.1 - y.1) + (k₂ : ℝ) * (x.2 - y.2)))) (summable_strip_k1 m hm N) (strip_term_norm_le m hm N x y))).comp
        (tendsto_add_atTop_nat N)).congr fun K => by unfold rectCov; rw [Finset.sum_product, Nat.add_comm N K]; rfl).pow 4
  have hlim : Tendsto (fun K : ℕ => ∫ x in posHalfSquare, ∫ y in posHalfSquare, (rectCov m (N + K) N x y) ^ 4)
      atTop (nhds (∫ x in posHalfSquare, ∫ y in posHalfSquare, (stripCov m N x y) ^ 4)) := by
    have hp_c : IsCompact posHalfSquare := isCompact_Icc.prod isCompact_Icc
    simp_rw [fun K => setIntegral_prod_compact hp_c hp_c (F := fun x y => (rectCov m (N + K) N x y) ^ 4) (hrect_cont K),
      setIntegral_prod_compact hp_c hp_c (F := fun x y => (stripCov m N x y) ^ 4) ((continuous_stripCov m hm N).pow 4)]
    exact tendsto_integral_of_dominated_convergence (fun _ => B ^ 4) (fun K => (hrect_cont K).aestronglyMeasurable)
      (integrableOn_const volume_posHalfSquare_prod_ne_top) (fun K => Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hrect_bd K p.1 p.2)
      (Eventually.of_forall fun p => hpt p.1 p.2)
  exact le_of_tendsto ((hlim.const_mul 24).sub tendsto_const_nhds)
    (Eventually.of_forall fun K => integral_rectCov_pow4_sub_le m hm (Nat.le_add_right N K))

private lemma ae_posHalfSquare_interior_prod :
    ∀ᵐ p ∂(volume.restrict (posHalfSquare ×ˢ posHalfSquare)),
      (p.1 ∈ posHalfSquare ∧ 0 < p.1.1 ∧ p.1.1 < 1 / 2) ∧ (p.2 ∈ posHalfSquare ∧ 0 < p.2.1 ∧ p.2.1 < 1 / 2) := by
  have hae_int : ∀ᵐ x ∂(volume.restrict posHalfSquare), x ∈ posHalfSquare ∧ 0 < x.1 ∧ x.1 < 1 / 2 := by
    have hz : ∀ c : ℝ, volume {x : ℝ × ℝ | x.1 = c} = 0 := fun c => by
      rw [show {x : ℝ × ℝ | x.1 = c} = {c} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    filter_upwards [ae_restrict_mem measurableSet_posHalfSquare,
      ae_restrict_of_ae (by rw [ae_iff]; simpa using hz 0 : ∀ᵐ x : ℝ × ℝ, x.1 ≠ 0),
      ae_restrict_of_ae (by rw [ae_iff]; simpa using hz (1 / 2) : ∀ᵐ x : ℝ × ℝ, x.1 ≠ 1 / 2)] with x hx h0 h1
    exact ⟨hx, lt_of_le_of_ne hx.1.1 (Ne.symm h0), lt_of_le_of_ne hx.1.2 h1⟩
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hms : MeasurableSet {x : ℝ × ℝ | x ∈ posHalfSquare ∧ 0 < x.1 ∧ x.1 < 1 / 2} :=
    measurableSet_posHalfSquare.inter ((measurableSet_Ioi.preimage measurable_fst).inter (measurableSet_Iio.preimage measurable_fst))
  exact (Measure.ae_prod_iff_ae_ae (hms.prod hms)).mpr (by filter_upwards [hae_int] with x hx; filter_upwards [hae_int] with y hy; exact ⟨hx, hy⟩)

private lemma eventually_mem_Qδ {x : ℝ × ℝ} (hx : x ∈ posHalfSquare) (h0 : 0 < x.1) (h1 : x.1 < 1 / 2) :
    ∀ᶠ r : ℕ in atTop, x ∈ Set.Icc (((r : ℝ) + 5)⁻¹ / 2) (1 / 2 - ((r : ℝ) + 5)⁻¹ / 2) ×ˢ Set.Icc (0 : ℝ) 1 := by
  have ht : Tendsto (fun r : ℕ => ((r : ℝ) + 5)⁻¹ / 2) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).div_const 2
  filter_upwards [(tendsto_order.mp ht).2 (min x.1 (1 / 2 - x.1)) (lt_min h0 (by linarith))] with r hr
  exact ⟨⟨(hr.trans_le (min_le_left _ _)).le, by linarith [hr.trans_le (min_le_right _ _)]⟩, hx.2⟩

private lemma abs_mollCov_le (m : ℝ) (hm : 0 < m) (N : ℕ) (δ : ℝ) (x y : ℝ × ℝ) :
    |mollCov m N δ x y| ≤ ∑' k₁ : ℤ, ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹ := by
  rw [← Real.norm_eq_abs]; unfold mollCov
  have hs := (Summable.of_norm_bounded (f := fun k₁ : ℤ => ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (sincWeight δ k₁) ^ 2 *
    (gffEig m (k₁, k₂))⁻¹ * Real.cos (2 * Real.pi * ((k₁ : ℝ) * (x.1 - y.1) + (k₂ : ℝ) * (x.2 - y.2))))
    (summable_strip_k1 m hm N) (moll_term_norm_le m hm N δ x y)).norm
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (moll_term_norm_le m hm N δ x y) (summable_strip_k1 m hm N))

private lemma tendsto_mollCov_pt (m : ℝ) (hm : 0 < m) (N : ℕ) (x y : ℝ × ℝ) :
    Tendsto (fun r : ℕ => (mollCov m N (((r : ℝ) + 5)⁻¹) x y) ^ 4) atTop (nhds ((stripCov m N x y) ^ 4)) := by
  suffices h : Tendsto (fun r : ℕ => mollCov m N (((r : ℝ) + 5)⁻¹) x y) atTop (nhds (stripCov m N x y)) from h.pow 4
  let g : ℤ → ℝ := fun k₁ => ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹
  let f : ℕ → ℤ → ℝ := fun r k₁ => ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (sincWeight (((r : ℝ) + 5)⁻¹) k₁) ^ 2 *
    (gffEig m (k₁, k₂))⁻¹ * Real.cos (2 * Real.pi * ((k₁ : ℝ) * (x.1 - y.1) + (k₂ : ℝ) * (x.2 - y.2)))
  let F : ℤ → ℝ := fun k₁ => ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹ *
    Real.cos (2 * Real.pi * ((k₁ : ℝ) * (x.1 - y.1) + (k₂ : ℝ) * (x.2 - y.2)))
  have hg : Summable g := summable_strip_k1 m hm N
  have hf_sum : ∀ r, Summable (f r) := fun r => Summable.of_norm_bounded hg (moll_term_norm_le m hm N (((r : ℝ) + 5)⁻¹) x y)
  have hF_sum : Summable F := Summable.of_norm_bounded hg (strip_term_norm_le m hm N x y)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (tendsto_sum_Icc_of_summable hg) (ε / 4) (by positivity)
  have htail_g : (∑' k₁ : ℤ, g k₁) - ∑ k₁ ∈ Finset.Icc (-(K : ℤ)) K, g k₁ < ε / 4 := by
    have h1 := hK K le_rfl; rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (hg.sum_le_tsum _ fun _ _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (gffEig_pos hm _).le))] at h1; exact h1
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp (tendsto_finsetSum (Finset.Icc (-(K : ℤ)) K) fun k₁ _ =>
    tendsto_finsetSum (Finset.Icc (-(N : ℤ)) N) fun k₂ _ => by
      simpa only [one_pow, one_mul] using (((tendsto_sincWeight k₁).pow 2).mul_const ((gffEig m (k₁, k₂))⁻¹)).mul_const
        (Real.cos (2 * Real.pi * ((k₁ : ℝ) * (x.1 - y.1) + (k₂ : ℝ) * (x.2 - y.2))))) (ε / 2) (by positivity)
  refine ⟨R, fun r hr => ?_⟩; rw [Real.dist_eq]; change |(∑' k₁, f r k₁) - ∑' k₁, F k₁| < ε
  let C : Set ℤ := (↑(Finset.Icc (-(K : ℤ)) K) : Set ℤ)ᶜ
  have hcompl_bd : |∑' k₁ : C, (f r k₁.1 - F k₁.1)| ≤ 2 * ((∑' k₁, g k₁) - ∑ k₁ ∈ Finset.Icc (-(K : ℤ)) K, g k₁) := by
    rw [← Real.norm_eq_abs]; have hcs := (((hf_sum r).sub hF_sum).subtype C).norm
    have h1 : ‖∑' k₁ : C, (f r k₁.1 - F k₁.1)‖ ≤ ∑' k₁ : C, (2 * g k₁.1) :=
      (norm_tsum_le_tsum_norm hcs).trans (hcs.tsum_le_tsum (fun k => (norm_sub_le _ _).trans
        (by linarith [moll_term_norm_le m hm N (((r : ℝ) + 5)⁻¹) x y k.1, strip_term_norm_le m hm N x y k.1])) ((hg.subtype C).mul_left 2))
    have hsum_g : (∑ x ∈ Finset.Icc (-(K : ℤ)) K, g x) + ∑' x : C, g x.1 = ∑' x : ℤ, g x :=
      hg.sum_add_tsum_compl (s := Finset.Icc (-(K : ℤ)) K)
    rw [tsum_mul_left] at h1; linarith
  have hfin_lt : |∑ k₁ ∈ Finset.Icc (-(K : ℤ)) K, (f r k₁ - F k₁)| < ε / 2 := by rw [Finset.sum_sub_distrib]; simpa [Real.dist_eq] using hR r hr
  rw [← (hf_sum r).tsum_sub hF_sum, ← ((hf_sum r).sub hF_sum).sum_add_tsum_compl (s := Finset.Icc (-(K : ℤ)) K)]
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma tendsto_mollCov_integral (m : ℝ) (hm : 0 < m) (N : ℕ) :
    Tendsto (fun r : ℕ =>
      let δ := ((r : ℝ) + 5)⁻¹; let Q := Set.Icc (δ / 2) (1 / 2 - δ / 2) ×ˢ Set.Icc (0 : ℝ) 1
      ∫ x in Q, ∫ y in Q, (mollCov m N δ x y) ^ 4)
      atTop (nhds (∫ x in posHalfSquare, ∫ y in posHalfSquare, (stripCov m N x y) ^ 4)) := by
  set B := ∑' k₁ : ℤ, ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (gffEig_pos hm _).le
  let δseq : ℕ → ℝ := fun r => ((r : ℝ) + 5)⁻¹
  have hδ0 : ∀ r, 0 < δseq r := fun r => by dsimp [δseq]; positivity
  let Qδ : ℕ → Set (ℝ × ℝ) := fun r => Set.Icc (δseq r / 2) (1 / 2 - δseq r / 2) ×ˢ Set.Icc (0 : ℝ) 1
  have hQ_sub : ∀ r, Qδ r ⊆ posHalfSquare := fun r x hx => ⟨⟨by linarith [hx.1.1, hδ0 r], by linarith [hx.1.2, hδ0 r]⟩, hx.2⟩
  have hQ_meas : ∀ r, MeasurableSet (Qδ r) := fun _ => measurableSet_Icc.prod measurableSet_Icc
  have hprod_r : ∀ r, ∫ x in Qδ r, ∫ y in Qδ r, (mollCov m N (δseq r) x y) ^ 4 =
      ∫ p in posHalfSquare ×ˢ posHalfSquare, (Qδ r ×ˢ Qδ r).indicator (fun p => (mollCov m N (δseq r) p.1 p.2) ^ 4) p := fun r => by
    have hQc : IsCompact (Qδ r) := isCompact_Icc.prod isCompact_Icc
    rw [setIntegral_prod_compact hQc hQc (F := fun x y => (mollCov m N (δseq r) x y) ^ 4) ((continuous_mollCov m hm N (δseq r)).pow 4),
      ← integral_indicator ((hQ_meas r).prod (hQ_meas r)), ← integral_indicator (measurableSet_posHalfSquare.prod measurableSet_posHalfSquare)]
    congr 1; ext p; by_cases hp : p ∈ Qδ r ×ˢ Qδ r
    · simp [hp, hQ_sub r hp.1, hQ_sub r hp.2]
    · by_cases hp2 : p ∈ posHalfSquare ×ˢ posHalfSquare <;> simp [hp, hp2]
  have hp_c : IsCompact posHalfSquare := isCompact_Icc.prod isCompact_Icc
  simp_rw [show ∀ r : ℕ, (let δ := ((r : ℝ) + 5)⁻¹; let Q := Set.Icc (δ / 2) (1 / 2 - δ / 2) ×ˢ Set.Icc (0 : ℝ) 1;
      ∫ x in Q, ∫ y in Q, (mollCov m N δ x y) ^ 4) =
      ∫ p in posHalfSquare ×ˢ posHalfSquare, (Qδ r ×ˢ Qδ r).indicator (fun p => (mollCov m N (δseq r) p.1 p.2) ^ 4) p from hprod_r,
    setIntegral_prod_compact hp_c hp_c (F := fun x y => (stripCov m N x y) ^ 4) ((continuous_stripCov m hm N).pow 4)]
  refine tendsto_integral_of_dominated_convergence (fun _ => B ^ 4)
    (fun r => (((continuous_mollCov m hm N (δseq r)).pow 4).measurable.indicator ((hQ_meas r).prod (hQ_meas r))).aestronglyMeasurable)
    (integrableOn_const volume_posHalfSquare_prod_ne_top) (fun r => Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; by_cases hp : p ∈ Qδ r ×ˢ Qδ r
      · simp only [Set.indicator_of_mem hp, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_mollCov_le m hm N (δseq r) p.1 p.2) 4
      · simp [hp]; positivity) ?_
  filter_upwards [ae_posHalfSquare_interior_prod] with p ⟨⟨hx, hx0, hx1⟩, ⟨hy, hy0, hy1⟩⟩
  exact (tendsto_mollCov_pt m hm N p.1 p.2).congr'
    (((eventually_mem_Qδ hx hx0 hx1).and (eventually_mem_Qδ hy hy0 hy1)).mono fun r ⟨h1, h2⟩ => (Set.indicator_of_mem (Set.mk_mem_prod h1 h2) _).symm)

private lemma tendsto_mollCrossCov_integral (m : ℝ) (hm : 0 < m) (N : ℕ) :
    Tendsto (fun r : ℕ =>
      let δ := ((r : ℝ) + 5)⁻¹; let Q := Set.Icc (δ / 2) (1 / 2 - δ / 2) ×ˢ Set.Icc (0 : ℝ) 1
      ∫ x in Q, ∫ y in posHalfSquare, (mollCrossCov m N δ x y) ^ 4)
      atTop (nhds (∫ x in posHalfSquare, ∫ y in posHalfSquare, (gffCov m N x y) ^ 4)) := by
  set B := ∑' k₁ : ℤ, ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (gffEig_pos hm _).le
  let δseq : ℕ → ℝ := fun r => ((r : ℝ) + 5)⁻¹
  have hδ0 : ∀ r, 0 < δseq r := fun r => by dsimp [δseq]; positivity
  let Qδ : ℕ → Set (ℝ × ℝ) := fun r => Set.Icc (δseq r / 2) (1 / 2 - δseq r / 2) ×ˢ Set.Icc (0 : ℝ) 1
  have hQ_sub : ∀ r, Qδ r ⊆ posHalfSquare := fun r x hx => ⟨⟨by linarith [hx.1.1, hδ0 r], by linarith [hx.1.2, hδ0 r]⟩, hx.2⟩
  have hQ_meas : ∀ r, MeasurableSet (Qδ r) := fun _ => measurableSet_Icc.prod measurableSet_Icc
  have hcross_cont : ∀ r, Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (mollCrossCov m N (δseq r) p.1 p.2) ^ 4) := fun r =>
    (continuous_finsetSum _ fun k _ => by fun_prop).pow 4
  have hgff_cont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (gffCov m N p.1 p.2) ^ 4) :=
    (continuous_finsetSum _ fun k _ => by fun_prop).pow 4
  have hcross_bd : ∀ r x y, |mollCrossCov m N (δseq r) x y| ≤ B := fun r x y => by
    unfold mollCrossCov
    calc |∑ k ∈ box2D N, _| ≤ ∑ k ∈ box2D N, (gffEig m k)⁻¹ := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ => by
            have hinv := inv_nonneg.mpr (gffEig_pos hm k).le; rw [abs_mul, abs_mul, abs_of_nonneg hinv]
            exact (mul_le_mul (mul_le_mul_of_nonneg_right (abs_sincWeight_le_one _ _) hinv) (Real.abs_cos_le_one _) (abs_nonneg _) (by linarith)).trans_eq (by ring))
      _ = ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N, ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹ := by unfold box2D; rw [Finset.sum_product]
      _ ≤ B := (summable_strip_k1 m hm N).sum_le_tsum _ fun _ _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (gffEig_pos hm _).le
  have hp_c : IsCompact posHalfSquare := isCompact_Icc.prod isCompact_Icc
  have hprod_r : ∀ r, ∫ x in Qδ r, ∫ y in posHalfSquare, (mollCrossCov m N (δseq r) x y) ^ 4 =
      ∫ p in posHalfSquare ×ˢ posHalfSquare, (Qδ r ×ˢ posHalfSquare).indicator (fun p => (mollCrossCov m N (δseq r) p.1 p.2) ^ 4) p := fun r => by
    rw [setIntegral_prod_compact (isCompact_Icc.prod isCompact_Icc) hp_c (F := fun x y => (mollCrossCov m N (δseq r) x y) ^ 4) (hcross_cont r),
      ← integral_indicator ((hQ_meas r).prod measurableSet_posHalfSquare), ← integral_indicator (measurableSet_posHalfSquare.prod measurableSet_posHalfSquare)]
    congr 1; ext p; by_cases hp : p ∈ Qδ r ×ˢ posHalfSquare
    · simp [hp, hQ_sub r hp.1, hp.2]
    · by_cases hp2 : p ∈ posHalfSquare ×ˢ posHalfSquare <;> simp [hp, hp2]
  simp_rw [show ∀ r : ℕ, (let δ := ((r : ℝ) + 5)⁻¹; let Q := Set.Icc (δ / 2) (1 / 2 - δ / 2) ×ˢ Set.Icc (0 : ℝ) 1;
      ∫ x in Q, ∫ y in posHalfSquare, (mollCrossCov m N δ x y) ^ 4) =
      ∫ p in posHalfSquare ×ˢ posHalfSquare, (Qδ r ×ˢ posHalfSquare).indicator (fun p => (mollCrossCov m N (δseq r) p.1 p.2) ^ 4) p from hprod_r,
    setIntegral_prod_compact hp_c hp_c (F := fun x y => (gffCov m N x y) ^ 4) hgff_cont]
  refine tendsto_integral_of_dominated_convergence (fun _ => B ^ 4)
    (fun r => ((hcross_cont r).measurable.indicator ((hQ_meas r).prod measurableSet_posHalfSquare)).aestronglyMeasurable)
    (integrableOn_const volume_posHalfSquare_prod_ne_top) (fun r => Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; by_cases hp : p ∈ Qδ r ×ˢ posHalfSquare
      · simp only [Set.indicator_of_mem hp, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hcross_bd r p.1 p.2) 4
      · simp [hp]; positivity) ?_
  filter_upwards [ae_posHalfSquare_interior_prod] with p ⟨⟨hx, hx0, hx1⟩, ⟨hy, _, _⟩⟩
  have hc_pt : Tendsto (fun r => (mollCrossCov m N (δseq r) p.1 p.2) ^ 4) atTop (nhds ((gffCov m N p.1 p.2) ^ 4)) :=
    (tendsto_finsetSum _ fun k _ => by
      simpa only [one_mul] using ((tendsto_sincWeight k.1).mul_const ((gffEig m k)⁻¹)).mul_const
        (Real.cos (2 * Real.pi * ((k.1 : ℝ) * (p.1.1 - p.2.1) + (k.2 : ℝ) * (p.1.2 - p.2.2))))).pow 4
  exact hc_pt.congr' ((eventually_mem_Qδ hx hx0 hx1).mono fun r hr => (Set.indicator_of_mem (Set.mk_mem_prod hr hy) _).symm)

private lemma strip_moll_approx (m : ℝ) (hm : 0 < m) (N : ℕ) {η : ℝ}
    (hη : wickConvConst m 4 * (∫ x in unitSquare, (posHalfInd x) ^ 2) * ((N : ℝ) + 1)⁻¹ < η) :
    ∃ r : ℕ,
      let δ := ((r : ℝ) + 5)⁻¹
      let Q := Set.Icc (δ / 2) (1 / 2 - δ / 2) ×ˢ Set.Icc (0 : ℝ) 1
      (24 * ∫ x in Q, ∫ y in Q, (mollCov m N δ x y) ^ 4) -
        2 * (24 * ∫ x in Q, ∫ y in posHalfSquare, (mollCrossCov m N δ x y) ^ 4) +
        (24 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (gffCov m N x y) ^ 4) < η := by
  have hlim_r := (((tendsto_mollCov_integral m hm N).const_mul 24).sub
    (((tendsto_mollCrossCov_integral m hm N).const_mul 24).const_mul 2)).add
    (tendsto_const_nhds (x := 24 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (gffCov m N x y) ^ 4))
  rw [show (24 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (stripCov m N x y) ^ 4) -
      2 * (24 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (gffCov m N x y) ^ 4) +
      (24 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (gffCov m N x y) ^ 4) =
      (24 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (stripCov m N x y) ^ 4) -
      (24 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (gffCov m N x y) ^ 4) by ring] at hlim_r
  exact ((tendsto_order.mp hlim_r).2 η ((strip_cov_sub_le m hm N).trans_lt hη)).exists

/-- **Positive-time `L²`-closure membership of the half-space Wick action `V_+`.** -/
theorem wickActionPosRep_inPosTimeL2Closure (m : ℝ) (hm : 0 < m) :
    InPosTimeL2Closure m hm (wickActionPosRep m hm) := by
  obtain ⟨K, hK_closed, hK_mem⟩ := posTimeSubmodule m hm
  have hK_orth : Kᗮᗮ = K := by
    rw [K.orthogonal_orthogonal_eq_closure]
    exact SetLike.coe_injective (by rw [Submodule.topologicalClosure_coe, hK_closed.closure_eq])
  refine inPosTimeL2Closure_of_approx m hm (memLp_wickActionPosRep m hm) fun ε hε => ?_
  set K₄ : ℝ := wickConvConst m 4 * (∫ x in unitSquare, (posHalfInd x) ^ 2)
  have hK₄ : 0 ≤ K₄ := mul_nonneg (wickConvConst_nonneg m hm 4) (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨N, hN⟩ := exists_nat_gt (16 * K₄ / ε ^ 2)
  have htail_lt : K₄ * ((N : ℝ) + 1)⁻¹ < ε ^ 2 / 16 := by
    have hN1 : 16 * K₄ / ε ^ 2 < (N : ℝ) + 1 := lt_trans hN (by linarith)
    rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hN1
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]; linarith
  obtain ⟨r, hr⟩ := strip_moll_approx m hm N (η := ε ^ 2 / 8) (htail_lt.trans (by nlinarith [sq_pos_of_pos hε]))
  set δ : ℝ := ((r : ℝ) + 5)⁻¹
  have hδ0 : 0 < δ := by positivity
  have hδ4 : δ < 1 / 4 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) r]
  let Q : Set (ℝ × ℝ) := Set.Icc (δ / 2) (1 / 2 - δ / 2) ×ˢ Set.Icc (0 : ℝ) 1
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hmoll_cont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => mollCov m N δ p.1 p.2) :=
    continuous_tsum (fun k₁ => continuous_finsetSum _ fun k₂ _ => by fun_prop) (summable_strip_k1 m hm N)
      fun k₁ p => moll_term_norm_le m hm N δ p.1 p.2 k₁
  let Φ : ℝ × ℝ → Lp ℝ 2 (gffMeasure m hm) := fun x =>
    if hx : x.1 ∈ Set.Icc (δ / 2) (1 / 2 - δ / 2) then
      (tendsto_wickMollCutoffLp m hm N δ hδ0 hδ4 x hx).choose.toLp _
    else 0
  have hΦ_cont : ContinuousOn Φ Q := by
    rw [Metric.continuousOn_iff]; intro x hx γ hγ
    have hcont_y : Continuous (fun y : ℝ × ℝ => 48 * ((mollVar m N δ) ^ 4 - (mollCov m N δ x y) ^ 4)) :=
      ((continuous_const.sub ((hmoll_cont.comp (continuous_const.prodMk continuous_id)).pow 4)).const_mul 48)
    have hval0 : 48 * ((mollVar m N δ) ^ 4 - (mollCov m N δ x x) ^ 4) = 0 := by unfold mollVar mollCov; simp
    obtain ⟨η, hη, hη_lt⟩ := Metric.continuousAt_iff.mp hcont_y.continuousAt (γ ^ 2) (sq_pos_of_pos hγ)
    refine ⟨η, hη, fun y hy hxy => ?_⟩; rw [dist_eq_norm]
    have hsq : ‖Φ y - Φ x‖ ^ 2 = 48 * ((mollVar m N δ) ^ 4 - (mollCov m N δ x y) ^ 4) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (Φ x)]
      simp only [Φ, dif_pos hy.1, dif_pos hx.1, inner_wickMoll_eq]
      have hxx : mollCov m N δ x x = mollVar m N δ := by unfold mollVar mollCov; simp
      have hyy : mollCov m N δ y y = mollVar m N δ := by unfold mollVar mollCov; simp
      rw [hxx, hyy]; ring
    have hlt := hη_lt hxy; rw [hval0, Real.dist_eq, sub_zero, ← hsq, abs_of_nonneg (sq_nonneg _)] at hlt
    nlinarith [norm_nonneg (Φ y - Φ x)]
  have hΦ_int : IntegrableOn Φ Q volume := hΦ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  let J : Lp ℝ 2 (gffMeasure m hm) := ∫ x in Q, Φ x
  have hΦ_in_K : ∀ x ∈ Q, Φ x ∈ K := fun x hx => by
    rw [hK_mem]; simp only [Φ, dif_pos hx.1]
    have hmem_x := (tendsto_wickMollCutoffLp m hm N δ hδ0 hδ4 x hx.1).choose
    have hpoly_in : InPosTimeL2Closure m hm (fun ω => wickPoly 4 (mollVar m N δ) (phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx.1) ω)) := by
      rw [show (fun ω => wickPoly 4 (mollVar m N δ) (phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx.1) ω)) =
          fun ω => ((phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx.1) ω) ^ 4 +
            ((-6 * mollVar m N δ) * (phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx.1) ω) ^ 2)) +
            3 * (mollVar m N δ) ^ 2 from funext fun _ => by rw [wickPoly_four]; ring]
      exact inPosTimeL2Closure_add m hm (inPosTimeL2Closure_add m hm
        (inPosTimeL2Closure_phiSmearedPos_pow m hm _ 4)
        (inPosTimeL2Closure_smul m hm _ (inPosTimeL2Closure_phiSmearedPos_pow m hm _ 2)))
        (inPosTimeL2Closure_of_trig m hm (isPosTimeTrig_const m hm _))
    refine ⟨Lp.memLp _, fun γ hγ => ?_⟩
    obtain ⟨H, hT, hlt⟩ := hpoly_in.2 γ hγ
    have heq : ∫ ω, ((hmem_x.toLp _ : Lp ℝ 2 (gffMeasure m hm)) ω - H ω) ^ 2 ∂gffMeasure m hm =
        ∫ ω, (wickPoly 4 (mollVar m N δ) (phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx.1) ω) - H ω) ^ 2 ∂gffMeasure m hm :=
      integral_congr_ae (hmem_x.coeFn_toLp.mono fun ω hω => by simp [hω])
    exact ⟨H, hT, by rwa [heq]⟩
  have hJ_in_K : J ∈ K := by
    rw [← hK_orth, Submodule.mem_orthogonal]; intro u hu
    have hcomm := (innerSL ℝ u).integral_comp_comm hΦ_int
    simp only [innerSL_apply_apply] at hcomm
    rw [← hcomm]; exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal K u).mp hu (Φ x) (hΦ_in_K x hx)
  let VN := wickSmearedLp m hm N 4 measurable_posHalfInd zero_le_one (fun z _ => abs_posHalfInd_le z)
  have hJV : inner ℝ J VN = 24 * ∫ x in Q, ∫ y in posHalfSquare, (mollCrossCov m N δ x y) ^ 4 := by
    rw [real_inner_comm]
    have hcomm := (innerSL ℝ VN).integral_comp_comm hΦ_int
    simp only [innerSL_apply_apply] at hcomm; rw [← hcomm, ← integral_const_mul]
    refine setIntegral_congr_fun hQ_meas fun x hx => ?_
    rw [real_inner_comm]; simp only [Φ, dif_pos hx.1]; exact inner_wickMoll_wickSmeared_eq m hm N δ hδ0 hδ4 x hx.1
  have hJJ : inner ℝ J J = 24 * ∫ x in Q, ∫ y in Q, (mollCov m N δ x y) ^ 4 := by
    have hcomm1 := (innerSL ℝ J).integral_comp_comm hΦ_int
    simp only [innerSL_apply_apply] at hcomm1; rw [← hcomm1, ← integral_const_mul]
    refine setIntegral_congr_fun hQ_meas fun x hx => ?_
    rw [real_inner_comm]
    have hcomm2 := (innerSL ℝ (Φ x)).integral_comp_comm hΦ_int
    simp only [innerSL_apply_apply] at hcomm2; rw [← hcomm2, ← integral_const_mul]
    refine setIntegral_congr_fun hQ_meas fun y hy => ?_
    simp only [Φ, dif_pos hx.1, dif_pos hy.1]; exact inner_wickMoll_eq m hm N δ hδ0 hδ4 x y hx.1 hy.1
  have hVV : inner ℝ VN VN = 24 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (gffCov m N x y) ^ 4 := by
    rw [L2.inner_def]
    have heq : ∫ ω, inner ℝ (VN ω) (VN ω) ∂gffMeasure m hm = ∫ ω, (wickSmeared m N 4 posHalfInd ω) ^ 2 ∂gffMeasure m hm :=
      integral_congr_ae ((MemLp.coeFn_toLp (memLp_wickSmeared m hm N 4 measurable_posHalfInd zero_le_one
        (fun z _ => abs_posHalfInd_le z) 2 (by simp))).mono fun ω hω => by
          dsimp only [VN, wickSmearedLp] at hω ⊢; rw [hω, RCLike.inner_apply, conj_trivial, sq])
    rw [heq]
    have hm4 := integral_wickSmeared_mul m hm (le_refl N) 4 4 measurable_posHalfInd measurable_posHalfInd zero_le_one zero_le_one
      (fun x _ => abs_posHalfInd_le x) (fun x _ => abs_posHalfInd_le x)
    simp only [↓reduceIte, ← sq] at hm4; rw [hm4, show ((4 : ℕ).factorial : ℝ) = 24 by norm_num]; congr 1
    have hpos_int : ∀ F : ℝ × ℝ → ℝ, ∫ y in unitSquare, F y * posHalfInd y = ∫ y in posHalfSquare, F y := fun F => by
      rw [← integral_indicator measurableSet_unitSquare, ← integral_indicator measurableSet_posHalfSquare]
      congr 1; ext y; unfold posHalfInd; by_cases hp : y ∈ posHalfSquare
      · have hu : y ∈ unitSquare := ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩; simp [hp, hu]
      · by_cases hu : y ∈ unitSquare <;> simp [hp, hu]
    simp_rw [show ∀ x : ℝ × ℝ, ∫ y in unitSquare, (gffCov m N x y) ^ 4 * (posHalfInd x * posHalfInd y) =
        posHalfInd x * ∫ y in posHalfSquare, (gffCov m N x y) ^ 4 from fun x => by
      rw [show (fun y => (gffCov m N x y) ^ 4 * (posHalfInd x * posHalfInd y)) =
          fun y => posHalfInd x * ((gffCov m N x y) ^ 4 * posHalfInd y) from funext fun _ => by ring, integral_const_mul, hpos_int],
      mul_comm (posHalfInd _)]; exact hpos_int _
  have hJVN : ‖J - VN‖ ^ 2 < ε ^ 2 / 8 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm J VN, hJJ, hJV, hVV]; linarith [hr]
  refine ⟨(J : GFFSample → ℝ), (hK_mem J).mp hJ_in_K, ?_⟩
  let Vlim := wickSmearedLimit m hm (by omega : 1 ≤ 4) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)
  rw [show ∫ ω, (wickActionPosRep m hm ω - (J : GFFSample → ℝ) ω) ^ 2 ∂gffMeasure m hm = ‖Vlim - J‖ ^ 2 by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub Vlim J, wickActionPosRep_ae_eq m hm] with ω hsub hrep
    rw [hsub, Pi.sub_apply, hrep, RCLike.inner_apply, conj_trivial, sq]]
  have h1 : ‖Vlim - VN‖ ^ 2 < ε ^ 2 / 16 := by
    rw [norm_sub_rev]
    exact (norm_sq_wickSmearedLp_sub_limit_le m hm N (by omega : 1 ≤ 4) measurable_posHalfInd zero_le_one (fun x _ => abs_posHalfInd_le x)).trans_lt htail_lt
  have htri : ‖Vlim - J‖ ≤ ‖Vlim - VN‖ + ‖J - VN‖ := by simpa [norm_sub_rev VN J] using norm_sub_le_norm_sub_add_norm_sub Vlim VN J
  nlinarith [norm_nonneg (Vlim - J), norm_nonneg (Vlim - VN), norm_nonneg (J - VN), sq_nonneg (‖Vlim - VN‖ - ‖J - VN‖), sq_pos_of_pos hε]

/-! ### 3. Exponential Weight `exp(-lam V_+) ∈ InPosTimeL2Closure` & Interacting OS RP -/

/-- For every `m > 0` and `lam ≥ 0`, `exp (-lam * V_+) ∈ InPosTimeL2Closure`. -/
theorem exp_neg_wickActionPosRep_inPosTimeL2Closure (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) :
    InPosTimeL2Closure m hm (fun ω => Real.exp (-lam * wickActionPosRep m hm ω)) := by
  have hmem_exp : MemLp (fun ω => Real.exp (-lam * wickActionPosRep m hm ω)) 2 (gffMeasure m hm) := by
    have hm_exp : AEStronglyMeasurable (fun ω => Real.exp (-lam * wickActionPosRep m hm ω)) (gffMeasure m hm) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_wickActionPosRep m hm))).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm_exp]
    have h2 := integrable_exp_neg_wickSmearedLimit m hm measurable_posHalfInd zero_le_one
      (fun x _ => abs_posHalfInd_le x) (fun x _ => posHalfInd_nonneg x) (fun x _ => posHalfInd_le_one x) (by linarith : 0 ≤ 2 * lam)
    refine h2.1.congr (Eventually.of_forall fun ω => ?_)
    dsimp only [wickActionPosRep]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have htrunc_in : ∀ R : ℕ, InPosTimeL2Closure m hm (fun ω => Real.exp (-lam * max (wickActionPosRep m hm ω) (-(R : ℝ)))) := fun R => by
    refine inPosTimeL2Closure_comp_lipschitz_bdd m hm (wickActionPosRep_inPosTimeL2Closure m hm)
      (ψ := fun t => Real.exp (-lam * max t (-(R : ℝ)))) (L := lam * Real.exp (lam * (R : ℝ)))
      (M := Real.exp (lam * (R : ℝ))) (by positivity) (fun x y => ?_) (fun x => ?_)
    · have hexp_lip : ∀ a b : ℝ, a ≤ lam * (R : ℝ) → b ≤ lam * (R : ℝ) →
          |Real.exp a - Real.exp b| ≤ Real.exp (lam * (R : ℝ)) * |a - b| := by
        have hone : ∀ u v : ℝ, u ≤ v → v ≤ lam * (R : ℝ) → Real.exp v - Real.exp u ≤ Real.exp (lam * (R : ℝ)) * (v - u) := fun u v huv hv => by
          rw [show Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) by rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
          exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u - v)]) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv) (by linarith))
        intro a b ha hb; rcases le_total a b with hab | hba
        · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]; exact hone a b hab hb
        · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)), abs_of_nonneg (sub_nonneg.mpr hba)]; exact hone b a hba ha
      refine (hexp_lip _ _ (by nlinarith [le_max_right x (-(R : ℝ))]) (by nlinarith [le_max_right y (-(R : ℝ))])).trans ?_
      rw [show -lam * max x (-(R : ℝ)) - (-lam * max y (-(R : ℝ))) = (-lam) * (max x (-(R : ℝ)) - max y (-(R : ℝ))) by ring,
        abs_mul, abs_neg, abs_of_nonneg hlam]
      have hmax_le : ∀ u v : ℝ, max u (-(R : ℝ)) - max v (-(R : ℝ)) ≤ |u - v| := fun u v =>
        sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left v (-(R : ℝ)), le_abs_self (u - v)])
          (by linarith [le_max_right v (-(R : ℝ)), abs_nonneg (u - v)]))
      have hmax_lip : |max x (-(R : ℝ)) - max y (-(R : ℝ))| ≤ |x - y| :=
        abs_le.mpr ⟨by linarith [hmax_le y x, abs_sub_comm y x], hmax_le x y⟩
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax_lip hlam) (Real.exp_pos (lam * (R : ℝ))).le]
    · rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by nlinarith [le_max_right x (-(R : ℝ))])
  refine inPosTimeL2Closure_of_approx m hm hmem_exp fun ε hε => ?_
  have hdom : Tendsto (fun R : ℕ => ∫ ω, (Real.exp (-lam * wickActionPosRep m hm ω) -
      Real.exp (-lam * max (wickActionPosRep m hm ω) (-(R : ℝ)))) ^ 2 ∂gffMeasure m hm) atTop (nhds 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (fun ω => (Real.exp (-lam * wickActionPosRep m hm ω)) ^ 2)
      (fun R => ((hmem_exp.aestronglyMeasurable.sub (htrunc_in R).1.aestronglyMeasurable).pow 2))
      hmem_exp.integrable_sq (fun R => Eventually.of_forall fun ω => by
        dsimp only [Pi.pow_apply, Pi.sub_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle : Real.exp (-lam * max (wickActionPosRep m hm ω) (-(R : ℝ))) ≤ Real.exp (-lam * wickActionPosRep m hm ω) :=
          Real.exp_le_exp.mpr (by nlinarith [le_max_left (wickActionPosRep m hm ω) (-(R : ℝ))])
        nlinarith [Real.exp_pos (-lam * wickActionPosRep m hm ω), Real.exp_pos (-lam * max (wickActionPosRep m hm ω) (-(R : ℝ)))])
      (Eventually.of_forall fun ω => by
        obtain ⟨R₀, hR₀⟩ := exists_nat_gt (-wickActionPosRep m hm ω)
        refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
        filter_upwards [eventually_ge_atTop R₀] with R hR
        have hRle : -(R : ℝ) ≤ wickActionPosRep m hm ω := by
          have : (R₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
          linarith
        dsimp only [Pi.pow_apply, Pi.sub_apply]; rw [max_eq_left hRle, sub_self, zero_pow (by norm_num)])
    simpa using hlim
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hdom (ε ^ 2) (sq_pos_of_pos hε)
  have hlt := hR R le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
  exact ⟨_, htrunc_in R, hlt⟩

/-- **Unnormalized Interacting `φ⁴₂` Osterwalder–Schrader Reflection Positivity:**
for every `m > 0`, `lam ≥ 0`, and every bounded positive-time observable `F ∈ InPosTimeL2Closure`,
`0 ≤ ∫ ω, F (Θ ω) * F ω * exp (-lam * V ω) ∂gffMeasure m hm`. -/
theorem phi4_2d_os_reflection_positivity_unnorm (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {F : GFFSample → ℝ} (hF : InPosTimeL2Closure m hm F) {B : ℝ} (hB : ∀ ω, |F ω| ≤ B) :
    0 ≤ ∫ ω, F (gffTimeReflect ω) * F ω * Real.exp (-lam * wickActionLimitRep m hm ω) ∂gffMeasure m hm := by
  have hcomm := inPosTimeL2Closure_mul_bdd m hm (exp_neg_wickActionPosRep_inPosTimeL2Closure m hm hlam) hF hB
  have hFE_in : InPosTimeL2Closure m hm (fun ω => F ω * Real.exp (-lam * wickActionPosRep m hm ω)) :=
    ⟨hcomm.1.ae_eq (Eventually.of_forall fun _ => mul_comm _ _), fun ε hε => by
      obtain ⟨H, hT, hlt⟩ := hcomm.2 ε hε
      exact ⟨H, hT, by simpa only [mul_comm (F _)] using hlt⟩⟩
  refine (free_gff_os_reflection_positivity m hm hFE_in).trans_eq (integral_congr_ae ?_)
  filter_upwards [wickActionLimitRep_ae_split m hm] with ω hω
  rw [hω, mul_add, Real.exp_add]; ring

end

end EverythingIsALie.Bridge.Phi42D
