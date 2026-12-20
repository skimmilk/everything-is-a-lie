/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DTorusNelson

/-!
# Positive-Time `L²`-Closure Membership of Smeared Cubic Wick Powers `:φ³:(g)`

Proves `wickSmeared3_posTime_inPosTimeL2Closure`: for every mass `m > 0` and every bounded
measurable `g : ℝ × ℝ → ℝ` supported on the positive-time half-torus `[0, 1/2] × [0, 1]`
(`∀ x ∈ unitSquare, 1 / 2 < x.1 → g x = 0`), the continuum smeared cubic Wick power
`wickSmeared3LimitRep m hm hg_meas hM hg_bd` belongs to `InPosTimeL2Closure m hm`.

The proof mirrors the positive-time local mollification construction for `:φ⁴:` in
`Phi42DMollification` and `Phi42DInteractingOS`, with degree `d = 3` (`3! = 6`) and general
bounded measurable smearing weight `g`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

private lemma memLp_wickMoll3Cutoff (m : ℝ) (hm : 0 < m) (N : ℕ) (δ : ℝ) (x : ℝ × ℝ) (K : ℕ) :
    MemLp (fun ω => wickPoly 3 (∑ k ∈ box2D (K + N), (mollCoeff N δ k * fourierBasis2D k x) ^ 2 * (gffEig m k)⁻¹)
      (linMode (box2D (K + N)) (fun k => mollCoeff N δ k * fourierBasis2D k x) ω)) 2 (gffMeasure m hm) := by
  have hall : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (linMode (box2D (K + N)) (fun k => mollCoeff N δ k * fourierBasis2D k x)) p (gffMeasure m hm) :=
    fun p hp => memLp_linMode m hm _ _ p hp
  rw [show (fun ω => wickPoly 3 _ (linMode _ _ ω)) = fun ω => (linMode _ _ ω) ^ 3 - 3 * _ * (linMode _ _ ω) from funext fun _ => wickPoly_three _ _]
  exact (memLp_pow_of_memLp_all hall 3 2 (by simp)).sub ((hall 2 (by simp)).const_mul _)

private def wickMoll3CutoffLp (m : ℝ) (hm : 0 < m) (N : ℕ) (δ : ℝ) (x : ℝ × ℝ) (K : ℕ) : Lp ℝ 2 (gffMeasure m hm) :=
  (memLp_wickMoll3Cutoff m hm N δ x K).toLp _

private lemma tendsto_wickMoll3CutoffLp (m : ℝ) (hm : 0 < m) (N : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (x : ℝ × ℝ) (hx : x.1 ∈ Set.Icc (δ / 2) (1 / 2 - δ / 2)) :
    ∃ (hmem : MemLp (fun ω => wickPoly 3 (mollVar m N δ) (phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx) ω)) 2 (gffMeasure m hm)),
      Tendsto (wickMoll3CutoffLp m hm N δ x) atTop
        (nhds (hmem.toLp (fun ω => wickPoly 3 (mollVar m N δ) (phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx) ω)))) := by
  let a : ℤ × ℤ → ℝ := fun k => mollCoeff N δ k * fourierBasis2D k x
  let v : ℕ → ℝ := fun K => ∑ k ∈ box2D (K + N), (a k) ^ 2 * (gffEig m k)⁻¹
  have hv_lim : Tendsto v atTop (nhds (mollVar m N δ)) := by
    have h := mollCov_sum_tendsto m hm N δ x x
    rw [show mollCov m N δ x x = mollVar m N δ by unfold mollVar mollCov; simp] at h
    exact h.congr fun K => Finset.sum_congr rfl fun _ _ => by simp [a, sq]
  have hnorm_sub : ∀ {K₁ K₂ : ℕ}, K₁ ≤ K₂ →
      ‖wickMoll3CutoffLp m hm N δ x K₂ - wickMoll3CutoffLp m hm N δ x K₁‖ ^ 2 = 6 * ((v K₂) ^ 3 - (v K₁) ^ 3) := by
    intro K₁ K₂ hle; have hsub : box2D (K₁ + N) ⊆ box2D (K₂ + N) := box2D_mono (Nat.add_le_add_right hle N)
    let a₁ : ℤ × ℤ → ℝ := fun k => if k ∈ box2D (K₁ + N) then a k else 0
    have ha1_lin : ∀ ω, linMode (box2D (K₂ + N)) a₁ ω = linMode (box2D (K₁ + N)) a ω := fun ω => by
      unfold linMode; rw [← Finset.sum_subset hsub (fun k _ hnot => by simp [a₁, hnot])]; exact Finset.sum_congr rfl fun k hk => by simp [a₁, hk]
    have ha1_var : ∑ k ∈ box2D (K₂ + N), (a₁ k) ^ 2 * (gffEig m k)⁻¹ = v K₁ := by
      rw [← Finset.sum_subset hsub (fun k _ hnot => by simp [a₁, hnot])]; exact Finset.sum_congr rfl fun k hk => by simp [a₁, hk]
    have hcross : ∑ k ∈ box2D (K₂ + N), a k * a₁ k * (gffEig m k)⁻¹ = v K₁ := by
      rw [← Finset.sum_subset hsub (fun k _ hnot => by simp [a₁, hnot])]; exact Finset.sum_congr rfl fun k hk => by simp [a₁, hk, sq]
    have hself : ∀ K, inner ℝ (wickMoll3CutoffLp m hm N δ x K) (wickMoll3CutoffLp m hm N δ x K) = 6 * (v K) ^ 3 := fun K => by
      rw [L2.inner_def]; have h := integral_wickPoly_linMode_mul m hm (box2D (K + N)) a a 3 3
      simp_rw [← sq] at h; norm_num at h; rw [← h]
      exact integral_congr_ae ((memLp_wickMoll3Cutoff m hm N δ x K).coeFn_toLp.mono fun ω hω => by dsimp only; rw [wickMoll3CutoffLp, hω, RCLike.inner_apply, conj_trivial]; exact (sq _).symm)
    have h12 : inner ℝ (wickMoll3CutoffLp m hm N δ x K₁) (wickMoll3CutoffLp m hm N δ x K₂) = 6 * (v K₁) ^ 3 := by
      rw [L2.inner_def]; have h := integral_wickPoly_linMode_mul m hm (box2D (K₂ + N)) a a₁ 3 3
      rw [ha1_var, hcross] at h; norm_num at h; rw [← h]; refine integral_congr_ae ?_
      filter_upwards [(memLp_wickMoll3Cutoff m hm N δ x K₁).coeFn_toLp, (memLp_wickMoll3Cutoff m hm N δ x K₂).coeFn_toLp] with ω h1 h2
      rw [wickMoll3CutoffLp, wickMoll3CutoffLp, h1, h2, RCLike.inner_apply, conj_trivial, ha1_lin]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm (wickMoll3CutoffLp m hm N δ x K₁) (wickMoll3CutoffLp m hm N δ x K₂), hself K₁, hself K₂, h12]; ring
  have hcauchy : CauchySeq (wickMoll3CutoffLp m hm N δ x) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨K₀, hK₀⟩ := Metric.cauchySeq_iff.mp (hv_lim.pow 3).cauchySeq (ε ^ 2 / 6) (by positivity)
    refine ⟨K₀, fun i hi j hj => ?_⟩; rw [dist_eq_norm]
    rcases le_total i j with hij | hji
    · have hsq := hnorm_sub hij; have hd := hK₀ j hj i hi; rw [Real.dist_eq] at hd; rw [norm_sub_rev]
      nlinarith [norm_nonneg (wickMoll3CutoffLp m hm N δ x j - wickMoll3CutoffLp m hm N δ x i), le_abs_self ((v j) ^ 3 - (v i) ^ 3)]
    · have hsq := hnorm_sub hji; have hd := hK₀ i hi j hj; rw [Real.dist_eq] at hd
      nlinarith [norm_nonneg (wickMoll3CutoffLp m hm N δ x i - wickMoll3CutoffLp m hm N δ x j), le_abs_self ((v i) ^ 3 - (v j) ^ 3)]
  obtain ⟨W, hW_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hA_lp := (tendsto_wickSmearedLp m hm (by omega : 1 ≤ 1) (mollTest N δ hδ0 hδ4 x hx).measurable
    (mollTest N δ hδ0 hδ4 x hx).bound_nonneg (mollTest N δ hδ0 hδ4 x hx).abs_le).comp (tendsto_add_atTop_nat N)
  obtain ⟨ns, hns_mono, hA_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) hA_lp).exists_seq_tendsto_ae
  obtain ⟨ns', hns'_mono, hW_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) (hW_lim.comp hns_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hae_id : (W : GFFSample → ℝ) =ᵐ[gffMeasure m hm]
      fun ω => wickPoly 3 (mollVar m N δ) (phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx) ω) := by
    have hA_coe : ∀ᵐ ω ∂gffMeasure m hm, ∀ j : ℕ,
        (wickSmearedLp m hm (ns (ns' j) + N) 1 (mollTest N δ hδ0 hδ4 x hx).measurable
          (mollTest N δ hδ0 hδ4 x hx).bound_nonneg (mollTest N δ hδ0 hδ4 x hx).abs_le : GFFSample → ℝ) ω = linMode (box2D (ns (ns' j) + N)) a ω :=
      ae_all_iff.mpr fun j => (memLp_wickSmeared m hm (ns (ns' j) + N) 1 (mollTest N δ hδ0 hδ4 x hx).measurable
        (mollTest N δ hδ0 hδ4 x hx).bound_nonneg (mollTest N δ hδ0 hδ4 x hx).abs_le 2 (by simp)).coeFn_toLp.mono fun ω hω => by
          rw [wickSmearedLp, hω, wickSmeared_mollTest_eq_linMode]
    filter_upwards [hA_ae, hW_ae, hA_coe, ae_all_iff.mpr fun j => (memLp_wickMoll3Cutoff m hm N δ x (ns (ns' j))).coeFn_toLp,
      phiSmeared_ae_eq m hm (mollTest N δ hδ0 hδ4 x hx).measurable (mollTest N δ hδ0 hδ4 x hx).bound_nonneg (mollTest N δ hδ0 hδ4 x hx).abs_le] with ω hAω hWω hAc hWc hphi
    have hlimA : Tendsto (fun j => linMode (box2D (ns (ns' j) + N)) a ω) atTop (nhds (phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx) ω)) := by
      simpa [phiSmearedPos, hphi] using (hAω.comp hns'_mono.tendsto_atTop).congr fun j => hAc j
    have hlim2 : Tendsto (fun j => wickPoly 3 (v (ns (ns' j))) (linMode (box2D (ns (ns' j) + N)) a ω))
        atTop (nhds (wickPoly 3 (mollVar m N δ) (phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx) ω))) := by
      simp_rw [wickPoly_three]; exact (hlimA.pow 3).sub ((((hv_lim.comp hns_mono.tendsto_atTop).comp hns'_mono.tendsto_atTop).const_mul 3).mul hlimA)
    exact tendsto_nhds_unique (hWω.congr fun j => hWc j) hlim2
  have hmem := (Lp.memLp W).ae_eq hae_id
  exact ⟨hmem, (by ext1; exact hmem.coeFn_toLp.trans hae_id.symm : hmem.toLp _ = W) ▸ hW_lim⟩

private lemma inner_wickMoll3_eq (m : ℝ) (hm : 0 < m) (N : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (x y : ℝ × ℝ) (hx : x.1 ∈ Set.Icc (δ / 2) (1 / 2 - δ / 2)) (hy : y.1 ∈ Set.Icc (δ / 2) (1 / 2 - δ / 2)) :
    inner ℝ ((tendsto_wickMoll3CutoffLp m hm N δ hδ0 hδ4 x hx).choose.toLp _)
      ((tendsto_wickMoll3CutoffLp m hm N δ hδ0 hδ4 y hy).choose.toLp _) = 6 * (mollCov m N δ x y) ^ 3 := by
  have hlim := Tendsto.inner (𝕜 := ℝ) (tendsto_wickMoll3CutoffLp m hm N δ hδ0 hδ4 x hx).choose_spec
    (tendsto_wickMoll3CutoffLp m hm N δ hδ0 hδ4 y hy).choose_spec
  have hK : ∀ K : ℕ, inner ℝ (wickMoll3CutoffLp m hm N δ x K) (wickMoll3CutoffLp m hm N δ y K) =
      6 * (∑ k ∈ box2D (K + N), (mollCoeff N δ k * fourierBasis2D k x) *
        (mollCoeff N δ k * fourierBasis2D k y) * (gffEig m k)⁻¹) ^ 3 := fun K => by
    rw [L2.inner_def]
    have h := integral_wickPoly_linMode_mul m hm (box2D (K + N))
      (fun k => mollCoeff N δ k * fourierBasis2D k x) (fun k => mollCoeff N δ k * fourierBasis2D k y) 3 3
    norm_num at h; rw [← h]; refine integral_congr_ae ?_
    filter_upwards [(memLp_wickMoll3Cutoff m hm N δ x K).coeFn_toLp,
      (memLp_wickMoll3Cutoff m hm N δ y K).coeFn_toLp] with ω h1 h2
    rw [wickMoll3CutoffLp, wickMoll3CutoffLp, h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  exact tendsto_nhds_unique (hlim.congr hK) (((mollCov_sum_tendsto m hm N δ x y).pow 3).const_mul 6)

private lemma setIntegral_unitSquare_eq_posHalfSquare {g : ℝ × ℝ → ℝ}
    (hg_supp : ∀ x ∈ unitSquare, 1 / 2 < x.1 → g x = 0) (F : ℝ × ℝ → ℝ) :
    ∫ y in unitSquare, F y * g y = ∫ y in posHalfSquare, F y * g y := by
  rw [← integral_indicator measurableSet_unitSquare, ← integral_indicator measurableSet_posHalfSquare]
  congr 1; ext y; by_cases hp : y ∈ posHalfSquare
  · have hu : y ∈ unitSquare := ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩; simp [hp, hu]
  · by_cases hu : y ∈ unitSquare
    · have hgt : 1 / 2 < y.1 := by
        by_contra hle; push Not at hle; exact hp ⟨⟨hu.1.1, hle⟩, hu.2⟩
      simp [hp, hu, hg_supp y hu hgt]
    · simp [hp, hu]

private lemma inner_wickMoll3_wickSmeared_eq (m : ℝ) (hm : 0 < m) (N : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (x : ℝ × ℝ) (hx : x.1 ∈ Set.Icc (δ / 2) (1 / 2 - δ / 2))
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ M)
    (hg_supp : ∀ y ∈ unitSquare, 1 / 2 < y.1 → g y = 0) :
    inner ℝ ((tendsto_wickMoll3CutoffLp m hm N δ hδ0 hδ4 x hx).choose.toLp _)
      (wickSmearedLp m hm N 3 hg_meas hM hg_bd) =
      6 * ∫ y in posHalfSquare, (mollCrossCov m N δ x y) ^ 3 * g y := by
  have hlim := Tendsto.inner (𝕜 := ℝ) (tendsto_wickMoll3CutoffLp m hm N δ hδ0 hδ4 x hx).choose_spec
    (tendsto_const_nhds (x := wickSmearedLp m hm N 3 hg_meas hM hg_bd))
  let a : ℤ × ℤ → ℝ := fun k => mollCoeff N δ k * fourierBasis2D k x
  have hconst : ∀ K : ℕ, inner ℝ (wickMoll3CutoffLp m hm N δ x K) (wickSmearedLp m hm N 3 hg_meas hM hg_bd) =
      6 * ∫ y in posHalfSquare, (mollCrossCov m N δ x y) ^ 3 * g y := fun K => by
    rw [L2.inner_def]
    have hrew : ∫ ω, inner ℝ (wickMoll3CutoffLp m hm N δ x K ω) (wickSmearedLp m hm N 3 hg_meas hM hg_bd ω) ∂gffMeasure m hm =
        ∫ ω, wickPoly 3 (∑ k ∈ box2D (K + N), (a k) ^ 2 * (gffEig m k)⁻¹) (linMode (box2D (K + N)) a ω) *
          (∫ y in unitSquare, wickPoly 3 (gffVar m N) (gffCutoff N ω y) * g y) ∂gffMeasure m hm := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_wickMoll3Cutoff m hm N δ x K).coeFn_toLp,
        (memLp_wickSmeared m hm N 3 hg_meas hM hg_bd 2 (by simp)).coeFn_toLp] with ω h1 h2
      rw [wickMoll3CutoffLp, wickSmearedLp, h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
    rw [hrew]
    let ν : Measure (ℝ × ℝ) := volume.restrict unitSquare
    let H : GFFSample → (ℝ × ℝ) → ℝ := fun ω y =>
      wickPoly 3 (∑ k ∈ box2D (K + N), (a k) ^ 2 * (gffEig m k)⁻¹) (linMode (box2D (K + N)) a ω) *
        (wickPoly 3 (gffVar m N) (gffCutoff N ω y) * g y)
    have hH_int : Integrable (Function.uncurry H) ((gffMeasure m hm).prod ν) := by
      obtain ⟨C₂, hC₂, hbd₂⟩ := wickPoly_bound 3 (gffVar m N)
      let D : GFFSample → ℝ := fun ω =>
        |wickPoly 3 (∑ k ∈ box2D (K + N), (a k) ^ 2 * (gffEig m k)⁻¹) (linMode (box2D (K + N)) a ω)| *
          (M * (C₂ * (1 + Real.sqrt 2 * ∑ k ∈ box2D N, |ω k|) ^ 3))
      have hD_int : Integrable D (gffMeasure m hm) := by
        have hall : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun ω => 1 + Real.sqrt 2 * ∑ k ∈ box2D N, |ω k|) q (gffMeasure m hm) := fun q hq =>
          (memLp_const (1 : ℝ)).add (((memLp_finsetSum' (box2D N) fun k _ => (memLp_gff_eval m hm k q hq).norm).ae_eq
            (Eventually.of_forall fun ω => by simp [Finset.sum_apply, Real.norm_eq_abs])).const_mul (Real.sqrt 2))
        exact (memLp_wickMoll3Cutoff m hm N δ x K).norm.integrable_mul (((memLp_pow_of_memLp_all hall 3 2 (by simp)).const_mul C₂).const_mul M)
      have hH_meas : Measurable (Function.uncurry H) :=
        ((continuous_wickPoly 3 _).measurable.comp ((measurable_linMode _ _).comp measurable_fst)).mul
          (((continuous_wickPoly 3 _).measurable.comp (Finset.measurable_sum (box2D N) fun k _ =>
            ((measurable_pi_apply k).comp measurable_fst).mul ((continuous_fourierBasis2D k).measurable.comp measurable_snd))).mul
            (hg_meas.comp measurable_snd))
      refine (hD_int.comp_fst (ν := ν)).mono' hH_meas.aestronglyMeasurable ?_
      filter_upwards [(Measure.ae_prod_iff_ae_ae (MeasurableSet.univ.prod measurableSet_unitSquare)).mpr
        (Eventually.of_forall fun _ => (ae_restrict_mem measurableSet_unitSquare).mono fun _ hy => ⟨trivial, hy⟩)] with ⟨ω, y⟩ ⟨_, hy⟩
      dsimp only [Function.uncurry, H, D]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hcut : |gffCutoff N ω y| ≤ Real.sqrt 2 * ∑ k ∈ box2D N, |ω k| :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun k => |ω k| * Real.sqrt 2) fun k _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_fourierBasis2D_le k y) (abs_nonneg _)).trans_eq (by rw [← Finset.sum_mul, mul_comm]))
      exact mul_le_mul_of_nonneg_left (by rw [mul_comm M]; exact mul_le_mul ((hbd₂ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 3) hC₂)) (hg_bd y hy) (abs_nonneg _) (by positivity)) (abs_nonneg _)
    simp_rw [show ∀ ω, wickPoly 3 (∑ k ∈ box2D (K + N), (a k) ^ 2 * (gffEig m k)⁻¹) (linMode (box2D (K + N)) a ω) *
        (∫ y in unitSquare, wickPoly 3 (gffVar m N) (gffCutoff N ω y) * g y) = ∫ y, H ω y ∂ν from fun _ => (integral_const_mul _ _).symm]
    rw [integral_integral_swap hH_int]
    have hinner_y : ∀ y : ℝ × ℝ, ∫ ω, H ω y ∂gffMeasure m hm = 6 * ((mollCrossCov m N δ x y) ^ 3 * g y) := fun y => by
      let b : ℤ × ℤ → ℝ := fun k => if k ∈ box2D N then fourierBasis2D k y else 0
      have hb_var : ∑ k ∈ box2D (K + N), (b k) ^ 2 * (gffEig m k)⁻¹ = gffVar m N := by
        rw [← Finset.sum_subset (box2D_mono (Nat.le_add_left N K)) (fun k _ hnot => by simp [b, hnot]),
          show ∑ k ∈ box2D N, (b k) ^ 2 * (gffEig m k)⁻¹ = ∑ k ∈ box2D N, (gffEig m k)⁻¹ * fourierBasis2D k y * fourierBasis2D k y from Finset.sum_congr rfl fun k hk => by simp [b, hk]; ring,
          sum_box2D_pair_cos N (fun k => (gffEig m k)⁻¹) (fun k => by rw [gffEig_neg])]; simp [gffVar]
      have hb_lin : ∀ ω, linMode (box2D (K + N)) b ω = gffCutoff N ω y := fun ω => by
        unfold linMode gffCutoff; rw [← Finset.sum_subset (box2D_mono (Nat.le_add_left N K)) (fun k _ hnot => by simp [b, hnot])]
        exact Finset.sum_congr rfl fun k hk => by simp [b, hk, mul_comm]
      have hcov_ab : ∑ k ∈ box2D (K + N), a k * b k * (gffEig m k)⁻¹ = mollCrossCov m N δ x y := by
        rw [← Finset.sum_subset (box2D_mono (Nat.le_add_left N K)) (fun k _ hnot => by simp [b, hnot]),
          show ∑ k ∈ box2D N, a k * b k * (gffEig m k)⁻¹ = ∑ k ∈ box2D N, (sincWeight δ k.1 * (gffEig m k)⁻¹) * fourierBasis2D k x * fourierBasis2D k y from
            Finset.sum_congr rfl fun k hk => by dsimp only [a, b]; rw [if_pos hk, mollCoeff, if_pos (Finset.mem_product.mp hk).2]; ring,
          sum_box2D_pair_cos N _ (fun k => by rw [gffEig_neg]; exact congrArg (· * _) (sincWeight_neg δ k.1))]; rfl
      rw [show (fun ω => H ω y) = fun ω => g y * (wickPoly 3 (∑ k ∈ box2D (K + N), (a k) ^ 2 * (gffEig m k)⁻¹) (linMode (box2D (K + N)) a ω) *
            wickPoly 3 (∑ k ∈ box2D (K + N), (b k) ^ 2 * (gffEig m k)⁻¹) (linMode (box2D (K + N)) b ω)) from funext fun ω => by dsimp only [H]; rw [hb_var, hb_lin]; ring,
        integral_const_mul, integral_wickPoly_linMode_mul m hm (box2D (K + N)) a b 3 3, hcov_ab]; norm_num; ring
    simp_rw [hinner_y, integral_const_mul]; congr 1; exact setIntegral_unitSquare_eq_posHalfSquare hg_supp (fun y => (mollCrossCov m N δ x y) ^ 3)
  exact tendsto_nhds_unique (hlim.congr hconst) tendsto_const_nhds

private lemma integral_rectCov_pow3_sub_le (m : ℝ) (hm : 0 < m) {N K : ℕ} (hNK : N ≤ K)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ M)
    (hg_supp : ∀ y ∈ unitSquare, 1 / 2 < y.1 → g y = 0) :
    (6 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (rectCov m K N x y) ^ 3 * (g x * g y)) -
      (6 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (gffCov m N x y) ^ 3 * (g x * g y)) ≤
      wickConvConst m 3 * (∫ x in unitSquare, (g x) ^ 2) * ((N : ℝ) + 1)⁻¹ := by
  let S : Finset (ℤ × ℤ) := Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(N : ℤ)) N
  have hS_neg : ∀ k, k ∈ S → -k ∈ S := fun k hk => by
    simp only [S, Finset.mem_product, Finset.mem_Icc, Prod.fst_neg, Prod.snd_neg] at hk ⊢; omega
  let ce : ℤ × ℤ → ℝ × ℝ → ℂ := fun k z => Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * z.1 + (k.2 : ℂ) * z.2))
  have hnorm_ce : ∀ k z, ‖ce k z‖ = 1 := fun k z => by
    dsimp only [ce]
    rw [show 2 * Real.pi * Complex.I * ((k.1 : ℂ) * z.1 + (k.2 : ℂ) * z.2) =
      ((2 * Real.pi * ((k.1 : ℝ) * z.1 + (k.2 : ℝ) * z.2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hrect_cexp : ∀ x y : ℝ × ℝ, (rectCov m K N x y : ℂ) =
      ∑ k ∈ S, ((gffEig m k)⁻¹ : ℂ) * ce k (x.1 - y.1, x.2 - y.2) := fun x y => by
    have hneg : ∀ F : ℤ × ℤ → ℂ, ∑ k ∈ S, F (-k) = ∑ k ∈ S, F k := fun F =>
      Finset.sum_nbij (fun k => -k) hS_neg (fun _ _ _ _ h => neg_inj.mp h) (fun k hk => ⟨-k, hS_neg k hk, neg_neg k⟩) (fun _ _ => rfl)
    refine mul_left_cancel₀ two_ne_zero ?_
    rw [two_mul, two_mul]; conv_rhs => rhs; rw [← hneg]
    rw [← Finset.sum_add_distrib]; unfold rectCov; push_cast; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gffEig_neg]; set θ : ℝ := 2 * Real.pi * ((k.1 : ℝ) * (x.1 - y.1) + (k.2 : ℝ) * (x.2 - y.2))
    dsimp only [ce]
    rw [show 2 * Real.pi * Complex.I * ((k.1 : ℂ) * ↑(x.1 - y.1) + (k.2 : ℂ) * ↑(x.2 - y.2)) = (θ : ℂ) * Complex.I by simp [θ]; ring,
      show 2 * Real.pi * Complex.I * (((-k).1 : ℂ) * ↑(x.1 - y.1) + ((-k).2 : ℂ) * ↑(x.2 - y.2)) = ((-θ : ℝ) : ℂ) * Complex.I by
        simp [θ, Prod.fst_neg, Prod.snd_neg]; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; simp [θ]; ring
  have hpos_eq : ∀ F : ℝ × ℝ → ℝ × ℝ → ℝ, ∫ x in posHalfSquare, ∫ y in posHalfSquare, F x y * (g x * g y) =
      ∫ x in unitSquare, ∫ y in unitSquare, F x y * (g x * g y) := fun F => by
    simp_rw [show ∀ x : ℝ × ℝ, ∫ y in unitSquare, F x y * (g x * g y) = (∫ y in posHalfSquare, F x y * g y) * g x from fun x => by
        rw [show (fun y => F x y * (g x * g y)) = fun y => g x * (F x y * g y) from funext fun _ => by ring,
          integral_const_mul, setIntegral_unitSquare_eq_posHalfSquare hg_supp, mul_comm],
      show ∀ x : ℝ × ℝ, ∫ y in posHalfSquare, F x y * (g x * g y) = (∫ y in posHalfSquare, F x y * g y) * g x from fun x => by
        rw [show (fun y => F x y * (g x * g y)) = fun y => g x * (F x y * g y) from funext fun _ => by ring, integral_const_mul, mul_comm]]
    exact (setIntegral_unitSquare_eq_posHalfSquare hg_supp _).symm
  have hconv_S : ∫ x in posHalfSquare, ∫ y in posHalfSquare, (rectCov m K N x y) ^ 3 * (g x * g y) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 3 => S), (∏ i : Fin 3, gffEig m (p i))⁻¹ * ‖fHat g (∑ i, p i)‖ ^ 2 := by
    rw [hpos_eq]; refine Complex.ofReal_injective ?_
    have hint_cexp : ∀ L : ℤ × ℤ, IntegrableOn (fun y : ℝ × ℝ => (g y : ℂ) * ce L y) unitSquare volume := fun L =>
      (integrableOn_const (C := M) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        ((Complex.continuous_ofReal.measurable.comp hg_meas).mul (by dsimp only [ce]; fun_prop : Continuous _).measurable).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by rw [norm_mul, hnorm_ce, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hg_bd y hy)
    have hconj_y : ∀ L : ℤ × ℤ, ∫ y in unitSquare, (g y : ℂ) * ce (-L) y = conj (fHat g L) := fun L => by
      rw [fHat, ← integral_conj]; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only [ce]; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; congr 2; ring
    have hc_eq : ∀ x y : ℝ × ℝ, (((rectCov m K N x y) ^ 3 * (g x * g y) : ℝ) : ℂ) =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 3 => S), (((∏ i : Fin 3, gffEig m (p i))⁻¹ : ℝ) : ℂ) *
          (((g x : ℂ) * ce (∑ i, p i) x) * ((g y : ℂ) * ce (-(∑ i, p i)) y)) := fun x y => by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_mul, hrect_cexp, Finset.sum_pow', Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, Complex.ofReal_prod]; dsimp only [ce]; rw [← Complex.exp_sum]
      rw [show ∑ i : Fin 3, 2 * Real.pi * Complex.I * ((p i).1 * ↑(x.1 - y.1) + (p i).2 * ↑(x.2 - y.2) : ℂ) =
          2 * Real.pi * Complex.I * (((∑ i, p i).1 : ℂ) * x.1 + ((∑ i, p i).2 : ℂ) * x.2) +
          2 * Real.pi * Complex.I * (((-(∑ i, p i)).1 : ℂ) * y.1 + ((-(∑ i, p i)).2 : ℂ) * y.2) by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, Complex.ofReal_sub, Prod.fst_sum, Prod.snd_sum]; push_cast; ring, Complex.exp_add]; push_cast; ring
    rw [show ((∫ x in unitSquare, ∫ y in unitSquare, (rectCov m K N x y) ^ 3 * (g x * g y) : ℝ) : ℂ) =
        ∫ x in unitSquare, ((∫ y in unitSquare, (rectCov m K N x y) ^ 3 * (g x * g y) : ℝ) : ℂ) from (integral_ofReal (𝕜 := ℂ)).symm, Complex.ofReal_sum]
    simp_rw [show ∀ x : ℝ × ℝ, ((∫ y in unitSquare, (rectCov m K N x y) ^ 3 * (g x * g y) : ℝ) : ℂ) =
        ∫ y in unitSquare, (((rectCov m K N x y) ^ 3 * (g x * g y) : ℝ) : ℂ) from fun _ => (integral_ofReal (𝕜 := ℂ)).symm, hc_eq,
      show ∀ x : ℝ × ℝ, ∫ y in unitSquare, ∑ p ∈ Fintype.piFinset (fun _ : Fin 3 => S),
          (((∏ i : Fin 3, gffEig m (p i))⁻¹ : ℝ) : ℂ) * (((g x : ℂ) * ce (∑ i, p i) x) * ((g y : ℂ) * ce (-(∑ i, p i)) y)) =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 3 => S), (((∏ i : Fin 3, gffEig m (p i))⁻¹ : ℝ) : ℂ) * (((g x : ℂ) * ce (∑ i, p i) x) * conj (fHat g (∑ i, p i))) from fun x => by
        rw [integral_finsetSum _ fun p _ => ((hint_cexp (-(∑ i, p i))).const_mul _).const_mul _]
        exact Finset.sum_congr rfl fun p _ => by rw [integral_const_mul, integral_const_mul, hconj_y]]
    rw [integral_finsetSum _ fun p _ => ((hint_cexp (∑ i, p i)).mul_const _).const_mul _]
    exact Finset.sum_congr rfl fun p _ => by
      rw [integral_const_mul, integral_mul_const, show ∫ x in unitSquare, (g x : ℂ) * ce (∑ i, p i) x = fHat g (∑ i, p i) from rfl,
        mul_comm (fHat g _), Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_mul]
  have hle_K := integral_wickSmeared_sub_sq_le m hm hNK (by omega : 1 ≤ 3) hg_meas hM hg_bd
  rw [integral_wickSmeared_sub_sq m hm hNK 3 hg_meas hM hg_bd, integral_gffCov_pow_mul_eq_convSum m K 3 hg_meas hM hg_bd,
    integral_gffCov_pow_mul_eq_convSum m N 3 hg_meas hM hg_bd] at hle_K; norm_num at hle_K
  have hsum_le : ∑ p ∈ Fintype.piFinset (fun _ : Fin 3 => S), (∏ i : Fin 3, gffEig m (p i))⁻¹ * ‖fHat g (∑ i, p i)‖ ^ 2 ≤
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 3 => box2D K), (∏ i : Fin 3, gffEig m (p i))⁻¹ * ‖fHat g (∑ i, p i)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Fintype.mem_piFinset.mpr fun i => by have hi := Fintype.mem_piFinset.mp hp i; simp only [S, box2D, Finset.mem_product, Finset.mem_Icc] at hi ⊢; omega)
      fun _ _ _ => mul_nonneg (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => (gffEig_pos hm _).le)) (sq_nonneg _)
  rw [hconv_S, hpos_eq, integral_gffCov_pow_mul_eq_convSum m N 3 hg_meas hM hg_bd]; simp_rw [Finset.prod_inv_distrib]; linarith

/-- **Positive-time `L²`-closure membership of smeared cubic Wick powers `:φ³:(g)`:**
for every `m > 0` and every bounded measurable `g` supported in `[0, 1/2] × [0, 1]`,
`wickSmeared3LimitRep m hm hg_meas hM hg_bd ∈ InPosTimeL2Closure m hm`. -/
theorem wickSmeared3_posTime_inPosTimeL2Closure (m : ℝ) (hm : 0 < m)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ M)
    (hg_supp : ∀ y ∈ unitSquare, 1 / 2 < y.1 → g y = 0) :
    InPosTimeL2Closure m hm (wickSmeared3LimitRep m hm hg_meas hM hg_bd) := by
  have hlift : ∀ {u : Lp ℝ 2 (gffMeasure m hm)} {h : GFFSample → ℝ},
      (u : GFFSample → ℝ) =ᵐ[gffMeasure m hm] h → InPosTimeL2Closure m hm h → InPosTimeL2Closure m hm (u : GFFSample → ℝ) :=
    fun {u h} hae hh => ⟨Lp.memLp u, fun ε hε => by
      obtain ⟨H, hT, hlt⟩ := hh.2 ε hε
      have heq : ∫ ω, ((u : GFFSample → ℝ) ω - H ω) ^ 2 ∂gffMeasure m hm = ∫ ω, (h ω - H ω) ^ 2 ∂gffMeasure m hm :=
        integral_congr_ae (hae.mono fun ω hω => by dsimp only; rw [hω])
      exact ⟨H, hT, by rwa [heq]⟩⟩
  let K : Submodule ℝ (Lp ℝ 2 (gffMeasure m hm)) :=
    { carrier := {v | InPosTimeL2Closure m hm (v : GFFSample → ℝ)}
      zero_mem' := hlift (Lp.coeFn_zero ℝ 2 (gffMeasure m hm)) (inPosTimeL2Closure_of_trig m hm (isPosTimeTrig_const m hm 0))
      add_mem' := fun hu hv => hlift (Lp.coeFn_add _ _) (inPosTimeL2Closure_add m hm hu hv)
      smul_mem' := fun a {u} hu => hlift ((Lp.coeFn_smul a u).mono fun _ h => by simpa [Pi.smul_apply, smul_eq_mul] using h)
        (inPosTimeL2Closure_smul m hm a hu) }
  have hK_closed : IsClosed (K : Set (Lp ℝ 2 (gffMeasure m hm))) := isClosed_iff_forall_filter.mpr fun v l _ hl hlim => by
    refine inPosTimeL2Closure_of_approx m hm (Lp.memLp v) fun ε hε => ?_
    obtain ⟨u, hu_dist, hu_mem⟩ := (Filter.Eventually.and (hlim (Metric.ball_mem_nhds v hε)) (Filter.le_principal_iff.mp hl)).exists
    refine ⟨(u : GFFSample → ℝ), hu_mem, ?_⟩
    have hsq : ∫ ω, ((v : GFFSample → ℝ) ω - (u : GFFSample → ℝ) ω) ^ 2 ∂gffMeasure m hm = ‖v - u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae ((Lp.coeFn_sub v u).mono fun ω hω => by dsimp only; rw [hω, Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq])
    rw [hsq, ← dist_eq_norm, dist_comm]; exact pow_lt_pow_left₀ hu_dist dist_nonneg (by norm_num)
  have hK_orth : Kᗮᗮ = K := by
    rw [K.orthogonal_orthogonal_eq_closure]
    exact SetLike.coe_injective (by rw [Submodule.topologicalClosure_coe, hK_closed.closure_eq])
  have hmem_rep : MemLp (wickSmeared3LimitRep m hm hg_meas hM hg_bd) 2 (gffMeasure m hm) :=
    (Lp.memLp _).ae_eq (wickSmeared3LimitRep_ae_eq m hm hg_meas hM hg_bd).symm
  refine inPosTimeL2Closure_of_approx m hm hmem_rep fun ε hε => ?_
  set K₃ : ℝ := wickConvConst m 3 * (∫ x in unitSquare, (g x) ^ 2)
  have hK₃ : 0 ≤ K₃ := mul_nonneg (wickConvConst_nonneg m hm 3) (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨N, hN⟩ := exists_nat_gt (16 * K₃ / ε ^ 2)
  have htail_lt : K₃ * ((N : ℝ) + 1)⁻¹ < ε ^ 2 / 16 := by
    have hN1 : 16 * K₃ / ε ^ 2 < (N : ℝ) + 1 := lt_trans hN (by linarith)
    rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hN1
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]; linarith
  set B := ∑' k₁ : ℤ, ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (gffEig_pos hm _).le
  have hstrip_norm : ∀ (x y : ℝ × ℝ) (k₁ : ℤ), ‖∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹ *
      Real.cos (2 * Real.pi * ((k₁ : ℝ) * (x.1 - y.1) + (k₂ : ℝ) * (x.2 - y.2)))‖ ≤
      ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹ := fun x y k₁ => by
    rw [Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k₂ _ => ?_)
    have hinv := inv_nonneg.mpr (gffEig_pos hm (k₁, k₂)).le
    rw [abs_mul, abs_of_nonneg hinv]; exact mul_le_of_le_one_right hinv (Real.abs_cos_le_one _)
  have hstrip_cont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => stripCov m N p.1 p.2) :=
    continuous_tsum (fun k₁ => continuous_finsetSum _ fun k₂ _ => by fun_prop) (summable_strip_k1 m hm N)
      fun k₁ p => hstrip_norm p.1 p.2 k₁
  have hmoll_cont : ∀ δ, Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => mollCov m N δ p.1 p.2) := fun δ =>
    continuous_tsum (fun k₁ => continuous_finsetSum _ fun k₂ _ => by fun_prop) (summable_strip_k1 m hm N)
      fun k₁ p => moll_term_norm_le m hm N δ p.1 p.2 k₁
  have hvol_pp : volume (posHalfSquare ×ˢ posHalfSquare) ≠ ∞ := by
    have h1 : volume posHalfSquare ≠ ∞ := by
      rw [posHalfSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_ne_top h1 h1
  have hprod_eq : ∀ (A Bset : Set (ℝ × ℝ)), MeasurableSet A → MeasurableSet Bset → A ⊆ unitSquare → Bset ⊆ unitSquare →
      ∀ (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ), Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => F p.1 p.2) →
      (∀ x y, |F x y| ≤ B ^ 3) →
      ∫ x in A, ∫ y in Bset, F x y * (g x * g y) = ∫ p in A ×ˢ Bset, F p.1 p.2 * (g p.1 * g p.2) := fun A Bset hA hB hAu hBu F hFc hFbd => by
    have hvolA : volume A ≠ ∞ := ne_top_of_le_ne_top (by rw [volume_unitSquare]; exact ENNReal.one_ne_top) (measure_mono hAu)
    have hvolB : volume Bset ≠ ∞ := ne_top_of_le_ne_top (by rw [volume_unitSquare]; exact ENNReal.one_ne_top) (measure_mono hBu)
    have hint : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => F p.1 p.2 * (g p.1 * g p.2)) (A ×ˢ Bset) volume := by
      refine (integrableOn_const (C := B ^ 3 * M ^ 2) (by rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_ne_top hvolA hvolB)).mono'
        (hFc.measurable.mul ((hg_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (hA.prod hB)] with p ⟨hp1, hp2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, sq]
      exact mul_le_mul (hFbd p.1 p.2) (mul_le_mul (hg_bd _ (hAu hp1)) (hg_bd _ (hBu hp2)) (abs_nonneg _) hM) (by positivity) (by positivity)
    rw [Measure.volume_eq_prod]; exact (setIntegral_prod (fun p : (ℝ × ℝ) × (ℝ × ℝ) => F p.1 p.2 * (g p.1 * g p.2)) (by rwa [← Measure.volume_eq_prod])).symm
  have hpos_sub_u : posHalfSquare ⊆ unitSquare := fun x hx => ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, hx.2⟩
  have hstrip_le : (6 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (stripCov m N x y) ^ 3 * (g x * g y)) -
      (6 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (gffCov m N x y) ^ 3 * (g x * g y)) ≤ K₃ * ((N : ℝ) + 1)⁻¹ := by
    have hrect_bd : ∀ K x y, |rectCov m (N + K) N x y| ≤ B := fun K x y => by
      unfold rectCov; rw [Finset.sum_product]
      exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k₁ _ => by
        simpa [Real.norm_eq_abs] using hstrip_norm x y k₁)).trans
        ((summable_strip_k1 m hm N).sum_le_tsum _ fun _ _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (gffEig_pos hm _).le)
    have hpt : ∀ x y : ℝ × ℝ, Tendsto (fun K : ℕ => (rectCov m (N + K) N x y) ^ 3 * (g x * g y)) atTop
        (nhds ((stripCov m N x y) ^ 3 * (g x * g y))) := fun x y =>
      ((((tendsto_sum_Icc_of_summable (Summable.of_norm_bounded (f := fun k₁ : ℤ => ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹ *
        Real.cos (2 * Real.pi * ((k₁ : ℝ) * (x.1 - y.1) + (k₂ : ℝ) * (x.2 - y.2)))) (summable_strip_k1 m hm N) (hstrip_norm x y))).comp
          (tendsto_add_atTop_nat N)).congr fun K => by unfold rectCov; rw [Finset.sum_product, Nat.add_comm N K]; rfl).pow 3).mul_const _
    have hlim : Tendsto (fun K : ℕ => ∫ x in posHalfSquare, ∫ y in posHalfSquare, (rectCov m (N + K) N x y) ^ 3 * (g x * g y))
        atTop (nhds (∫ x in posHalfSquare, ∫ y in posHalfSquare, (stripCov m N x y) ^ 3 * (g x * g y))) := by
      have hsc_bd : ∀ x y, |(stripCov m N x y) ^ 3| ≤ B ^ 3 := fun x y => by
        rw [abs_pow]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 3; rw [← Real.norm_eq_abs]; unfold stripCov
        have hs := (Summable.of_norm_bounded (summable_strip_k1 m hm N) (hstrip_norm x y)).norm
        exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (hstrip_norm x y) (summable_strip_k1 m hm N))
      simp_rw [fun K => hprod_eq posHalfSquare posHalfSquare measurableSet_posHalfSquare measurableSet_posHalfSquare hpos_sub_u hpos_sub_u
          (fun x y => (rectCov m (N + K) N x y) ^ 3) ((continuous_finsetSum _ fun _ _ => by fun_prop).pow 3)
          (fun x y => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hrect_bd K x y) 3),
        hprod_eq posHalfSquare posHalfSquare measurableSet_posHalfSquare measurableSet_posHalfSquare hpos_sub_u hpos_sub_u
          (fun x y => (stripCov m N x y) ^ 3) (hstrip_cont.pow 3) hsc_bd]
      refine tendsto_integral_of_dominated_convergence (fun _ => B ^ 3 * M ^ 2)
        (fun K => (((continuous_finsetSum _ fun _ _ => by fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => rectCov m (N + K) N p.1 p.2).pow 3).measurable.mul
          ((hg_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd))).aestronglyMeasurable)
        (integrableOn_const hvol_pp) (fun K => (ae_restrict_mem (measurableSet_posHalfSquare.prod measurableSet_posHalfSquare)).mono fun p ⟨h1, h2⟩ => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, sq]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hrect_bd K p.1 p.2) 3)
            (mul_le_mul (hg_bd _ (hpos_sub_u h1)) (hg_bd _ (hpos_sub_u h2)) (abs_nonneg _) hM) (by positivity) (by positivity))
        (Eventually.of_forall fun p => hpt p.1 p.2)
    exact le_of_tendsto ((hlim.const_mul 6).sub tendsto_const_nhds)
      (Eventually.of_forall fun K => integral_rectCov_pow3_sub_le m hm (Nat.le_add_right N K) hg_meas hM hg_bd hg_supp)
  -- Choose `r` so mollifier error `< ε² / 8`:
  let δseq : ℕ → ℝ := fun r => ((r : ℝ) + 5)⁻¹
  have hδ0_seq : ∀ r, 0 < δseq r := fun r => by dsimp [δseq]; positivity
  let Qδ : ℕ → Set (ℝ × ℝ) := fun r => Set.Icc (δseq r / 2) (1 / 2 - δseq r / 2) ×ˢ Set.Icc (0 : ℝ) 1
  have hQ_sub : ∀ r, Qδ r ⊆ posHalfSquare := fun r x hx => ⟨⟨by linarith [hx.1.1, hδ0_seq r], by linarith [hx.1.2, hδ0_seq r]⟩, hx.2⟩
  have hQ_meas : ∀ r, MeasurableSet (Qδ r) := fun _ => measurableSet_Icc.prod measurableSet_Icc
  have hae_int : ∀ᵐ p ∂(volume.restrict (posHalfSquare ×ˢ posHalfSquare)),
      (p.1 ∈ posHalfSquare ∧ 0 < p.1.1 ∧ p.1.1 < 1 / 2) ∧ (p.2 ∈ posHalfSquare ∧ 0 < p.2.1 ∧ p.2.1 < 1 / 2) := by
    have h1 : ∀ᵐ x ∂(volume.restrict posHalfSquare), x ∈ posHalfSquare ∧ 0 < x.1 ∧ x.1 < 1 / 2 := by
      have hz : ∀ c : ℝ, volume {x : ℝ × ℝ | x.1 = c} = 0 := fun c => by
        rw [show {x : ℝ × ℝ | x.1 = c} = {c} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
          Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      filter_upwards [ae_restrict_mem measurableSet_posHalfSquare,
        ae_restrict_of_ae (by rw [ae_iff]; simpa using hz 0 : ∀ᵐ x : ℝ × ℝ, x.1 ≠ 0),
        ae_restrict_of_ae (by rw [ae_iff]; simpa using hz (1 / 2) : ∀ᵐ x : ℝ × ℝ, x.1 ≠ 1 / 2)] with x hx h0 h1
      exact ⟨hx, lt_of_le_of_ne hx.1.1 (Ne.symm h0), lt_of_le_of_ne hx.1.2 h1⟩
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (Measure.ae_prod_iff_ae_ae ((measurableSet_posHalfSquare.inter ((measurableSet_Ioi.preimage measurable_fst).inter (measurableSet_Iio.preimage measurable_fst))).prod
      (measurableSet_posHalfSquare.inter ((measurableSet_Ioi.preimage measurable_fst).inter (measurableSet_Iio.preimage measurable_fst))))).mpr
      (by filter_upwards [h1] with x hx; filter_upwards [h1] with y hy; exact ⟨hx, hy⟩)
  have hev_Q : ∀ {x : ℝ × ℝ}, x ∈ posHalfSquare → 0 < x.1 → x.1 < 1 / 2 → ∀ᶠ r : ℕ in atTop, x ∈ Qδ r := fun {x} hx h0 h1 => by
    have ht : Tendsto (fun r : ℕ => δseq r / 2) atTop (nhds 0) := by
      simpa [δseq] using (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).div_const 2
    filter_upwards [(tendsto_order.mp ht).2 (min x.1 (1 / 2 - x.1)) (lt_min h0 (by linarith))] with r hr
    exact ⟨⟨(hr.trans_le (min_le_left _ _)).le, by linarith [hr.trans_le (min_le_right _ _)]⟩, hx.2⟩
  have hmoll_bd : ∀ r x y, |mollCov m N (δseq r) x y| ≤ B := fun r x y => by
    rw [← Real.norm_eq_abs]; unfold mollCov
    have hs := (Summable.of_norm_bounded (summable_strip_k1 m hm N) (moll_term_norm_le m hm N (δseq r) x y)).norm
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (moll_term_norm_le m hm N (δseq r) x y) (summable_strip_k1 m hm N))
  have hcross_bd : ∀ r x y, |mollCrossCov m N (δseq r) x y| ≤ B := fun r x y => by
    unfold mollCrossCov
    calc |∑ k ∈ box2D N, _| ≤ ∑ k ∈ box2D N, (gffEig m k)⁻¹ := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ => by
            have hinv := inv_nonneg.mpr (gffEig_pos hm k).le; rw [abs_mul, abs_mul, abs_of_nonneg hinv]
            exact (mul_le_mul (mul_le_mul_of_nonneg_right (abs_sincWeight_le_one _ _) hinv) (Real.abs_cos_le_one _) (abs_nonneg _) (by linarith)).trans_eq (by ring))
      _ = ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N, ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹ := by unfold box2D; rw [Finset.sum_product]
      _ ≤ B := (summable_strip_k1 m hm N).sum_le_tsum _ fun _ _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (gffEig_pos hm _).le
  have hmoll_pt : ∀ x y, Tendsto (fun r => mollCov m N (δseq r) x y) atTop (nhds (stripCov m N x y)) := fun x y => by
    let hb := summable_strip_k1 m hm N
    let f : ℕ → ℤ → ℝ := fun r k₁ => ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (sincWeight (δseq r) k₁) ^ 2 *
      (gffEig m (k₁, k₂))⁻¹ * Real.cos (2 * Real.pi * ((k₁ : ℝ) * (x.1 - y.1) + (k₂ : ℝ) * (x.2 - y.2)))
    let F : ℤ → ℝ := fun k₁ => ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹ *
      Real.cos (2 * Real.pi * ((k₁ : ℝ) * (x.1 - y.1) + (k₂ : ℝ) * (x.2 - y.2)))
    have hf_s : ∀ r, Summable (f r) := fun r => Summable.of_norm_bounded hb (moll_term_norm_le m hm N (δseq r) x y)
    have hF_s : Summable F := Summable.of_norm_bounded hb (hstrip_norm x y)
    rw [Metric.tendsto_atTop]; intro γ hγ
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp (tendsto_sum_Icc_of_summable hb) (γ / 4) (by positivity)
    have htail : B - ∑ k₁ ∈ Finset.Icc (-(K₀ : ℤ)) K₀, ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹ < γ / 4 := by
      have h1 := hK₀ K₀ le_rfl; rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (hb.sum_le_tsum _ fun _ _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (gffEig_pos hm _).le))] at h1; exact h1
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp (tendsto_finsetSum (Finset.Icc (-(K₀ : ℤ)) K₀) fun k₁ _ =>
      tendsto_finsetSum (Finset.Icc (-(N : ℤ)) N) fun k₂ _ => by
        simpa only [one_pow, one_mul] using (((tendsto_sincWeight k₁).pow 2).mul_const ((gffEig m (k₁, k₂))⁻¹)).mul_const
          (Real.cos (2 * Real.pi * ((k₁ : ℝ) * (x.1 - y.1) + (k₂ : ℝ) * (x.2 - y.2))))) (γ / 2) (by positivity)
    refine ⟨R, fun r hr => ?_⟩; rw [Real.dist_eq]; change |(∑' k₁, f r k₁) - ∑' k₁, F k₁| < γ
    let C : Set ℤ := (↑(Finset.Icc (-(K₀ : ℤ)) K₀) : Set ℤ)ᶜ
    have hcompl : |∑' k₁ : C, (f r k₁.1 - F k₁.1)| ≤ 2 * (B - ∑ k₁ ∈ Finset.Icc (-(K₀ : ℤ)) K₀, ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹) := by
      rw [← Real.norm_eq_abs]; have hcs := (((hf_s r).sub hF_s).subtype C).norm
      have h1 : ‖∑' k₁ : C, (f r k₁.1 - F k₁.1)‖ ≤ ∑' k₁ : C, (2 * ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁.1, k₂))⁻¹) :=
        (norm_tsum_le_tsum_norm hcs).trans (hcs.tsum_le_tsum (fun k => (norm_sub_le _ _).trans
          (by linarith [moll_term_norm_le m hm N (δseq r) x y k.1, hstrip_norm x y k.1])) ((hb.subtype C).mul_left 2))
      have hsum_g := hb.sum_add_tsum_compl (s := Finset.Icc (-(K₀ : ℤ)) K₀); rw [tsum_mul_left] at h1; linarith
    have hfin : |∑ k₁ ∈ Finset.Icc (-(K₀ : ℤ)) K₀, (f r k₁ - F k₁)| < γ / 2 := by rw [Finset.sum_sub_distrib]; simpa [Real.dist_eq] using hR r hr
    rw [← (hf_s r).tsum_sub hF_s, ← ((hf_s r).sub hF_s).sum_add_tsum_compl (s := Finset.Icc (-(K₀ : ℤ)) K₀)]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hdom_lim : ∀ (A_seq B_seq : ℕ → Set (ℝ × ℝ)) (F_seq : ℕ → (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (F_lim : (ℝ × ℝ) → (ℝ × ℝ) → ℝ),
      (∀ r, MeasurableSet (A_seq r)) → (∀ r, MeasurableSet (B_seq r)) →
      (∀ r, A_seq r ⊆ posHalfSquare) → (∀ r, B_seq r ⊆ posHalfSquare) →
      (∀ r, Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => F_seq r p.1 p.2) →
      (Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => F_lim p.1 p.2) →
      (∀ r x y, |F_seq r x y| ≤ B) → (∀ x y, |F_lim x y| ≤ B) →
      (∀ᵐ p ∂(volume.restrict (posHalfSquare ×ˢ posHalfSquare)),
        Tendsto (fun r => (A_seq r ×ˢ B_seq r).indicator (fun q => (F_seq r q.1 q.2) ^ 3 * (g q.1 * g q.2)) p) atTop
          (nhds ((F_lim p.1 p.2) ^ 3 * (g p.1 * g p.2)))) →
      Tendsto (fun r => ∫ x in A_seq r, ∫ y in B_seq r, (F_seq r x y) ^ 3 * (g x * g y)) atTop
        (nhds (∫ x in posHalfSquare, ∫ y in posHalfSquare, (F_lim x y) ^ 3 * (g x * g y))) :=
    fun A_seq B_seq F_seq F_lim hAm hBm hAs hBs hFc hFlc hFb hFlb hpt => by
      have hrew_r : ∀ r, ∫ x in A_seq r, ∫ y in B_seq r, (F_seq r x y) ^ 3 * (g x * g y) =
          ∫ p in posHalfSquare ×ˢ posHalfSquare, (A_seq r ×ˢ B_seq r).indicator (fun p => (F_seq r p.1 p.2) ^ 3 * (g p.1 * g p.2)) p := fun r => by
        rw [hprod_eq (A_seq r) (B_seq r) (hAm r) (hBm r) ((hAs r).trans hpos_sub_u) ((hBs r).trans hpos_sub_u)
            (fun x y => (F_seq r x y) ^ 3) ((hFc r).pow 3) (fun x y => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hFb r x y) 3),
          ← integral_indicator ((hAm r).prod (hBm r)), ← integral_indicator (measurableSet_posHalfSquare.prod measurableSet_posHalfSquare)]
        congr 1; ext p; by_cases hp : p ∈ A_seq r ×ˢ B_seq r
        · simp [hp, hAs r hp.1, hBs r hp.2]
        · by_cases hp2 : p ∈ posHalfSquare ×ˢ posHalfSquare <;> simp [hp, hp2]
      simp_rw [hrew_r, hprod_eq posHalfSquare posHalfSquare measurableSet_posHalfSquare measurableSet_posHalfSquare hpos_sub_u hpos_sub_u
          (fun x y => (F_lim x y) ^ 3) (hFlc.pow 3) (fun x y => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hFlb x y) 3)]
      exact tendsto_integral_of_dominated_convergence (fun _ => B ^ 3 * M ^ 2)
        (fun r => ((((hFc r).pow 3).measurable.mul ((hg_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd))).indicator ((hAm r).prod (hBm r))).aestronglyMeasurable)
        (integrableOn_const hvol_pp) (fun r => (ae_restrict_mem (measurableSet_posHalfSquare.prod measurableSet_posHalfSquare)).mono fun p ⟨h1, h2⟩ => by
          rw [Real.norm_eq_abs]; by_cases hp : p ∈ A_seq r ×ˢ B_seq r
          · simp only [Set.indicator_of_mem hp, abs_mul, abs_pow, sq]
            exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hFb r p.1 p.2) 3) (mul_le_mul (hg_bd _ (hpos_sub_u h1)) (hg_bd _ (hpos_sub_u h2)) (abs_nonneg _) hM) (by positivity) (by positivity)
          · simp [hp]; positivity) hpt
  have hlim_moll : Tendsto (fun r => ∫ x in Qδ r, ∫ y in Qδ r, (mollCov m N (δseq r) x y) ^ 3 * (g x * g y)) atTop
      (nhds (∫ x in posHalfSquare, ∫ y in posHalfSquare, (stripCov m N x y) ^ 3 * (g x * g y))) :=
    hdom_lim Qδ Qδ (fun r => mollCov m N (δseq r)) (stripCov m N) hQ_meas hQ_meas hQ_sub hQ_sub
      (fun r => hmoll_cont (δseq r)) hstrip_cont hmoll_bd (fun x y => by
        rw [← Real.norm_eq_abs]; unfold stripCov
        have hs := (Summable.of_norm_bounded (summable_strip_k1 m hm N) (hstrip_norm x y)).norm
        exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (hstrip_norm x y) (summable_strip_k1 m hm N)))
      (by filter_upwards [hae_int] with p ⟨⟨hx, hx0, hx1⟩, ⟨hy, hy0, hy1⟩⟩
          exact (((hmoll_pt p.1 p.2).pow 3).mul_const (g p.1 * g p.2)).congr'
            (((hev_Q hx hx0 hx1).and (hev_Q hy hy0 hy1)).mono fun r ⟨h1, h2⟩ => (Set.indicator_of_mem (Set.mk_mem_prod h1 h2) _).symm))
  have hlim_cross : Tendsto (fun r => ∫ x in Qδ r, ∫ y in posHalfSquare, (mollCrossCov m N (δseq r) x y) ^ 3 * (g x * g y)) atTop
      (nhds (∫ x in posHalfSquare, ∫ y in posHalfSquare, (gffCov m N x y) ^ 3 * (g x * g y))) :=
    hdom_lim Qδ (fun _ => posHalfSquare) (fun r => mollCrossCov m N (δseq r)) (gffCov m N) hQ_meas (fun _ => measurableSet_posHalfSquare) hQ_sub (fun _ => Set.Subset.rfl)
      (fun r => continuous_finsetSum _ fun _ _ => by fun_prop) (continuous_finsetSum _ fun _ _ => by fun_prop) hcross_bd (fun x y => by
        unfold gffCov
        calc |∑ k ∈ box2D N, _| ≤ ∑ k ∈ box2D N, (gffEig m k)⁻¹ := (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun k _ => by have hinv := inv_nonneg.mpr (gffEig_pos hm k).le; rw [abs_mul, abs_of_nonneg hinv]; exact mul_le_of_le_one_right hinv (Real.abs_cos_le_one _))
          _ = ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N, ∑ k₂ ∈ Finset.Icc (-(N : ℤ)) N, (gffEig m (k₁, k₂))⁻¹ := by unfold box2D; rw [Finset.sum_product]
          _ ≤ B := (summable_strip_k1 m hm N).sum_le_tsum _ fun _ _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (gffEig_pos hm _).le)
      (by filter_upwards [hae_int] with p ⟨⟨hx, hx0, hx1⟩, ⟨hy, _, _⟩⟩
          exact (((tendsto_finsetSum _ fun k _ => by
            simpa only [one_mul] using ((tendsto_sincWeight k.1).mul_const ((gffEig m k)⁻¹)).mul_const
              (Real.cos (2 * Real.pi * ((k.1 : ℝ) * (p.1.1 - p.2.1) + (k.2 : ℝ) * (p.1.2 - p.2.2))))).pow 3).mul_const _).congr'
            ((hev_Q hx hx0 hx1).mono fun r hr => (Set.indicator_of_mem (Set.mk_mem_prod hr hy) _).symm))
  have hlim_r := ((hlim_moll.const_mul 6).sub ((hlim_cross.const_mul 6).const_mul 2)).add
    (tendsto_const_nhds (x := 6 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (gffCov m N x y) ^ 3 * (g x * g y)))
  rw [show (6 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (stripCov m N x y) ^ 3 * (g x * g y)) -
      2 * (6 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (gffCov m N x y) ^ 3 * (g x * g y)) +
      (6 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (gffCov m N x y) ^ 3 * (g x * g y)) =
      (6 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (stripCov m N x y) ^ 3 * (g x * g y)) -
      (6 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (gffCov m N x y) ^ 3 * (g x * g y)) by ring] at hlim_r
  obtain ⟨r, hr⟩ := ((tendsto_order.mp hlim_r).2 (ε ^ 2 / 8) (hstrip_le.trans_lt (htail_lt.trans (by nlinarith [sq_pos_of_pos hε])))).exists
  let δ : ℝ := δseq r
  have hδ0 : 0 < δ := hδ0_seq r
  have hδ4 : δ < 1 / 4 := by dsimp [δ, δseq]; rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) r]
  let Q : Set (ℝ × ℝ) := Set.Icc (δ / 2) (1 / 2 - δ / 2) ×ˢ Set.Icc (0 : ℝ) 1
  let Φ : ℝ × ℝ → Lp ℝ 2 (gffMeasure m hm) := fun x =>
    if hx : x.1 ∈ Set.Icc (δ / 2) (1 / 2 - δ / 2) then
      (tendsto_wickMoll3CutoffLp m hm N δ hδ0 hδ4 x hx).choose.toLp _
    else 0
  have hΦ_cont : ContinuousOn Φ Q := by
    rw [Metric.continuousOn_iff]; intro x hx γ hγ
    have hcont_y : Continuous (fun y : ℝ × ℝ => 12 * ((mollVar m N δ) ^ 3 - (mollCov m N δ x y) ^ 3)) :=
      ((continuous_const.sub (((hmoll_cont δ).comp (continuous_const.prodMk continuous_id)).pow 3)).const_mul 12)
    have hval0 : 12 * ((mollVar m N δ) ^ 3 - (mollCov m N δ x x) ^ 3) = 0 := by unfold mollVar mollCov; simp
    obtain ⟨η, hη, hη_lt⟩ := Metric.continuousAt_iff.mp hcont_y.continuousAt (γ ^ 2) (sq_pos_of_pos hγ)
    refine ⟨η, hη, fun y hy hxy => ?_⟩; rw [dist_eq_norm]
    have hsq : ‖Φ y - Φ x‖ ^ 2 = 12 * ((mollVar m N δ) ^ 3 - (mollCov m N δ x y) ^ 3) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (Φ x)]
      simp only [Φ, dif_pos hy.1, dif_pos hx.1, inner_wickMoll3_eq]
      rw [show mollCov m N δ x x = mollVar m N δ by unfold mollVar mollCov; simp,
        show mollCov m N δ y y = mollVar m N δ by unfold mollVar mollCov; simp]; ring
    have hlt := hη_lt hxy; rw [hval0, Real.dist_eq, sub_zero, ← hsq, abs_of_nonneg (sq_nonneg _)] at hlt; nlinarith [norm_nonneg (Φ y - Φ x)]
  obtain ⟨CΦ, hCΦ⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact Q).exists_bound_of_continuousOn hΦ_cont
  have hgΦ_int : IntegrableOn (fun x => g x • Φ x) Q volume := by
    refine (integrableOn_const (C := M * max CΦ 0) (ne_top_of_le_ne_top (by rw [volume_unitSquare]; exact ENNReal.one_ne_top) (measure_mono ((hQ_sub r).trans hpos_sub_u)))).mono'
      (hg_meas.aestronglyMeasurable.smul (hΦ_cont.aestronglyMeasurable (hQ_meas r)))
      ((ae_restrict_mem (hQ_meas r)).mono fun x hx => by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (hg_bd x ((hQ_sub r).trans hpos_sub_u hx)) ((hCΦ x hx).trans (le_max_left _ _)) (norm_nonneg _) hM)
  let J : Lp ℝ 2 (gffMeasure m hm) := ∫ x in Q, g x • Φ x
  have hΦ_in_K : ∀ x ∈ Q, Φ x ∈ K := fun x hx => by
    change InPosTimeL2Closure m hm ((Φ x : Lp ℝ 2 (gffMeasure m hm)) : GFFSample → ℝ); simp only [Φ, dif_pos hx.1]
    exact hlift (tendsto_wickMoll3CutoffLp m hm N δ hδ0 hδ4 x hx.1).choose.coeFn_toLp (by
      rw [show (fun ω => wickPoly 3 (mollVar m N δ) (phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx.1) ω)) =
          fun ω => (phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx.1) ω) ^ 3 + ((-3 * mollVar m N δ) * (phiSmearedPos m hm (mollTest N δ hδ0 hδ4 x hx.1) ω) ^ 1) from
          funext fun _ => by rw [wickPoly_three, pow_one]; ring]
      exact inPosTimeL2Closure_add m hm (inPosTimeL2Closure_phiSmearedPos_pow m hm _ 3)
        (inPosTimeL2Closure_smul m hm _ (inPosTimeL2Closure_phiSmearedPos_pow m hm _ 1)))
  have hJ_in_K : J ∈ K := by
    rw [← hK_orth, Submodule.mem_orthogonal]; intro u hu
    have hcomm := (innerSL ℝ u).integral_comp_comm hgΦ_int; simp only [innerSL_apply_apply] at hcomm
    rw [← hcomm]; exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [real_inner_comm]; exact (Submodule.mem_orthogonal K u).mp hu (g x • Φ x) (K.smul_mem (g x) (hΦ_in_K x hx))
  let VN := wickSmearedLp m hm N 3 hg_meas hM hg_bd
  have hJV : inner ℝ J VN = 6 * ∫ x in Q, ∫ y in posHalfSquare, (mollCrossCov m N δ x y) ^ 3 * (g x * g y) := by
    rw [real_inner_comm]; have hcomm := (innerSL ℝ VN).integral_comp_comm hgΦ_int
    simp only [innerSL_apply_apply] at hcomm; rw [← hcomm, ← integral_const_mul]
    refine setIntegral_congr_fun (hQ_meas r) fun x hx => ?_
    rw [real_inner_comm, inner_smul_left, starRingEnd_apply, star_trivial]; simp only [Φ, dif_pos hx.1]
    rw [inner_wickMoll3_wickSmeared_eq m hm N δ hδ0 hδ4 x hx.1 hg_meas hM hg_bd hg_supp, ← mul_assoc, mul_comm (g x) 6, mul_assoc, ← integral_const_mul]
    congr 1; exact setIntegral_congr_fun measurableSet_posHalfSquare fun y _ => by ring
  have hJJ : inner ℝ J J = 6 * ∫ x in Q, ∫ y in Q, (mollCov m N δ x y) ^ 3 * (g x * g y) := by
    have hcomm1 := (innerSL ℝ J).integral_comp_comm hgΦ_int; simp only [innerSL_apply_apply] at hcomm1; rw [← hcomm1, ← integral_const_mul]
    refine setIntegral_congr_fun (hQ_meas r) fun x hx => ?_; rw [real_inner_comm]
    have hcomm2 := (innerSL ℝ (g x • Φ x)).integral_comp_comm hgΦ_int; simp only [innerSL_apply_apply] at hcomm2; rw [← hcomm2, ← integral_const_mul]
    refine setIntegral_congr_fun (hQ_meas r) fun y hy => ?_
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]; simp only [Φ, dif_pos hx.1, dif_pos hy.1]; rw [inner_wickMoll3_eq]; ring
  have hVV : inner ℝ VN VN = 6 * ∫ x in posHalfSquare, ∫ y in posHalfSquare, (gffCov m N x y) ^ 3 * (g x * g y) := by
    rw [L2.inner_def, show ∫ ω, inner ℝ (VN ω) (VN ω) ∂gffMeasure m hm = ∫ ω, (wickSmeared m N 3 g ω) ^ 2 ∂gffMeasure m hm from
      integral_congr_ae ((MemLp.coeFn_toLp (memLp_wickSmeared m hm N 3 hg_meas hM hg_bd 2 (by simp))).mono fun ω hω => by
        dsimp only [VN, wickSmearedLp] at hω ⊢; rw [hω, RCLike.inner_apply, conj_trivial, sq])]
    have hm3 := integral_wickSmeared_mul m hm (le_refl N) 3 3 hg_meas hg_meas hM hM hg_bd hg_bd
    simp only [↓reduceIte, ← sq] at hm3; rw [hm3, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num]; congr 1
    simp_rw [show ∀ x : ℝ × ℝ, ∫ y in unitSquare, (gffCov m N x y) ^ 3 * (g x * g y) = (∫ y in posHalfSquare, (gffCov m N x y) ^ 3 * g y) * g x from fun x => by
        rw [show (fun y => (gffCov m N x y) ^ 3 * (g x * g y)) = fun y => g x * ((gffCov m N x y) ^ 3 * g y) from funext fun _ => by ring,
          integral_const_mul, setIntegral_unitSquare_eq_posHalfSquare hg_supp, mul_comm],
      show ∀ x : ℝ × ℝ, ∫ y in posHalfSquare, (gffCov m N x y) ^ 3 * (g x * g y) = (∫ y in posHalfSquare, (gffCov m N x y) ^ 3 * g y) * g x from fun x => by
        rw [show (fun y => (gffCov m N x y) ^ 3 * (g x * g y)) = fun y => g x * ((gffCov m N x y) ^ 3 * g y) from funext fun _ => by ring, integral_const_mul, mul_comm]]
    exact setIntegral_unitSquare_eq_posHalfSquare hg_supp _
  have hJVN : ‖J - VN‖ ^ 2 < ε ^ 2 / 8 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm J VN, hJJ, hJV, hVV]; linarith [hr]
  refine ⟨(J : GFFSample → ℝ), hJ_in_K, ?_⟩
  let Vlim := wickSmearedLimit m hm (by omega : 1 ≤ 3) hg_meas hM hg_bd
  rw [show ∫ ω, (wickSmeared3LimitRep m hm hg_meas hM hg_bd ω - (J : GFFSample → ℝ) ω) ^ 2 ∂gffMeasure m hm = ‖Vlim - J‖ ^ 2 by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub Vlim J, wickSmeared3LimitRep_ae_eq m hm hg_meas hM hg_bd] with ω hsub hrep
    rw [hsub, Pi.sub_apply, hrep, RCLike.inner_apply, conj_trivial, sq]]
  have h1 : ‖Vlim - VN‖ ^ 2 < ε ^ 2 / 16 := by rw [norm_sub_rev]; exact (norm_sq_wickSmearedLp_sub_limit_le m hm N (by omega : 1 ≤ 3) hg_meas hM hg_bd).trans_lt htail_lt
  have htri : ‖Vlim - J‖ ≤ ‖Vlim - VN‖ + ‖J - VN‖ := by simpa [norm_sub_rev VN J] using norm_sub_le_norm_sub_add_norm_sub Vlim VN J
  nlinarith [norm_nonneg (Vlim - J), norm_nonneg (Vlim - VN), norm_nonneg (J - VN), sq_nonneg (‖Vlim - VN‖ - ‖J - VN‖), sq_pos_of_pos hε]

end

end EverythingIsALie.Bridge.Phi42D
