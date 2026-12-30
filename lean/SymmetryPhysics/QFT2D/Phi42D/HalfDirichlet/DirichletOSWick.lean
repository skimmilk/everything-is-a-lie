/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletOSWickBox

/-!
# Positive-Time Membership of Continuum Dirichlet Wick Powers `dirWickLimitRep`

Proves that every continuum smeared Dirichlet Wick power `dirWickLimitRep m hm hd g` with an
`L²([0, 1]²)` weight `g` vanishing on `x₁ < 1/2` belongs to `InDirPosTimeL2Closure m hm`:

1. **Uniform `L²` Convergence of Rectangular-Box Wick Polynomials (`dirSpatialWick_lp_approx`):**
   for fixed spatial cutoff `M`, the `Lp ℝ 2`-valued map `x ↦ :φ_{rectBox K₁ M}(x)^d:` converges
   uniformly on `ℝ²` to the continuous bounded `Lp ℝ 2`-valued map `x ↦ :Φ_M(x)^d:`.
2. **Bochner Integral in `K` & Exact Pythagorean Bound (`dirWickPos_inDirPosTimeL2Closure`):**
   integrates `x ↦ g x • :Φ_M(x)^d:` inside the closed positive-time subspace `K = Kᗮᗮ` and bounds
   `‖J_M(g) - dirWickLp m hm M d g‖₂² ≤ 4^d * wickConvConst (2 * m) d * (∫ g²) * (M + 1)⁻¹ → 0`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

private def dirRectWickLp (m : ℝ) (hm : 0 < m) (K₁ M d : ℕ) (x : ℝ × ℝ) :
    Lp ℝ 2 (gffMeasure (2 * m) (mul_pos zero_lt_two hm)) :=
  (memLp_wickPoly_box m hm (rectBox K₁ M) d x).toLp _

private def dirSpatialWickLp (m : ℝ) (hm : 0 < m) (M d : ℕ) (x : ℝ × ℝ) :
    Lp ℝ 2 (gffMeasure (2 * m) (mul_pos zero_lt_two hm)) :=
  (memLp_dirSpatialWick_all m hm M d x 2 (by simp)).toLp (dirSpatialWick m hm M d x)

private lemma inner_dirRectWickLp (m : ℝ) (hm : 0 < m) (M d : ℕ) {A B : ℕ} (hAB : A ≤ B) (x y : ℝ × ℝ) :
    inner ℝ (dirRectWickLp m hm A M d x) (dirRectWickLp m hm B M d y) =
      (d.factorial : ℝ) * (dirCovBox m (rectBox A M) x y) ^ d := by
  have hsub : rectBox A M ⊆ rectBox B M :=
    Finset.product_subset_product (Finset.Icc_subset_Icc_right (by exact_mod_cast hAB)) Subset.rfl
  rw [L2.inner_def]
  refine (integral_congr_ae (by
    filter_upwards [MemLp.coeFn_toLp (memLp_wickPoly_box m hm (rectBox A M) d x),
      MemLp.coeFn_toLp (memLp_wickPoly_box m hm (rectBox B M) d y)] with ω hA hB
    dsimp only [dirRectWickLp]; rw [hA, hB, RCLike.inner_apply, conj_trivial, mul_comm])).trans
    (integral_wickPoly_box_mul m hm hsub d x y)

private lemma norm_sq_dirRectWickLp_sub (m : ℝ) (hm : 0 < m) (M d : ℕ) {A B : ℕ} (hAB : A ≤ B) (x : ℝ × ℝ) :
    ‖dirRectWickLp m hm B M d x - dirRectWickLp m hm A M d x‖ ^ 2 =
      (d.factorial : ℝ) * ((dirCovBox m (rectBox B M) x x) ^ d - (dirCovBox m (rectBox A M) x x) ^ d) := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm (dirRectWickLp m hm A M d x) (dirRectWickLp m hm B M d x),
    inner_dirRectWickLp m hm M d le_rfl x x, inner_dirRectWickLp m hm M d le_rfl x x,
    inner_dirRectWickLp m hm M d hAB x x]; ring

private lemma tendsto_dirCovBox_rect (m : ℝ) (hm : 0 < m) (M : ℕ) (x : ℝ × ℝ) :
    Tendsto (fun K₁ => dirCovBox m (rectBox K₁ M) x x) atTop (𝓝 (dirSpatialVar m M x)) := by
  simp_rw [dirCovBox_rect_eq_sum_range]; unfold dirSpatialVar
  exact tendsto_finsetSum (Finset.Icc 1 M) fun k₂ _ =>
    (((summable_sin1D_sq_eig m hm k₂ x.1).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).const_mul _

private lemma lp_coeFn_sum {ι : Type*} {μ : Measure GFFSample} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : GFFSample → ℝ) =ᵐ[μ] fun ω => ∑ i ∈ s, (f i : GFFSample → ℝ) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Lp.coeFn_zero ℝ 2 μ).mono fun ω hω => by simpa [Finset.sum_empty] using hω
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω hadd hs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hs]

private lemma tendsto_dirRectWickLp_to_spatial (m : ℝ) (hm : 0 < m) (M d : ℕ) (x : ℝ × ℝ) :
    Tendsto (fun K₁ => dirRectWickLp m hm K₁ M d x) atTop (𝓝 (dirSpatialWickLp m hm M d x)) := by
  have hcauchy : CauchySeq (fun K₁ => dirRectWickLp m hm K₁ M d x) := by
    rw [Metric.cauchySeq_iff]; intro γ hγ
    have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ((tendsto_dirCovBox_rect m hm M x).pow d).cauchySeq (γ ^ 2 / (d.factorial : ℝ)) (div_pos (sq_pos_of_pos hγ) hfac)
    refine ⟨N, fun A hA B hB => ?_⟩
    wlog hAB : A ≤ B generalizing A B
    · rw [dist_comm]; exact this B hB A hA (le_of_not_ge hAB)
    rw [dist_eq_norm, norm_sub_rev]
    have hsq : ‖dirRectWickLp m hm B M d x - dirRectWickLp m hm A M d x‖ ^ 2 < γ ^ 2 := by
      rw [norm_sq_dirRectWickLp_sub m hm M d hAB x]
      have hab : (dirCovBox m (rectBox B M) x x) ^ d - (dirCovBox m (rectBox A M) x x) ^ d < γ ^ 2 / (d.factorial : ℝ) :=
        (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN B hB A hA)
      exact (mul_lt_mul_of_pos_left hab hfac).trans_eq (mul_div_cancel₀ _ hfac.ne')
    nlinarith [norm_nonneg (dirRectWickLp m hm B M d x - dirRectWickLp m hm A M d x)]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hphi_lim : Tendsto (fun K₁ => dirRectWickLp m hm K₁ M 1 x)
      atTop (𝓝 ((memLp_dirSpatialField_all m hm M x 2 (by simp)).toLp (dirSpatialField m hm M x))) := by
    have hsum_lp : ∀ K₁, dirRectWickLp m hm K₁ M 1 x =
        ∑ k₂ ∈ Finset.Icc 1 M, sin1D k₂ x.2 • dirSliceCutoffLp m hm K₁ k₂ x.1 := fun K₁ => by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (memLp_wickPoly_box m hm (rectBox K₁ M) 1 x),
        lp_coeFn_sum (Finset.Icc 1 M) (fun k₂ => sin1D k₂ x.2 • dirSliceCutoffLp m hm K₁ k₂ x.1),
        ae_all_iff.mpr fun k₂ : ℕ => Lp.coeFn_smul (sin1D k₂ x.2) (dirSliceCutoffLp m hm K₁ k₂ x.1),
        ae_all_iff.mpr fun k₂ : ℕ => MemLp.coeFn_toLp (memLp_dirSliceCutoff m hm K₁ k₂ x.1 2 (by simp))] with ω h1 h2 h3 h4
      dsimp only [dirRectWickLp] at h1 ⊢
      rw [h1, h2, wickPoly_one]; simp_rw [h3, Pi.smul_apply, smul_eq_mul, dirSliceCutoffLp, h4]
      unfold phiDirBox linMode rectBox; rw [Finset.sum_product_right]
      refine (Finset.sum_nbij (fun k₂ : ℕ => (k₂ : ℤ)) (fun k₂ hk₂ => by simp only [Finset.mem_Icc] at hk₂ ⊢; omega)
        (fun a _ b _ h => Int.ofNat.inj h) (fun k₂ hk₂ => by simp only [Finset.mem_coe, Finset.mem_Icc] at hk₂; exact ⟨k₂.toNat, Finset.mem_coe.mpr (by simp only [Finset.mem_Icc]; omega), by dsimp only; omega⟩)
        fun k₂ _ => ?_).symm
      unfold dirSliceCutoff; rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun k₁ : ℕ => (k₁ : ℤ)) (fun k₁ hk₁ => by simp only [Finset.mem_Icc] at hk₁ ⊢; omega)
        (fun a _ b _ h => Int.ofNat.inj h) (fun k₁ hk₁ => by simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁; exact ⟨k₁.toNat, Finset.mem_coe.mpr (by simp only [Finset.mem_Icc]; omega), by dsimp only; omega⟩)
        fun k₁ _ => by unfold sin2D; simp only [Int.toNat_natCast]; ring
    have hlim_lp : (memLp_dirSpatialField_all m hm M x 2 (by simp)).toLp (dirSpatialField m hm M x) =
        ∑ k₂ ∈ Finset.Icc 1 M, sin1D k₂ x.2 • dirSliceLp m hm k₂ x.1 := by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (memLp_dirSpatialField_all m hm M x 2 (by simp)),
        lp_coeFn_sum (Finset.Icc 1 M) (fun k₂ => sin1D k₂ x.2 • dirSliceLp m hm k₂ x.1),
        ae_all_iff.mpr fun k₂ : ℕ => Lp.coeFn_smul (sin1D k₂ x.2) (dirSliceLp m hm k₂ x.1),
        ae_all_iff.mpr fun k₂ : ℕ => dirSliceRep_ae_eq m hm k₂ x.1] with ω h1 h2 h3 h4
      rw [h1, h2]; unfold dirSpatialField
      exact Finset.sum_congr rfl fun k₂ _ => by rw [h3 k₂, Pi.smul_apply, smul_eq_mul, ← h4 k₂]
    simp_rw [hsum_lp, hlim_lp]; exact tendsto_finsetSum (Finset.Icc 1 M) fun k₂ _ => (tendsto_dirSliceCutoffLp m hm k₂ x.1).const_smul _
  obtain ⟨ns₁, hns₁_m, hns₁_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) hL).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂_m, hns₂_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) (hphi_lim.comp hns₁_m.tendsto_atTop)).exists_seq_tendsto_ae
  let φ := ns₁ ∘ ns₂
  have hL_eq : L = dirSpatialWickLp m hm M d x := by
    apply Lp.ext
    filter_upwards [hns₁_ae, hns₂_ae, MemLp.coeFn_toLp (memLp_dirSpatialWick_all m hm M d x 2 (by simp)),
      MemLp.coeFn_toLp (memLp_dirSpatialField_all m hm M x 2 (by simp)),
      ae_all_iff.mpr fun r => MemLp.coeFn_toLp (memLp_wickPoly_box m hm (rectBox (φ r) M) d x),
      ae_all_iff.mpr fun r => MemLp.coeFn_toLp (memLp_wickPoly_box m hm (rectBox (φ r) M) 1 x)] with ω h1 h2 hsp hfld hrW hrP
    have hl1 : Tendsto (fun r => wickPoly d (dirCovBox m (rectBox (φ r) M) x x) (phiDirBox (rectBox (φ r) M) ω x)) atTop (𝓝 ((L : GFFSample → ℝ) ω)) :=
      (h1.comp hns₂_m.tendsto_atTop).congr fun r => by dsimp only [dirRectWickLp, φ] at hrW ⊢; exact hrW r
    have hphi_pt : Tendsto (fun r => phiDirBox (rectBox (φ r) M) ω x) atTop (𝓝 (dirSpatialField m hm M x ω)) := by
      rw [← hfld]
      exact h2.congr fun r => by dsimp only [Function.comp_apply, dirRectWickLp, φ] at hrP ⊢; simpa only [wickPoly_one] using hrP r
    have hl2 : Tendsto (fun r => wickPoly d (dirCovBox m (rectBox (φ r) M) x x) (phiDirBox (rectBox (φ r) M) ω x)) atTop (𝓝 ((dirSpatialWickLp m hm M d x : GFFSample → ℝ) ω)) := by
      dsimp only [dirSpatialWickLp]; rw [hsp]; unfold dirSpatialWick
      exact (continuous_wickPoly_pair d).continuousAt.tendsto.comp (((tendsto_dirCovBox_rect m hm M x).comp (hns₁_m.comp hns₂_m).tendsto_atTop).prodMk_nhds hphi_pt)
    exact tendsto_nhds_unique hl1 hl2
  rwa [← hL_eq]

private lemma dirSpatialWick_lp_approx (m : ℝ) (hm : 0 < m) (M : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ K₁, Continuous (dirRectWickLp m hm K₁ M d)) ∧
      (∀ K₁ x, ‖dirRectWickLp m hm K₁ M d x‖ ≤ B) ∧
      Continuous (dirSpatialWickLp m hm M d) ∧
      (∀ x, ‖dirSpatialWickLp m hm M d x‖ ≤ B) ∧
      TendstoUniformly (fun K₁ => dirRectWickLp m hm K₁ M d) (dirSpatialWickLp m hm M d) atTop := by
  have h2m : 0 < 2 * m := mul_pos zero_lt_two hm
  let V_M : ℝ := ∑ k₂ ∈ Finset.Icc 1 M, 2 * ∑' k₁ : ℕ, if k₁ = 0 then (0 : ℝ) else 8 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹
  have hVM_nn : 0 ≤ V_M := Finset.sum_nonneg fun k₂ _ => mul_nonneg zero_le_two
    (tsum_nonneg fun k₁ => by split_ifs; exact le_rfl; exact mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos h2m _).le))
  have hcov_le_var : ∀ K₁ x, dirCovBox m (rectBox K₁ M) x x ≤ dirSpatialVar m M x := fun K₁ x => by
    rw [dirCovBox_rect_eq_sum_range]; unfold dirSpatialVar
    exact Finset.sum_le_sum fun k₂ _ => mul_le_mul_of_nonneg_left
      ((summable_sin1D_sq_eig m hm k₂ x.1).sum_le_tsum _ fun k₁ _ => by split_ifs; exact le_rfl; exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos h2m _).le)) (sq_nonneg _)) (sq_nonneg _)
  have hvar_le_VM : ∀ x, dirSpatialVar m M x ≤ V_M := fun x => Finset.sum_le_sum fun k₂ _ =>
    mul_le_mul (sin1D_sq_le_two k₂ x.2) ((summable_sin1D_sq_eig m hm k₂ x.1).tsum_le_tsum (fun k₁ => by
      by_cases hk₁ : k₁ = 0; · simp [hk₁]
      · rw [if_neg hk₁, if_neg hk₁]; nlinarith [sin1D_sq_le_two k₁ x.1, inv_nonneg.mpr (gffEig_pos h2m ((k₁ : ℤ), (k₂ : ℤ))).le])
      (summable_slice_k1 m hm k₂))
      (tsum_nonneg fun k₁ => by split_ifs; exact le_rfl; exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos h2m _).le)) (sq_nonneg _)) zero_le_two
  let tail1 : ℕ → ℝ := fun K₁ => ∑ k₂ ∈ Finset.Icc 1 M, 2 * ∑' k₁ : ℕ, 8 * (gffEig (2 * m) (((k₁ + (K₁ + 1) : ℕ) : ℤ), (k₂ : ℤ)))⁻¹
  have htail1_nn : ∀ K₁, 0 ≤ tail1 K₁ := fun K₁ => Finset.sum_nonneg fun k₂ _ =>
    mul_nonneg zero_le_two (tsum_nonneg fun k₁ => mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos h2m _).le))
  have htail1_lim : Tendsto tail1 atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.Icc 1 M)]
    refine tendsto_finsetSum (Finset.Icc 1 M) fun k₂ _ => ?_
    have hs := summable_slice_k1 m hm k₂
    let S_k₂ : ℝ := ∑' k₁ : ℕ, if k₁ = 0 then (0 : ℝ) else 8 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹
    have hteq : ∀ K₁, (∑' k₁ : ℕ, 8 * (gffEig (2 * m) (((k₁ + (K₁ + 1) : ℕ) : ℤ), (k₂ : ℤ)))⁻¹) =
        S_k₂ - ∑ k₁ ∈ Finset.range (K₁ + 1), (if k₁ = 0 then (0 : ℝ) else 8 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) := fun K₁ => by
      have h1 := hs.sum_add_tsum_nat_add (K₁ + 1)
      have h2 : (∑' k₁ : ℕ, if k₁ + (K₁ + 1) = 0 then (0 : ℝ) else 8 * (gffEig (2 * m) (((k₁ + (K₁ + 1) : ℕ) : ℤ), (k₂ : ℤ)))⁻¹) =
          ∑' k₁ : ℕ, 8 * (gffEig (2 * m) (((k₁ + (K₁ + 1) : ℕ) : ℤ), (k₂ : ℤ)))⁻¹ := tsum_congr fun k₁ => by simp
      dsimp only [S_k₂]; linarith
    simp_rw [hteq]
    simpa [S_k₂, sub_self] using ((tendsto_const_nhds (x := S_k₂)).sub ((hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))).const_mul (2 : ℝ)
  have hunif_sq : ∀ K₁ x, ‖dirSpatialWickLp m hm M d x - dirRectWickLp m hm K₁ M d x‖ ^ 2 ≤
      (d.factorial : ℝ) * (d : ℝ) * V_M ^ (d - 1) * tail1 K₁ := fun K₁ x => by
    have hsp_le : ‖dirSpatialWickLp m hm M d x - dirRectWickLp m hm K₁ M d x‖ ^ 2 ≤
        (d.factorial : ℝ) * ((dirSpatialVar m M x) ^ d - (dirCovBox m (rectBox K₁ M) x x) ^ d) :=
      le_of_tendsto ((((tendsto_dirRectWickLp_to_spatial m hm M d x).sub tendsto_const_nhds).norm).pow 2)
        ((eventually_ge_atTop K₁).mono fun B hB => by
          rw [norm_sq_dirRectWickLp_sub m hm M d hB x]
          exact mul_le_mul_of_nonneg_left (sub_le_sub_right (pow_le_pow_left₀ (dirCovBox_diag_nonneg hm _ x) (hcov_le_var B x) d) _) (Nat.cast_nonneg _))
    have hvd : dirSpatialVar m M x - dirCovBox m (rectBox K₁ M) x x ≤ tail1 K₁ := by
      rw [dirCovBox_rect_eq_sum_range]; unfold dirSpatialVar; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k₂ _ => ?_; rw [← mul_sub]
      have hs_k₂ := summable_sin1D_sq_eig m hm k₂ x.1
      have hsub_eq : (∑' k₁ : ℕ, if k₁ = 0 then (0 : ℝ) else 4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ * (sin1D k₁ x.1) ^ 2) -
          ∑ k₁ ∈ Finset.range (K₁ + 1), (if k₁ = 0 then (0 : ℝ) else 4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ * (sin1D k₁ x.1) ^ 2) =
          ∑' k₁ : ℕ, 4 * (gffEig (2 * m) (((k₁ + (K₁ + 1) : ℕ) : ℤ), (k₂ : ℤ)))⁻¹ * (sin1D (k₁ + (K₁ + 1)) x.1) ^ 2 := by
        have h1 := hs_k₂.sum_add_tsum_nat_add (K₁ + 1)
        have h2 : (∑' k₁ : ℕ, if k₁ + (K₁ + 1) = 0 then (0 : ℝ) else 4 * (gffEig (2 * m) (((k₁ + (K₁ + 1) : ℕ) : ℤ), (k₂ : ℤ)))⁻¹ * (sin1D (k₁ + (K₁ + 1)) x.1) ^ 2) =
            ∑' k₁ : ℕ, 4 * (gffEig (2 * m) (((k₁ + (K₁ + 1) : ℕ) : ℤ), (k₂ : ℤ)))⁻¹ * (sin1D (k₁ + (K₁ + 1)) x.1) ^ 2 := tsum_congr fun k₁ => by simp
        linarith
      rw [hsub_eq]
      have hsum_L : Summable (fun k₁ : ℕ => 4 * (gffEig (2 * m) (((k₁ + (K₁ + 1) : ℕ) : ℤ), (k₂ : ℤ)))⁻¹ * (sin1D (k₁ + (K₁ + 1)) x.1) ^ 2) :=
        (hs_k₂.comp_injective (add_left_injective (K₁ + 1))).congr fun k₁ => by simp
      have hsum_R : Summable (fun k₁ : ℕ => 8 * (gffEig (2 * m) (((k₁ + (K₁ + 1) : ℕ) : ℤ), (k₂ : ℤ)))⁻¹) :=
        ((summable_slice_k1 m hm k₂).comp_injective (add_left_injective (K₁ + 1))).congr fun k₁ => by simp
      exact mul_le_mul (sin1D_sq_le_two k₂ x.2)
        (hsum_L.tsum_le_tsum (fun k₁ => by nlinarith [sin1D_sq_le_two (k₁ + (K₁ + 1)) x.1, inv_nonneg.mpr (gffEig_pos h2m (((k₁ + (K₁ + 1) : ℕ) : ℤ), (k₂ : ℤ))).le]) hsum_R)
        (tsum_nonneg fun k₁ => mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos h2m _).le)) (sq_nonneg _)) zero_le_two
    have hpow : (dirSpatialVar m M x) ^ d - (dirCovBox m (rectBox K₁ M) x x) ^ d ≤ (d : ℝ) * V_M ^ (d - 1) * (dirSpatialVar m M x - dirCovBox m (rectBox K₁ M) x x) := by
      have ht := (geom_sum₂_mul (dirSpatialVar m M x) (dirCovBox m (rectBox K₁ M) x x) d).symm
      rw [mul_comm] at ht; rw [ht, mul_comm (dirSpatialVar m M x - _)]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (hcov_le_var K₁ x))
      calc ∑ j ∈ Finset.range d, (dirSpatialVar m M x) ^ j * (dirCovBox m (rectBox K₁ M) x x) ^ (d - 1 - j)
          ≤ ∑ _j ∈ Finset.range d, V_M ^ (d - 1) := Finset.sum_le_sum fun j hj => by
            have hj' : j ≤ d - 1 := by have := Finset.mem_range.mp hj; omega
            calc _ ≤ V_M ^ j * V_M ^ (d - 1 - j) := mul_le_mul (pow_le_pow_left₀ ((dirCovBox_diag_nonneg hm _ x).trans (hcov_le_var K₁ x)) (hvar_le_VM x) j)
                  (pow_le_pow_left₀ (dirCovBox_diag_nonneg hm _ x) ((hcov_le_var K₁ x).trans (hvar_le_VM x)) _) (pow_nonneg (dirCovBox_diag_nonneg hm _ x) _) (pow_nonneg hVM_nn _)
              _ = V_M ^ (d - 1) := by rw [← pow_add, show j + (d - 1 - j) = d - 1 by omega]
        _ = (d : ℝ) * V_M ^ (d - 1) := by simp
    calc _ ≤ (d.factorial : ℝ) * ((dirSpatialVar m M x) ^ d - (dirCovBox m (rectBox K₁ M) x x) ^ d) := hsp_le
      _ ≤ (d.factorial : ℝ) * ((d : ℝ) * V_M ^ (d - 1) * tail1 K₁) := mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_left hvd (by positivity))) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hW_rect_cont : ∀ K₁, Continuous (dirRectWickLp m hm K₁ M d) := fun K₁ => by
    rw [Metric.continuous_iff]; intro x γ hγ
    have hcont_y : Continuous (fun y : ℝ × ℝ => (d.factorial : ℝ) * ((dirCovBox m (rectBox K₁ M) y y) ^ d -
        2 * (dirCovBox m (rectBox K₁ M) x y) ^ d + (dirCovBox m (rectBox K₁ M) x x) ^ d)) := by
      have hc1 : Continuous (fun y : ℝ × ℝ => dirCovBox m (rectBox K₁ M) y y) :=
        continuous_finsetSum _ fun _ _ => (continuous_const.mul (continuous_sin2D _)).mul (continuous_sin2D _)
      have hc2 : Continuous (fun y : ℝ × ℝ => dirCovBox m (rectBox K₁ M) x y) :=
        continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sin2D _)
      exact (((hc1.pow d).sub ((hc2.pow d).const_mul 2)).add continuous_const).const_mul _
    obtain ⟨η, hη, hη_lt⟩ := Metric.continuousAt_iff.mp (hcont_y.continuousAt (x := x)) (γ ^ 2) (sq_pos_of_pos hγ)
    refine ⟨η, hη, fun y hy => ?_⟩; rw [dist_eq_norm]
    have hsq : ‖dirRectWickLp m hm K₁ M d y - dirRectWickLp m hm K₁ M d x‖ ^ 2 = (d.factorial : ℝ) * ((dirCovBox m (rectBox K₁ M) y y) ^ d -
        2 * (dirCovBox m (rectBox K₁ M) x y) ^ d + (dirCovBox m (rectBox K₁ M) x x) ^ d) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm (dirRectWickLp m hm K₁ M d x) (dirRectWickLp m hm K₁ M d y),
        inner_dirRectWickLp m hm M d le_rfl y y, inner_dirRectWickLp m hm M d le_rfl x y, inner_dirRectWickLp m hm M d le_rfl x x]; ring
    have hlt := hη_lt hy
    rw [show (d.factorial : ℝ) * ((dirCovBox m (rectBox K₁ M) x x) ^ d - 2 * (dirCovBox m (rectBox K₁ M) x x) ^ d + (dirCovBox m (rectBox K₁ M) x x) ^ d) = 0 by ring,
      Real.dist_eq, sub_zero, ← hsq, abs_of_nonneg (sq_nonneg _)] at hlt
    nlinarith [norm_nonneg (dirRectWickLp m hm K₁ M d y - dirRectWickLp m hm K₁ M d x)]
  have hW_rect_bd : ∀ K₁ x, ‖dirRectWickLp m hm K₁ M d x‖ ≤ Real.sqrt ((d.factorial : ℝ) * V_M ^ d) := fun K₁ x => by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_dirRectWickLp m hm M d le_rfl x x]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dirCovBox_diag_nonneg hm _ x) ((hcov_le_var K₁ x).trans (hvar_le_VM x)) d) (Nat.cast_nonneg _))
  have hunif : TendstoUniformly (fun K₁ => dirRectWickLp m hm K₁ M d) (dirSpatialWickLp m hm M d) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro γ hγ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (htail1_lim.const_mul ((d.factorial : ℝ) * (d : ℝ) * V_M ^ (d - 1))) (γ ^ 2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with K₁ hK₁ x
    have hlt := hN K₁ hK₁
    rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (htail1_nn K₁))] at hlt
    rw [dist_eq_norm]; nlinarith [norm_nonneg (dirSpatialWickLp m hm M d x - dirRectWickLp m hm K₁ M d x), (hunif_sq K₁ x).trans_lt hlt]
  exact ⟨Real.sqrt ((d.factorial : ℝ) * V_M ^ d), Real.sqrt_nonneg _, hW_rect_cont, hW_rect_bd,
    hunif.continuous (Frequently.of_forall hW_rect_cont),
    fun x => le_of_tendsto (tendsto_dirRectWickLp_to_spatial m hm M d x).norm (Eventually.of_forall fun K₁ => hW_rect_bd K₁ x), hunif⟩

/-- **Positive-Time Membership of Continuum Dirichlet Wick Powers:**
for every `m > 0`, `d ≥ 1`, and measurable `g ∈ L²([0, 1]²)` vanishing on `x₁ < 1/2`,
`dirWickLimitRep m hm hd hg_m hg_i hg_s ∈ InDirPosTimeL2Closure m hm`. -/
theorem dirWickPos_inDirPosTimeL2Closure (m : ℝ) (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d)
    {g : ℝ × ℝ → ℝ} (hg_m : Measurable g) (hg_i : IntegrableOn g unitSquare volume)
    (hg_s : IntegrableOn (fun x => (g x) ^ 2) unitSquare volume)
    (hg_pos : ∀ x ∈ unitSquare, x.1 < 1 / 2 → g x = 0) :
    InDirPosTimeL2Closure m hm (dirWickLimitRep m hm hd hg_m hg_i hg_s) := by
  have h2m : 0 < 2 * m := mul_pos zero_lt_two hm
  let μ := gffMeasure (2 * m) h2m
  obtain ⟨K, hK_closed, hK_mem⟩ := dirPosTimeSubmodule m hm
  have hK_orth : Kᗮᗮ = K := by have := hK_closed.completeSpace_coe; exact Submodule.orthogonal_orthogonal K
  refine inDirPosTimeL2Closure_of_approx m hm ((Lp.memLp _).ae_eq (dirWickLimitRep_ae_eq m hm hd hg_m hg_i hg_s).symm) fun ε hε => ?_
  let C_uv : ℝ := (4 : ℝ) ^ d * wickConvConst (2 * m) d * (∫ x in unitSquare, (g x) ^ 2)
  have hC_uv : 0 ≤ C_uv := mul_nonneg (mul_nonneg (by positivity) (wickConvConst_nonneg (2 * m) h2m d)) (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (16 * C_uv / ε ^ 2)
  have htail_M : C_uv * ((M : ℝ) + 1)⁻¹ < ε ^ 2 / 16 := by
    have h1 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp (hM_gt.trans (by linarith : (M : ℝ) < (M : ℝ) + 1))
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)]; linarith
  obtain ⟨B, _, hW_rect_cont, hW_rect_bd, hW_sp_cont, hW_sp_bd, hunif⟩ := dirSpatialWick_lp_approx m hm M hd
  have hgW_int : IntegrableOn (fun x => g x • dirSpatialWickLp m hm M d x) unitSquare volume :=
    (hg_i.norm.const_mul B).mono' (hg_m.aestronglyMeasurable.smul hW_sp_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [norm_smul, Real.norm_eq_abs, mul_comm]; exact mul_le_mul_of_nonneg_right (hW_sp_bd x) (abs_nonneg _))
  have hRW_int : ∀ K₁, IntegrableOn (fun x => g x • dirRectWickLp m hm K₁ M d x) unitSquare volume := fun K₁ =>
    (hg_i.norm.const_mul B).mono' (hg_m.aestronglyMeasurable.smul (hW_rect_cont K₁).aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [norm_smul, Real.norm_eq_abs, mul_comm]; exact mul_le_mul_of_nonneg_right (hW_rect_bd K₁ x) (abs_nonneg _))
  let J_M : Lp ℝ 2 μ := ∫ x in unitSquare, g x • dirSpatialWickLp m hm M d x
  have hJ_in_K : J_M ∈ K := by
    rw [← hK_orth, Submodule.mem_orthogonal]; intro u hu
    have hcomm := (innerSL ℝ u).integral_comp_comm hgW_int; simp only [innerSL_apply_apply] at hcomm; rw [← hcomm]
    have hzero : ∀ c : ℝ, volume {x : ℝ × ℝ | x.1 = c} = 0 := fun c => by
      rw [show {x : ℝ × ℝ | x.1 = c} = {c} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hae0 : (fun x : ℝ × ℝ => inner ℝ u (g x • dirSpatialWickLp m hm M d x)) =ᵐ[volume.restrict unitSquare] fun _ => (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_unitSquare,
        ae_restrict_of_ae (by rw [ae_iff]; simpa using hzero (1 / 2) : ∀ᵐ x : ℝ × ℝ, x.1 ≠ 1 / 2),
        ae_restrict_of_ae (by rw [ae_iff]; simpa using hzero 1 : ∀ᵐ x : ℝ × ℝ, x.1 ≠ 1)] with x hx hne1 hne2
      by_cases hlt : x.1 < 1 / 2
      · rw [hg_pos x hx hlt, zero_smul, inner_zero_right]
      · push Not at hlt
        have hW_in : dirSpatialWickLp m hm M d x ∈ K := (hK_mem _).mpr (inDirPosTimeL2Closure_ae_eq m hm
          (dirSpatialWick_inDirPosTimeL2Closure m hm M d ⟨lt_of_le_of_ne hlt hne1.symm, lt_of_le_of_ne hx.1.2 hne2⟩) (MemLp.coeFn_toLp _).symm)
        rw [inner_smul_right, real_inner_comm, (Submodule.mem_orthogonal K u).mp hu _ hW_in, mul_zero]
    rw [integral_congr_ae hae0, integral_zero]
  let R_lp : ℕ → Lp ℝ 2 μ := fun K₁ => (memLp_dirWickBox m hm (rectBox K₁ M) d hg_m hg_i).toLp (dirWickBox m (rectBox K₁ M) d g)
  have hR_eq_int : ∀ K₁, R_lp K₁ = ∫ x in unitSquare, g x • dirRectWickLp m hm K₁ M d x := fun K₁ => by
    refine ext_inner_left ℝ fun u => ?_
    have hcomm := (innerSL ℝ u).integral_comp_comm (hRW_int K₁); simp only [innerSL_apply_apply] at hcomm; rw [← hcomm]
    obtain ⟨C, _, hbd⟩ := dirWickBox_dom m hm (rectBox K₁ M) d
    have hF_int : Integrable (fun p : GFFSample × (ℝ × ℝ) => (u : GFFSample → ℝ) p.1 *
        (wickPoly d (dirCovBox m (rectBox K₁ M) p.2 p.2) (phiDirBox (rectBox K₁ M) p.1 p.2) * g p.2)) (μ.prod (volume.restrict unitSquare)) :=
      (((Lp.memLp u).norm.integrable_mul ((memLp_box_dom m hm (rectBox K₁ M) d).const_mul C)).mul_prod hg_i.norm).mono'
        (((Lp.memLp u).aestronglyMeasurable.comp_fst).mul (((continuous_wickPoly_box m (rectBox K₁ M) d).measurable.mul (hg_m.comp measurable_snd)).aestronglyMeasurable))
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]; dsimp only [Pi.mul_apply, Real.norm_eq_abs]
          have h1 := mul_le_mul_of_nonneg_left (hbd p.1 p.2) (abs_nonneg ((u : GFFSample → ℝ) p.1))
          have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (g p.2)); linarith)
    have hL_eq : inner ℝ u (R_lp K₁) = ∫ ω, (∫ x in unitSquare, (u : GFFSample → ℝ) ω *
        (wickPoly d (dirCovBox m (rectBox K₁ M) x x) (phiDirBox (rectBox K₁ M) ω x) * g x)) ∂μ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_dirWickBox m hm (rectBox K₁ M) d hg_m hg_i)] with ω hω
      dsimp only [R_lp]; rw [hω, RCLike.inner_apply, conj_trivial, mul_comm]; unfold dirWickBox; exact (integral_const_mul _ _).symm
    rw [hL_eq, integral_integral_swap hF_int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [inner_smul_right, L2.inner_def, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_wickPoly_box m hm (rectBox K₁ M) d x)] with ω hω
    dsimp only [dirRectWickLp]; rw [hω, RCLike.inner_apply, conj_trivial]; ring
  have hR_to_J : Tendsto R_lp atTop (𝓝 J_M) := by
    rw [Metric.tendsto_atTop]; intro γ hγ
    let I_g : ℝ := ∫ x in unitSquare, |g x|
    have hIg_nn : 0 ≤ I_g := integral_nonneg fun _ => abs_nonneg _
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif (γ / (I_g + 1)) (div_pos hγ (by linarith)))
    refine ⟨N, fun K₁ hK₁ => ?_⟩; rw [dist_eq_norm, hR_eq_int K₁]; dsimp only [J_M]; rw [← integral_sub (hRW_int K₁) hgW_int]
    have hgi_abs : Integrable (fun x => (γ / (I_g + 1)) * |g x|) (volume.restrict unitSquare) := by
      simpa only [Real.norm_eq_abs] using hg_i.norm.const_mul (γ / (I_g + 1))
    calc ‖∫ x in unitSquare, (g x • dirRectWickLp m hm K₁ M d x - g x • dirSpatialWickLp m hm M d x)‖
        ≤ ∫ x in unitSquare, ‖g x • dirRectWickLp m hm K₁ M d x - g x • dirSpatialWickLp m hm M d x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in unitSquare, (γ / (I_g + 1)) * |g x| := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hgi_abs
            (Eventually.of_forall fun x => by
              dsimp only; rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_comm, norm_sub_rev]
              exact mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hN K₁ hK₁ x).le) (abs_nonneg _))
      _ = (γ / (I_g + 1)) * I_g := integral_const_mul _ _
      _ < γ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  have hpyth : ∀ K₁, M ≤ K₁ → ‖R_lp K₁ - dirWickLp m hm M d hg_i‖ ^ 2 ≤ ‖dirWickLp m hm K₁ d hg_i - dirWickLp m hm M d hg_i‖ ^ 2 := fun K₁ hMK => by
    have hinner_eq : ∀ {B₁ B₂ : Finset (ℤ × ℤ)} (hB : B₁ ⊆ B₂) (u v : Lp ℝ 2 μ),
        (u : GFFSample → ℝ) =ᵐ[μ] dirWickBox m B₁ d g → (v : GFFSample → ℝ) =ᵐ[μ] dirWickBox m B₂ d g →
        inner ℝ u v = inner ℝ u u := fun {B₁ B₂} hB u v hu hv => by
      calc inner ℝ u v
          = ∫ ω, dirWickBox m B₁ d g ω * dirWickBox m B₂ d g ω ∂μ := by
            rw [L2.inner_def]
            exact integral_congr_ae (by filter_upwards [hu, hv] with ω h1 h2; rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm])
        _ = (d.factorial : ℝ) * ∫ z in unitSquare ×ˢ unitSquare, (dirCovBox m B₁ z.1 z.2) ^ d * (g z.1 * g z.2) :=
            integral_dirWickBox_mul_eq m hm hB d hg_m hg_i
        _ = ∫ ω, dirWickBox m B₁ d g ω * dirWickBox m B₁ d g ω ∂μ :=
            (integral_dirWickBox_mul_eq m hm Subset.rfl d hg_m hg_i).symm
        _ = inner ℝ u u := by
            rw [L2.inner_def]
            exact integral_congr_ae (hu.mono fun ω h1 => by dsimp only; rw [h1, RCLike.inner_apply, conj_trivial])
    have hae_pos : ∀ K, (dirWickLp m hm K d hg_i : GFFSample → ℝ) =ᵐ[μ] dirWickBox m (posBox2D K) d g := fun K =>
      (MemLp.coeFn_toLp (memLp_dirWick m hm K d hg_i 2 (by simp))).mono fun ω hω => hω.trans (by
        unfold dirWick dirWickBox; refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
        congr 2; unfold dirVar dirCovBox; exact Finset.sum_congr rfl fun k _ => by ring)
    have hae_R : (R_lp K₁ : GFFSample → ℝ) =ᵐ[μ] dirWickBox m (rectBox K₁ M) d g := MemLp.coeFn_toLp _
    have h1 := hinner_eq (Finset.product_subset_product Subset.rfl (Finset.Icc_subset_Icc_right (by exact_mod_cast hMK))) (R_lp K₁) (dirWickLp m hm K₁ d hg_i) hae_R (hae_pos K₁)
    have h2 := hinner_eq (Finset.product_subset_product (Finset.Icc_subset_Icc_right (by exact_mod_cast hMK)) Subset.rfl) (dirWickLp m hm M d hg_i) (R_lp K₁) (hae_pos M) hae_R
    have h3 := hinner_eq (posBox2D_mono hMK) (dirWickLp m hm M d hg_i) (dirWickLp m hm K₁ d hg_i) (hae_pos M) (hae_pos K₁)
    have horth : inner ℝ (dirWickLp m hm K₁ d hg_i - R_lp K₁) (R_lp K₁ - dirWickLp m hm M d hg_i) = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (R_lp K₁) (dirWickLp m hm K₁ d hg_i),
        real_inner_comm (dirWickLp m hm M d hg_i) (dirWickLp m hm K₁ d hg_i), real_inner_comm (dirWickLp m hm M d hg_i) (R_lp K₁), h1, h2, h3]; ring
    have hsplit : ‖dirWickLp m hm K₁ d hg_i - dirWickLp m hm M d hg_i‖ ^ 2 =
        ‖dirWickLp m hm K₁ d hg_i - R_lp K₁‖ ^ 2 + ‖R_lp K₁ - dirWickLp m hm M d hg_i‖ ^ 2 := by
      rw [show dirWickLp m hm K₁ d hg_i - dirWickLp m hm M d hg_i = (dirWickLp m hm K₁ d hg_i - R_lp K₁) + (R_lp K₁ - dirWickLp m hm M d hg_i) by abel,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm (dirWickLp m hm K₁ d hg_i - R_lp K₁) (R_lp K₁ - dirWickLp m hm M d hg_i), horth]; ring
    linarith [sq_nonneg ‖dirWickLp m hm K₁ d hg_i - R_lp K₁‖]
  have hnorm_tail : ∀ K₁, M ≤ K₁ → ‖dirWickLp m hm K₁ d hg_i - dirWickLp m hm M d hg_i‖ ^ 2 ≤ C_uv * ((M : ℝ) + 1)⁻¹ := fun K₁ hK₁ => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine (integral_congr_ae (by
      filter_upwards [Lp.coeFn_sub (dirWickLp m hm K₁ d hg_i) (dirWickLp m hm M d hg_i),
        MemLp.coeFn_toLp (memLp_dirWick m hm K₁ d hg_i 2 (by simp)), MemLp.coeFn_toLp (memLp_dirWick m hm M d hg_i 2 (by simp))] with ω hsub ha hb
      rw [hsub, Pi.sub_apply]; dsimp only [dirWickLp]; rw [ha, hb, RCLike.inner_apply, conj_trivial, sq])).trans_le
      (integral_dirWick_sub_sq_le m hm hK₁ hd hg_m hg_i hg_s)
  have hJM_sub : ‖J_M - dirWickLp m hm M d hg_i‖ ^ 2 ≤ C_uv * ((M : ℝ) + 1)⁻¹ :=
    le_of_tendsto (((hR_to_J.sub tendsto_const_nhds).norm).pow 2) ((eventually_ge_atTop M).mono fun K₁ hK₁ => (hpyth K₁ hK₁).trans (hnorm_tail K₁ hK₁))
  have hlim_sub : ‖dirWickLimit m hm hd hg_m hg_i hg_s - dirWickLp m hm M d hg_i‖ ^ 2 ≤ C_uv * ((M : ℝ) + 1)⁻¹ :=
    le_of_tendsto ((((tendsto_dirWickLp m hm hd hg_m hg_i hg_s).sub tendsto_const_nhds).norm).pow 2) ((eventually_ge_atTop M).mono hnorm_tail)
  refine ⟨(J_M : GFFSample → ℝ), (hK_mem J_M).mp hJ_in_K, ?_⟩
  rw [show ∫ ω, (dirWickLimitRep m hm hd hg_m hg_i hg_s ω - (J_M : GFFSample → ℝ) ω) ^ 2 ∂μ = ‖dirWickLimit m hm hd hg_m hg_i hg_s - J_M‖ ^ 2 by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (dirWickLimit m hm hd hg_m hg_i hg_s) J_M, dirWickLimitRep_ae_eq m hm hd hg_m hg_i hg_s] with ω hsub hrep
    rw [hsub, Pi.sub_apply, hrep, RCLike.inner_apply, conj_trivial, sq]]
  have htri : ‖dirWickLimit m hm hd hg_m hg_i hg_s - J_M‖ ≤
      ‖dirWickLimit m hm hd hg_m hg_i hg_s - dirWickLp m hm M d hg_i‖ + ‖J_M - dirWickLp m hm M d hg_i‖ := by
    simpa [norm_sub_rev J_M] using norm_sub_le_norm_sub_add_norm_sub (dirWickLimit m hm hd hg_m hg_i hg_s) (dirWickLp m hm M d hg_i) J_M
  nlinarith [norm_nonneg (dirWickLimit m hm hd hg_m hg_i hg_s - J_M),
    sq_nonneg (‖dirWickLimit m hm hd hg_m hg_i hg_s - dirWickLp m hm M d hg_i‖ - ‖J_M - dirWickLp m hm M d hg_i‖), sq_pos_of_pos hε]

end

end SymmetryPhysics.QFT2D.Phi42D
