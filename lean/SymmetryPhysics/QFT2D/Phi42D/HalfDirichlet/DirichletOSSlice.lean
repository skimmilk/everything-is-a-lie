/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletOSClosure
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# 1D Time-Slice Dirichlet Mode Fields and Positive-Time Closure

Constructs the continuum 1D time-slice Dirichlet mode fields `dirSliceRep m hm k₂ x₁` (with full
infinite sum in time mode `k₁ ≥ 1` and fixed spatial mode `k₂ ≥ 1`) on `(0, 1)²`:

1. **Exact 1D Sine Orthonormality (`integral_sin1D_mul`):**
   `∫ s in [0, 1], sin1D m s * sin1D n s = if m = n ∧ m ≠ 0 then 1 else 0`.
2. **1D Time-Slice Field (`dirSliceCutoff`, `dirSliceCutoffLp`, `dirSliceLp`, `dirSliceRep`,
   `memLp_dirSliceRep_all`, `dirSliceRep_inDirPosTimeL2Closure`):**
   proves uniform `L²` convergence as `K₁ → ∞`, `MemLp q` for all `q < ∞`, and membership in
   `InDirPosTimeL2Closure m hm` for every `x₁ ∈ (1/2, 1)` via narrow positive-time slabs.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Exact 1D Sine Orthonormality -/

theorem integral_sin1D_mul (m n : ℕ) :
    ∫ s in Set.Icc (0 : ℝ) 1, sin1D m s * sin1D n s = if m = n ∧ m ≠ 0 then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hm0 : m = 0
  · subst hm0; simp [sin1D]
  · by_cases hn0 : n = 0
    · subst hn0; simp [sin1D, hm0]
    · have hcos_int : ∀ k : ℤ, k ≠ 0 → ∫ s in (0 : ℝ)..1, Real.cos (Real.pi * (k : ℝ) * s) = 0 := fun k hk => by
        have hpk : Real.pi * (k : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => Real.sin (Real.pi * (k : ℝ) * s) / (Real.pi * (k : ℝ)))
          (f' := fun s => Real.cos (Real.pi * (k : ℝ) * s)) (a := 0) (b := 1)
          (fun s _ => by
            have hd : HasDerivAt (fun t => Real.pi * (k : ℝ) * t) (Real.pi * (k : ℝ)) s := by
              simpa using (hasDerivAt_id s).const_mul (Real.pi * (k : ℝ))
            simpa [mul_div_cancel_right₀ _ hpk] using (Real.hasDerivAt_sin _).comp s hd |>.div_const (Real.pi * (k : ℝ)))
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
        rw [hftc, mul_one, mul_zero, Real.sin_zero, zero_div, sub_zero,
          show Real.pi * (k : ℝ) = (k : ℝ) * Real.pi by ring, Real.sin_int_mul_pi, zero_div]
      have hrew : (fun s => sin1D m s * sin1D n s) =
          fun s => Real.cos (Real.pi * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * s) -
            Real.cos (Real.pi * (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * s) := funext fun s => by
        unfold sin1D; rw [if_neg hm0, if_neg hn0]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        have h1 : Real.pi * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * s = Real.pi * (m : ℝ) * s - Real.pi * (n : ℝ) * s := by push_cast; ring
        have h2 : Real.pi * (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * s = Real.pi * (m : ℝ) * s + Real.pi * (n : ℝ) * s := by push_cast; ring
        rw [h1, h2, Real.cos_sub, Real.cos_add]
        calc Real.sqrt 2 * Real.sin (Real.pi * (m : ℝ) * s) * (Real.sqrt 2 * Real.sin (Real.pi * (n : ℝ) * s))
            = (Real.sqrt 2 * Real.sqrt 2) * (Real.sin (Real.pi * (m : ℝ) * s) * Real.sin (Real.pi * (n : ℝ) * s)) := by ring
          _ = _ := by rw [hsq2]; ring
      rw [hrew, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        hcos_int ((m : ℤ) + (n : ℤ)) (by omega), sub_zero]
      by_cases hmn : m = n
      · subst hmn; simp [hm0]
      · rw [if_neg (by tauto), hcos_int ((m : ℤ) - (n : ℤ)) (by omega)]

/-! ### 2. 1D Time-Slice Mode Field `dirSliceRep m hm k₂ x₁` -/

/-- Truncated 1D time-slice mode field `∑_{k₁=1}^{K₁} 2 sin1D k₁ x₁ ω_{(k₁, k₂)}`. -/
def dirSliceCutoff (K₁ k₂ : ℕ) (x₁ : ℝ) (ω : GFFSample) : ℝ :=
  ∑ k₁ ∈ Finset.Icc 1 K₁, 2 * sin1D k₁ x₁ * ω ((k₁ : ℤ), (k₂ : ℤ))

theorem memLp_dirSliceCutoff (m : ℝ) (hm : 0 < m) (K₁ k₂ : ℕ) (x₁ : ℝ) (q : ℝ≥0∞) (hq : q ≠ ∞) :
    MemLp (dirSliceCutoff K₁ k₂ x₁) q (gffMeasure (2 * m) (by positivity)) := by
  have h2m : 0 < 2 * m := by positivity
  exact (memLp_finsetSum' (Finset.Icc 1 K₁) fun k₁ _ =>
    (memLp_gff_eval (2 * m) h2m ((k₁ : ℤ), (k₂ : ℤ)) q hq).const_mul (2 * sin1D k₁ x₁)).ae_eq
    (Eventually.of_forall fun ω => by simp [dirSliceCutoff, Finset.sum_apply])

private lemma integral_dirSliceCutoff_mul (m : ℝ) (hm : 0 < m) {A B : ℕ} (hAB : A ≤ B) (k₂ : ℕ) (x₁ y₁ : ℝ) :
    ∫ ω, dirSliceCutoff A k₂ x₁ ω * dirSliceCutoff B k₂ y₁ ω ∂gffMeasure (2 * m) (by positivity) =
      ∑ k₁ ∈ Finset.Icc 1 A, 4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ * sin1D k₁ x₁ * sin1D k₁ y₁ := by
  have h2m : 0 < 2 * m := by positivity
  let μ := gffMeasure (2 * m) h2m
  have hint_kl : ∀ k₁ l₁ : ℕ, Integrable (fun ω : GFFSample =>
      (2 * sin1D k₁ x₁ * ω ((k₁ : ℤ), (k₂ : ℤ))) * (2 * sin1D l₁ y₁ * ω ((l₁ : ℤ), (k₂ : ℤ)))) μ := fun k₁ l₁ =>
    (((memLp_gff_eval (2 * m) h2m _ 2 (by simp)).const_mul _).integrable_mul
      ((memLp_gff_eval (2 * m) h2m _ 2 (by simp)).const_mul _)).congr (Eventually.of_forall fun _ => rfl)
  simp_rw [dirSliceCutoff, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun l₁ _ => hint_kl k₁ l₁]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  rw [integral_finsetSum _ fun l₁ _ => hint_kl k₁ l₁]
  have hterm : ∀ l₁ ∈ Finset.Icc 1 B,
      ∫ ω, (2 * sin1D k₁ x₁ * ω ((k₁ : ℤ), (k₂ : ℤ))) * (2 * sin1D l₁ y₁ * ω ((l₁ : ℤ), (k₂ : ℤ))) ∂μ =
        if l₁ = k₁ then 4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ * sin1D k₁ x₁ * sin1D k₁ y₁ else 0 := fun l₁ _ => by
    rw [show (fun ω : GFFSample => (2 * sin1D k₁ x₁ * ω ((k₁ : ℤ), (k₂ : ℤ))) * (2 * sin1D l₁ y₁ * ω ((l₁ : ℤ), (k₂ : ℤ)))) =
      fun ω => (4 * sin1D k₁ x₁ * sin1D l₁ y₁) * (ω ((k₁ : ℤ), (k₂ : ℤ)) * ω ((l₁ : ℤ), (k₂ : ℤ))) from funext fun _ => by ring,
      integral_const_mul]
    by_cases hlk : l₁ = k₁
    · subst hlk; rw [if_pos rfl, show (fun ω : GFFSample => ω ((l₁ : ℤ), (k₂ : ℤ)) * ω ((l₁ : ℤ), (k₂ : ℤ))) =
        fun ω => (ω ((l₁ : ℤ), (k₂ : ℤ))) ^ 2 from funext fun _ => (sq _).symm, integral_gff_eval_sq]; ring
    · rw [if_neg hlk]
      have hne : ((k₁ : ℤ), (k₂ : ℤ)) ≠ ((l₁ : ℤ), (k₂ : ℤ)) := fun h => hlk (Int.ofNat.inj (congrArg Prod.fst h).symm)
      rw [integral_gff_eval_mul (2 * m) h2m hne, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.Icc_subset_Icc_right hAB hk₁)]

private lemma summable_slice_tail (m : ℝ) (hm : 0 < m) (k₂ : ℕ) :
    Summable (fun k₁ : ℕ => if k₁ = 0 then (0 : ℝ) else 8 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) := by
  have hs := (summable_inv_two_pi_sq_add (mul_pos zero_lt_two (dirFreq_pos hm k₂))).comp_injective Int.ofNat_injective
  refine Summable.of_nonneg_of_le (fun k₁ => by split_ifs; exact le_rfl; exact mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos (by positivity) _).le))
    (fun k₁ => ?_) (hs.mul_left 8)
  split_ifs
  · exact mul_nonneg (by norm_num) (inv_nonneg.mpr (by positivity))
  · rw [gffEig_eq_dirFreq]; exact le_rfl

/-- `L²` element of `dirSliceCutoff K₁ k₂ x₁`. -/
def dirSliceCutoffLp (m : ℝ) (hm : 0 < m) (K₁ k₂ : ℕ) (x₁ : ℝ) : Lp ℝ 2 (gffMeasure (2 * m) (by positivity)) :=
  (memLp_dirSliceCutoff m hm K₁ k₂ x₁ 2 (by simp)).toLp (dirSliceCutoff K₁ k₂ x₁)

theorem norm_sq_dirSliceCutoffLp_sub (m : ℝ) (hm : 0 < m) {A B : ℕ} (hAB : A ≤ B) (k₂ : ℕ) (x₁ : ℝ) :
    ‖dirSliceCutoffLp m hm B k₂ x₁ - dirSliceCutoffLp m hm A k₂ x₁‖ ^ 2 =
      ∑ k₁ ∈ Finset.Icc 1 B \ Finset.Icc 1 A, 4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ * (sin1D k₁ x₁) ^ 2 := by
  let μ := gffMeasure (2 * m) (by positivity)
  have heq : ‖dirSliceCutoffLp m hm B k₂ x₁ - dirSliceCutoffLp m hm A k₂ x₁‖ ^ 2 =
      ∫ ω, (dirSliceCutoff B k₂ x₁ ω - dirSliceCutoff A k₂ x₁ ω) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (dirSliceCutoffLp m hm B k₂ x₁) (dirSliceCutoffLp m hm A k₂ x₁),
      MemLp.coeFn_toLp (memLp_dirSliceCutoff m hm B k₂ x₁ 2 (by simp)),
      MemLp.coeFn_toLp (memLp_dirSliceCutoff m hm A k₂ x₁ 2 (by simp))] with ω hsub hB hA
    rw [hsub, Pi.sub_apply]; dsimp only [dirSliceCutoffLp]; rw [hB, hA, RCLike.inner_apply, conj_trivial, sq]
  rw [heq]
  have hmA := memLp_dirSliceCutoff m hm A k₂ x₁ 2 (by simp)
  have hmB := memLp_dirSliceCutoff m hm B k₂ x₁ 2 (by simp)
  have hBB : Integrable (fun ω => dirSliceCutoff B k₂ x₁ ω * dirSliceCutoff B k₂ x₁ ω) μ := hmB.integrable_mul hmB
  have hAA : Integrable (fun ω => dirSliceCutoff A k₂ x₁ ω * dirSliceCutoff A k₂ x₁ ω) μ := hmA.integrable_mul hmA
  have hABi : Integrable (fun ω => 2 * (dirSliceCutoff A k₂ x₁ ω * dirSliceCutoff B k₂ x₁ ω)) μ := (hmA.integrable_mul hmB).const_mul 2
  have hsq_exp : (fun ω => (dirSliceCutoff B k₂ x₁ ω - dirSliceCutoff A k₂ x₁ ω) ^ 2) =
      fun ω => (dirSliceCutoff B k₂ x₁ ω * dirSliceCutoff B k₂ x₁ ω + dirSliceCutoff A k₂ x₁ ω * dirSliceCutoff A k₂ x₁ ω) -
        2 * (dirSliceCutoff A k₂ x₁ ω * dirSliceCutoff B k₂ x₁ ω) := funext fun _ => by ring
  have hBA : Integrable (fun ω => dirSliceCutoff B k₂ x₁ ω * dirSliceCutoff B k₂ x₁ ω + dirSliceCutoff A k₂ x₁ ω * dirSliceCutoff A k₂ x₁ ω) μ := hBB.add hAA
  rw [hsq_exp, integral_sub hBA hABi, integral_add hBB hAA, integral_const_mul,
    integral_dirSliceCutoff_mul m hm (A := B) (B := B) le_rfl k₂ x₁ x₁,
    integral_dirSliceCutoff_mul m hm (A := A) (B := A) le_rfl k₂ x₁ x₁,
    integral_dirSliceCutoff_mul m hm hAB k₂ x₁ x₁]
  have hsub := Finset.Icc_subset_Icc_right (a := 1) hAB
  rw [← Finset.sum_sdiff hsub]
  have hrew : ∀ k₁ : ℕ, 4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ * sin1D k₁ x₁ * sin1D k₁ x₁ =
      4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ * (sin1D k₁ x₁) ^ 2 := fun _ => by ring
  simp_rw [hrew]; ring

theorem cauchySeq_dirSliceCutoffLp (m : ℝ) (hm : 0 < m) (k₂ : ℕ) (x₁ : ℝ) :
    CauchySeq (fun K₁ => dirSliceCutoffLp m hm K₁ k₂ x₁) := by
  have hs := summable_slice_tail m hm k₂
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hs.hasSum.tendsto_sum_nat) (ε ^ 2 / 2) (by positivity)
  refine ⟨N, fun A hA B hB => ?_⟩
  wlog hAB : A ≤ B generalizing A B
  · rw [dist_comm]; exact this B hB A hA (le_of_not_ge hAB)
  rw [dist_eq_norm, norm_sub_rev]
  have hsq : ‖dirSliceCutoffLp m hm B k₂ x₁ - dirSliceCutoffLp m hm A k₂ x₁‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_dirSliceCutoffLp_sub m hm hAB k₂ x₁]
    have hle : ∑ k₁ ∈ Finset.Icc 1 B \ Finset.Icc 1 A, 4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ * (sin1D k₁ x₁) ^ 2 ≤
        ∑ k₁ ∈ Finset.Icc 1 B \ Finset.Icc 1 A, (if k₁ = 0 then (0 : ℝ) else 8 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) :=
      Finset.sum_le_sum fun k₁ hk₁ => by
        have hk1 : k₁ ≠ 0 := by simp only [Finset.mem_sdiff, Finset.mem_Icc] at hk₁; omega
        rw [if_neg hk1]
        have hs2 : (sin1D k₁ x₁) ^ 2 ≤ 2 := by
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sin1D_le k₁ x₁) 2).trans (by rw [Real.sq_sqrt zero_le_two])
        have heig : 0 ≤ (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ := inv_nonneg.mpr (gffEig_pos (by positivity) _).le
        nlinarith
    have hdisj : Disjoint (Finset.range N) (Finset.Icc 1 B \ Finset.Icc 1 A) := Finset.disjoint_left.mpr fun k hk1 hk2 => by
      simp only [Finset.mem_range, Finset.mem_sdiff, Finset.mem_Icc] at hk1 hk2; omega
    have hsum_tail : ∑ k₁ ∈ Finset.Icc 1 B \ Finset.Icc 1 A, (if k₁ = 0 then (0 : ℝ) else 8 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) ≤
        (∑' k₁ : ℕ, if k₁ = 0 then (0 : ℝ) else 8 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) -
        ∑ k₁ ∈ Finset.range N, (if k₁ = 0 then (0 : ℝ) else 8 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) := by
      have htot := hs.sum_le_tsum (Finset.range N ∪ (Finset.Icc 1 B \ Finset.Icc 1 A)) fun k₁ _ => by
        split_ifs; exact le_rfl; exact mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos (by positivity) _).le)
      rw [Finset.sum_union hdisj] at htot; linarith
    have hlt := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hs.sum_le_tsum _ fun k₁ _ => by
      split_ifs; exact le_rfl; exact mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos (by positivity) _).le)))] at hlt
    linarith [sq_pos_of_pos hε]
  nlinarith [norm_nonneg (dirSliceCutoffLp m hm B k₂ x₁ - dirSliceCutoffLp m hm A k₂ x₁)]

/-- Continuum 1D time-slice mode field in `Lp ℝ 2 (gffMeasure (2 * m))`. -/
def dirSliceLp (m : ℝ) (hm : 0 < m) (k₂ : ℕ) (x₁ : ℝ) : Lp ℝ 2 (gffMeasure (2 * m) (by positivity)) :=
  Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_dirSliceCutoffLp m hm k₂ x₁))

theorem tendsto_dirSliceCutoffLp (m : ℝ) (hm : 0 < m) (k₂ : ℕ) (x₁ : ℝ) :
    Tendsto (fun K₁ => dirSliceCutoffLp m hm K₁ k₂ x₁) atTop (𝓝 (dirSliceLp m hm k₂ x₁)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_dirSliceCutoffLp m hm k₂ x₁))

/-- Canonical measurable representative of `dirSliceLp m hm k₂ x₁`. -/
def dirSliceRep (m : ℝ) (hm : 0 < m) (k₂ : ℕ) (x₁ : ℝ) : GFFSample → ℝ :=
  (Lp.aestronglyMeasurable (dirSliceLp m hm k₂ x₁)).mk (dirSliceLp m hm k₂ x₁)

theorem measurable_dirSliceRep (m : ℝ) (hm : 0 < m) (k₂ : ℕ) (x₁ : ℝ) :
    Measurable (dirSliceRep m hm k₂ x₁) :=
  (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable

theorem dirSliceRep_ae_eq (m : ℝ) (hm : 0 < m) (k₂ : ℕ) (x₁ : ℝ) :
    dirSliceRep m hm k₂ x₁ =ᵐ[gffMeasure (2 * m) (by positivity)] (dirSliceLp m hm k₂ x₁ : GFFSample → ℝ) :=
  (Lp.aestronglyMeasurable _).ae_eq_mk.symm

/-- `dirSliceRep m hm k₂ x₁` has all finite moments `MemLp q` (first-chaos hypercontractivity + Fatou). -/
theorem memLp_dirSliceRep_all (m : ℝ) (hm : 0 < m) (k₂ : ℕ) (x₁ : ℝ) (q : ℝ≥0∞) (hq : q ≠ ∞) :
    MemLp (dirSliceRep m hm k₂ x₁) q (gffMeasure (2 * m) (by positivity)) := by
  have h2m : 0 < 2 * m := by positivity
  let μ := gffMeasure (2 * m) h2m
  let p : ℕ := max ⌈q.toReal⌉₊ 1
  have hp1 : 1 ≤ p := le_max_right _ _
  have hqp : q ≤ ((2 * p : ℕ) : ℝ≥0∞) := by
    rw [(ENNReal.ofReal_toReal hq).symm, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by
      have h1 : q.toReal ≤ (⌈q.toReal⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈q.toReal⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_max_left ⌈q.toReal⌉₊ 1
      push_cast; linarith)
  refine MemLp.mono_exponent ?_ hqp
  obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) (tendsto_dirSliceCutoffLp m hm k₂ x₁)).exists_seq_tendsto_ae
  let V : ℝ := ∑' k₁ : ℕ, if k₁ = 0 then (0 : ℝ) else 8 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹
  have hV_nn : 0 ≤ V := tsum_nonneg fun k₁ => by split_ifs; exact le_rfl; exact mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos h2m _).le)
  have hL2 : ∀ K₁ : ℕ, ∫ ω, (dirSliceCutoff K₁ k₂ x₁ ω) ^ 2 ∂μ ≤ V := fun K₁ => by
    have heq := integral_dirSliceCutoff_mul m hm (A := K₁) (B := K₁) le_rfl k₂ x₁ x₁
    simp_rw [← sq] at heq; rw [heq]
    refine (Finset.sum_le_sum fun k₁ hk₁ => ?_).trans ((summable_slice_tail m hm k₂).sum_le_tsum _ fun k₁ _ => by
      split_ifs; exact le_rfl; exact mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos h2m _).le))
    have hk1 : k₁ ≠ 0 := by simp only [Finset.mem_Icc] at hk₁; omega
    rw [if_neg hk1]
    have hs2 : (sin1D k₁ x₁) ^ 2 ≤ 2 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sin1D_le k₁ x₁) 2).trans (by rw [Real.sq_sqrt zero_le_two])
    have heig : 0 ≤ (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ := inv_nonneg.mpr (gffEig_pos h2m _).le
    nlinarith
  have hmom_K : ∀ K₁ : ℕ, ∫⁻ ω, ENNReal.ofReal ((dirSliceCutoff K₁ k₂ x₁ ω) ^ (2 * p)) ∂μ ≤
      ENNReal.ofReal (((2 * (p : ℝ) - 1) ^ 1 * V) ^ p) := fun K₁ => by
    let B : Finset (ℤ × ℤ) := (Finset.Icc 1 K₁).image fun k₁ : ℕ => ((k₁ : ℤ), (k₂ : ℤ))
    have hpoly : IsModePoly B 1 (dirSliceCutoff K₁ k₂ x₁) := by
      let e_ind : B → (B → ℕ) := fun k j => if j = k then 1 else 0
      have he_inj : Function.Injective e_ind := fun a b hab => by
        have h1 := congrFun hab a; simp only [e_ind, if_pos rfl] at h1
        by_contra hne; simp [hne] at h1
      refine ⟨Finset.univ.image e_ind,
        fun α => if h : ∃ k : B, e_ind k = α then 2 * sin1D (Classical.choose h).1.1.toNat x₁ else 0,
        fun α hα => by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hα; simp [e_ind], fun ω => ?_⟩
      rw [Finset.sum_image (fun a _ b _ h => he_inj h)]
      have hterm : ∀ k : B, (if h : ∃ j : B, e_ind j = e_ind k then 2 * sin1D (Classical.choose h).1.1.toNat x₁ else 0) *
          ∏ j : B, (ω j.1) ^ (e_ind k j) = 2 * sin1D k.1.1.toNat x₁ * ω k.1 := fun k => by
        have hex : ∃ j : B, e_ind j = e_ind k := ⟨k, rfl⟩
        rw [dif_pos hex, he_inj (Classical.choose_spec hex),
          Finset.prod_eq_single k (fun j _ hj => by simp [e_ind, hj]) (by simp)]
        simp [e_ind]
      simp_rw [hterm]
      rw [Finset.univ_eq_attach, Finset.sum_attach B (fun k => 2 * sin1D k.1.toNat x₁ * ω k),
        Finset.sum_image (fun a _ b _ h => Int.ofNat.inj (congrArg Prod.fst h))]
      unfold dirSliceCutoff; exact Finset.sum_congr rfl fun k₁ _ => by simp
    have hhc := gff_hypercontractivity_modePoly (2 * m) h2m B 1 p hp1 hpoly
    have hi := memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_dirSliceCutoff m hm K₁ k₂ x₁) (2 * p) 1 (by simp))
    have hnn : ∀ ω, 0 ≤ (dirSliceCutoff K₁ k₂ x₁ ω) ^ (2 * p) := fun ω => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn)]
    have hp1r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    exact ENNReal.ofReal_le_ofReal (hhc.trans (pow_le_pow_left₀
      (mul_nonneg (by linarith) (integral_nonneg fun _ => sq_nonneg _))
      (mul_le_mul_of_nonneg_left (hL2 K₁) (by linarith)) p))
  have hae_lim : ∀ᵐ ω ∂μ, Tendsto (fun r => dirSliceCutoff (ns r) k₂ x₁ ω) atTop (𝓝 (dirSliceRep m hm k₂ x₁ ω)) := by
    have hc : ∀ r, (dirSliceCutoffLp m hm (ns r) k₂ x₁ : GFFSample → ℝ) =ᵐ[μ] dirSliceCutoff (ns r) k₂ x₁ := fun r =>
      MemLp.coeFn_toLp (memLp_dirSliceCutoff m hm (ns r) k₂ x₁ 2 (by simp))
    filter_upwards [hns_ae, dirSliceRep_ae_eq m hm k₂ x₁, ae_all_iff.mpr hc] with ω h1 hr h2
    rw [hr]; exact h1.congr fun r => h2 r
  have hlint_le : ∫⁻ ω, ENNReal.ofReal ((dirSliceRep m hm k₂ x₁ ω) ^ (2 * p)) ∂μ ≤
      ENNReal.ofReal (((2 * (p : ℝ) - 1) ^ 1 * V) ^ p) := by
    have hlim_e : (fun ω => ENNReal.ofReal ((dirSliceRep m hm k₂ x₁ ω) ^ (2 * p))) =ᵐ[μ]
        fun ω => liminf (fun r => ENNReal.ofReal ((dirSliceCutoff (ns r) k₂ x₁ ω) ^ (2 * p))) atTop :=
      hae_lim.mono fun ω hω =>
        (((ENNReal.continuous_ofReal.comp (continuous_pow (2 * p))).continuousAt.tendsto.comp hω).liminf_eq).symm
    rw [lintegral_congr_ae hlim_e]
    refine (lintegral_liminf_le' fun r => (ENNReal.continuous_ofReal.measurable.comp
      ((memLp_dirSliceCutoff m hm (ns r) k₂ x₁ 2 (by simp)).1.measurable_mk.pow_const (2 * p))).aemeasurable.congr
      (((memLp_dirSliceCutoff m hm (ns r) k₂ x₁ 2 (by simp)).1.ae_eq_mk).symm.mono fun ω hω => by
        dsimp only [Function.comp_apply]; rw [hω])).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun r => hmom_K (ns r)))
  refine ⟨(measurable_dirSliceRep m hm k₂ x₁).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by exact_mod_cast (by omega : 2 * p ≠ 0)) (ENNReal.natCast_ne_top (2 * p))]
  rw [show (fun ω => ‖dirSliceRep m hm k₂ x₁ ω‖ₑ ^ (((2 * p : ℕ) : ℝ≥0∞).toReal)) =
      fun ω => ENNReal.ofReal ((dirSliceRep m hm k₂ x₁ ω) ^ (2 * p)) from funext fun ω => by
    rw [ENNReal.toReal_natCast, Real.enorm_eq_ofReal_abs, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), pow_mul, sq_abs, ← pow_mul]]
  exact hlint_le.trans_lt ENNReal.ofReal_lt_top

/-- **Positive-Time Membership of 1D Time-Slice Mode Fields (`dirSliceRep_inDirPosTimeL2Closure`):**
for every `k₂ ≥ 1` and every `x₁ ∈ (1/2, 1)`, `dirSliceRep m hm k₂ x₁ ∈ InDirPosTimeL2Closure m hm`. -/
theorem dirSliceRep_inDirPosTimeL2Closure (m : ℝ) (hm : 0 < m) {k₂ : ℕ} (hk₂ : 1 ≤ k₂)
    {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    InDirPosTimeL2Closure m hm (dirSliceRep m hm k₂ x₁) := by
  have h2m : 0 < 2 * m := by positivity
  let μ := gffMeasure (2 * m) h2m
  refine inDirPosTimeL2Closure_of_approx m hm (memLp_dirSliceRep_all m hm k₂ x₁ 2 (by simp)) fun ε hε => ?_
  let δ : ℕ → ℝ := fun n => (1 - x₁) / ((n : ℝ) + 2)
  have hδ_pos : ∀ n, 0 < δ n := fun n => div_pos (by linarith [hx₁.2]) (by positivity)
  have hδ_lt : ∀ n, x₁ + δ n < 1 := fun n => by
    have h1 : δ n < 1 - x₁ := by
      dsimp only [δ]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      nlinarith [hx₁.2, Nat.cast_nonneg (α := ℝ) n]
    linarith
  let slab : ℕ → DirPosTimeTest := fun n =>
    { toFun := fun y => (if x₁ ≤ y.1 ∧ y.1 ≤ x₁ + δ n then (δ n)⁻¹ else 0) * sin1D k₂ y.2
      measurable := (measurable_const.ite ((measurableSet_Icc : MeasurableSet (Set.Icc x₁ (x₁ + δ n))).preimage measurable_fst) measurable_const).mul
        ((continuous_sin1D k₂).measurable.comp measurable_snd)
      integrable := (integrableOn_const (C := (δ n)⁻¹ * Real.sqrt 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        (((measurable_const.ite ((measurableSet_Icc : MeasurableSet (Set.Icc x₁ (x₁ + δ n))).preimage measurable_fst) measurable_const).mul
          ((continuous_sin1D k₂).measurable.comp measurable_snd))).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |if x₁ ≤ y.1 ∧ y.1 ≤ x₁ + δ n then (δ n)⁻¹ else 0| ≤ (δ n)⁻¹ := by
            split_ifs; · rw [abs_of_pos (inv_pos.mpr (hδ_pos n))]
            · rw [abs_zero]; exact inv_nonneg.mpr (hδ_pos n).le
          exact mul_le_mul h1 (abs_sin1D_le k₂ y.2) (abs_nonneg _) (inv_nonneg.mpr (hδ_pos n).le))
      integrable_sq := (integrableOn_const (C := ((δ n)⁻¹ * Real.sqrt 2) ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        ((((measurable_const.ite ((measurableSet_Icc : MeasurableSet (Set.Icc x₁ (x₁ + δ n))).preimage measurable_fst) measurable_const).mul
          ((continuous_sin1D k₂).measurable.comp measurable_snd))).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_mul]
          have h1 : |if x₁ ≤ y.1 ∧ y.1 ≤ x₁ + δ n then (δ n)⁻¹ else 0| ≤ (δ n)⁻¹ := by
            split_ifs; · rw [abs_of_pos (inv_pos.mpr (hδ_pos n))]
            · rw [abs_zero]; exact inv_nonneg.mpr (hδ_pos n).le
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul h1 (abs_sin1D_le k₂ y.2) (abs_nonneg _) (inv_nonneg.mpr (hδ_pos n).le)) 2)
      support_pos := fun y _ hy => by
        rw [if_neg (fun h => by linarith [hx₁.1, h.1]), zero_mul] }
  -- Exact mode coefficient of `slab n`: only `k.2 = k₂` survives!
  have hcoeff : ∀ (n : ℕ) (k : ℕ × ℕ), ∫ y in unitSquare, sin2D k y * (slab n).toFun y =
      if k.2 = k₂ then (δ n)⁻¹ * ∫ t in x₁..(x₁ + δ n), sin1D k.1 t else 0 := fun n k => by
    rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hsep : (fun y : ℝ × ℝ => sin2D k y * (slab n).toFun y) =
        fun y => (sin1D k.1 y.1 * (if x₁ ≤ y.1 ∧ y.1 ≤ x₁ + δ n then (δ n)⁻¹ else 0)) * (sin1D k.2 y.2 * sin1D k₂ y.2) :=
      funext fun y => by unfold sin2D; dsimp only [slab]; ring
    rw [hsep, integral_prod_mul (f := fun t => sin1D k.1 t * (if x₁ ≤ t ∧ t ≤ x₁ + δ n then (δ n)⁻¹ else 0))
      (g := fun s => sin1D k.2 s * sin1D k₂ s), integral_sin1D_mul k.2 k₂]
    by_cases heq : k.2 = k₂
    · subst heq; rw [if_pos ⟨rfl, by omega⟩, if_pos rfl, mul_one]
      have hsub : Set.Icc x₁ (x₁ + δ n) ⊆ Set.Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [hx₁.1, ht.1], by linarith [hδ_lt n, ht.2]⟩
      have hind : (fun t : ℝ => sin1D k.1 t * (if x₁ ≤ t ∧ t ≤ x₁ + δ n then (δ n)⁻¹ else 0)) =
          Set.indicator (Set.Icc x₁ (x₁ + δ n)) (fun t => (δ n)⁻¹ * sin1D k.1 t) := funext fun t => by
        by_cases ht : t ∈ Set.Icc x₁ (x₁ + δ n)
        · simp [ht, Set.mem_Icc.mp ht, mul_comm]
        · have hnot : ¬(x₁ ≤ t ∧ t ≤ x₁ + δ n) := fun h => ht h
          simp [ht, hnot]
      rw [hind, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_left.mpr hsub, integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [hδ_pos n])]
    · rw [if_neg (by tauto), if_neg heq, mul_zero]
  -- Exact L² distance between `phiDirPos (slab n)` and `dirSliceRep k₂ x₁`
  have hdist_sq : ∀ n : ℕ, ∫ ω, (dirSliceRep m hm k₂ x₁ ω - phiDirPos m hm (slab n) ω) ^ 2 ∂μ ≤
      ∑' k₁ : ℕ, if k₁ = 0 then (0 : ℝ) else
        4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ * (sin1D k₁ x₁ - (δ n)⁻¹ * ∫ t in x₁..(x₁ + δ n), sin1D k₁ t) ^ 2 := fun n => by
    have hK_eq : ∀ K : ℕ, k₂ ≤ K → ∫ ω, (dirSliceCutoff K k₂ x₁ ω - dirWick m K 1 (slab n).toFun ω) ^ 2 ∂μ =
        ∑ k₁ ∈ Finset.Icc 1 K, 4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ *
          (sin1D k₁ x₁ - (δ n)⁻¹ * ∫ t in x₁..(x₁ + δ n), sin1D k₁ t) ^ 2 := fun K hK => by
      have hdiff_sum : ∀ ω, dirSliceCutoff K k₂ x₁ ω - dirWick m K 1 (slab n).toFun ω =
          ∑ k₁ ∈ Finset.Icc 1 K, (2 * (sin1D k₁ x₁ - (δ n)⁻¹ * ∫ t in x₁..(x₁ + δ n), sin1D k₁ t)) * ω ((k₁ : ℤ), (k₂ : ℤ)) := fun ω => by
        rw [dirWick_one_eq_sum_nat m K (slab n).measurable (slab n).integrable ω]
        simp_rw [hcoeff n]
        have hcol : ∑ k ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K,
            (2 * (if k.2 = k₂ then (δ n)⁻¹ * ∫ t in x₁..(x₁ + δ n), sin1D k.1 t else 0)) * ω ((k.1 : ℤ), (k.2 : ℤ)) =
            ∑ k₁ ∈ Finset.Icc 1 K, (2 * ((δ n)⁻¹ * ∫ t in x₁..(x₁ + δ n), sin1D k₁ t)) * ω ((k₁ : ℤ), (k₂ : ℤ)) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_eq_single k₂ (fun b _ hb => by simp [hb]) (fun hnot => absurd (Finset.mem_Icc.mpr ⟨hk₂, hK⟩) hnot)]
          simp
        rw [hcol, dirSliceCutoff, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k₁ _ => by ring
      simp_rw [hdiff_sum, sq, Finset.sum_mul_sum]
      let a : ℕ → ℝ := fun k₁ => 2 * (sin1D k₁ x₁ - (δ n)⁻¹ * ∫ t in x₁..(x₁ + δ n), sin1D k₁ t)
      have hint_kl : ∀ k₁ l₁ : ℕ, Integrable (fun ω : GFFSample => (a k₁ * ω ((k₁ : ℤ), (k₂ : ℤ))) * (a l₁ * ω ((l₁ : ℤ), (k₂ : ℤ)))) μ := fun k₁ l₁ =>
        (((memLp_gff_eval (2 * m) h2m _ 2 (by simp)).const_mul _).integrable_mul
          ((memLp_gff_eval (2 * m) h2m _ 2 (by simp)).const_mul _)).congr (Eventually.of_forall fun _ => rfl)
      rw [integral_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun l₁ _ => hint_kl k₁ l₁]
      refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
      rw [integral_finsetSum _ fun l₁ _ => hint_kl k₁ l₁]
      have hterm : ∀ l₁ ∈ Finset.Icc 1 K, ∫ ω, (a k₁ * ω ((k₁ : ℤ), (k₂ : ℤ))) * (a l₁ * ω ((l₁ : ℤ), (k₂ : ℤ))) ∂μ =
          if l₁ = k₁ then (a k₁) ^ 2 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ else 0 := fun l₁ _ => by
        rw [show (fun ω : GFFSample => (a k₁ * ω ((k₁ : ℤ), (k₂ : ℤ))) * (a l₁ * ω ((l₁ : ℤ), (k₂ : ℤ)))) =
          fun ω => (a k₁ * a l₁) * (ω ((k₁ : ℤ), (k₂ : ℤ)) * ω ((l₁ : ℤ), (k₂ : ℤ))) from funext fun _ => by ring, integral_const_mul]
        by_cases hlk : l₁ = k₁
        · subst hlk; rw [if_pos rfl, show (fun ω : GFFSample => ω ((l₁ : ℤ), (k₂ : ℤ)) * ω ((l₁ : ℤ), (k₂ : ℤ))) =
            fun ω => (ω ((l₁ : ℤ), (k₂ : ℤ))) ^ 2 from funext fun _ => (sq _).symm, integral_gff_eval_sq]; ring
        · rw [if_neg hlk]
          have hne : ((k₁ : ℤ), (k₂ : ℤ)) ≠ ((l₁ : ℤ), (k₂ : ℤ)) := fun h => hlk (Int.ofNat.inj (congrArg Prod.fst h).symm)
          rw [integral_gff_eval_mul (2 * m) h2m hne, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hk₁]; dsimp only [a]; ring
    have hs_diff : Summable (fun k₁ : ℕ => if k₁ = 0 then (0 : ℝ) else
        4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ * (sin1D k₁ x₁ - (δ n)⁻¹ * ∫ t in x₁..(x₁ + δ n), sin1D k₁ t) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun k₁ => by split_ifs; exact le_rfl; exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos h2m _).le)) (sq_nonneg _))
        (fun k₁ => ?_) ((summable_slice_tail m hm k₂).mul_left 4)
      by_cases hk₁ : k₁ = 0
      · simp [hk₁]
      · rw [if_neg hk₁, if_neg hk₁]
        have havg : |(δ n)⁻¹ * ∫ t in x₁..(x₁ + δ n), sin1D k₁ t| ≤ Real.sqrt 2 := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (hδ_pos n))]
          have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₁) (b := x₁ + δ n) (C := Real.sqrt 2)
            (f := sin1D k₁) fun t _ => by simpa [Real.norm_eq_abs] using abs_sin1D_le k₁ t
          rw [Real.norm_eq_abs, show |x₁ + δ n - x₁| = δ n by rw [add_sub_cancel_left, abs_of_pos (hδ_pos n)]] at hi
          calc (δ n)⁻¹ * |∫ t in x₁..(x₁ + δ n), sin1D k₁ t| ≤ (δ n)⁻¹ * (Real.sqrt 2 * δ n) := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (hδ_pos n).le)
            _ = Real.sqrt 2 := by field_simp [(hδ_pos n).ne']
        have hsub_le : (sin1D k₁ x₁ - (δ n)⁻¹ * ∫ t in x₁..(x₁ + δ n), sin1D k₁ t) ^ 2 ≤ 8 := by
          have hab : |sin1D k₁ x₁ - (δ n)⁻¹ * ∫ t in x₁..(x₁ + δ n), sin1D k₁ t| ≤ 2 * Real.sqrt 2 :=
            (abs_sub _ _).trans (by linarith [abs_sin1D_le k₁ x₁, havg])
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
          rw [sq_abs, mul_pow, Real.sq_sqrt zero_le_two] at hsq; linarith
        have heig : 0 ≤ (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ := inv_nonneg.mpr (gffEig_pos h2m _).le
        nlinarith
    have hlim : Tendsto (fun K : ℕ => ∫ ω, (dirSliceCutoff K k₂ x₁ ω - dirWick m K 1 (slab n).toFun ω) ^ 2 ∂μ) atTop
        (𝓝 (∫ ω, (dirSliceRep m hm k₂ x₁ ω - phiDirPos m hm (slab n) ω) ^ 2 ∂μ)) := by
      have h1 : ∀ K, ∫ ω, (dirSliceCutoff K k₂ x₁ ω - dirWick m K 1 (slab n).toFun ω) ^ 2 ∂μ =
          ‖dirSliceCutoffLp m hm K k₂ x₁ - dirWickLp m hm K 1 (slab n).integrable‖ ^ 2 := fun K => by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (dirSliceCutoffLp m hm K k₂ x₁) (dirWickLp m hm K 1 (slab n).integrable),
          MemLp.coeFn_toLp (memLp_dirSliceCutoff m hm K k₂ x₁ 2 (by simp)),
          MemLp.coeFn_toLp (memLp_dirWick m hm K 1 (slab n).integrable 2 (by simp))] with ω hsub ha hb
        rw [hsub, Pi.sub_apply]; dsimp only [dirSliceCutoffLp, dirWickLp]; rw [ha, hb, RCLike.inner_apply, conj_trivial, sq]
      have h2 : ∫ ω, (dirSliceRep m hm k₂ x₁ ω - phiDirPos m hm (slab n) ω) ^ 2 ∂μ =
          ‖dirSliceLp m hm k₂ x₁ - dirWickLimit m hm (by omega : 1 ≤ 1) (slab n).measurable (slab n).integrable (slab n).integrable_sq‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (dirSliceLp m hm k₂ x₁) (dirWickLimit m hm (by omega : 1 ≤ 1) (slab n).measurable (slab n).integrable (slab n).integrable_sq),
          dirSliceRep_ae_eq m hm k₂ x₁, dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 1) (slab n).measurable (slab n).integrable (slab n).integrable_sq] with ω hsub ha hb
        rw [hsub, Pi.sub_apply]; unfold phiDirPos phiDirUnit; rw [ha, hb, RCLike.inner_apply, conj_trivial, sq]
      simp_rw [h1, h2]
      exact (((tendsto_dirSliceCutoffLp m hm k₂ x₁).sub (tendsto_dirWickLp m hm (by omega : 1 ≤ 1) (slab n).measurable (slab n).integrable (slab n).integrable_sq)).norm).pow 2
    exact le_of_tendsto hlim ((eventually_ge_atTop k₂).mono fun K hK => by
      rw [hK_eq K hK]
      have hrew : ∑ k₁ ∈ Finset.Icc 1 K, 4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ * (sin1D k₁ x₁ - (δ n)⁻¹ * ∫ t in x₁..(x₁ + δ n), sin1D k₁ t) ^ 2 =
          ∑ k₁ ∈ Finset.Icc 1 K, (if k₁ = 0 then (0 : ℝ) else 4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ * (sin1D k₁ x₁ - (δ n)⁻¹ * ∫ t in x₁..(x₁ + δ n), sin1D k₁ t) ^ 2) :=
        Finset.sum_congr rfl fun k₁ hk₁ => by rw [if_neg (by simp only [Finset.mem_Icc] at hk₁; omega)]
      rw [hrew]; exact hs_diff.sum_le_tsum _ fun k₁ _ => by split_ifs; exact le_rfl; exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos h2m _).le)) (sq_nonneg _))
  -- Tail truncation + continuity of `sin1D k₁` at `x₁` gives `< ε²` for large `n`!
  have hs4 := (summable_slice_tail m hm k₂).mul_left 4
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hs4.hasSum.tendsto_sum_nat) (ε ^ 2 / 2) (by positivity)
  have hpt_lim : ∀ k₁ : ℕ, Tendsto (fun n => (δ n)⁻¹ * ∫ t in x₁..(x₁ + δ n), sin1D k₁ t) atTop (𝓝 (sin1D k₁ x₁)) := fun k₁ => by
    rw [Metric.tendsto_atTop]; intro γ hγ
    obtain ⟨η, hη, hη_lt⟩ := Metric.continuousAt_iff.mp ((continuous_sin1D k₁).continuousAt (x := x₁)) (γ / 2) (half_pos hγ)
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 - x₁) / η)
    refine ⟨N, fun n hn => ?_⟩
    have hδ_lt_η : δ n < η := by
      dsimp only [δ]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have h1 : (1 - x₁) / η < (n : ℝ) + 2 := hN.trans (by exact_mod_cast (by omega : N < n + 2))
      have := (div_lt_iff₀ hη).mp h1; linarith
    rw [Real.dist_eq]
    have hsub_int : ((δ n)⁻¹ * ∫ t in x₁..(x₁ + δ n), sin1D k₁ t) - sin1D k₁ x₁ =
        (δ n)⁻¹ * ∫ t in x₁..(x₁ + δ n), (sin1D k₁ t - sin1D k₁ x₁) := by
      rw [intervalIntegral.integral_sub ((continuous_sin1D k₁).intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_sub]
      congr 1; field_simp [(hδ_pos n).ne']
    rw [hsub_int, abs_mul, abs_of_pos (inv_pos.mpr (hδ_pos n))]
    have hbd : |∫ t in x₁..(x₁ + δ n), (sin1D k₁ t - sin1D k₁ x₁)| ≤ (γ / 2) * δ n := by
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₁) (b := x₁ + δ n) (C := γ / 2)
        (f := fun t => sin1D k₁ t - sin1D k₁ x₁) fun t ht => by
          rw [Set.uIoc_of_le (by linarith [hδ_pos n])] at ht
          have hdist : dist t x₁ < η := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2, hδ_lt_η]
          simpa [Real.norm_eq_abs, Real.dist_eq] using (hη_lt hdist).le
      rwa [Real.norm_eq_abs, show |x₁ + δ n - x₁| = δ n by rw [add_sub_cancel_left, abs_of_pos (hδ_pos n)]] at hi
    calc (δ n)⁻¹ * |∫ t in x₁..(x₁ + δ n), (sin1D k₁ t - sin1D k₁ x₁)|
        ≤ (δ n)⁻¹ * ((γ / 2) * δ n) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (hδ_pos n).le)
      _ = γ / 2 := by field_simp [(hδ_pos n).ne']
      _ < γ := half_lt_self hγ
  have hfin_lim : Tendsto (fun n => ∑ k₁ ∈ Finset.range M,
      if k₁ = 0 then (0 : ℝ) else 4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ *
        (sin1D k₁ x₁ - (δ n)⁻¹ * ∫ t in x₁..(x₁ + δ n), sin1D k₁ t) ^ 2) atTop (𝓝 0) := by
    have h0 : ∑ k₁ ∈ Finset.range M, (0 : ℝ) = 0 := Finset.sum_const_zero
    rw [← h0]; refine tendsto_finsetSum (Finset.range M) fun k₁ _ => ?_
    by_cases hk₁ : k₁ = 0
    · simp [hk₁]
    · simp only [hk₁, if_false]
      simpa [sub_self] using (((tendsto_const_nhds (x := sin1D k₁ x₁)).sub (hpt_lim k₁)).pow 2).const_mul _
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hfin_lim (ε ^ 2 / 2) (by positivity)
  refine ⟨phiDirPos m hm (slab n₀), inDirPosTimeL2Closure_phiDirPos m hm (slab n₀), (hdist_sq n₀).trans_lt ?_⟩
  let g : ℕ → ℝ := fun k₁ => if k₁ = 0 then 0 else
    4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ * (sin1D k₁ x₁ - (δ n₀)⁻¹ * ∫ t in x₁..(x₁ + δ n₀), sin1D k₁ t) ^ 2
  have hg_le : ∀ k₁, g k₁ ≤ 4 * (if k₁ = 0 then (0 : ℝ) else 8 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) := fun k₁ => by
    dsimp only [g]; by_cases hk₁ : k₁ = 0
    · simp [hk₁]
    · rw [if_neg hk₁, if_neg hk₁]
      have havg : |(δ n₀)⁻¹ * ∫ t in x₁..(x₁ + δ n₀), sin1D k₁ t| ≤ Real.sqrt 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (hδ_pos n₀))]
        have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₁) (b := x₁ + δ n₀) (C := Real.sqrt 2)
          (f := sin1D k₁) fun t _ => by simpa [Real.norm_eq_abs] using abs_sin1D_le k₁ t
        rw [Real.norm_eq_abs, show |x₁ + δ n₀ - x₁| = δ n₀ by rw [add_sub_cancel_left, abs_of_pos (hδ_pos n₀)]] at hi
        calc _ ≤ (δ n₀)⁻¹ * (Real.sqrt 2 * δ n₀) := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (hδ_pos n₀).le)
          _ = Real.sqrt 2 := by field_simp [(hδ_pos n₀).ne']
      have hsub_le : (sin1D k₁ x₁ - (δ n₀)⁻¹ * ∫ t in x₁..(x₁ + δ n₀), sin1D k₁ t) ^ 2 ≤ 8 := by
        have hab : |sin1D k₁ x₁ - (δ n₀)⁻¹ * ∫ t in x₁..(x₁ + δ n₀), sin1D k₁ t| ≤ 2 * Real.sqrt 2 :=
          (abs_sub _ _).trans (by linarith [abs_sin1D_le k₁ x₁, havg])
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
        rw [sq_abs, mul_pow, Real.sq_sqrt zero_le_two] at hsq; linarith
      have heig : 0 ≤ (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ := inv_nonneg.mpr (gffEig_pos h2m _).le
      nlinarith
  have hg_nn : ∀ k₁, 0 ≤ g k₁ := fun k₁ => by
    dsimp only [g]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos h2m _).le)) (sq_nonneg _)
  have hg_sum : Summable g := Summable.of_nonneg_of_le hg_nn hg_le hs4
  have hsplit : ∑' k₁ : ℕ, g k₁ = (∑ k₁ ∈ Finset.range M, g k₁) + ∑' k₁ : ℕ, g (k₁ + M) :=
    (hg_sum.sum_add_tsum_nat_add M).symm
  have htail_le : ∑' k₁ : ℕ, g (k₁ + M) ≤ ∑' k₁ : ℕ, 4 * (if k₁ + M = 0 then (0 : ℝ) else 8 * (gffEig (2 * m) (((k₁ + M : ℕ) : ℤ), (k₂ : ℤ)))⁻¹) :=
    (hg_sum.comp_injective (add_left_injective M)).tsum_le_tsum (fun k₁ => hg_le (k₁ + M)) (hs4.comp_injective (add_left_injective M))
  have htail_eq : (∑' k₁ : ℕ, 4 * (if k₁ + M = 0 then (0 : ℝ) else 8 * (gffEig (2 * m) (((k₁ + M : ℕ) : ℤ), (k₂ : ℤ)))⁻¹)) =
      (∑' k₁ : ℕ, 4 * (if k₁ = 0 then (0 : ℝ) else 8 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹)) -
      ∑ k₁ ∈ Finset.range M, 4 * (if k₁ = 0 then (0 : ℝ) else 8 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) := by
    linarith [hs4.sum_add_tsum_nat_add M]
  have hM_lt := hM M le_rfl
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hs4.sum_le_tsum _ fun k₁ _ => by
    split_ifs; · simp
    · exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos h2m _).le))))] at hM_lt
  have hn₀_lt := hn₀ n₀ le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun k₁ _ => hg_nn k₁)] at hn₀_lt
  change ∑' k₁ : ℕ, g k₁ < ε ^ 2
  linarith

end

end SymmetryPhysics.QFT2D.Phi42D
