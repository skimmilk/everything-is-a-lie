/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterNeumannWick

/-!
# Universal Single-Square Discrete Neumann Nelson Estimate

Combines the uniform-in-`(M, m ≥ 1)` variance bound (`sqNeuVarCutoff_le_log`) and `L²` tail bound
(`integral_sqNeuWickSmeared_sub_sq_le`) with Gaussian hypercontractivity
(`gff_hypercontractivity_modePoly`) and `nelson_exp_integrable_abstract` to prove a single-square
discrete Neumann Nelson bound completely independent of `M ≥ 1`, `m ≥ 1`, and ambient volume `Ω`:

- `sqNeu_nelson_shifted_uniform`: for all `1 ≤ M`, `1 ≤ m`, `0 ≤ B`, `0 ≤ α`, and any shift `h`
  with `δ² ∑_x (h x)² ≤ B`, `∫ exp (-α V_{Neu, h}) ∂sqNeuGFFMeasure m M ≤ sqNeuNelsonBound B α`.
- `sqNeuStabConst`: universal `(M, m, Ω)`-free stability constant (`≥ 1`), bounding
  `∫ exp (-α V_{Neu, h}) ∂sqNeuGFFMeasure m M ≤ sqNeuStabConst` for all `0 ≤ α ≤ 2` and
  `δ² ∑_x (h x)² ≤ wickShiftL2Const`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. `IsModePoly` Closure for `sqNeuWickSmeared` -/

theorem isModePoly_sqNeuWickSmeared (m : ℝ) (M K d : ℕ) (g : Fin M × Fin M → ℝ) :
    IsModePoly (latFreq2D (2 * M)) d (sqNeuWickSmeared m M K d g) := by
  have hfield : ∀ x : Fin M × Fin M, IsModePoly (latFreq2D (2 * M)) 1 (fun ω => sqNeuFieldCutoff m M K ω x) := fun x => by
    classical
    unfold sqNeuFieldCutoff latFieldCutoff
    refine isModePoly_smul _ (isModePoly_sum Finset.univ (latFreq2D (2 * M)) 1 _ fun r _ =>
      isModePoly_sum (latCutoffModes (2 * M) K) (latFreq2D (2 * M)) 1 _ fun k hk => ?_)
    let k' : latFreq2D (2 * M) := ⟨k, (Finset.mem_inter.mp hk).1⟩
    let δk : latFreq2D (2 * M) → ℕ := fun j => if j = k' then 1 else 0
    refine ⟨{δk}, fun _ => latModeCoeff 2 m (2 * M) k * latBasis (2 * M) k (reflect2D M r (embedSq x)),
      fun α hα => by rw [Finset.mem_singleton.mp hα]; simp [δk], fun ω => ?_⟩
    simp only [Finset.sum_singleton, δk]
    rw [show (∏ j : latFreq2D (2 * M), (ω j.1) ^ (if j = k' then 1 else 0)) = ω k by
      rw [Finset.prod_eq_single k' (fun j _ hj => by simp [hj]) (by simp)]; simp [k']]
  have hpt : ∀ x : Fin M × Fin M,
      IsModePoly (latFreq2D (2 * M)) d (fun ω => wickPoly d (sqNeuVarCutoff m M K x) (sqNeuFieldCutoff m M K ω x)) := fun x => by
    induction d using Nat.strong_induction_on with
    | h r ih => match r with
      | 0 => simpa [wickPoly] using isModePoly_const (latFreq2D (2 * M)) 0 1
      | 1 => simpa [wickPoly] using hfield x
      | s + 2 =>
        have h1 := isModePoly_mono (by omega : 1 + (s + 1) ≤ s + 2) (isModePoly_mul (hfield x) (ih (s + 1) (by omega)))
        have h2 := isModePoly_mono (by omega : s ≤ s + 2) (isModePoly_smul (-(((s + 1 : ℕ) : ℝ) * sqNeuVarCutoff m M K x)) (ih s (by omega)))
        simpa [wickPoly, sub_eq_add_neg, neg_mul] using isModePoly_add h1 h2
  unfold sqNeuWickSmeared
  exact isModePoly_smul _ (isModePoly_sum Finset.univ (latFreq2D (2 * M)) d _ fun x _ => by
    simpa [mul_comm] using isModePoly_smul (g x) (hpt x))

/-! ### 2. Universal Single-Square Discrete Neumann Nelson Estimate -/

/-- Shifted single-square discrete Neumann quartic interaction on `Fin M × Fin M`. -/
def sqNeuWickActionShifted (m : ℝ) (M : ℕ) (h : Fin M × Fin M → ℝ) (φ : Fin M × Fin M → ℝ) : ℝ :=
  ((M : ℝ)⁻¹) ^ 2 * ∑ x : Fin M × Fin M, wickPoly 4 (sqNeuCov M m x x + h x) (φ x)

/-- Universal `(M, m ≥ 1)`-independent log lower-bound constant for single-square Neumann Nelson. -/
def sqNeuNelsonLogConst (B : ℝ) : ℝ := 12 * (4 * latVarLogConst 2 1) ^ 2 + 12 * B

/-- Universal `(M, m ≥ 1)`-independent tail constant for single-square Neumann Nelson. -/
def sqNeuNelsonTailConst (B : ℝ) : ℝ :=
  max (2 * (4 : ℝ) ^ 5 * latWickConvConst 2 1 4 + 72 * (4 : ℝ) ^ 3 * B * latWickConvConst 2 1 2) 1

/-- Universal `(M, m ≥ 1)`-independent single-square discrete Neumann Nelson upper bound. -/
def sqNeuNelsonBound (B α : ℝ) : ℝ :=
  nelsonExpBound (sqNeuNelsonLogConst B) (sqNeuNelsonTailConst B) α

/-- Universal `(M, m ≥ 1, Ω)`-free single-square stability constant (`≥ 1`). -/
def sqNeuStabConst : ℝ := max (sqNeuNelsonBound wickShiftL2Const 2) 1

theorem one_le_sqNeuStabConst : 1 ≤ sqNeuStabConst := le_max_right _ _
theorem sqNeuStabConst_pos : 0 < sqNeuStabConst := lt_of_lt_of_le zero_lt_one one_le_sqNeuStabConst

theorem sqNeuNelsonLogConst_pos {B : ℝ} (hB : 0 ≤ B) : 0 < sqNeuNelsonLogConst B := by
  unfold sqNeuNelsonLogConst; have := latVarLogConst_pos zero_lt_two zero_lt_one; positivity

/-- **Uniform Single-Square Discrete Neumann Nelson Estimate (`sqNeu_nelson_shifted_uniform`):**
for EVERY `1 ≤ M`, `1 ≤ m`, `0 ≤ B`, `0 ≤ α`, and ANY shift `h : Fin M × Fin M → ℝ` with
`δ² ∑_x (h x)² ≤ B`, `∫ exp (-α V_{Neu, h}) ∂sqNeuGFFMeasure m M ≤ sqNeuNelsonBound B α`. -/
theorem sqNeu_nelson_shifted_uniform {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    {B α : ℝ} (hB : 0 ≤ B) (hα : 0 ≤ α) {h : Fin M × Fin M → ℝ}
    (hh_L2 : ((M : ℝ)⁻¹) ^ 2 * ∑ x : Fin M × Fin M, (h x) ^ 2 ≤ B) :
    Integrable (fun φ => Real.exp (-α * sqNeuWickActionShifted m M h φ)) (sqNeuGFFMeasure m M) ∧
      ∫ φ, Real.exp (-α * sqNeuWickActionShifted m M h φ) ∂sqNeuGFFMeasure m M ≤
        sqNeuNelsonBound B α := by
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let X : GFFSample → ℝ := fun ω => sqNeuWickActionShifted m M h (sqNeuField m M ω)
  have hX_meas : Measurable X :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun x _ =>
      (continuous_wickPoly 4 _).measurable.comp ((measurable_pi_apply x).comp (measurable_sqNeuField m M)))
  have hmain : Integrable (fun ω => Real.exp (-α * X ω)) (gffMeasure 1 zero_lt_one) ∧
      ∫ ω, Real.exp (-α * X ω) ∂gffMeasure 1 zero_lt_one ≤ sqNeuNelsonBound B α := by
    refine nelson_exp_integrable_abstract 1 zero_lt_one (sqNeuNelsonLogConst_pos hB) (le_max_right _ _) hX_meas (fun K => ?_) hα
    let K' : ℕ := min K (2 * M)
    let Y : GFFSample → ℝ := fun ω =>
      ((M : ℝ)⁻¹) ^ 2 * ∑ x : Fin M × Fin M, wickPoly 4 (sqNeuVarCutoff m M K' x + h x) (sqNeuFieldCutoff m M K' ω x)
    refine ⟨Y, fun ω => ?_, fun p hp => ?_⟩
    · have hlog_nn : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])
      have hlog_mono : 1 + Real.log ((K' : ℝ) + 1) ≤ 1 + Real.log ((K : ℝ) + 1) := by
        linarith [Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right (min_le_left K (2 * M)) 1 : (K' : ℝ) + 1 ≤ (K : ℝ) + 1)]
      have hpt : ∀ x : Fin M × Fin M,
          -12 * (4 * latVarLogConst 2 1) ^ 2 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 - 12 * (h x) ^ 2 ≤
            wickPoly 4 (sqNeuVarCutoff m M K' x + h x) (sqNeuFieldCutoff m M K' ω x) := fun x => by
        have hv : sqNeuVarCutoff m M K' x ≤ 4 * latVarLogConst 2 1 * (1 + Real.log ((K : ℝ) + 1)) :=
          (sqNeuVarCutoff_le_log hM hm1 K' x).trans (mul_le_mul_of_nonneg_left hlog_mono (by have := latVarLogConst_pos zero_lt_two zero_lt_one; positivity))
        have hvsq : (sqNeuVarCutoff m M K' x) ^ 2 ≤ (4 * latVarLogConst 2 1) ^ 2 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (sqNeuVarCutoff_nonneg hM hm K' x) hv 2
        have h1 := wickPoly_four_ge (sqNeuVarCutoff m M K' x + h x) (sqNeuFieldCutoff m M K' ω x)
        have h2 : (sqNeuVarCutoff m M K' x + h x) ^ 2 ≤ 2 * (sqNeuVarCutoff m M K' x) ^ 2 + 2 * (h x) ^ 2 := by
          nlinarith [sq_nonneg (sqNeuVarCutoff m M K' x - h x)]
        nlinarith
      have hY_lb : -12 * (4 * latVarLogConst 2 1) ^ 2 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 - 12 * B ≤ Y ω := by
        have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun x _ => hpt x) (sq_nonneg ((M : ℝ)⁻¹))
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, mul_sub] at hs
        have hM1 : ((M : ℝ)⁻¹) ^ 2 * ((M * M : ℕ) : ℝ) = 1 := by push_cast; field_simp [hMpos.ne']
        have hleft : ((M : ℝ)⁻¹) ^ 2 * (((M * M : ℕ) : ℝ) * (-12 * (4 * latVarLogConst 2 1) ^ 2 * (1 + Real.log ((K : ℝ) + 1)) ^ 2)) =
            -12 * (4 * latVarLogConst 2 1) ^ 2 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 := by rw [← mul_assoc, hM1, one_mul]
        dsimp only [Y]; rw [hleft] at hs; nlinarith
      have h1log : 1 ≤ (1 + Real.log ((K : ℝ) + 1)) ^ 2 := one_le_pow₀ (by linarith)
      unfold sqNeuNelsonLogConst; nlinarith [hB]
    · have hdiff_eq : (fun ω => X ω - Y ω) = fun ω =>
          (sqNeuWickSmeared m M (2 * M) 4 (fun _ => 1) ω - sqNeuWickSmeared m M K' 4 (fun _ => 1) ω) +
            (-6) * (sqNeuWickSmeared m M (2 * M) 2 h ω - sqNeuWickSmeared m M K' 2 h ω) := funext fun ω => by
        dsimp only [X, Y, sqNeuWickActionShifted, sqNeuWickSmeared, sqNeuField]
        have hcov : ∀ x, sqNeuCov M m x x = sqNeuVarCutoff m M (2 * M) x := fun x =>
          (sqNeuCovCutoff_full hM hm x x).symm
        simp_rw [hcov, wickPoly_four_shift]
        rw [← mul_sub, ← mul_sub, ← mul_sub, ← mul_assoc, mul_comm (-6), mul_assoc, ← mul_add]
        congr 1; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hp4 := isModePoly_sub (isModePoly_sqNeuWickSmeared m M (2 * M) 4 (fun _ => 1))
        (isModePoly_sqNeuWickSmeared m M K' 4 (fun _ => 1))
      have hp2 := isModePoly_sub (isModePoly_sqNeuWickSmeared m M (2 * M) 2 h)
        (isModePoly_sqNeuWickSmeared m M K' 2 h)
      have hpoly : IsModePoly (latFreq2D (2 * M)) 4 (fun ω => X ω - Y ω) := by
        rw [hdiff_eq]; exact isModePoly_add hp4 (isModePoly_smul (-6) (isModePoly_mono (by omega : 2 ≤ 4) hp2))
      refine ⟨memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all (memLp_of_isModePoly hpoly) (2 * p) 1 (by simp)), ?_⟩
      have hhc := gff_hypercontractivity_modePoly 1 zero_lt_one (latFreq2D (2 * M)) 4 p hp hpoly
      have hL2 : ∫ ω, (X ω - Y ω) ^ 2 ∂gffMeasure 1 zero_lt_one ≤ sqNeuNelsonTailConst B * ((K : ℝ) + 1)⁻¹ := by
        by_cases hKM : K ≤ 2 * M
        · have hK' : K' = K := min_eq_left hKM
          have hI4 := (memLp_of_isModePoly hp4 2 (by simp)).integrable_sq
          have hI2 := (memLp_of_isModePoly hp2 2 (by simp)).integrable_sq
          have hIXY := (memLp_of_isModePoly hpoly 2 (by simp)).integrable_sq
          have hpt2 : ∀ ω, (X ω - Y ω) ^ 2 ≤
              2 * (sqNeuWickSmeared m M (2 * M) 4 (fun _ => 1) ω - sqNeuWickSmeared m M K' 4 (fun _ => 1) ω) ^ 2 +
              72 * (sqNeuWickSmeared m M (2 * M) 2 h ω - sqNeuWickSmeared m M K' 2 h ω) ^ 2 := fun ω => by
            rw [show X ω - Y ω = (sqNeuWickSmeared m M (2 * M) 4 (fun _ => 1) ω - sqNeuWickSmeared m M K' 4 (fun _ => 1) ω) +
              (-6) * (sqNeuWickSmeared m M (2 * M) 2 h ω - sqNeuWickSmeared m M K' 2 h ω) from congrFun hdiff_eq ω]
            nlinarith [sq_nonneg ((sqNeuWickSmeared m M (2 * M) 4 (fun _ => 1) ω - sqNeuWickSmeared m M K' 4 (fun _ => 1) ω) -
              (-6) * (sqNeuWickSmeared m M (2 * M) 2 h ω - sqNeuWickSmeared m M K' 2 h ω))]
          have hb4 := integral_sqNeuWickSmeared_sub_sq_le hM hm1 hKM (by omega : 1 ≤ 4) (fun _ => 1)
          have hb2 := integral_sqNeuWickSmeared_sub_sq_le hM hm1 hKM (by omega : 1 ≤ 2) h
          have h1sq : ((M : ℝ)⁻¹) ^ 2 * ∑ _x : Fin M × Fin M, ((1 : ℝ) ^ 2) = 1 := by
            simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
            push_cast; field_simp [hMpos.ne']
          rw [h1sq, mul_one] at hb4
          have hb2' : ∫ ω, (sqNeuWickSmeared m M (2 * M) 2 h ω - sqNeuWickSmeared m M K 2 h ω) ^ 2 ∂gffMeasure 1 zero_lt_one ≤
              (4 : ℝ) ^ 3 * latWickConvConst 2 1 2 * B * ((K : ℝ) + 1)⁻¹ :=
            hb2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_L2
              (mul_nonneg (by positivity) (latWickConvConst_nonneg zero_lt_two zero_lt_one 2))) (by positivity))
          have hint_le := integral_mono hIXY ((hI4.const_mul 2).add (hI2.const_mul 72)) hpt2
          simp only [Pi.add_apply] at hint_le
          rw [integral_add (hI4.const_mul 2) (hI2.const_mul 72), integral_const_mul, integral_const_mul, hK'] at hint_le
          have hle_max : 2 * (4 : ℝ) ^ 5 * latWickConvConst 2 1 4 + 72 * (4 : ℝ) ^ 3 * B * latWickConvConst 2 1 2 ≤
              sqNeuNelsonTailConst B := le_max_left _ _
          calc ∫ ω, (X ω - Y ω) ^ 2 ∂gffMeasure 1 zero_lt_one
              ≤ 2 * ((4 : ℝ) ^ 5 * latWickConvConst 2 1 4 * ((K : ℝ) + 1)⁻¹) +
                72 * ((4 : ℝ) ^ 3 * latWickConvConst 2 1 2 * B * ((K : ℝ) + 1)⁻¹) := by linarith
            _ = (2 * (4 : ℝ) ^ 5 * latWickConvConst 2 1 4 + 72 * (4 : ℝ) ^ 3 * B * latWickConvConst 2 1 2) * ((K : ℝ) + 1)⁻¹ := by ring
            _ ≤ sqNeuNelsonTailConst B * ((K : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_right hle_max (by positivity)
        · have hK' : K' = 2 * M := min_eq_right (by omega)
          have h0 : ∀ ω, X ω - Y ω = 0 := fun ω => by rw [congrFun hdiff_eq ω, hK']; ring
          simp_rw [h0, zero_pow (by norm_num : 2 ≠ 0), integral_zero]
          exact mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (by positivity)
      have h2p_nn : (0 : ℝ) ≤ (2 * (p : ℝ) - 1) ^ 4 := by
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        positivity
      exact hhc.trans (pow_le_pow_left₀ (mul_nonneg h2p_nn (integral_nonneg fun _ => sq_nonneg _))
        (mul_le_mul_of_nonneg_left hL2 h2p_nn) p)
  have hm_exp : AEStronglyMeasurable (fun φ => Real.exp (-α * sqNeuWickActionShifted m M h φ)) (sqNeuGFFMeasure m M) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun x _ => (continuous_wickPoly 4 _).measurable.comp (measurable_pi_apply x))))).aestronglyMeasurable
  refine ⟨(integrable_map_measure hm_exp (measurable_sqNeuField m M).aemeasurable).mpr hmain.1, ?_⟩
  rw [sqNeuGFFMeasure, integral_map (measurable_sqNeuField m M).aemeasurable hm_exp]; exact hmain.2

/-- **Universal `α ∈ [0, 2]` Single-Square Discrete Neumann Stability Bound:**
for EVERY `1 ≤ M`, `1 ≤ m`, `0 ≤ α ≤ 2`, and ANY shift `h` with `δ² ∑_x (h x)² ≤ wickShiftL2Const`,
`∫ exp (-α V_{Neu, h}) ∂sqNeuGFFMeasure m M ≤ sqNeuStabConst`. -/
theorem sqNeu_nelson_stab_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) {h : Fin M × Fin M → ℝ}
    (hh_L2 : ((M : ℝ)⁻¹) ^ 2 * ∑ x : Fin M × Fin M, (h x) ^ 2 ≤ wickShiftL2Const) :
    Integrable (fun φ => Real.exp (-α * sqNeuWickActionShifted m M h φ)) (sqNeuGFFMeasure m M) ∧
      ∫ φ, Real.exp (-α * sqNeuWickActionShifted m M h φ) ∂sqNeuGFFMeasure m M ≤ sqNeuStabConst := by
  obtain ⟨hI2, hle2⟩ := sqNeu_nelson_shifted_uniform hM hm1 wickShiftL2Const_pos.le (by norm_num : (0 : ℝ) ≤ 2) hh_L2
  set θ : ℝ := α / 2
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  have hpt : ∀ φ, Real.exp (-α * sqNeuWickActionShifted m M h φ) ≤
      θ * Real.exp (-2 * sqNeuWickActionShifted m M h φ) + (1 - θ) := fun φ => by
    set V := sqNeuWickActionShifted m M h φ
    have hpow : Real.exp (-α * V) = (Real.exp (-2 * V)) ^ θ * (1 : ℝ) ^ (1 - θ) := by
      rw [Real.one_rpow, mul_one, ← Real.exp_mul]; congr 1; dsimp [θ]; ring
    rw [hpow]
    exact (Real.geom_mean_le_arith_mean2_weighted hθ0 (by linarith) (Real.exp_pos _).le zero_le_one
      (by ring : θ + (1 - θ) = 1)).trans_eq (by ring)
  have hmeas : AEStronglyMeasurable (fun φ => Real.exp (-α * sqNeuWickActionShifted m M h φ)) (sqNeuGFFMeasure m M) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun x _ => (continuous_wickPoly 4 _).measurable.comp (measurable_pi_apply x))))).aestronglyMeasurable
  have hdom : Integrable (fun φ => θ * Real.exp (-2 * sqNeuWickActionShifted m M h φ) + (1 - θ)) (sqNeuGFFMeasure m M) :=
    (hI2.const_mul θ).add (integrable_const _)
  have hIα : Integrable (fun φ => Real.exp (-α * sqNeuWickActionShifted m M h φ)) (sqNeuGFFMeasure m M) :=
    hdom.mono' hmeas (Eventually.of_forall fun φ => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt φ)
  refine ⟨hIα, ?_⟩
  have hint := integral_mono hIα hdom hpt
  rw [integral_add (hI2.const_mul θ) (integrable_const _), integral_const_mul, integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hint
  have h2le : sqNeuNelsonBound wickShiftL2Const 2 ≤ sqNeuStabConst := le_max_left _ _
  have h1le : 1 ≤ sqNeuStabConst := one_le_sqNeuStabConst
  nlinarith

end

end SymmetryPhysics.QFT2D.Phi42D
