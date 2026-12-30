/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.LevyMasterFieldPDE

/-!
# Multi-Face `U(N)` ↔ `SU(N)` Bridge, `s → 0⁺` Initial Condition, and Biane Wound-Loop Match

Establishes the three remaining finite-`N` foundations needed for uniform large-`N` convergence:
1. `uNMultiWordExpect_eq_exp_mul_suNMultiWordExpect`: exact multi-face `U(N)` ↔ `SU(N)` bridge
   `E_N^{U(N)}(W; t) = (∏ c, exp(-t_c (totalWinding c W)² / (2 N²))) * E_N^{SU(N)}(W; t)` (`N ≥ 2`).
2. `tendsto_uNMultiWordExpect_ray_zero`: exact `s → 0⁺` Dirac-delta initial condition
   `uNMultiWordExpect N W (s • t) → 1` (`N ≥ 1`, `∀ c, 0 < t c`).
3. `uNMultiWordExpect_replicate_eq_uNWoundLoopExpect` and
   `suNMultiWordExpect_replicate_eq_suNWoundLoopExpect`: exact single-face match with Biane's
   finite-`N` wound-loop expectations.
-/

namespace SymmetryPhysics.YangMills2D.LevyMasterField

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.CompactLie SymmetryPhysics.Lie
open SymmetryPhysics.YangMills2D.CompactGroup SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.YangMills2D.AbelianContinuum
open SymmetryPhysics.YangMills2D.UNHeatEquation
open SymmetryPhysics.YangMills2D.BianeMasterField
open SymmetryPhysics.YangMills2D.BianeAllK

noncomputable section

/-! ### 1. Exact Multi-Face `U(N)` ↔ `SU(N)` Bridge -/

private lemma u1MulSUN_inv {N : ℕ} (z : Circle) (V : CompactSU N) :
    ((u1MulSUN N (z, V))⁻¹).1 = ((z⁻¹ : Circle) : ℂ) • (V⁻¹).1 := by
  have h : (u1MulSUN N (z, V))⁻¹ = u1MulSUN N (z⁻¹, V⁻¹) := (map_inv (u1MulSUN N) (z, V)).symm
  rw [h]; rfl

private lemma wordEval_u1MulSUN {N r : ℕ} (z : Fin r → Circle) (V : Fin r → CompactSU N)
    (w : FaceWord r) :
    (wordEval (fun c => u1MulSUN N (z c, V c)) w).1 =
      (∏ c : Fin r, (z c : ℂ) ^ wordWinding c w) • (wordEval V w).1 := by
  induction w with
  | nil =>
    simp only [wordEval_nil, wordWinding, List.map_nil, List.sum_nil, zpow_zero, Finset.prod_const_one, one_smul]; rfl
  | cons s w ih =>
    have hstep : (stepEval (fun c => u1MulSUN N (z c, V c)) s).1 =
        (if s.2 then (z s.1 : ℂ) else ((z s.1 : ℂ)⁻¹)) • (stepEval V s).1 := by
      unfold stepEval; cases hb : s.2
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [u1MulSUN_inv, Circle.coe_inv]
      · simp only [↓reduceIte]; rfl
    have hprod : (if s.2 then (z s.1 : ℂ) else (z s.1 : ℂ)⁻¹) * (∏ c : Fin r, (z c : ℂ) ^ wordWinding c w) =
        ∏ c : Fin r, (z c : ℂ) ^ wordWinding c (s :: w) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1), ← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1),
        ← mul_assoc]
      congr 1
      · have hw1 : wordWinding s.1 (s :: w) = (if s.2 then 1 else -1) + wordWinding s.1 w := by
          simp [wordWinding]
        rw [hw1, zpow_add₀ (Circle.coe_ne_zero (z s.1))]
        cases s.2 <;> simp
      · refine Finset.prod_congr rfl fun c hc => ?_
        have hne : s.1 ≠ c := (Finset.ne_of_mem_erase hc).symm
        have hw2 : wordWinding c (s :: w) = wordWinding c w := by simp [wordWinding, hne]
        rw [hw2]
    change (stepEval (fun c => u1MulSUN N (z c, V c)) s).1 * (wordEval (fun c => u1MulSUN N (z c, V c)) w).1 = _
    rw [hstep, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hprod]; rfl

private lemma uNMultiWord_u1MulSUN {N r D : ℕ} (W : WordConfig r D) (z : Fin r → Circle)
    (V : Fin r → CompactSU N) :
    uNMultiWord N W (fun c => u1MulSUN N (z c, V c)) =
      (∏ c : Fin r, (z c : ℂ) ^ totalWinding c W) * suNMultiWord N W V := by
  have htr (w : FaceWord r) : uNWordTrace N w (fun c => u1MulSUN N (z c, V c)) =
      (∏ c : Fin r, (z c : ℂ) ^ wordWinding c w) * suNWordTrace N w V := by
    unfold uNWordTrace suNWordTrace
    rw [wordEval_u1MulSUN, Matrix.trace_smul, smul_eq_mul]; ring
  have hlist (ws : List (FaceWord r)) :
      (ws.map fun w => uNWordTrace N w (fun c => u1MulSUN N (z c, V c))).prod =
        (∏ c : Fin r, (z c : ℂ) ^ (∑ i : Fin ws.length, wordWinding c (ws[i]))) *
          (ws.map fun w => suNWordTrace N w V).prod := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      rw [List.map_cons, List.prod_cons, htr, ih]
      have hpow (c : Fin r) : (z c : ℂ) ^ wordWinding c w * (z c : ℂ) ^ (∑ i : Fin ws.length, wordWinding c (ws[i])) =
          (z c : ℂ) ^ (∑ i : Fin (w :: ws).length, wordWinding c ((w :: ws)[i])) := by
        rw [← zpow_add₀ (Circle.coe_ne_zero (z c))]; congr 1
        change wordWinding c w + _ = ∑ i : Fin (ws.length + 1), wordWinding c ((w :: ws)[i])
        rw [Fin.sum_univ_succ]; rfl
      calc (∏ c : Fin r, (z c : ℂ) ^ wordWinding c w) * suNWordTrace N w V *
            ((∏ c : Fin r, (z c : ℂ) ^ ∑ i : Fin ws.length, wordWinding c (ws[i])) * (ws.map fun w => suNWordTrace N w V).prod)
          = ((∏ c : Fin r, (z c : ℂ) ^ wordWinding c w) * (∏ c : Fin r, (z c : ℂ) ^ ∑ i : Fin ws.length, wordWinding c (ws[i]))) *
            (suNWordTrace N w V * (ws.map fun w => suNWordTrace N w V).prod) := by ring
        _ = (∏ c : Fin r, (z c : ℂ) ^ ∑ i : Fin (w :: ws).length, wordWinding c ((w :: ws)[i])) *
            (suNWordTrace N w V * (ws.map fun w => suNWordTrace N w V).prod) := by
          rw [← Finset.prod_mul_distrib]; congr 1; exact Finset.prod_congr rfl fun c _ => hpow c
  exact hlist W.words

private lemma suNMultiWord_update_center {N : ℕ} (hN : 1 ≤ N) {r D : ℕ} (W : WordConfig r D)
    (V : Fin r → CompactSU N) (c : Fin r) (k : ℕ) (X : CompactSU N) :
    suNMultiWord N W (Function.update V c ((suNCenterZeta N) ^ k * X)) =
      ((Circle.exp (2 * Real.pi * (k : ℝ) / (N : ℝ)) : Circle) : ℂ) ^ totalWinding c W *
        suNMultiWord N W (Function.update V c X) := by
  let ζ : Circle := Circle.exp (2 * Real.pi * (k : ℝ) / (N : ℝ))
  have hpow : ∀ n : ℕ, ((suNCenterZeta N) ^ n).1 = (suNZeta N) ^ n • (1 : Matrix (Fin N) (Fin N) ℂ) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      change ((suNCenterZeta N) ^ n).1 * (suNCenterZeta N).1 = _
      rw [ih, suNCenterZeta_val hN, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, pow_succ]
  have hzeta : (ζ : ℂ) = (suNZeta N) ^ k := by
    dsimp only [ζ]; rw [Circle.coe_exp, suNZeta, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hU_eq : (fun i : Fin r => u1MulSUN N (if i = c then ζ else 1, Function.update V c X i)) =
      fun i : Fin r => u1MulSUN N (1, Function.update V c ((suNCenterZeta N) ^ k * X) i) := funext fun i => by
    by_cases hi : i = c
    · subst hi; simp only [↓reduceIte, Function.update_self]
      apply Subtype.ext; change (ζ : ℂ) • X.1 = (1 : ℂ) • (((suNCenterZeta N) ^ k).1 * X.1)
      rw [one_smul, hpow k, Matrix.smul_mul, Matrix.one_mul, ← hzeta]
    · simp only [if_neg hi, Function.update_of_ne hi]
  have h1 := congrArg (uNMultiWord N W) hU_eq
  rw [uNMultiWord_u1MulSUN, uNMultiWord_u1MulSUN] at h1
  have hprod1 : (∏ i : Fin r, ((if i = c then ζ else 1 : Circle) : ℂ) ^ totalWinding i W) = (ζ : ℂ) ^ totalWinding c W := by
    rw [Finset.prod_eq_single c (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  have hprod2 : (∏ i : Fin r, ((1 : Circle) : ℂ) ^ totalWinding i W) = 1 := by simp
  rw [hprod1, hprod2, one_mul] at h1; exact h1.symm

private lemma single_coord_uN_to_suN {N : ℕ} (h2 : 2 ≤ N) {r D : ℕ} (W : WordConfig r D)
    {A : ℝ} (hA : 0 < A) (c : Fin r) (V : Fin r → CompactSU N) :
    ∫ q : Circle × CompactSU N,
        uNHeatKernel N (A / (N : ℝ)) (u1MulSUN N q) * (q.1 : ℂ) ^ totalWinding c W *
          suNMultiWord N W (Function.update V c q.2) ∂(circleHaarMeasure.prod (suNHaarMeasure N)) =
      (Real.exp (-A * (totalWinding c W : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) *
        ∫ X : CompactSU N, heatKernelG (suNYM2DSystem N h2) (A / (N : ℝ)) X *
          suNMultiWord N W (Function.update V c X) ∂(suNHaarMeasure N) := by
  have hN : 1 ≤ N := by omega
  have hAN : 0 < A / (N : ℝ) := div_pos hA (by positivity)
  have hAN2 : 0 < A / (N : ℝ) / (N : ℝ) := div_pos hAN (by positivity)
  set d : ℤ := totalWinding c W
  let g (k : Fin N) (q : Circle × CompactSU N) : ℂ :=
    (heatKernelG u1YM2DSystem (A / (N : ℝ) / (N : ℝ)) (q.1 * Circle.exp (2 * Real.pi * (k.1 : ℝ) / (N : ℝ))) * (q.1 : ℂ) ^ d) *
    (heatKernelG (suNYM2DSystem N h2) (A / (N : ℝ)) (((suNCenterZeta N)⁻¹) ^ k.1 * q.2) *
      suNMultiWord N W (Function.update V c q.2))
  have hrew : (fun q : Circle × CompactSU N =>
        uNHeatKernel N (A / (N : ℝ)) (u1MulSUN N q) * (q.1 : ℂ) ^ d * suNMultiWord N W (Function.update V c q.2)) =
      fun q => ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N, g k q := funext fun q => by
    rw [uNHeatKernel_u1MulSUN h2, mul_assoc, mul_assoc, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by dsimp only [g]; ring)
  have hvalC : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have hc_upd : Continuous fun X : CompactSU N => Function.update V c X :=
    continuous_pi fun i => by
      by_cases hi : i = c
      · subst hi
        have h1 : (fun X : CompactSU N => Function.update V i X i) = id := funext fun X => Function.update_self i X V
        rw [h1]; exact continuous_id
      · simp only [Function.update_of_ne hi]; exact continuous_const
  have hc_g (k : Fin N) : Continuous (g k) :=
    (((continuous_heatKernelG u1YM2DSystem hAN2).comp (continuous_fst.mul continuous_const)).mul
      ((hvalC.comp continuous_fst).zpow₀ d fun q => Or.inl (Circle.coe_ne_zero q.1))).mul
    (((continuous_heatKernelG (suNYM2DSystem N h2) hAN).comp (continuous_const.mul continuous_snd)).mul
      (((continuous_suNMultiWord W).comp hc_upd).comp continuous_snd))
  rw [hrew, integral_const_mul, integral_finsetSum Finset.univ fun k _ =>
    (hc_g k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  have hterm (k : Fin N) : ∫ q : Circle × CompactSU N, g k q ∂(circleHaarMeasure.prod (suNHaarMeasure N)) =
      (Real.exp (-A * (d : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) *
        ∫ X : CompactSU N, heatKernelG (suNYM2DSystem N h2) (A / (N : ℝ)) X *
          suNMultiWord N W (Function.update V c X) ∂(suNHaarMeasure N) := by
    dsimp only [g]
    rw [integral_prod_mul (f := fun z : Circle => heatKernelG u1YM2DSystem (A / (N : ℝ) / (N : ℝ))
          (z * Circle.exp (2 * Real.pi * (k.1 : ℝ) / (N : ℝ))) * (z : ℂ) ^ d)
        (g := fun X : CompactSU N => heatKernelG (suNYM2DSystem N h2) (A / (N : ℝ)) (((suNCenterZeta N)⁻¹) ^ k.1 * X) *
          suNMultiWord N W (Function.update V c X)),
      u1_heatKernel_zpow_shift_integral d hAN2]
    let ζ : Circle := Circle.exp (2 * Real.pi * (k.1 : ℝ) / (N : ℝ))
    have hsu : ∫ X : CompactSU N, heatKernelG (suNYM2DSystem N h2) (A / (N : ℝ)) (((suNCenterZeta N)⁻¹) ^ k.1 * X) *
          suNMultiWord N W (Function.update V c X) ∂(suNHaarMeasure N) =
        (ζ : ℂ) ^ d * ∫ X : CompactSU N, heatKernelG (suNYM2DSystem N h2) (A / (N : ℝ)) X *
          suNMultiWord N W (Function.update V c X) ∂(suNHaarMeasure N) := by
      rw [← integral_mul_left_eq_self (fun X : CompactSU N =>
        heatKernelG (suNYM2DSystem N h2) (A / (N : ℝ)) (((suNCenterZeta N)⁻¹) ^ k.1 * X) *
          suNMultiWord N W (Function.update V c X)) ((suNCenterZeta N) ^ k.1)]
      have hcan : ((suNCenterZeta N)⁻¹) ^ k.1 * (suNCenterZeta N) ^ k.1 = 1 := by rw [inv_pow, inv_mul_cancel]
      have hrew2 : (fun X : CompactSU N =>
            heatKernelG (suNYM2DSystem N h2) (A / (N : ℝ)) (((suNCenterZeta N)⁻¹) ^ k.1 * ((suNCenterZeta N) ^ k.1 * X)) *
              suNMultiWord N W (Function.update V c ((suNCenterZeta N) ^ k.1 * X))) =
          fun X => (ζ : ℂ) ^ d * (heatKernelG (suNYM2DSystem N h2) (A / (N : ℝ)) X *
            suNMultiWord N W (Function.update V c X)) := funext fun X => by
        rw [← mul_assoc, hcan, one_mul, suNMultiWord_update_center hN W V c k.1 X]; ring
      rw [hrew2, integral_const_mul]
    rw [hsu]
    have hexp_eq : -(A / (N : ℝ) / (N : ℝ)) * (d : ℝ) ^ 2 / 2 = -A * (d : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2) := by
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN0]
    have hcan : ((ζ⁻¹ : Circle) : ℂ) ^ d * (ζ : ℂ) ^ d = 1 := by
      rw [Circle.coe_inv, inv_zpow, inv_mul_cancel₀ (zpow_ne_zero d (Circle.coe_ne_zero ζ))]
    rw [hexp_eq]
    set Isu := ∫ X : CompactSU N, heatKernelG (suNYM2DSystem N h2) (A / (N : ℝ)) X *
      suNMultiWord N W (Function.update V c X) ∂(suNHaarMeasure N)
    calc ((ζ⁻¹ : Circle) : ℂ) ^ d * (Real.exp (-A * (d : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) * ((ζ : ℂ) ^ d * Isu)
        = (((ζ⁻¹ : Circle) : ℂ) ^ d * (ζ : ℂ) ^ d) * ((Real.exp (-A * (d : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) * Isu) := by ring
      _ = (Real.exp (-A * (d : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) * Isu := by rw [hcan, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hN0]

/-- **Exact Multi-Face `U(N)` ↔ `SU(N)` Bridge (`N ≥ 2`, `∀ c, 0 < t c`):**
`uNMultiWordExpect N W t = (∏ c, exp(-t_c (totalWinding c W)² / (2 N²))) * suNMultiWordExpect N W t`. -/
theorem uNMultiWordExpect_eq_exp_mul_suNMultiWordExpect {N : ℕ} (h2 : 2 ≤ N) {r D : ℕ}
    (W : WordConfig r D) {t : Fin r → ℝ} (ht : ∀ c : Fin r, 0 < t c) :
    uNMultiWordExpect N W t =
      (∏ c : Fin r, (Real.exp (-t c * (totalWinding c W : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ)) *
        suNMultiWordExpect N W t := by
  have hN : 1 ≤ N := by omega
  have : NeZero N := ⟨by omega⟩
  simp only [uNMultiWordExpect, suNMultiWordExpect, dif_pos h2, if_pos ht]
  let ν : Measure (Circle × CompactSU N) := circleHaarMeasure.prod (suNHaarMeasure N)
  let μ : Measure (Fin r → Circle × CompactSU N) := Measure.pi fun _ : Fin r => ν
  have hmp_uN : MeasurePreserving (fun p : Fin r → Circle × CompactSU N => fun c => u1MulSUN N (p c))
      μ (uNProductMeasure N r) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ =>
      ⟨(continuous_u1MulSUN N).measurable, rfl⟩
  have hmp_suN : MeasurePreserving (fun p : Fin r → Circle × CompactSU N => fun c => (p c).2)
      μ (suNProductMeasure N r) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ =>
      MeasureTheory.measurePreserving_snd
  let H (k : ℕ) (p : Fin r → Circle × CompactSU N) : ℂ :=
    (∏ c : Fin r,
      if c.1 < k then
        (Real.exp (-t c * (totalWinding c W : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) *
          heatKernelG (suNYM2DSystem N h2) (t c / (N : ℝ)) (p c).2
      else
        uNHeatKernel N (t c / (N : ℝ)) (u1MulSUN N (p c)) * ((p c).1 : ℂ) ^ totalWinding c W) *
      suNMultiWord N W (fun c => (p c).2)
  have hvalC : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have hH_cont (k : ℕ) : Continuous (H k) := by
    refine (continuous_finsetProd _ fun c _ => ?_).mul
      ((continuous_suNMultiWord W).comp (continuous_pi fun c => continuous_snd.comp (continuous_apply c)))
    by_cases hck : c.1 < k
    · simp only [if_pos hck]
      exact continuous_const.mul ((continuous_heatKernelG (suNYM2DSystem N h2) (div_pos (ht c) (by positivity))).comp
        (continuous_snd.comp (continuous_apply c)))
    · simp only [if_neg hck]
      exact ((continuous_uNHeatKernel hN (div_pos (ht c) (by positivity))).comp
        ((continuous_u1MulSUN N).comp (continuous_apply c))).mul
        (((hvalC.comp continuous_fst).comp (continuous_apply c)).zpow₀ (totalWinding c W)
          fun p => Or.inl (Circle.coe_ne_zero (p c).1))
  have hstep (k : ℕ) (hk : k < r) : ∫ p, H k p ∂μ = ∫ p, H (k + 1) p ∂μ := by
    let c₀ : Fin r := ⟨k, hk⟩
    rw [integral_pi_update_eq ν c₀ (hH_cont k), integral_pi_update_eq ν c₀ (hH_cont (k + 1))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    have hother (q : Circle × CompactSU N) :
        ∏ c ∈ Finset.univ.erase c₀,
          (if c.1 < k then (Real.exp (-t c * (totalWinding c W : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) *
            heatKernelG (suNYM2DSystem N h2) (t c / (N : ℝ)) (Function.update p c₀ q c).2
          else uNHeatKernel N (t c / (N : ℝ)) (u1MulSUN N (Function.update p c₀ q c)) *
            ((Function.update p c₀ q c).1 : ℂ) ^ totalWinding c W) =
        ∏ c ∈ Finset.univ.erase c₀,
          (if c.1 < k + 1 then (Real.exp (-t c * (totalWinding c W : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) *
            heatKernelG (suNYM2DSystem N h2) (t c / (N : ℝ)) (p c).2
          else uNHeatKernel N (t c / (N : ℝ)) (u1MulSUN N (p c)) *
            ((p c).1 : ℂ) ^ totalWinding c W) := by
      refine Finset.prod_congr rfl fun c hc => ?_
      have hne : c ≠ c₀ := Finset.ne_of_mem_erase hc
      have hvalne : c.1 ≠ k := fun h => hne (Fin.ext h)
      have hlt_iff : (c.1 < k) ↔ (c.1 < k + 1) := by omega
      rw [Function.update_of_ne hne]; simp only [hlt_iff]
    set Pother : ℂ := ∏ c ∈ Finset.univ.erase c₀,
      if c.1 < k + 1 then (Real.exp (-t c * (totalWinding c W : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) *
        heatKernelG (suNYM2DSystem N h2) (t c / (N : ℝ)) (p c).2
      else uNHeatKernel N (t c / (N : ℝ)) (u1MulSUN N (p c)) * ((p c).1 : ℂ) ^ totalWinding c W
    have hupd_snd (q : Circle × CompactSU N) :
        (fun c => (Function.update p c₀ q c).2) = Function.update (fun c => (p c).2) c₀ q.2 := funext fun c => by
      by_cases hc : c = c₀; · subst hc; simp
      · simp [Function.update_of_ne hc]
    have hL : (fun q : Circle × CompactSU N => H k (Function.update p c₀ q)) =
        fun q => Pother * (uNHeatKernel N (t c₀ / (N : ℝ)) (u1MulSUN N q) * (q.1 : ℂ) ^ totalWinding c₀ W *
          suNMultiWord N W (Function.update (fun c => (p c).2) c₀ q.2)) := funext fun q => by
      dsimp only [H]; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀), hother q, hupd_snd q]
      simp only [c₀, lt_self_iff_false, ↓reduceIte, Function.update_self]; ring
    have hR : (fun q : Circle × CompactSU N => H (k + 1) (Function.update p c₀ q)) =
        fun q => (Pother * (Real.exp (-t c₀ * (totalWinding c₀ W : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ)) *
          ((1 : ℂ) * (heatKernelG (suNYM2DSystem N h2) (t c₀ / (N : ℝ)) q.2 *
            suNMultiWord N W (Function.update (fun c => (p c).2) c₀ q.2))) := funext fun q => by
      dsimp only [H]; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀), hupd_snd q]
      have her : ∏ c ∈ Finset.univ.erase c₀,
            (if c.1 < k + 1 then (Real.exp (-t c * (totalWinding c W : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) *
              heatKernelG (suNYM2DSystem N h2) (t c / (N : ℝ)) (Function.update p c₀ q c).2
            else uNHeatKernel N (t c / (N : ℝ)) (u1MulSUN N (Function.update p c₀ q c)) *
              ((Function.update p c₀ q c).1 : ℂ) ^ totalWinding c W) = Pother :=
        Finset.prod_congr rfl fun c hc => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
      rw [her]; simp only [c₀, Nat.lt_succ_self, ↓reduceIte, Function.update_self]; ring
    dsimp only; rw [hL, hR, integral_const_mul, integral_const_mul,
      single_coord_uN_to_suN h2 W (ht c₀) c₀ (fun c => (p c).2),
      integral_prod_mul (f := fun _ : Circle => (1 : ℂ))
        (g := fun X : CompactSU N => heatKernelG (suNYM2DSystem N h2) (t c₀ / (N : ℝ)) X *
          suNMultiWord N W (Function.update (fun c => (p c).2) c₀ X))]
    simp [mul_assoc]
  have hind : ∀ k ≤ r, ∫ p, H 0 p ∂μ = ∫ p, H k p ∂μ := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; exact (ih (by omega)).trans (hstep k (by omega))
  have h0 : ∫ p, H 0 p ∂μ = ∫ U : Fin r → CompactU N,
      (∏ c : Fin r, uNHeatKernel N (t c / (N : ℝ)) (U c)) * uNMultiWord N W U ∂(uNProductMeasure N r) := by
    have hc_uN : Continuous fun U : Fin r → CompactU N =>
        (∏ c : Fin r, uNHeatKernel N (t c / (N : ℝ)) (U c)) * uNMultiWord N W U :=
      (continuous_finsetProd _ fun c _ => (continuous_uNHeatKernel hN (div_pos (ht c) (by positivity))).comp
        (continuous_apply c)).mul (continuous_uNMultiWord W)
    rw [← hmp_uN.map_eq, integral_map hmp_uN.measurable.aemeasurable hc_uN.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [H]; simp only [Nat.not_lt_zero, ↓reduceIte, Finset.prod_mul_distrib]
    rw [uNMultiWord_u1MulSUN W (fun c => (p c).1) (fun c => (p c).2)]; ring
  have hr : ∫ p, H r p ∂μ = (∏ c : Fin r, (Real.exp (-t c * (totalWinding c W : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ)) *
      ∫ U : Fin r → CompactSU N, (∏ c : Fin r, heatKernelG (suNYM2DSystem N h2) (t c / (N : ℝ)) (U c)) *
        suNMultiWord N W U ∂(suNProductMeasure N r) := by
    have hc_suN : Continuous fun U : Fin r → CompactSU N =>
        (∏ c : Fin r, heatKernelG (suNYM2DSystem N h2) (t c / (N : ℝ)) (U c)) * suNMultiWord N W U :=
      (continuous_finsetProd _ fun c _ => (continuous_heatKernelG (suNYM2DSystem N h2) (div_pos (ht c) (by positivity))).comp
        (continuous_apply c)).mul (continuous_suNMultiWord W)
    rw [← hmp_suN.map_eq, integral_map hmp_suN.measurable.aemeasurable hc_suN.aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [H]
    have halt (c : Fin r) : c.1 < r := c.2
    simp only [halt, ↓reduceIte, Finset.prod_mul_distrib]; ring
  rw [← h0, hind r le_rfl, hr]

/-! ### 2. Monomial Expansion and Exact `s → 0⁺` Dirac-Delta Limit -/

private lemma exists_monomial_expansion_wordEval_entry (N : ℕ) {r : ℕ} (w : FaceWord r) (i j : Fin N) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (m : Fin n → Fin r → List (Fin N × Fin N × Bool)),
      ∀ U : Fin r → CompactU N, (wordEval U w).1 i j = ∑ x : Fin n, c x * ∏ f : Fin r, evalMonomialU (m x f) (U f) := by
  induction w generalizing i with
  | nil =>
    refine ⟨1, fun _ => if i = j then 1 else 0, fun _ _ => [], fun U => ?_⟩
    simp [wordEval_nil, evalMonomialU, Matrix.one_apply]
  | cons s w ih =>
    choose n c m hspec using fun k : Fin N => ih k
    let e := (Fintype.equivFin (Σ k : Fin N, Fin (n k))).symm
    refine ⟨Fintype.card (Σ k : Fin N, Fin (n k)), fun y => c (e y).1 (e y).2,
      fun y => Function.update (m (e y).1 (e y).2) s.1 ((i, (e y).1, s.2) :: m (e y).1 (e y).2 s.1), fun U => ?_⟩
    change ((stepEval U s).1 * (wordEval U w).1) i j = _
    rw [Matrix.mul_apply, Fintype.sum_equiv e _ (fun p : Σ k : Fin N, Fin (n k) =>
      c p.1 p.2 * ∏ f : Fin r, evalMonomialU (Function.update (m p.1 p.2) s.1 ((i, p.1, s.2) :: m p.1 p.2 s.1) f) (U f))
      (fun _ => rfl), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hspec k U, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hstep_entry : (stepEval U s).1 i k = if s.2 then (U s.1).1 i k else ((U s.1)⁻¹).1 i k := by
      unfold stepEval; cases s.2 <;> rfl
    have hprod_upd : ∏ f : Fin r, evalMonomialU (Function.update (m k x) s.1 ((i, k, s.2) :: m k x s.1) f) (U f) =
        (if s.2 then (U s.1).1 i k else ((U s.1)⁻¹).1 i k) * ∏ f : Fin r, evalMonomialU (m k x f) (U f) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1), ← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1),
        Function.update_self]
      have her : ∏ f ∈ Finset.univ.erase s.1,
            evalMonomialU (Function.update (m k x) s.1 ((i, k, s.2) :: m k x s.1) f) (U f) =
          ∏ f ∈ Finset.univ.erase s.1, evalMonomialU (m k x f) (U f) :=
        Finset.prod_congr rfl fun f hf => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hf)]
      rw [her]; unfold evalMonomialU; simp only [List.map_cons, List.prod_cons]; ring
    rw [hstep_entry, hprod_upd]; ring

private lemma exists_monomial_expansion_uNWordTrace (N : ℕ) {r : ℕ} (w : FaceWord r) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (m : Fin n → Fin r → List (Fin N × Fin N × Bool)),
      ∀ U : Fin r → CompactU N, uNWordTrace N w U = ∑ x : Fin n, c x * ∏ f : Fin r, evalMonomialU (m x f) (U f) := by
  choose n c m hspec using fun i : Fin N => exists_monomial_expansion_wordEval_entry N w i i
  let e := (Fintype.equivFin (Σ i : Fin N, Fin (n i))).symm
  refine ⟨Fintype.card (Σ i : Fin N, Fin (n i)), fun y => (1 / (N : ℂ)) * c (e y).1 (e y).2,
    fun y => m (e y).1 (e y).2, fun U => ?_⟩
  unfold uNWordTrace; rw [Matrix.trace]; simp_rw [Matrix.diag_apply]
  rw [Fintype.sum_equiv e _ (fun p : Σ i : Fin N, Fin (n i) =>
      ((1 / (N : ℂ)) * c p.1 p.2) * ∏ f : Fin r, evalMonomialU (m p.1 p.2 f) (U f))
      (fun _ => rfl), Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hspec i U, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring

private lemma evalMonomialU_append {N : ℕ} (m₁ m₂ : List (Fin N × Fin N × Bool)) (W : CompactU N) :
    evalMonomialU (m₁ ++ m₂) W = evalMonomialU m₁ W * evalMonomialU m₂ W := by
  unfold evalMonomialU; rw [List.map_append, List.prod_append]

private lemma exists_monomial_expansion_list (N : ℕ) {r : ℕ} (ws : List (FaceWord r)) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (m : Fin n → Fin r → List (Fin N × Fin N × Bool)),
      ∀ U : Fin r → CompactU N, (ws.map fun w => uNWordTrace N w U).prod =
        ∑ x : Fin n, c x * ∏ f : Fin r, evalMonomialU (m x f) (U f) := by
  induction ws with
  | nil => exact ⟨1, fun _ => 1, fun _ _ => [], fun _ => by simp [evalMonomialU]⟩
  | cons w ws ih =>
    obtain ⟨n₁, c₁, m₁, hs₁⟩ := exists_monomial_expansion_uNWordTrace N w
    obtain ⟨n₂, c₂, m₂, hs₂⟩ := ih
    let e := (Fintype.equivFin (Fin n₁ × Fin n₂)).symm
    refine ⟨Fintype.card (Fin n₁ × Fin n₂), fun z => c₁ (e z).1 * c₂ (e z).2,
      fun z f => m₁ (e z).1 f ++ m₂ (e z).2 f, fun U => ?_⟩
    rw [List.map_cons, List.prod_cons, hs₁ U, hs₂ U,
      Fintype.sum_equiv e _ (fun p : Fin n₁ × Fin n₂ =>
        (c₁ p.1 * c₂ p.2) * ∏ f : Fin r, evalMonomialU (m₁ p.1 f ++ m₂ p.2 f) (U f))
        (fun _ => rfl), Fintype.sum_prod_type]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [evalMonomialU_append, Finset.prod_mul_distrib]; ring

/-- **Exact `s → 0⁺` Dirac-Delta Limit for Multi-Face `U(N)` Expectations (`N ≥ 1`, `∀ c, 0 < t c`):**
`uNMultiWordExpect N W (s • t) → 1` as `s → 0⁺`. -/
theorem tendsto_uNMultiWordExpect_ray_zero {N : ℕ} (hN : 1 ≤ N) {r D : ℕ} (W : WordConfig r D)
    {t : Fin r → ℝ} (ht : ∀ c : Fin r, 0 < t c) :
    Tendsto (fun s : ℝ => uNMultiWordExpect N W (s • t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨n, c, m, hspec⟩ := exists_monomial_expansion_list N W.words
  have hsum1 : ∑ x : Fin n, c x * ∏ f : Fin r, evalMonomialU (m x f) 1 = 1 := by
    rw [← hspec (fun _ => (1 : CompactU N))]; exact uNMultiWord_one hN W
  have hlim_term (x : Fin n) (f : Fin r) :
      Tendsto (fun s : ℝ => ∫ X : CompactU N, uNHeatKernel N (s * t f / (N : ℝ)) X * evalMonomialU (m x f) X ∂(uNHaarMeasure N))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (evalMonomialU (m x f) 1)) := by
    have hscale : Tendsto (fun s : ℝ => s * t f / (N : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun s hs => div_pos (mul_pos (Set.mem_Ioi.mp hs) (ht f)) hNpos)
      have h0 : (0 : ℝ) * t f / (N : ℝ) = 0 := by ring
      simpa [h0] using (((continuous_id.mul continuous_const).div_const (N : ℝ)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    exact (tendsto_uN_heatKernel_monomial hN (m x f)).comp hscale
  have hlim : Tendsto (fun s : ℝ => ∑ x : Fin n, c x * ∏ f : Fin r,
        ∫ X : CompactU N, uNHeatKernel N (s * t f / (N : ℝ)) X * evalMonomialU (m x f) X ∂(uNHaarMeasure N))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    rw [← hsum1]
    exact tendsto_finsetSum Finset.univ fun x _ =>
      tendsto_const_nhds.mul (tendsto_finsetProd Finset.univ fun f _ => hlim_term x f)
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
  have hspos : 0 < s := Set.mem_Ioi.mp hs
  have hst : ∀ f : Fin r, 0 < s * t f := fun f => mul_pos hspos (ht f)
  symm; simp only [uNMultiWordExpect, Pi.smul_apply, smul_eq_mul, if_pos hst]
  have hrew : (fun U : Fin r → CompactU N => (∏ f : Fin r, uNHeatKernel N (s * t f / (N : ℝ)) (U f)) * uNMultiWord N W U) =
      fun U => ∑ x : Fin n, c x * ∏ f : Fin r, (uNHeatKernel N (s * t f / (N : ℝ)) (U f) * evalMonomialU (m x f) (U f)) :=
    funext fun U => by
      change (∏ f : Fin r, _) * (W.words.map fun w => uNWordTrace N w U).prod = _
      rw [hspec U, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.prod_mul_distrib]; ring
  have hint (x : Fin n) : Integrable (fun U : Fin r → CompactU N =>
      c x * ∏ f : Fin r, (uNHeatKernel N (s * t f / (N : ℝ)) (U f) * evalMonomialU (m x f) (U f))) (uNProductMeasure N r) :=
    (continuous_const.mul (continuous_finsetProd _ fun f _ =>
      ((continuous_uNHeatKernel hN (div_pos (mul_pos hspos (ht f)) hNpos)).comp (continuous_apply f)).mul
        ((continuous_evalMonomialU (m x f)).comp (continuous_apply f)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hrew, integral_finsetSum Finset.univ fun x _ => hint x]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_const_mul, uNProductMeasure,
    integral_fintype_prod_eq_prod (μ := fun _ : Fin r => uNHaarMeasure N)
      (f := fun f X => uNHeatKernel N (s * t f / (N : ℝ)) X * evalMonomialU (m x f) X)]

/-! ### 3. Exact Single-Face Match with Biane's Wound-Loop Expectations -/

private lemma wordEval_replicate_false {G : Type*} [Group G] (g : G) (k : ℕ) :
    wordEval (fun _ : Fin 1 => g) (List.replicate k (0, false)) = g⁻¹ ^ k := by
  induction k with
  | zero => simp [wordEval_nil]
  | succ k ih =>
    rw [List.replicate_succ, wordEval_cons, ih, pow_succ']; rfl

private lemma trace_inv_pow_eq_star_pow {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (hU : M ∈ Matrix.unitaryGroup (Fin N) ℂ) (k : ℕ) :
    ((⟨M, hU⟩⁻¹ : Matrix.unitaryGroup (Fin N) ℂ).1 ^ k).trace = star (M ^ k).trace := by
  have hinv : (⟨M, hU⟩⁻¹ : Matrix.unitaryGroup (Fin N) ℂ).1 = Mᴴ := rfl
  rw [hinv, ← Matrix.conjTranspose_pow, Matrix.trace_conjTranspose]

/-- Exact match of single-face multi-word `U(N)` expectations with `BianeAllK.uNWoundLoopExpect`. -/
theorem uNMultiWordExpect_replicate_eq_uNWoundLoopExpect {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    {A : ℝ} (hA : 0 < A) :
    uNMultiWordExpect N (singleWordConfig (List.replicate k (0, false))) ![A] = uNWoundLoopExpect k N A := by
  have : NeZero N := ⟨by omega⟩
  have ht : ∀ c : Fin 1, 0 < (![A] : Fin 1 → ℝ) c := fun c => by fin_cases c; exact hA
  simp only [uNMultiWordExpect, if_pos ht, uNWoundLoopExpect, if_pos hN]
  have hmp : MeasurePreserving (fun U : Fin 1 → CompactU N => U 0) (uNProductMeasure N 1) (uNHaarMeasure N) :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => uNHaarMeasure N) 0
  have hrew : (fun U : Fin 1 → CompactU N =>
        (∏ c : Fin 1, uNHeatKernel N ((![A] : Fin 1 → ℝ) c / (N : ℝ)) (U c)) *
          uNMultiWord N (singleWordConfig (List.replicate k (0, false))) U) =
      fun U => (1 / (N : ℂ)) * (uNHeatKernel N (A / (N : ℝ)) (U 0) * star ((U 0).1 ^ k).trace) := funext fun U => by
    have hU : U = fun _ : Fin 1 => U 0 := funext fun c => by fin_cases c; rfl
    have hne : List.replicate k ((0 : Fin 1), false) ≠ [] := by simp [Nat.ne_of_gt hk]
    have hmw : uNMultiWord N (singleWordConfig (List.replicate k (0, false))) U =
        (1 / (N : ℂ)) * star ((U 0).1 ^ k).trace := by
      unfold uNMultiWord singleWordConfig; dsimp only
      rw [if_neg hne, List.map_singleton, List.prod_singleton, uNWordTrace]
      conv_lhs => rw [hU]
      rw [wordEval_replicate_false (U 0) k]
      have hpow : ∀ n : ℕ, (((U 0)⁻¹ ^ n : CompactU N)).1 = ((U 0)⁻¹).1 ^ n := fun n => by
        induction n with | zero => rfl | succ m ih => rw [pow_succ, pow_succ, ← ih]; rfl
      rw [hpow k, trace_inv_pow_eq_star_pow (U 0).1 (U 0).2 k]
    rw [Fin.prod_univ_one, Matrix.cons_val_zero, hmw]; ring
  have hc_g : Continuous fun W : CompactU N => uNHeatKernel N (A / (N : ℝ)) W * star (W.1 ^ k).trace :=
    (continuous_uNHeatKernel hN (div_pos hA (by positivity))).mul
      (continuous_star.comp (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).comp ((continuous_apply i).comp ((continuous_subtype_val : Continuous fun W : CompactU N => W.1).pow k))))
  rw [hrew, integral_const_mul, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc_g.aestronglyMeasurable]

/-- Exact match of single-face multi-word `SU(N)` expectations with `BianeAllK.suNWoundLoopExpect`. -/
theorem suNMultiWordExpect_replicate_eq_suNWoundLoopExpect {k N : ℕ} (hk : 1 ≤ k) (h2 : 2 ≤ N)
    {A : ℝ} (hA : 0 < A) :
    suNMultiWordExpect N (singleWordConfig (List.replicate k (0, false))) ![A] = suNWoundLoopExpect k N A := by
  have ht : ∀ c : Fin 1, 0 < (![A] : Fin 1 → ℝ) c := fun c => by fin_cases c; exact hA
  simp only [suNMultiWordExpect, dif_pos h2, if_pos ht, suNWoundLoopExpect]
  have hmp : MeasurePreserving (fun U : Fin 1 → CompactSU N => U 0) (suNProductMeasure N 1) (suNHaarMeasure N) :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => suNHaarMeasure N) 0
  have hrew : (fun U : Fin 1 → CompactSU N =>
        (∏ c : Fin 1, heatKernelG (suNYM2DSystem N h2) ((![A] : Fin 1 → ℝ) c / (N : ℝ)) (U c)) *
          suNMultiWord N (singleWordConfig (List.replicate k (0, false))) U) =
      fun U => (1 / (N : ℂ)) * (heatKernelG (suNYM2DSystem N h2) (A / (N : ℝ)) (U 0) * star ((U 0).1 ^ k).trace) := funext fun U => by
    have hU : U = fun _ : Fin 1 => U 0 := funext fun c => by fin_cases c; rfl
    have hne : List.replicate k ((0 : Fin 1), false) ≠ [] := by simp [Nat.ne_of_gt hk]
    have hmw : suNMultiWord N (singleWordConfig (List.replicate k (0, false))) U =
        (1 / (N : ℂ)) * star ((U 0).1 ^ k).trace := by
      unfold suNMultiWord singleWordConfig; dsimp only
      rw [if_neg hne, List.map_singleton, List.prod_singleton, suNWordTrace]
      conv_lhs => rw [hU]
      rw [wordEval_replicate_false (U 0) k]
      have hpow : ∀ n : ℕ, (((U 0)⁻¹ ^ n : CompactSU N)).1 = ((U 0)⁻¹).1 ^ n := fun n => by
        induction n with | zero => rfl | succ m ih => rw [pow_succ, pow_succ, ← ih]; rfl
      have hinv : ((U 0)⁻¹).1 = (U 0).1ᴴ := rfl
      rw [hpow k, hinv, ← Matrix.conjTranspose_pow, Matrix.trace_conjTranspose]
    rw [Fin.prod_univ_one, Matrix.cons_val_zero, hmw]; ring
  have hc_g : Continuous fun U : CompactSU N => heatKernelG (suNYM2DSystem N h2) (A / (N : ℝ)) U * star (U.1 ^ k).trace :=
    (continuous_heatKernelG (suNYM2DSystem N h2) (div_pos hA (by positivity))).mul
      (continuous_star.comp (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).comp ((continuous_apply i).comp ((continuous_subtype_val : Continuous fun U : CompactSU N => U.1).pow k))))
  rw [hrew, integral_const_mul, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc_g.aestronglyMeasurable]

end
end SymmetryPhysics.YangMills2D.LevyMasterField
