/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.LargeN.BianeMultiTraceODE
import EverythingIsALie.YangMills2D.LargeN.BianeMasterField
import EverythingIsALie.YangMills2D.Continuum.SUNHeatEquation

/-!
# Exact `U(N)` ↔ `SU(N)` Multi-Trace Bridge, Character Expansions, and `t → 0⁺` Initial Condition

Connects finite-`N` `U(N)` and `SU(N)` continuum 2D Yang–Mills multi-trace expectations and proves
their exact `t → 0⁺` Dirac-delta initial conditions for every partition `L : Nat.Partition D`:

1. **Exact `U(N)` ↔ `SU(N)` Bridge (`uNMultiTraceExpect_eq_exp_mul_suNMultiTraceExpect`,
   `uNWoundLoopExpect_eq_exp_mul_suNWoundLoopExpect`):**
   for all `N ≥ 2`, `D : ℕ`, `L : Nat.Partition D`, and `t > 0`,
   `uNMultiTraceExpect N L t = exp(-t D² / (2 N²)) * suNMultiTraceExpect N L t`,
   and for `N = 1`, `uNMultiTraceExpect 1 L t = exp(-t D² / 2)`.
2. **All-Tuple `SU(N)` Character Expansions (`exists_suN_char_expansion_multiTrace`):**
   every multi-trace product `suNMultiTrace N L U` (`N ≥ 2`) is a finite linear combination of
   irreducible `CompactSU N` characters.
3. **Exact `t → 0⁺` Dirac-Delta Limits (`tendsto_suNMultiTraceExpect_zero`,
   `tendsto_uNMultiTraceExpect_zero`):**
   both `suNMultiTraceExpect N L t` (`N ≥ 2`) and `uNMultiTraceExpect N L t` (`N ≥ 1`) converge to
   `1` as `t → 0⁺`.
-/

namespace EverythingIsALie.YangMills2D.BianeAllK
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open EverythingIsALie.Lie EverythingIsALie.YangMills2D.FierzIdentities
open EverythingIsALie.YangMills2D.CompactGroup EverythingIsALie.YangMills2D.SUN
open EverythingIsALie.YangMills2D.AbelianContinuum
open EverythingIsALie.YangMills2D.UNHeatEquation
open EverythingIsALie.YangMills2D.BianeMasterField

noncomputable section

/-! ### 1. Wound Wilson Loops and Exact `U(N)` ↔ `SU(N)` Multi-Trace Bridge -/

/-- `'t Hooft`-scaled (`A = t / N`) continuum 2D `U(N)` winding-`k` Wilson loop expectation. -/
def uNWoundLoopExpect (k N : ℕ) (t : ℝ) : ℂ :=
  if 1 ≤ N then (1 / (N : ℂ)) * ∫ W : CompactU N, uNHeatKernel N (t / (N : ℝ)) W * star (W.1 ^ k).trace ∂(uNHaarMeasure N)
  else 0

/-- Single-part partition `{k}` of `k` (`k ≥ 1`). -/
def singlePart {k : ℕ} (hk : 1 ≤ k) : Nat.Partition k where
  parts := {k}
  parts_pos := by intro i hi; rw [Multiset.mem_singleton.mp hi]; omega
  parts_sum := by simp

theorem uNMultiTraceExpect_singlePart {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    uNMultiTraceExpect N (singlePart hk) t = uNWoundLoopExpect k N t := by
  simp only [uNMultiTraceExpect, uNWoundLoopExpect, not_le.mpr ht, ↓reduceIte, hN]
  have hrew : (fun W : CompactU N => uNHeatKernel N (t / (N : ℝ)) W * star (uNMultiTrace N (singlePart hk) W)) =
      fun W => (1 / (N : ℂ)) * (uNHeatKernel N (t / (N : ℝ)) W * star (W.1 ^ k).trace) := funext fun W => by
    simp only [uNMultiTrace, singlePart, Multiset.map_singleton, Multiset.prod_singleton, uNNormTrace,
      star_mul', star_div₀, star_one, star_natCast]; ring
  rw [hrew, integral_const_mul]

theorem suNMultiTraceExpect_singlePart {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) :
    suNMultiTraceExpect N (singlePart hk) t = suNWoundLoopExpect k N t := by
  simp only [suNMultiTraceExpect, suNWoundLoopExpect, dif_pos hN, not_le.mpr ht, ↓reduceIte]
  have hrew : (fun U : CompactSU N => heatKernelG (suNYM2DSystem N hN) (t / (N : ℝ)) U * star (suNMultiTrace N (singlePart hk) U)) =
      fun U => (1 / (N : ℂ)) * (heatKernelG (suNYM2DSystem N hN) (t / (N : ℝ)) U * star (U.1 ^ k).trace) := funext fun U => by
    simp only [suNMultiTrace, singlePart, Multiset.map_singleton, Multiset.prod_singleton,
      star_mul', star_div₀, star_one, star_natCast]; ring
  rw [hrew, integral_const_mul]

private lemma u1_heatKernel_pow_integral (D : ℕ) {A : ℝ} (hA : 0 < A) :
    ∫ z : Circle, heatKernelG u1YM2DSystem A z * star ((z : ℂ) ^ D) ∂circleHaarMeasure =
      (Real.exp (-A * (D : ℝ) ^ 2 / 2) : ℂ) := by
  have ha : Summable fun m : ℤ => ‖(u1YM2DSystem.dim m : ℂ) * (Real.exp (-A * u1YM2DSystem.casimir m) : ℂ)‖ * (u1YM2DSystem.dim m : ℝ) :=
    (u1YM2DSystem.heat_summable A hA).congr fun m => by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; ring
  have hb : Summable fun m : ℤ => ‖(if m = (D : ℤ) then (1 : ℂ) else 0)‖ * (u1YM2DSystem.dim m : ℝ) :=
    summable_of_ne_finset_zero (s := {(D : ℤ)}) fun m hm => by simp [Finset.mem_singleton.not.mp hm]
  have hglue := hasSum_integral_char_star_glue u1YM2DSystem ha hb (fun W => hasSum_heatKernelG u1YM2DSystem hA W)
    (fun W => (hasSum_ite_eq (D : ℤ) (star (u1YM2DSystem.char (D : ℤ) W))).congr_fun fun m => by by_cases hm : m = (D : ℤ) <;> simp [hm])
  have heval := (hglue.congr_fun fun m => by by_cases hm : m = (D : ℤ) <;> simp only [hm, ↓reduceIte, mul_one, mul_zero]).unique
    (hasSum_ite_eq (D : ℤ) ((u1YM2DSystem.dim (D : ℤ) : ℂ) * (Real.exp (-A * u1YM2DSystem.casimir (D : ℤ)) : ℂ)))
  have hI : ∫ z : Circle, heatKernelG u1YM2DSystem A z * star ((z : ℂ) ^ D) ∂circleHaarMeasure =
      ∫ W : U1Group, heatKernelG u1YM2DSystem A W * star (u1YM2DSystem.char (D : ℤ) W) ∂u1YM2DSystem.μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun z => by simp [u1YM2DSystem])
  rw [hI, heval]; simp only [u1YM2DSystem, Nat.cast_one, one_mul, Int.cast_natCast]; congr 2; ring

private lemma u1_heatKernel_pow_shift_integral (D : ℕ) {A : ℝ} (hA : 0 < A) (c : Circle) :
    ∫ z : Circle, heatKernelG u1YM2DSystem A (z * c) * star ((z : ℂ) ^ D) ∂circleHaarMeasure =
      (c : ℂ) ^ D * (Real.exp (-A * (D : ℝ) ^ 2 / 2) : ℂ) := by
  rw [← integral_mul_right_eq_self (fun z : Circle => heatKernelG u1YM2DSystem A (z * c) * star ((z : ℂ) ^ D)) c⁻¹]
  have hrew : (fun z : Circle => heatKernelG u1YM2DSystem A (z * c⁻¹ * c) * star (((z * c⁻¹ : Circle) : ℂ) ^ D)) =
      fun z => (c : ℂ) ^ D * (heatKernelG u1YM2DSystem A z * star ((z : ℂ) ^ D)) := funext fun z => by
    have hsc : star ((c⁻¹ : Circle) : ℂ) = (c : ℂ) := by rw [Complex.star_def, ← Circle.coe_inv_eq_conj c⁻¹, inv_inv]
    have hst : star (((c⁻¹ : Circle) : ℂ) ^ D) = (c : ℂ) ^ D := by rw [star_pow, hsc]
    rw [mul_assoc, inv_mul_cancel, mul_one, Circle.coe_mul, mul_pow, star_mul', hst]; ring
  rw [hrew, integral_const_mul, u1_heatKernel_pow_integral D hA]

private lemma smul_pow_trace {N : ℕ} (c : ℂ) (M : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) :
    ((c • M) ^ k).trace = c ^ k * (M ^ k).trace := by
  have hpow : (c • M) ^ k = c ^ k • M ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hpow, Matrix.trace_smul, smul_eq_mul]

private lemma multiset_prod_mul_pow {s : Multiset ℕ} (c : ℂ) (g : ℕ → ℂ) :
    (s.map fun k => c ^ k * g k).prod = c ^ s.sum * (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons k s ih => simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, pow_add, ih]; ring

private lemma uNMultiTrace_u1MulSUN (N : ℕ) {D : ℕ} (L : Nat.Partition D) (z : Circle) (U : CompactSU N) :
    uNMultiTrace N L (u1MulSUN N (z, U)) = (z : ℂ) ^ D * suNMultiTrace N L U := by
  unfold uNMultiTrace suNMultiTrace uNNormTrace
  have hterm (k : ℕ) : (1 / (N : ℂ)) * ((u1MulSUN N (z, U)).1 ^ k).trace = (z : ℂ) ^ k * ((1 / (N : ℂ)) * (U.1 ^ k).trace) := by
    change (1 / (N : ℂ)) * (((z : ℂ) • U.1) ^ k).trace = _
    rw [smul_pow_trace]; ring
  simp_rw [hterm, multiset_prod_mul_pow, L.parts_sum]

private lemma continuous_suN_pow_mat (N k : ℕ) : Continuous fun U : CompactSU N => U.1 ^ k := by
  induction k with
  | zero => simpa using (continuous_const : Continuous fun _ : CompactSU N => (1 : Matrix (Fin N) (Fin N) ℂ))
  | succ k ih => simpa only [pow_succ, Function.comp_def] using continuous_mul.comp (ih.prodMk continuous_subtype_val)

private lemma continuous_suNMultiTrace (N : ℕ) {D : ℕ} (L : Nat.Partition D) : Continuous (suNMultiTrace N L) := by
  have hterm (k : ℕ) : Continuous fun U : CompactSU N => (1 / (N : ℂ)) * (U.1 ^ k).trace :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp (continuous_suN_pow_mat N k)))
  unfold suNMultiTrace
  induction L.parts using Multiset.induction_on with
  | empty => simpa using continuous_const
  | cons k s ih => simp only [Multiset.map_cons, Multiset.prod_cons]; exact (hterm k).mul ih

/-- **Exact `U(N)` ↔ `SU(N)` Multi-Trace Bridge (`N ≥ 2`, `t > 0`):**
`uNMultiTraceExpect N L t = exp(-t D² / (2 N²)) * suNMultiTraceExpect N L t`. -/
theorem uNMultiTraceExpect_eq_exp_mul_suNMultiTraceExpect {N : ℕ} (hN : 2 ≤ N) {D : ℕ} (L : Nat.Partition D)
    {t : ℝ} (ht : 0 < t) :
    uNMultiTraceExpect N L t =
      (Real.exp (-t * (D : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) * suNMultiTraceExpect N L t := by
  have hN1 : 1 ≤ N := by omega
  have hA : 0 < t / (N : ℝ) := div_pos ht (by positivity)
  have hAN : 0 < (t / (N : ℝ)) / (N : ℝ) := div_pos hA (by positivity)
  simp only [uNMultiTraceExpect, suNMultiTraceExpect, dif_pos hN, not_le.mpr ht, ↓reduceIte]
  have hcont : Continuous fun W : CompactU N => uNHeatKernel N (t / (N : ℝ)) W * star (uNMultiTrace N L W) :=
    (continuous_uNHeatKernel hN1 hA).mul (continuous_star.comp (continuous_uNMultiTrace N L))
  rw [uNHaarMeasure, integral_map (continuous_u1MulSUN N).aemeasurable hcont.aestronglyMeasurable]
  let gU (r : Fin N) (p : Circle × CompactSU N) : ℂ :=
    (heatKernelG u1YM2DSystem ((t / (N : ℝ)) / (N : ℝ)) (p.1 * Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ))) * star ((p.1 : ℂ) ^ D)) *
    (heatKernelG (suNYM2DSystem N hN) (t / (N : ℝ)) (((suNCenterZeta N)⁻¹) ^ r.1 * p.2) * star (suNMultiTrace N L p.2))
  have hrew : (fun p : Circle × CompactSU N => uNHeatKernel N (t / (N : ℝ)) (u1MulSUN N p) * star (uNMultiTrace N L (u1MulSUN N p))) =
      fun p => ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ r : Fin N, gU r p := funext fun p => by
    rw [uNHeatKernel_u1MulSUN hN, uNMultiTrace_u1MulSUN N L p.1 p.2, star_mul', mul_assoc, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun r _ => by dsimp only [gU]; ring)
  have hvalC : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have hc_gU (r : Fin N) : Continuous (gU r) :=
    (((continuous_heatKernelG u1YM2DSystem hAN).comp (continuous_fst.mul continuous_const)).mul
      (continuous_star.comp ((hvalC.comp continuous_fst).pow D))).mul
    (((continuous_heatKernelG (suNYM2DSystem N hN) hA).comp (continuous_const.mul continuous_snd)).mul
      (continuous_star.comp ((continuous_suNMultiTrace N L).comp continuous_snd)))
  rw [hrew, integral_const_mul, integral_finsetSum Finset.univ fun r _ => (hc_gU r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  set I : ℂ := ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N hN) (t / (N : ℝ)) U * star (suNMultiTrace N L U) ∂(suNHaarMeasure N)
  have hterm (r : Fin N) : ∫ p : Circle × CompactSU N, gU r p ∂(circleHaarMeasure.prod (suNHaarMeasure N)) =
      (Real.exp (-t * (D : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) * I := by
    dsimp only [gU]
    rw [integral_prod_mul (f := fun z : Circle => heatKernelG u1YM2DSystem ((t / (N : ℝ)) / (N : ℝ)) (z * Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ))) * star ((z : ℂ) ^ D))
      (g := fun U : CompactSU N => heatKernelG (suNYM2DSystem N hN) (t / (N : ℝ)) (((suNCenterZeta N)⁻¹) ^ r.1 * U) * star (suNMultiTrace N L U)),
      u1_heatKernel_pow_shift_integral D hAN]
    let ζ : Circle := Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ))
    have hsu : ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N hN) (t / (N : ℝ)) (((suNCenterZeta N)⁻¹) ^ r.1 * U) * star (suNMultiTrace N L U) ∂(suNHaarMeasure N) =
        ((ζ : ℂ) ^ D)⁻¹ * I := by
      rw [← integral_mul_left_eq_self (fun U : CompactSU N => heatKernelG (suNYM2DSystem N hN) (t / (N : ℝ)) (((suNCenterZeta N)⁻¹) ^ r.1 * U) * star (suNMultiTrace N L U)) ((suNCenterZeta N) ^ r.1)]
      have hpow : ∀ n : ℕ, ((suNCenterZeta N) ^ n).1 = (suNZeta N) ^ n • (1 : Matrix (Fin N) (Fin N) ℂ) := fun n => by
        induction n with
        | zero => simp
        | succ n ih => change ((suNCenterZeta N) ^ n).1 * (suNCenterZeta N).1 = _; rw [ih, suNCenterZeta_val hN1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, pow_succ]
      have hzeta : (ζ : ℂ) = (suNZeta N) ^ r.1 := by dsimp only [ζ]; rw [Circle.coe_exp, suNZeta, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hcan : ((suNCenterZeta N)⁻¹) ^ r.1 * (suNCenterZeta N) ^ r.1 = 1 := by rw [inv_pow, inv_mul_cancel]
      have hrew2 : (fun U : CompactSU N => heatKernelG (suNYM2DSystem N hN) (t / (N : ℝ)) (((suNCenterZeta N)⁻¹) ^ r.1 * ((suNCenterZeta N) ^ r.1 * U)) *
          star (suNMultiTrace N L ((suNCenterZeta N) ^ r.1 * U))) =
          fun U => ((ζ : ℂ) ^ D)⁻¹ * (heatKernelG (suNYM2DSystem N hN) (t / (N : ℝ)) U * star (suNMultiTrace N L U)) := funext fun U => by
        rw [← mul_assoc, hcan, one_mul]
        have hmt : suNMultiTrace N L ((suNCenterZeta N) ^ r.1 * U) = (ζ : ℂ) ^ D * suNMultiTrace N L U := by
          unfold suNMultiTrace
          have hk (k : ℕ) : (1 / (N : ℂ)) * (((suNCenterZeta N) ^ r.1 * U).1 ^ k).trace = (ζ : ℂ) ^ k * ((1 / (N : ℂ)) * (U.1 ^ k).trace) := by
            change (1 / (N : ℂ)) * ((((suNCenterZeta N) ^ r.1).1 * U.1) ^ k).trace = _
            rw [hpow r.1, Matrix.smul_mul, Matrix.one_mul, ← hzeta, smul_pow_trace]; ring
          simp_rw [hk, multiset_prod_mul_pow, L.parts_sum]
        rw [hmt, star_mul', star_pow, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_pow]; ring
      rw [hrew2, integral_const_mul]
    rw [hsu]
    have hζ0 : (ζ : ℂ) ^ D ≠ 0 := pow_ne_zero D (Circle.coe_ne_zero ζ)
    have hexp : -((t / (N : ℝ)) / (N : ℝ)) * (D : ℝ) ^ 2 / 2 = -t * (D : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2) := by
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      field_simp [hN0]
    rw [hexp]
    calc (ζ : ℂ) ^ D * (Real.exp (-t * (D : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) * (((ζ : ℂ) ^ D)⁻¹ * I)
        = ((ζ : ℂ) ^ D * ((ζ : ℂ) ^ D)⁻¹) * ((Real.exp (-t * (D : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) * I) := by ring
      _ = (Real.exp (-t * (D : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) * I := by rw [mul_inv_cancel₀ hζ0, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hN0C]

/-- **Exact `U(N)` ↔ `SU(N)` Wound Wilson Loop Bridge (`k ≥ 1`, `N ≥ 2`, `t > 0`):**
`uNWoundLoopExpect k N t = exp(-t k² / (2 N²)) * suNWoundLoopExpect k N t`. -/
theorem uNWoundLoopExpect_eq_exp_mul_suNWoundLoopExpect {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) :
    uNWoundLoopExpect k N t = (Real.exp (-t * (k : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) * suNWoundLoopExpect k N t := by
  rw [← uNMultiTraceExpect_singlePart hk (by omega) ht, ← suNMultiTraceExpect_singlePart hk hN ht]
  exact uNMultiTraceExpect_eq_exp_mul_suNMultiTraceExpect hN (singlePart hk) ht

/-- Exact `N = 1` evaluation of `uNMultiTraceExpect 1 L t = exp(-t D² / 2)`. -/
theorem uNMultiTraceExpect_one {D : ℕ} (L : Nat.Partition D) {t : ℝ} (ht : 0 < t) :
    uNMultiTraceExpect 1 L t = (Real.exp (-t * (D : ℝ) ^ 2 / 2) : ℂ) := by
  simp only [uNMultiTraceExpect, not_le.mpr ht, ↓reduceIte, Nat.cast_one, div_one]
  have hcont : Continuous fun W : CompactU 1 => uNHeatKernel 1 t W * star (uNMultiTrace 1 L W) :=
    (continuous_uNHeatKernel le_rfl ht).mul (continuous_star.comp (continuous_uNMultiTrace 1 L))
  rw [uNHaarMeasure, integral_map (continuous_u1MulSUN 1).aemeasurable hcont.aestronglyMeasurable]
  have hrew : (fun p : Circle × CompactSU 1 => uNHeatKernel 1 t (u1MulSUN 1 p) * star (uNMultiTrace 1 L (u1MulSUN 1 p))) =
      fun p => (heatKernelG u1YM2DSystem t p.1 * star ((p.1 : ℂ) ^ D)) * (1 : ℂ) := funext fun p => by
    have hp2 : p.2.1 0 0 = 1 := by have hd : p.2.1.det = 1 := p.2.2.2; simpa [Matrix.det_fin_one] using hd
    have h00 : (u1MulSUN 1 p).1 0 0 = (p.1 : ℂ) := by change (p.1 : ℂ) * p.2.1 0 0 = (p.1 : ℂ); rw [hp2, mul_one]
    have hhk : uNHeatKernel 1 t (u1MulSUN 1 p) = heatKernelG u1YM2DSystem t p.1 := by
      unfold uNHeatKernel; simp only [show ¬(2 ≤ 1) by omega, ↓reduceDIte]; congr 1; exact Subtype.ext h00
    have hsu1 : suNMultiTrace 1 L p.2 = 1 := by
      have hp1 : p.2.1 = 1 := by ext i j; fin_cases i; fin_cases j; exact hp2
      unfold suNMultiTrace
      have h1 : L.parts.map (fun k => (1 / ((1 : ℕ) : ℂ)) * (p.2.1 ^ k).trace) = Multiset.replicate (Multiset.card L.parts) (1 : ℂ) := by
        rw [Multiset.eq_replicate]; refine ⟨by simp, fun z hz => ?_⟩
        obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hz; simp [hp1]
      rw [h1, Multiset.prod_replicate, one_pow]
    rw [hhk, uNMultiTrace_u1MulSUN 1 L p.1 p.2, hsu1, mul_one, mul_one]
  rw [hrew, integral_prod_mul (f := fun z : Circle => heatKernelG u1YM2DSystem t z * star ((z : ℂ) ^ D)) (g := fun _ : CompactSU 1 => (1 : ℂ)),
    u1_heatKernel_pow_integral D ht]; simp

/-! ### 2. All-Tuple `SU(N)` Character Expansions and Exact `t → 0⁺` Dirac-Delta Limits -/

private lemma suNWeylAlt_mul_powerSum' (N m : ℕ) (s : Fin N → ℕ) (θ : Fin (N - 1) → ℝ) :
    suNWeylAlt N s θ * (∑ i : Fin N, suNTorusDiag N θ i ^ m) =
      ∑ k : Fin N, suNWeylAlt N (Function.update s k (s k + m)) θ := by
  unfold suNWeylAlt; rw [Finset.sum_mul, Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_assoc, Finset.mul_sum, ← Fintype.sum_equiv σ.symm _ _ fun _ => rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm k)), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm k))]
  have hprod : ∏ i ∈ Finset.univ.erase (σ.symm k), Complex.exp (((s (σ i) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I) =
      ∏ i ∈ Finset.univ.erase (σ.symm k), Complex.exp (((Function.update s k (s k + m) (σ i) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne fun heq => (Finset.mem_erase.mp hi).1 (by rw [← heq, Equiv.symm_apply_apply])]
  have hdiag : suNTorusDiag N θ (σ.symm k) ^ m = Complex.exp (((m : ℤ) : ℂ) * (suNAngle N θ (σ.symm k) : ℂ) * Complex.I) := by
    change (Complex.exp (((1 : ℤ) : ℂ) * (suNAngle N θ (σ.symm k) : ℂ) * Complex.I)) ^ m = _; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hexp : Complex.exp (((s k : ℤ) : ℂ) * (suNAngle N θ (σ.symm k) : ℂ) * Complex.I) *
      Complex.exp (((m : ℤ) : ℂ) * (suNAngle N θ (σ.symm k) : ℂ) * Complex.I) =
      Complex.exp ((((s k + m : ℕ) : ℤ) : ℂ) * (suNAngle N θ (σ.symm k) : ℂ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [Equiv.apply_symm_apply, Function.update_self, hprod, hdiag]
  linear_combination (∏ i ∈ Finset.univ.erase (σ.symm k), Complex.exp (((Function.update s k (s k + m) (σ i) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)) * hexp

private lemma suNWeylAlt_comp_perm' (N : ℕ) (s : Fin N → ℕ) (perm : Equiv.Perm (Fin N)) (θ : Fin (N - 1) → ℝ) :
    suNWeylAlt N (s ∘ perm) θ = ((Equiv.Perm.sign perm : ℤ) : ℂ) * suNWeylAlt N s θ := by
  unfold suNWeylAlt; rw [Finset.mul_sum]; symm; rw [← Fintype.sum_equiv (Equiv.mulLeft perm) _ _ fun _ => rfl]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsign : ((Equiv.Perm.sign (perm * σ) : ℤ) : ℂ) = ((Equiv.Perm.sign perm : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) := by rw [map_mul, Units.val_mul, Int.cast_mul]
  have hinv : ((Equiv.Perm.sign perm : ℤ) : ℂ) * ((Equiv.Perm.sign perm : ℤ) : ℂ) = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign perm) with h | h <;> simp [h]
  change ((Equiv.Perm.sign perm : ℤ) : ℂ) * (((Equiv.Perm.sign (perm * σ) : ℤ) : ℂ) *
      ∏ i : Fin N, Complex.exp (((s (perm (σ i)) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i : Fin N, Complex.exp (((s (perm (σ i)) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)
  rw [hsign]; linear_combination (∏ i : Fin N, Complex.exp (((s (perm (σ i)) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)) * ((Equiv.Perm.sign σ : ℤ) : ℂ) * hinv

private lemma suNWeylAlt_sub_const {N : ℕ} (hN : 2 ≤ N) (s : Fin N → ℕ) (c : ℕ) (hc : ∀ i, c ≤ s i) (θ : Fin (N - 1) → ℝ) :
    suNWeylAlt N (fun i => s i - c) θ = suNWeylAlt N s θ := by
  have hsum0 : ∑ i : Fin N, suNAngle N θ i = 0 := by
    cases N with | zero => omega | succ r => rw [Fin.sum_univ_castSucc]; simp [suNAngle, Fin.last]
  unfold suNWeylAlt; refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  rw [← Complex.exp_sum, ← Complex.exp_sum]; congr 1
  have hrew : ∑ i : Fin N, (((s (σ i) - c : ℕ) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I =
      (∑ i : Fin N, ((s (σ i) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I) -
        ((c : ℂ) * Complex.I) * ((∑ i : Fin N, suNAngle N θ i : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_sub (hc (σ i))]; ring
  rw [hrew, hsum0, Complex.ofReal_zero, mul_zero, sub_zero]

private lemma suNWeylAlt_eq_signed_char {N : ℕ} (hN : 2 ≤ N) (s : Fin N → ℕ) :
    ∃ (c : ℂ) (mu : SUNDomPart N), ∀ θ : Fin (N - 1) → ℝ,
      suNWeylAlt N s θ = c * (suNWeylDenom N θ * (suNYM2DSystem N hN).char mu (suNTorus N θ)) := by
  classical
  by_cases hinj : Function.Injective s
  · let img : Finset ℕ := Finset.univ.image s
    have hcard : img.card = N := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let o : Fin N ≃o img := img.orderIsoOfFin hcard
    let f : Fin N → Fin N := fun i => (Finset.mem_image.mp (o i.rev).2).choose
    have hsf (i : Fin N) : s (f i) = (o i.rev).1 := (Finset.mem_image.mp (o i.rev).2).choose_spec.2
    have hanti : StrictAnti (s ∘ f) := fun i j hij => by
      simp only [Function.comp_apply, hsf]; exact o.strictMono (Fin.rev_lt_rev.mpr hij)
    have hfinj : Function.Injective f := fun i j h => hanti.injective (by simp [h])
    let perm : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hstep : ∀ (n : ℕ) (a b : Fin N), b.1 = a.1 + n → s (perm b) + n ≤ s (perm a) := fun n => by
      induction n with
      | zero => intro a b h; obtain rfl : a = b := Fin.ext (by omega); simp
      | succ n ih =>
        intro a b h
        let c : Fin N := ⟨a.1 + n, by omega⟩
        have hlt : c < b := Fin.lt_def.mpr (by dsimp [c]; omega)
        have hbc : s (perm b) < s (perm c) := hanti hlt
        have hca := ih a c rfl; omega
    let last : Fin N := ⟨N - 1, by omega⟩
    let c0 : ℕ := s (perm last)
    let muVal : Fin N → ℕ := fun i => (s (perm i) - c0) - (N - 1 - i.1)
    have hge (i : Fin N) : c0 + (N - 1 - i.1) ≤ s (perm i) := hstep (N - 1 - i.1) i last (by dsimp [last]; omega)
    let mu : SUNDomPart N := ⟨muVal, fun i j hij => by
      have h1 := hstep (j.1 - i.1) i j (by have := Fin.le_def.mp hij; omega)
      have h2 := hge i; have h3 := hge j; have hi := i.isLt; have hj := j.isLt; dsimp only [muVal]; omega,
      fun _ => by dsimp only [muVal, c0, last]; omega⟩
    refine ⟨((Equiv.Perm.sign perm : ℤ) : ℂ), mu, fun θ => ?_⟩
    have h1 := suNWeylAlt_comp_perm' N s perm θ
    have hinv : ((Equiv.Perm.sign perm : ℤ) : ℂ) * ((Equiv.Perm.sign perm : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign perm) with h | h <;> simp [h]
    have h2 : suNWeylAlt N s θ = ((Equiv.Perm.sign perm : ℤ) : ℂ) * suNWeylAlt N (s ∘ perm) θ := by
      rw [h1, ← mul_assoc, hinv, one_mul]
    rw [h2, ← suNWeylAlt_sub_const hN (s ∘ perm) c0 (fun i => le_trans (Nat.le_add_right _ _) (hge i)) θ]
    have heq : (fun i : Fin N => (s ∘ perm) i - c0) = fun i => mu.val i + (N - 1 - i.1) := funext fun i => by
      have := hge i; dsimp only [Function.comp_apply, mu, muVal]; omega
    rw [heq, ← suNWeylDenom_mul_suNSchurClassFn hN mu.val θ, suNSchurClassFn_eq_irrep_char hN mu.val (mu.dom hN)]; rfl
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, s i = s j ∧ i ≠ j := by
      by_contra h; push Not at h; exact hinj h
    let mu0 : SUNDomPart N := ⟨0, fun _ _ _ => le_rfl, fun _ => rfl⟩
    exact ⟨0, mu0, fun θ => by rw [zero_mul]; exact suNWeylAlt_eq_zero_of_eq hne hij θ⟩

private lemma compactSUN_classFn_eq_zero' {N : ℕ} (hN : 2 ≤ N) {G : CompactSU N → ℂ} (hcont : Continuous G)
    (hconj : ∀ V U, G (V * U * V⁻¹) = G U) (h0 : ∀ θ : Fin (N - 1) → ℝ, suNWeylDenom N θ * G (suNTorus N θ) = 0) (U : CompactSU N) : G U = 0 := by
  have hnc : Continuous (fun X : CompactSU N => ‖G X‖ ^ 2) := (continuous_norm.comp hcont).pow 2
  have hni : Integrable (fun X : CompactSU N => ‖G X‖ ^ 2) (suNHaarMeasure N) := hnc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw : ∫ X : CompactSU N, ((‖G X‖ ^ 2 : ℝ) : ℂ) ∂(suNHaarMeasure N) = 0 := by
    rw [compactSUN_haar_weyl_integration hN (fun X => ((‖G X‖ ^ 2 : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hnc) (fun V X => by rw [hconj V X])]
    unfold suNWeylIntegral suNWeylDensity
    have hz : (fun θ : Fin (N - 1) → ℝ => ((‖G (suNTorus N θ)‖ ^ 2 : ℝ) : ℂ) * ((‖suNWeylDenom N θ‖ ^ 2 : ℝ) : ℂ)) = fun _ => 0 := funext fun θ => by
      have hm : ‖G (suNTorus N θ)‖ ^ 2 * ‖suNWeylDenom N θ‖ ^ 2 = 0 := by
        rw [mul_comm, ← mul_pow, ← norm_mul, h0 θ, norm_zero, zero_pow two_ne_zero]
      rw [← Complex.ofReal_mul, hm, Complex.ofReal_zero]
    rw [hz, torusIntegral_zero_fun, mul_zero]
  have hr : ∫ X : CompactSU N, ‖G X‖ ^ 2 ∂(suNHaarMeasure N) = 0 := Complex.ofReal_injective ((Complex.ofRealCLM.integral_comp_comm hni).symm.trans hw)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun (Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hni).mp hr) hnc continuous_const) U))

/-- Every `SU(N)` multi-trace product `suNMultiTrace N L` is a finite linear combination of irreducible characters. -/
theorem exists_suN_char_expansion_multiTrace {N : ℕ} (hN : 2 ≤ N) {D : ℕ} (L : Nat.Partition D) :
    ∃ (F : Finset (SUNDomPart N)) (c : SUNDomPart N → ℂ), ∀ U : CompactSU N,
      suNMultiTrace N L U = ∑ lam ∈ F, c lam * (suNYM2DSystem N hN).char lam U := by
  classical
  let S := suNYM2DSystem N hN
  have hpow_conj (k : ℕ) (V U : CompactSU N) : ((V * U * V⁻¹).1 ^ k).trace = (U.1 ^ k).trace := by
    have hVV : V.1 * V⁻¹.1 = 1 := V.2.1.2
    have hV'V : V⁻¹.1 * V.1 = 1 := V.2.1.1
    have hpow : (V * U * V⁻¹).1 ^ k = V.1 * U.1 ^ k * V⁻¹.1 := by
      induction k with
      | zero => simp [hVV]
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]; change V.1 * U.1 ^ k * V⁻¹.1 * (V.1 * U.1 * V⁻¹.1) = _
        calc V.1 * U.1 ^ k * V⁻¹.1 * (V.1 * U.1 * V⁻¹.1) = V.1 * U.1 ^ k * (V⁻¹.1 * V.1) * U.1 * V⁻¹.1 := by simp only [Matrix.mul_assoc]
          _ = V.1 * (U.1 ^ k * U.1) * V⁻¹.1 := by rw [hV'V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hpow, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV'V, Matrix.one_mul]
  have htorus_pow (k : ℕ) (θ : Fin (N - 1) → ℝ) : ((suNTorus N θ).1 ^ k).trace = ∑ i : Fin N, suNTorusDiag N θ i ^ k := by
    have hd : (suNTorus N θ).1 ^ k = Matrix.diagonal (fun i => suNTorusDiag N θ i ^ k) := by
      induction k with | zero => simp [Matrix.diagonal_one] | succ k ih => rw [pow_succ, ih]; change Matrix.diagonal _ * Matrix.diagonal _ = _; rw [Matrix.diagonal_mul_diagonal]; rfl
    rw [hd, Matrix.trace_diagonal]
  have hstep (lam : SUNDomPart N) (k : ℕ) : ∃ (G : Finset (SUNDomPart N)) (d : SUNDomPart N → ℂ),
      ∀ U : CompactSU N, S.char lam U * (U.1 ^ k).trace = ∑ mu ∈ G, d mu * S.char mu U := by
    let term (r : Fin N) := suNWeylAlt_eq_signed_char hN (Function.update (fun i => lam.val i + (N - 1 - i.1)) r ((lam.val r + (N - 1 - r.1)) + k))
    let coef (r : Fin N) : ℂ := (term r).choose
    let part (r : Fin N) : SUNDomPart N := (term r).choose_spec.choose
    have hspec (r : Fin N) (θ : Fin (N - 1) → ℝ) :
        suNWeylAlt N (Function.update (fun i => lam.val i + (N - 1 - i.1)) r ((lam.val r + (N - 1 - r.1)) + k)) θ =
          coef r * (suNWeylDenom N θ * S.char (part r) (suNTorus N θ)) := (term r).choose_spec.choose_spec θ
    let G : Finset (SUNDomPart N) := Finset.univ.image part
    let d : SUNDomPart N → ℂ := fun mu => ∑ r ∈ Finset.univ.filter (fun r => part r = mu), coef r
    have hcont_tr : Continuous fun U : CompactSU N => (U.1 ^ k).trace :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp (continuous_suN_pow_mat N k))
    refine ⟨G, d, fun U => sub_eq_zero.mp (compactSUN_classFn_eq_zero' hN
      (G := fun X => S.char lam X * (X.1 ^ k).trace - ∑ mu ∈ G, d mu * S.char mu X)
      (((S.char_cont lam).mul hcont_tr).sub (continuous_finsetSum G fun mu _ => continuous_const.mul (S.char_cont mu)))
      (fun V X => by simp only [S.char_conj, hpow_conj]) (fun θ => ?_) U)⟩
    rw [mul_sub, ← mul_assoc, show S.char lam (suNTorus N θ) = suNSchurClassFn N hN lam.val (suNTorus N θ) from
        (suNSchurClassFn_eq_irrep_char hN lam.val (lam.dom hN) _).symm,
      suNWeylDenom_mul_suNSchurClassFn, htorus_pow, suNWeylAlt_mul_powerSum']
    simp_rw [hspec]; rw [Finset.mul_sum]
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G) (g := part) (fun r _ => Finset.mem_image_of_mem part (Finset.mem_univ r))
      (f := fun r => coef r * (suNWeylDenom N θ * S.char (part r) (suNTorus N θ)))).symm
    rw [hfib, sub_eq_zero]; refine Finset.sum_congr rfl fun mu _ => ?_
    dsimp only [d]; rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_; rw [(Finset.mem_filter.mp hr).2]; ring
  have hraw (s : Multiset ℕ) : ∃ (F : Finset (SUNDomPart N)) (c : SUNDomPart N → ℂ),
      ∀ U : CompactSU N, (s.map fun k => (U.1 ^ k).trace).prod = ∑ lam ∈ F, c lam * S.char lam U := by
    induction s using Multiset.induction_on with
    | empty =>
      let z0 : SUNDomPart N := ⟨0, fun _ _ _ => le_rfl, fun _ => rfl⟩
      refine ⟨{z0}, fun _ => 1, fun U => ?_⟩
      simp only [Multiset.map_zero, Multiset.prod_zero, Finset.sum_singleton, one_mul]
      rw [show S.char z0 U = suNSchurClassFn N hN 0 U from (suNSchurClassFn_eq_irrep_char hN z0.val (z0.dom hN) U).symm, suNSchurClassFn_zero]
    | cons k s ih =>
      obtain ⟨F, c, hF⟩ := ih
      let G (lam : SUNDomPart N) : Finset (SUNDomPart N) := (hstep lam k).choose
      let d (lam : SUNDomPart N) : SUNDomPart N → ℂ := (hstep lam k).choose_spec.choose
      have hd (lam : SUNDomPart N) (U : CompactSU N) : S.char lam U * (U.1 ^ k).trace = ∑ mu ∈ G lam, d lam mu * S.char mu U :=
        (hstep lam k).choose_spec.choose_spec U
      refine ⟨F.biUnion G, fun mu => ∑ lam ∈ F, if mu ∈ G lam then c lam * d lam mu else 0, fun U => ?_⟩
      simp only [Multiset.map_cons, Multiset.prod_cons, hF U, mul_comm ((U.1 ^ k).trace), Finset.sum_mul]
      calc ∑ lam ∈ F, c lam * S.char lam U * (U.1 ^ k).trace
          = ∑ lam ∈ F, ∑ mu ∈ F.biUnion G, (if mu ∈ G lam then c lam * d lam mu else 0) * S.char mu U := by
            refine Finset.sum_congr rfl fun lam hlam => ?_
            rw [mul_assoc, hd lam U, Finset.mul_sum]
            rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem G hlam) (fun mu _ hnot => by simp [hnot])]
            exact Finset.sum_congr rfl fun mu hmu => by rw [if_pos hmu]; ring
        _ = ∑ mu ∈ F.biUnion G, ∑ lam ∈ F, (if mu ∈ G lam then c lam * d lam mu else 0) * S.char mu U := Finset.sum_comm
  obtain ⟨F, c, hF⟩ := hraw L.parts
  refine ⟨F, fun lam => (1 / (N : ℂ)) ^ (Multiset.card L.parts) * c lam, fun U => ?_⟩
  have hscale : suNMultiTrace N L U = (1 / (N : ℂ)) ^ (Multiset.card L.parts) * (L.parts.map fun k => (U.1 ^ k).trace).prod := by
    unfold suNMultiTrace
    induction L.parts using Multiset.induction_on with
    | empty => simp
    | cons k s ih => simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, ih]; ring
  rw [hscale, hF U, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact `t → 0⁺` Dirac-delta initial condition for `SU(N)` multi-trace expectations (`N ≥ 2`). -/
theorem tendsto_suNMultiTraceExpect_zero {N : ℕ} (hN : 2 ≤ N) {D : ℕ} (L : Nat.Partition D) :
    Tendsto (suNMultiTraceExpect N L) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  obtain ⟨F, c, hF⟩ := exists_suN_char_expansion_multiTrace hN L
  have h1 : suNMultiTrace N L 1 = 1 := by
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold suNMultiTrace
    have hm : L.parts.map (fun k => (1 / (N : ℂ)) * ((1 : CompactSU N).1 ^ k).trace) = Multiset.replicate (Multiset.card L.parts) (1 : ℂ) := by
      rw [Multiset.eq_replicate]; refine ⟨by simp, fun z hz => ?_⟩
      obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hz
      change (1 / (N : ℂ)) * ((1 : Matrix (Fin N) (Fin N) ℂ) ^ k).trace = 1
      rw [one_pow, Matrix.trace_one, Fintype.card_fin]; field_simp [hN0]
    rw [hm, Multiset.prod_replicate, one_pow]
  have hlim0 := tendsto_suN_heatKernel_integral_char_linearComb hN F c
  have hscale : Tendsto (fun t : ℝ => t / (N : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuous_id.div_const (N : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => div_pos (Set.mem_Ioi.mp ht) (by positivity))
  have hlim := hlim0.comp hscale
  have htarget : star (∑ lam ∈ F, c lam * (suNYM2DSystem N hN).char lam 1) = 1 := by rw [← hF 1, h1, star_one]
  rw [htarget] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
  simp only [Function.comp_apply, suNMultiTraceExpect, dif_pos hN, not_le.mpr (Set.mem_Ioi.mp ht), ↓reduceIte]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [hF U])

/-- Exact `t → 0⁺` Dirac-delta initial condition for `U(N)` multi-trace expectations (`N ≥ 1`). -/
theorem tendsto_uNMultiTraceExpect_zero {N : ℕ} (hN : 1 ≤ N) {D : ℕ} (L : Nat.Partition D) :
    Tendsto (uNMultiTraceExpect N L) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  by_cases h2 : 2 ≤ N
  · have hexp : Tendsto (fun t : ℝ => (Real.exp (-t * (D : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h0 : (Real.exp (-(0 : ℝ) * (D : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) = 1 := by simp
      rw [← h0]; exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_id.neg.mul continuous_const).div_const _))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun t : ℝ => (Real.exp (-t * (D : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ) * suNMultiTraceExpect N L t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by simpa using hexp.mul (tendsto_suNMultiTraceExpect_zero h2 L)
    exact hmul.congr' (eventually_nhdsWithin_of_forall fun t ht => (uNMultiTraceExpect_eq_exp_mul_suNMultiTraceExpect h2 L (Set.mem_Ioi.mp ht)).symm)
  · obtain rfl : N = 1 := by omega
    have hexp : Tendsto (fun t : ℝ => (Real.exp (-t * (D : ℝ) ^ 2 / 2) : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h0 : (Real.exp (-(0 : ℝ) * (D : ℝ) ^ 2 / 2) : ℂ) = 1 := by simp
      rw [← h0]; exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_id.neg.mul continuous_const).div_const _))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hexp.congr' (eventually_nhdsWithin_of_forall fun t ht => (uNMultiTraceExpect_one L (Set.mem_Ioi.mp ht)).symm)

end
end EverythingIsALie.YangMills2D.BianeAllK
