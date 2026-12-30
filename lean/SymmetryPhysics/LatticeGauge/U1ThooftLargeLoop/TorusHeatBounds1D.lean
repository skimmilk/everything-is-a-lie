/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop.TorusHeat1D
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# 1D Torus Heat-Kernel On-Diagonal & Off-Diagonal Gaussian Decay Bounds

Establishes the uniform-in-`M` quantitative bounds on `torusHeat1D M t z`:

1. `torusHeat1D_zero_le`: `torusHeat1D M t 0 ≤ 1 / M + 1 / (2 √t)` for all `t > 0`.
2. `cosh_sub_one_le_sq`: `Real.cosh lam - 1 ≤ lam ^ 2` for `0 ≤ lam ≤ 1`.
3. `sum_torusHeat1D_tail_le`: Chernoff tail bound `∑_{d_M(w) ≥ r} torusHeat1D M t w ≤ 2 e^{-lam r + 2 t lam²}`.
4. `torusHeat1D_offdiag_le`: semigroup + Chernoff bound
   `torusHeat1D M t z ≤ 4 * torusHeat1D M (t / 2) 0 * e^{-lam (d_M(z) / 2) + t lam²}`.
-/

open scoped Real BigOperators Topology
open MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop

noncomputable section

/-- Uniform on-diagonal torus heat-kernel bound `torusHeat1D M t 0 ≤ 1 / M + 1 / (2 √t)` (`t > 0`). -/
theorem torusHeat1D_zero_le (M : ℕ) [NeZero M] {t : ℝ} (ht : 0 < t) :
    torusHeat1D M t 0 ≤ 1 / (M : ℝ) + 1 / (2 * Real.sqrt t) := by
  have hMP : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  set c : ℝ := 16 * t / (M : ℝ) ^ 2
  have hc : 0 < c := by positivity
  have hSumExp : (∑ q ∈ (Finset.univ : Finset (ZMod M)).erase 0,
      Real.exp (-4 * t * (Real.sin (Real.pi * (q.val : ℝ) / (M : ℝ))) ^ 2)) ≤
      2 * ∑' k : ℕ, if 1 ≤ k then Real.exp (-c * (k : ℝ) ^ 2) else 0 := by
    have hTerm : ∀ q ∈ (Finset.univ : Finset (ZMod M)).erase 0,
        Real.exp (-4 * t * (Real.sin (Real.pi * (q.val : ℝ) / (M : ℝ))) ^ 2) ≤
          Real.exp (-c * (torusDist1D M q : ℝ) ^ 2) := fun q _ => by
      refine Real.exp_le_exp.mpr ?_
      have hEqSin : Real.sin (Real.pi * (q.val : ℝ) / (M : ℝ)) =
          Real.sin (Real.pi * (torusDist1D M q : ℝ) / (M : ℝ)) := by
        unfold torusDist1D; by_cases h : q.val ≤ M - q.val
        · rw [min_eq_left h]
        · rw [min_eq_right (le_of_not_ge h), ← Real.sin_pi_sub]; congr 1
          rw [Nat.cast_sub q.val_lt.le]; field_simp [hMP.ne']
      rw [hEqSin]
      have hdLe : (torusDist1D M q : ℝ) ≤ (M : ℝ) / 2 := by
        have h2 : 2 * (torusDist1D M q : ℝ) ≤ (M : ℝ) := by exact_mod_cast torusDist1D_le_half M q
        linarith
      have hJ := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * (torusDist1D M q : ℝ) / (M : ℝ))
        (by rw [div_le_div_iff₀ hMP (by norm_num)]; nlinarith [Real.pi_pos])
      rw [show 2 / Real.pi * (Real.pi * (torusDist1D M q : ℝ) / (M : ℝ)) =
        2 * (torusDist1D M q : ℝ) / (M : ℝ) by field_simp [Real.pi_ne_zero, hMP.ne']] at hJ
      have hSq := sq_le_sq' (by linarith [show (0 : ℝ) ≤ 2 * (torusDist1D M q : ℝ) / (M : ℝ) by positivity]) hJ
      dsimp only [c]
      have hMul := mul_le_mul_of_nonneg_left hSq (by positivity : 0 ≤ 4 * t)
      linarith [show 4 * t * (2 * (torusDist1D M q : ℝ) / (M : ℝ)) ^ 2 =
        16 * t / (M : ℝ) ^ 2 * (torusDist1D M q : ℝ) ^ 2 by ring]
    have hFib : ∀ k ∈ Finset.Icc 1 M,
        (((Finset.univ : Finset (ZMod M)).erase 0).filter fun q => torusDist1D M q = k).card ≤ 2 := fun k _ => by
      have hSub : (((Finset.univ : Finset (ZMod M)).erase 0).filter fun q => torusDist1D M q = k) ⊆
          {(k : ZMod M), -(k : ZMod M)} := fun q hq => by
        have hEq : min q.val (M - q.val) = k := (Finset.mem_filter.mp hq).2
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_cases h : q.val ≤ M - q.val
        · left; rw [min_eq_left h] at hEq; rw [← hEq, ZMod.natCast_zmod_val]
        · right; rw [min_eq_right (le_of_not_ge h)] at hEq
          have hvLt : q.val < M := q.val_lt
          have hC : ((M - q.val + q.val : ℕ) : ZMod M) = 0 := by rw [Nat.sub_add_cancel hvLt.le, ZMod.natCast_self]
          push_cast at hC; rw [hEq, ZMod.natCast_zmod_val] at hC; linear_combination hC
      exact (Finset.card_le_card hSub).trans Finset.card_le_two
    have hSumK : Summable (fun k : ℕ => if 1 ≤ k then Real.exp (-c * (k : ℝ) ^ 2) else 0) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith : -c < 0))).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) fun k => by
          split_ifs with hk
          · rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hkSq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
            nlinarith [hc]
          · exact pow_nonneg (Real.exp_pos _).le k
    calc _ ≤ ∑ q ∈ (Finset.univ : Finset (ZMod M)).erase 0, Real.exp (-c * (torusDist1D M q : ℝ) ^ 2) :=
          Finset.sum_le_sum hTerm
      _ = ∑ k ∈ Finset.Icc 1 M, ∑ q ∈ (((Finset.univ : Finset (ZMod M)).erase 0).filter fun q => torusDist1D M q = k),
            Real.exp (-c * (torusDist1D M q : ℝ) ^ 2) := by
          rw [Finset.sum_fiberwise_of_maps_to]
          intro q hq; rw [Finset.mem_Icc]
          have hne := Finset.ne_of_mem_erase hq
          have hvPos : 0 < q.val := Nat.pos_of_ne_zero fun h => hne ((ZMod.val_eq_zero _).mp h)
          have hvLt : q.val < M := q.val_lt
          unfold torusDist1D; omega
      _ = ∑ k ∈ Finset.Icc 1 M, ∑ _q ∈ (((Finset.univ : Finset (ZMod M)).erase 0).filter fun q => torusDist1D M q = k),
            Real.exp (-c * (k : ℝ) ^ 2) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
      _ ≤ ∑ k ∈ Finset.Icc 1 M, 2 * Real.exp (-c * (k : ℝ) ^ 2) := Finset.sum_le_sum fun k hk => by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hFib k hk) (Real.exp_pos _).le
      _ = 2 * ∑ k ∈ Finset.Icc 1 M, (if 1 ≤ k then Real.exp (-c * (k : ℝ) ^ 2) else 0) := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_Icc.mp hk).1]
      _ ≤ 2 * ∑' k : ℕ, if 1 ≤ k then Real.exp (-c * (k : ℝ) ^ 2) else 0 :=
          mul_le_mul_of_nonneg_left (hSumK.sum_le_tsum (Finset.Icc 1 M) fun k _ => by split_ifs <;> positivity)
            (by norm_num)
  have hGauss : (∑' k : ℕ, if 1 ≤ k then Real.exp (-c * (k : ℝ) ^ 2) else 0) ≤
      (1 / 2 : ℝ) * Real.sqrt (Real.pi / c) := by
    have hIntG : Integrable (fun x : ℝ => Real.exp (-c * x ^ 2)) := integrable_exp_neg_mul_sq hc
    have hHalf : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x ^ 2)) = (1 / 2 : ℝ) * Real.sqrt (Real.pi / c) := by
      rw [integral_gaussian_Ioi c]; ring
    have hPart : ∀ N : ℕ, (∑ k ∈ Finset.range N, if 1 ≤ k then Real.exp (-c * (k : ℝ) ^ 2) else 0) ≤
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x ^ 2) := fun N => by
      have hStep : ∀ k ∈ Finset.Ico 1 N,
          Real.exp (-c * (k : ℝ) ^ 2) ≤ ∫ x in Set.Ioc ((k - 1 : ℕ) : ℝ) (k : ℝ), Real.exp (-c * x ^ 2) := fun k hk => by
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hLe : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have hConst : Real.exp (-c * (k : ℝ) ^ 2) =
            ∫ _x in Set.Ioc ((k - 1 : ℕ) : ℝ) (k : ℝ), Real.exp (-c * (k : ℝ) ^ 2) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
            Nat.cast_sub hk1, Nat.cast_one, show (k : ℝ) - ((k : ℝ) - 1) = 1 by ring, one_smul]
        rw [hConst]
        refine setIntegral_mono_on (integrableOn_const (by simp)) hIntG.integrableOn measurableSet_Ioc fun x hx => ?_
        refine Real.exp_le_exp.mpr ?_
        have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hx.1.le
        have hxSq : x ^ 2 ≤ (k : ℝ) ^ 2 := sq_le_sq' (by linarith) hx.2
        nlinarith
      have hSumIoc : ∀ K : ℕ, (∑ k ∈ Finset.Ico 1 K,
          ∫ x in Set.Ioc ((k - 1 : ℕ) : ℝ) (k : ℝ), Real.exp (-c * x ^ 2)) ≤
          ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x ^ 2) := by
        intro K
        have hEq : (∑ k ∈ Finset.Ico 1 K, ∫ x in Set.Ioc ((k - 1 : ℕ) : ℝ) (k : ℝ), Real.exp (-c * x ^ 2)) =
            ∫ x in Set.Ioc (0 : ℝ) ((K - 1 : ℕ) : ℝ), Real.exp (-c * x ^ 2) := by
          cases K with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            induction m with
            | zero => simp
            | succ n ih =>
              rw [Finset.sum_Ico_succ_top (by omega), ih, Nat.add_sub_cancel]
              rw [← setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1])
                measurableSet_Ioc hIntG.integrableOn hIntG.integrableOn,
                Set.Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ n)]
        rw [hEq]
        exact setIntegral_mono_set hIntG.integrableOn (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
          (Filter.Eventually.of_forall fun x hx => hx.1)
      have hFilt : (∑ k ∈ Finset.range N, if 1 ≤ k then Real.exp (-c * (k : ℝ) ^ 2) else 0) =
          ∑ k ∈ Finset.Ico 1 N, Real.exp (-c * (k : ℝ) ^ 2) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext k; simp; omega) fun _ _ => rfl
      rw [hFilt]
      exact (Finset.sum_le_sum hStep).trans (hSumIoc N)
    have hSumK : Summable (fun k : ℕ => if 1 ≤ k then Real.exp (-c * (k : ℝ) ^ 2) else 0) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith : -c < 0))).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity) fun k => by
          split_ifs with hk
          · rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hkSq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
            nlinarith [hc]
          · exact pow_nonneg (Real.exp_pos _).le k
    rw [← hHalf]; exact le_of_tendsto hSumK.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hPart)
  unfold torusHeat1D
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod M))]
  simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, zero_pow, Real.exp_zero,
    Real.cos_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
  have hTail : (∑ q ∈ (Finset.univ : Finset (ZMod M)).erase 0,
      Real.exp (-4 * t * (Real.sin (Real.pi * (q.val : ℝ) / (M : ℝ))) ^ 2)) ≤
      (M : ℝ) / (2 * Real.sqrt t) := by
    have h1 := hSumExp.trans (mul_le_mul_of_nonneg_left hGauss (by norm_num))
    have hSqrt : Real.sqrt (Real.pi / c) = (M : ℝ) * Real.sqrt Real.pi / (4 * Real.sqrt t) := by
      have hEq : Real.pi / c = ((M : ℝ) ^ 2 * Real.pi) / (16 * t) := by dsimp only [c]; field_simp [hMP.ne', ht.ne']
      rw [hEq, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMP.le,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt 16 = 4 by norm_num]
    rw [hSqrt] at h1
    have hSqrtPi : Real.sqrt Real.pi ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
    calc _ ≤ (M : ℝ) * Real.sqrt Real.pi / (4 * Real.sqrt t) := by linarith
      _ ≤ (M : ℝ) * 2 / (4 * Real.sqrt t) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrtPi hMP.le) (by positivity)
      _ = (M : ℝ) / (2 * Real.sqrt t) := by ring
  calc (1 / (M : ℝ)) * (1 + ∑ q ∈ (Finset.univ : Finset (ZMod M)).erase 0,
          Real.exp (-4 * t * (Real.sin (Real.pi * (q.val : ℝ) / (M : ℝ))) ^ 2))
      ≤ (1 / (M : ℝ)) * (1 + (M : ℝ) / (2 * Real.sqrt t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 / (M : ℝ) + 1 / (2 * Real.sqrt t) := by field_simp [hMP.ne']

/-- Elementary bound `cosh lam - 1 ≤ lam²` for all `0 ≤ lam ≤ 1`. -/
lemma cosh_sub_one_le_sq {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : Real.cosh lam - 1 ≤ lam ^ 2 := by
  have hExp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  let f (x : ℝ) : ℝ := 2 * x ^ 2 + 2 - Real.exp x - Real.exp (-x)
  let f' (x : ℝ) : ℝ := 4 * x - Real.exp x + Real.exp (-x)
  have hf'D : ∀ x : ℝ, HasDerivAt f' (4 - Real.exp x - Real.exp (-x)) x := fun x => by
    have h1' := ((hasDerivAt_id x).const_mul (4 : ℝ)).sub (Real.hasDerivAt_exp x)
    have h2' := ((hasDerivAt_id x).neg.exp)
    exact (h1'.add h2').congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
  have hfD : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x => by
    have h1' := (((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).add_const (2 : ℝ)).sub (Real.hasDerivAt_exp x)
    have h2' := (hasDerivAt_id x).neg.exp
    exact (h1'.sub h2').congr_deriv (by dsimp only [f']; simp only [Pi.neg_apply, id_eq]; ring)
  have hf'Mono : MonotoneOn f' (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x _ => (hf'D x).continuousAt.continuousWithinAt)
      (fun x _ => (hf'D x).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := interior_subset hx
    rw [(hf'D x).deriv]
    have hx1 : Real.exp x ≤ 3 := (Real.exp_le_exp.mpr hxI.2).trans hExp1
    have hx2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hxI.1])
    linarith
  have hfMono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x _ => (hfD x).continuousAt.continuousWithinAt)
      (fun x _ => (hfD x).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := interior_subset hx
    rw [(hfD x).deriv]
    have h0' : f' 0 ≤ f' x := hf'Mono ⟨le_rfl, by norm_num⟩ hxI hxI.1
    simp only [f', mul_zero, Real.exp_zero, neg_zero, zero_sub, neg_add_cancel] at h0'; exact h0'
  have hF0 : f 0 ≤ f lam := hfMono ⟨le_rfl, by norm_num⟩ ⟨h0, h1⟩ h0
  simp only [f, sq, mul_zero, zero_add, Real.exp_zero, neg_zero] at hF0
  rw [Real.cosh_eq]; linarith

/-- Chernoff tail bound on the wrapped 1D torus heat kernel:
for any `t ≥ 0`, `r : ℝ`, and `0 ≤ lam ≤ 1`,
`∑_{w : ZMod M, (torusDist1D M w : ℝ) ≥ r} torusHeat1D M t w ≤ 2 * exp(-lam r + 2 t lam²)`. -/
lemma sum_torusHeat1D_tail_le (M : ℕ) [NeZero M] {t : ℝ} (ht : 0 ≤ t) {r lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    (∑ w ∈ Finset.univ.filter (fun w : ZMod M => r ≤ (torusDist1D M w : ℝ)), torusHeat1D M t w) ≤
      2 * Real.exp (-lam * r + 2 * t * lam ^ 2) := by
  have hDistLe : ∀ n : ℤ, (torusDist1D M (n : ZMod M) : ℝ) ≤ |(n : ℝ)| := fun n => by
    have hNat : torusDist1D M (n : ZMod M) ≤ n.natAbs := by
      have hCastLe : ∀ k : ℕ, torusDist1D M (k : ZMod M) ≤ k := fun k => by
        unfold torusDist1D
        exact (min_le_left _ _).trans (by rw [ZMod.val_natCast]; exact Nat.mod_le k M)
      rcases Int.natAbs_eq n with hPos | hNeg
      · conv_lhs => rw [hPos, Int.cast_natCast]
        exact hCastLe n.natAbs
      · conv_lhs => rw [hNeg, Int.cast_neg, Int.cast_natCast, torusDist1D_neg]
        exact hCastLe n.natAbs
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hNat
  have hSumExp : Summable (fun n : ℤ => (Real.exp (lam * (n : ℝ)) + Real.exp (-lam * (n : ℝ))) * rw1D t n) := by
    have h1 := (tsum_exp_mul_rw1D ht lam).1
    have h2 := (tsum_exp_mul_rw1D ht (-lam)).1
    exact (h1.add h2).congr fun n => by ring
  let S : Set ℤ := { n : ℤ | r ≤ (torusDist1D M (n : ZMod M) : ℝ) }
  have hEqInd : (∑ w ∈ Finset.univ.filter (fun w : ZMod M => r ≤ (torusDist1D M w : ℝ)), torusHeat1D M t w) =
      ∑' n : ℤ, S.indicator (rw1D t) n := by
    simp_rw [torusHeat1D_eq_tsum_rw1D M ht]
    have hEach : ∀ w : ZMod M, (∑' n : { n : ℤ // (n : ZMod M) = w }, rw1D t n.1) =
        ∑' n : ℤ, ({ n : ℤ | (n : ZMod M) = w } : Set ℤ).indicator (rw1D t) n := fun w =>
      tsum_subtype _ _
    simp_rw [hEach]
    rw [← Summable.tsum_finsetSum (fun w _ => (summable_rw1D ht).indicator _)]
    refine tsum_congr fun n => ?_
    by_cases hMem : r ≤ (torusDist1D M (n : ZMod M) : ℝ)
    · rw [Set.indicator_of_mem (show n ∈ S from hMem)]
      rw [Finset.sum_eq_single (n : ZMod M)]
      · simp [Set.indicator]
      · intro w _ hne; simp [Set.indicator, hne.symm]
      · intro hNot; exact absurd hMem (by simpa using hNot)
    · rw [Set.indicator_of_notMem (show n ∉ S from hMem)]
      refine Finset.sum_eq_zero fun w hw => ?_
      have hne : (n : ZMod M) ≠ w := fun hEq => hMem (hEq ▸ (Finset.mem_filter.mp hw).2)
      simp [Set.indicator, hne]
  rw [hEqInd]
  have hPt : ∀ n : ℤ, S.indicator (rw1D t) n ≤
      Real.exp (-lam * r) * ((Real.exp (lam * (n : ℝ)) + Real.exp (-lam * (n : ℝ))) * rw1D t n) := fun n => by
    by_cases hn : n ∈ S
    · rw [Set.indicator_of_mem hn]
      have hrLe : r ≤ |(n : ℝ)| := le_trans hn (hDistLe n)
      have h1 : 1 ≤ Real.exp (-lam * r) * (Real.exp (lam * (n : ℝ)) + Real.exp (-lam * (n : ℝ))) := by
        have hAbs : Real.exp (lam * |(n : ℝ)|) ≤ Real.exp (lam * (n : ℝ)) + Real.exp (-lam * (n : ℝ)) := by
          rcases le_or_gt 0 (n : ℝ) with h | h
          · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-lam * (n : ℝ))]
          · rw [abs_of_neg h, mul_neg, ← neg_mul]; linarith [Real.exp_pos (lam * (n : ℝ))]
        calc (1 : ℝ) = Real.exp (-lam * r) * Real.exp (lam * r) := by rw [← Real.exp_add]; simp
          _ ≤ Real.exp (-lam * r) * Real.exp (lam * |(n : ℝ)|) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrLe hlam0)) (Real.exp_pos _).le
          _ ≤ _ := mul_le_mul_of_nonneg_left hAbs (Real.exp_pos _).le
      nlinarith [rw1D_nonneg ht n]
    · rw [Set.indicator_of_notMem hn]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (rw1D_nonneg ht n))
  have hLe := ((summable_rw1D ht).indicator S).tsum_le_tsum hPt (hSumExp.mul_left _)
  rw [tsum_mul_left] at hLe
  have hSumVal : (∑' n : ℤ, (Real.exp (lam * (n : ℝ)) + Real.exp (-lam * (n : ℝ))) * rw1D t n) =
      2 * Real.exp (2 * t * (Real.cosh lam - 1)) := by
    have hEq : (fun n : ℤ => (Real.exp (lam * (n : ℝ)) + Real.exp (-lam * (n : ℝ))) * rw1D t n) =
        fun n : ℤ => Real.exp (lam * (n : ℝ)) * rw1D t n + Real.exp (-lam * (n : ℝ)) * rw1D t n :=
      funext fun _ => add_mul _ _ _
    rw [hEq, (tsum_exp_mul_rw1D ht lam).1.tsum_add (tsum_exp_mul_rw1D ht (-lam)).1,
      (tsum_exp_mul_rw1D ht lam).2, (tsum_exp_mul_rw1D ht (-lam)).2, Real.cosh_neg]; ring
  rw [hSumVal] at hLe
  refine hLe.trans ?_
  calc Real.exp (-lam * r) * (2 * Real.exp (2 * t * (Real.cosh lam - 1)))
      = 2 * Real.exp (-lam * r + 2 * t * (Real.cosh lam - 1)) := by rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    _ ≤ 2 * Real.exp (-lam * r + 2 * t * lam ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (cosh_sub_one_le_sq hlam0 hlam1) (by linarith : 0 ≤ 2 * t)]))
          (by norm_num)

/-- Semigroup + Chernoff off-diagonal bound on `torusHeat1D M t z`:
for `0 ≤ t` and `0 ≤ lam ≤ 1`,
`torusHeat1D M t z ≤ 4 * torusHeat1D M (t / 2) 0 * exp(-lam (d_M(z) / 2) + t lam²)`. -/
theorem torusHeat1D_offdiag_le (M : ℕ) [NeZero M] {t : ℝ} (ht : 0 ≤ t) (z : ZMod M)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    torusHeat1D M t z ≤
      4 * torusHeat1D M (t / 2) 0 *
        Real.exp (-lam * ((torusDist1D M z : ℝ) / 2) + t * lam ^ 2) := by
  have hSemi : torusHeat1D M t z =
      ∑ w : ZMod M, torusHeat1D M (t / 2) w * torusHeat1D M (t / 2) (z - w) := by
    conv_lhs => rw [show t = t / 2 + t / 2 by ring]
    exact torusHeat1D_semigroup M (t / 2) (t / 2) z
  rw [hSemi]
  set r : ℝ := (torusDist1D M z : ℝ) / 2
  let A : Finset (ZMod M) := Finset.univ.filter fun w => r ≤ (torusDist1D M w : ℝ)
  let B : Finset (ZMod M) := Finset.univ.filter fun w => r ≤ (torusDist1D M (z - w) : ℝ)
  have hCov : (Finset.univ : Finset (ZMod M)) ⊆ A ∪ B := fun w _ => by
    rw [Finset.mem_union]; by_contra hNot; push Not at hNot
    have h1 : (torusDist1D M w : ℝ) < r := lt_of_not_ge (fun h => hNot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have h2 : (torusDist1D M (z - w) : ℝ) < r := lt_of_not_ge (fun h => hNot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hTri : (torusDist1D M z : ℝ) ≤ (torusDist1D M w : ℝ) + (torusDist1D M (z - w) : ℝ) := by
      have hNat := torusDist1D_add_le M w (z - w); rw [add_sub_cancel] at hNat; exact_mod_cast hNat
    dsimp only [r] at h1 h2; linarith
  have hNonneg : ∀ w : ZMod M, 0 ≤ torusHeat1D M (t / 2) w * torusHeat1D M (t / 2) (z - w) := fun w =>
    mul_nonneg (torusHeat1D_nonneg M (by linarith) w) (torusHeat1D_nonneg M (by linarith) (z - w))
  have hSplit : (∑ w : ZMod M, torusHeat1D M (t / 2) w * torusHeat1D M (t / 2) (z - w)) ≤
      (∑ w ∈ A, torusHeat1D M (t / 2) w * torusHeat1D M (t / 2) (z - w)) +
      (∑ w ∈ B, torusHeat1D M (t / 2) w * torusHeat1D M (t / 2) (z - w)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hCov fun _ _ _ => hNonneg _).trans
      (by rw [← Finset.sum_union_inter]; linarith [Finset.sum_nonneg (s := A ∩ B) fun w _ => hNonneg w])
  have hA : (∑ w ∈ A, torusHeat1D M (t / 2) w * torusHeat1D M (t / 2) (z - w)) ≤
      torusHeat1D M (t / 2) 0 * (2 * Real.exp (-lam * r + t * lam ^ 2)) := by
    calc _ ≤ ∑ w ∈ A, torusHeat1D M (t / 2) w * torusHeat1D M (t / 2) 0 :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (torusHeat1D_le_zero M (t / 2) (z - w))
              (torusHeat1D_nonneg M (by linarith) w)
      _ = torusHeat1D M (t / 2) 0 * ∑ w ∈ A, torusHeat1D M (t / 2) w := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ torusHeat1D M (t / 2) 0 * (2 * Real.exp (-lam * r + 2 * (t / 2) * lam ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_torusHeat1D_tail_le M (by linarith) hlam0 hlam1)
            (torusHeat1D_nonneg M (by linarith) 0)
      _ = torusHeat1D M (t / 2) 0 * (2 * Real.exp (-lam * r + t * lam ^ 2)) := by congr 3; ring
  have hB : (∑ w ∈ B, torusHeat1D M (t / 2) w * torusHeat1D M (t / 2) (z - w)) ≤
      torusHeat1D M (t / 2) 0 * (2 * Real.exp (-lam * r + t * lam ^ 2)) := by
    have hSwap : (∑ w ∈ B, torusHeat1D M (t / 2) w * torusHeat1D M (t / 2) (z - w)) =
        ∑ u ∈ A, torusHeat1D M (t / 2) (z - u) * torusHeat1D M (t / 2) u := by
      refine Finset.sum_bij (fun w _ => z - w) (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
        (fun w₁ _ w₂ _ h => by linear_combination -h)
        (fun u hu => ⟨z - u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hu).2⟩, by abel⟩)
        (fun w _ => by simp)
    rw [hSwap]
    calc _ ≤ ∑ u ∈ A, torusHeat1D M (t / 2) 0 * torusHeat1D M (t / 2) u :=
          Finset.sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_right (torusHeat1D_le_zero M (t / 2) (z - u))
              (torusHeat1D_nonneg M (by linarith) u)
      _ = torusHeat1D M (t / 2) 0 * ∑ u ∈ A, torusHeat1D M (t / 2) u := (Finset.mul_sum _ _ _).symm
      _ ≤ torusHeat1D M (t / 2) 0 * (2 * Real.exp (-lam * r + 2 * (t / 2) * lam ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_torusHeat1D_tail_le M (by linarith) hlam0 hlam1)
            (torusHeat1D_nonneg M (by linarith) 0)
      _ = torusHeat1D M (t / 2) 0 * (2 * Real.exp (-lam * r + t * lam ^ 2)) := by congr 3; ring
  linarith

end
end SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop
