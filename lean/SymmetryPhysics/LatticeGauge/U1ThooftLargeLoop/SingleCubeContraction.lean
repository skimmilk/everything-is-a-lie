/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftObservable

/-!
# Representative-Uniform 1D Single-Cube Gaussian Phase Contraction

Proves the `b`-uniform (`-2 ≤ b ≤ 3`) 1D shifted Gaussian trigonometric ratio bound used in the
all-`β` upper perimeter law for 4D compact `U(1)` Villain 't Hooft loops:

- `summable_gauss1D`: summability of `k ↦ exp(-(6 k² + 2 b k) / (2β))` for `β > 0`, `-2 ≤ b ≤ 3`.
- `tsum_gauss1D_le`: uniform upper bound `∑'_{k : ℤ} exp(-(6 k² + 2 b k) / (2β)) ≤ 3 + 4 √β`.
- `norm_tsum_gauss1D_phase_le`: pairing `k = 0` with `k = ±1` yields the contraction ratio
  `‖∑'_{k : ℤ} a(k) e^{i θ k}‖ ≤ exp(-exp(-3 / β) * (1 - cos θ) / (2 * (3 + 4 √β))) * ∑'_{k : ℤ} a(k)`.
-/

open scoped Real BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop

open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1ThooftDuality

noncomputable section

/-- Elementary bound `∑'_{n : ℕ} (if 2 ≤ n then exp(-c n²) else 0) ≤ 2 / √c` for all `c > 0`. -/
private lemma tsum_exp_neg_mul_sq_ge2_le {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, if 2 ≤ n then Real.exp (-c * (n : ℝ) ^ 2) else 0) ≤ 2 / Real.sqrt c := by
  have hSum : Summable (fun n : ℕ => if 2 ≤ n then Real.exp (-c * (n : ℝ) ^ 2) else 0) := by
    have hN : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) :=
      ((summable_exp_neg_mul_sq hc).comp_injective Int.ofNat_injective).congr fun n => by simp [neg_mul]
    exact hN.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
  let M : ℕ := max 1 (Nat.ceil (1 / Real.sqrt c))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMGe : 1 / Real.sqrt c ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (1 / Real.sqrt c)))
  have hMSub : ((M - 1 : ℕ) : ℝ) ≤ 1 / Real.sqrt c := by
    by_cases hLe : 1 / Real.sqrt c ≤ 1
    · have hC : Nat.ceil (1 / Real.sqrt c) ≤ 1 := Nat.ceil_le.mpr (by simpa using hLe)
      have hMeq : M = 1 := by dsimp only [M]; omega
      rw [hMeq]; simp only [tsub_self, Nat.cast_zero]; positivity
    · push Not at hLe
      have hC : 1 ≤ Nat.ceil (1 / Real.sqrt c) := by
        have := Nat.le_ceil (1 / Real.sqrt c)
        by_contra h0; push Not at h0
        have hEq0 : Nat.ceil (1 / Real.sqrt c) = 0 := by omega
        rw [hEq0, Nat.cast_zero] at this; linarith
      have hMeq : M = Nat.ceil (1 / Real.sqrt c) := max_eq_right hC
      rw [hMeq, Nat.cast_sub hC, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / Real.sqrt c)]
  have hPartLe : ∀ N : ℕ, M + 1 ≤ N →
      (∑ n ∈ Finset.range N, if 2 ≤ n then Real.exp (-c * (n : ℝ) ^ 2) else 0) ≤ 2 / Real.sqrt c := by
    intro N hN
    have hSplit : Finset.range N = Finset.range (M + 1) ∪ Finset.Ico (M + 1) N := by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hDisj : Disjoint (Finset.range (M + 1)) (Finset.Ico (M + 1) N) :=
      Finset.disjoint_left.mpr fun n h1 h2 => by simp at h1 h2; omega
    rw [hSplit, Finset.sum_union hDisj]
    have hHead : (∑ n ∈ Finset.range (M + 1), if 2 ≤ n then Real.exp (-c * (n : ℝ) ^ 2) else 0) ≤
        1 / Real.sqrt c := by
      have hLe1 : (∑ n ∈ Finset.range (M + 1), if 2 ≤ n then Real.exp (-c * (n : ℝ) ^ 2) else 0) ≤
          ∑ n ∈ Finset.range (M + 1), if 2 ≤ n then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun n _ => by
          split_ifs
          · exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (n : ℝ)])
          · exact le_rfl
      have hCard : (∑ n ∈ Finset.range (M + 1), if 2 ≤ n then (1 : ℝ) else 0) = ((M - 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hF : Finset.filter (fun n => 2 ≤ n) (Finset.range (M + 1)) = Finset.Ico 2 (M + 1) := by
          ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hF, Nat.card_Ico]; congr 1
      linarith
    have hTail : (∑ n ∈ Finset.Ico (M + 1) N, if 2 ≤ n then Real.exp (-c * (n : ℝ) ^ 2) else 0) ≤
        1 / Real.sqrt c := by
      have hStep : ∀ n ∈ Finset.Ico (M + 1) N,
          (if 2 ≤ n then Real.exp (-c * (n : ℝ) ^ 2) else 0) ≤
            (1 / c) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := fun n hn => by
        have hn2 : 2 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
        rw [if_pos hn2]
        have hExpLe : Real.exp (-c * (n : ℝ) ^ 2) ≤ 1 / (c * (n : ℝ) ^ 2) := by
          rw [neg_mul, Real.exp_neg, one_div]
          exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (c * (n : ℝ) ^ 2)])
        have hn1Pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
        have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
        have hDiff : 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) = 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
          have hCast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hCast]; field_simp [hnPos.ne', show (n : ℝ) - 1 ≠ 0 by linarith]; ring
        rw [hDiff]
        refine hExpLe.trans ?_
        rw [one_div_mul_one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hLe : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        have hProd : ((n - 1 : ℕ) : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left hProd hc.le
      have hTele : ∀ K : ℕ, M + 1 ≤ K →
          (∑ n ∈ Finset.Ico (M + 1) K, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ))) =
            1 / (M : ℝ) - 1 / (K - 1 : ℕ) := by
        intro K hK
        induction K, hK using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Ico_succ_top hk, ih]
          simp only [Nat.add_sub_cancel]; ring
      calc _ ≤ ∑ n ∈ Finset.Ico (M + 1) N, (1 / c) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
            Finset.sum_le_sum hStep
        _ = (1 / c) * ∑ n ∈ Finset.Ico (M + 1) N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ = (1 / c) * (1 / (M : ℝ) - 1 / ((N - 1 : ℕ) : ℝ)) := by rw [hTele N hN]
        _ ≤ (1 / c) * (1 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
        _ ≤ (1 / c) * Real.sqrt c := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ (by exact_mod_cast (show 0 < M by omega))]
            have h1 := mul_le_mul_of_nonneg_left hMGe (Real.sqrt_nonneg c)
            rwa [mul_one_div_cancel (Real.sqrt_pos.mpr hc).ne'] at h1
        _ = 1 / Real.sqrt c := by
            have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
            field_simp [hc.ne', hsc]; rw [Real.sq_sqrt hc.le]
    have hSum2 : 1 / Real.sqrt c + 1 / Real.sqrt c = 2 / Real.sqrt c := by ring
    linarith
  exact le_of_tendsto hSum.hasSum.tendsto_sum_nat
    (Filter.eventually_atTop.mpr ⟨M + 1, fun N hN => hPartLe N hN⟩)

private lemma gauss1D_major {β : ℝ} (hβ : 0 < β) {b : ℤ} (hbLo : -2 ≤ b) (hbHi : b ≤ 3) (k : ℤ) :
    Real.exp (-((6 * (k : ℝ) ^ 2 + 2 * (b : ℝ) * (k : ℝ)) / (2 * β))) ≤
      (if k ∈ ({-1, 0, 1} : Finset ℤ) then 1 else 0) +
      (if 2 ≤ k.natAbs then Real.exp (-(3 / (2 * β)) * (k : ℝ) ^ 2) else 0) := by
  have hbAbs : |(b : ℝ)| ≤ 3 :=
    abs_le.mpr ⟨by exact_mod_cast (by omega : (-3 : ℤ) ≤ b), by exact_mod_cast hbHi⟩
  by_cases hk : k ∈ ({-1, 0, 1} : Finset ℤ)
  · rw [if_pos hk]
    have hQuad : 0 ≤ 6 * (k : ℝ) ^ 2 + 2 * (b : ℝ) * (k : ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> push_cast <;> linarith [abs_le.mp hbAbs]
    have ha1 : Real.exp (-((6 * (k : ℝ) ^ 2 + 2 * (b : ℝ) * (k : ℝ)) / (2 * β))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
    linarith [show (0 : ℝ) ≤ if 2 ≤ k.natAbs then Real.exp (-(3 / (2 * β)) * (k : ℝ) ^ 2) else 0 by split_ifs <;> positivity]
  · have hk2 : 2 ≤ k.natAbs := by
      by_contra hlt; push Not at hlt
      apply hk; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    rw [if_neg hk, zero_add, if_pos hk2]
    refine Real.exp_le_exp.mpr ?_
    have hkAbs : (2 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hk2
    have hQuad : 3 * (k : ℝ) ^ 2 ≤ 6 * (k : ℝ) ^ 2 + 2 * (b : ℝ) * (k : ℝ) := by
      have hbk : -6 * |(k : ℝ)| ≤ 2 * (b : ℝ) * (k : ℝ) := by
        have := neg_abs_le ((b : ℝ) * (k : ℝ))
        rw [abs_mul] at this; nlinarith [abs_nonneg (k : ℝ)]
      nlinarith [sq_abs (k : ℝ)]
    have hDiv := div_le_div_of_nonneg_right hQuad (by positivity : (0 : ℝ) ≤ 2 * β)
    linarith [show -(3 / (2 * β)) * (k : ℝ) ^ 2 = -(3 * (k : ℝ) ^ 2 / (2 * β)) by ring]

/-- Summability of the 1D shifted Gaussian weight for `β > 0` and `-2 ≤ b ≤ 3`. -/
lemma summable_gauss1D {β : ℝ} (hβ : 0 < β) {b : ℤ} (hbLo : -2 ≤ b) (hbHi : b ≤ 3) :
    Summable (fun k : ℤ => Real.exp (-((6 * (k : ℝ) ^ 2 + 2 * (b : ℝ) * (k : ℝ)) / (2 * β)))) := by
  have hSumC : Summable (fun k : ℤ => if 2 ≤ k.natAbs then Real.exp (-(3 / (2 * β)) * (k : ℝ) ^ 2) else 0) :=
    (summable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 3 / (2 * β))).of_nonneg_of_le
      (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [exact le_of_eq (by ring_nf); exact (Real.exp_pos _).le])
  have hSumF : Summable (fun k : ℤ => if k ∈ ({-1, 0, 1} : Finset ℤ) then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := ({-1, 0, 1} : Finset ℤ)) fun k hk => if_neg hk
  exact (hSumF.add hSumC).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (gauss1D_major hβ hbLo hbHi)

/-- Representative-uniform upper bound on the 1D shifted Gaussian partition function for `-2 ≤ b ≤ 3`:
`∑'_{k : ℤ} exp(-(6 k² + 2 b k) / (2β)) ≤ 3 + 4 √β` for EVERY `β > 0`. -/
lemma tsum_gauss1D_le {β : ℝ} (hβ : 0 < β) {b : ℤ} (hbLo : -2 ≤ b) (hbHi : b ≤ 3) :
    (∑' k : ℤ, Real.exp (-((6 * (k : ℝ) ^ 2 + 2 * (b : ℝ) * (k : ℝ)) / (2 * β)))) ≤
      3 + 4 * Real.sqrt β := by
  have hSumA := summable_gauss1D hβ hbLo hbHi
  have hSumC : Summable (fun k : ℤ => if 2 ≤ k.natAbs then Real.exp (-(3 / (2 * β)) * (k : ℝ) ^ 2) else 0) :=
    (summable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 3 / (2 * β))).of_nonneg_of_le
      (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [exact le_of_eq (by ring_nf); exact (Real.exp_pos _).le])
  have hSumF : Summable (fun k : ℤ => if k ∈ ({-1, 0, 1} : Finset ℤ) then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := ({-1, 0, 1} : Finset ℤ)) fun k hk => if_neg hk
  have hFVal : (∑' k : ℤ, if k ∈ ({-1, 0, 1} : Finset ℤ) then (1 : ℝ) else 0) = 3 := by
    rw [tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ)) (fun k hk => if_neg hk)]
    simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  have hCVal : (∑' k : ℤ, if 2 ≤ k.natAbs then Real.exp (-(3 / (2 * β)) * (k : ℝ) ^ 2) else 0) ≤
      4 * Real.sqrt β := by
    let g : ℕ → ℝ := fun n => if 2 ≤ n then Real.exp (-(3 / (2 * β)) * (n : ℝ) ^ 2) else 0
    have hGn : Summable g := (hSumC.comp_injective Int.ofNat_injective).congr fun n => by simp [g]
    let eZ : ℕ ⊕ ℕ ≃ ℤ :=
      { toFun := Sum.elim Int.ofNat Int.negSucc
        invFun := fun k => match k with | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
        left_inv := fun x => by cases x <;> rfl
        right_inv := fun k => by cases k <;> rfl }
    have hEq2 : (∑' k : ℤ, if 2 ≤ k.natAbs then Real.exp (-(3 / (2 * β)) * (k : ℝ) ^ 2) else 0) =
        2 * ∑' n : ℕ, g n := by
      have hG : (fun k : ℤ => if 2 ≤ k.natAbs then Real.exp (-(3 / (2 * β)) * (k : ℝ) ^ 2) else 0) =
          fun k : ℤ => g k.natAbs := funext fun k => by simp [g]
      rw [hG, ← eZ.tsum_eq]
      let fS : ℕ ⊕ ℕ → ℝ := fun x => g (eZ x).natAbs
      have hInl : Summable (fS ∘ Sum.inl) := hGn.congr fun n => by simp [fS, eZ]
      have hInr : Summable (fS ∘ Sum.inr) :=
        (hGn.comp_injective Nat.succ_injective).congr fun n => by simp [fS, eZ]
      change (∑' x : ℕ ⊕ ℕ, fS x) = 2 * ∑' n : ℕ, g n
      rw [hInl.tsum_sum hInr]
      have hL : (∑' n : ℕ, fS (Sum.inl n)) = ∑' n : ℕ, g n :=
        tsum_congr fun n => by simp [fS, eZ]
      have hR : (∑' n : ℕ, fS (Sum.inr n)) = ∑' n : ℕ, g n := by
        have hShift := hGn.tsum_eq_zero_add
        have hg0 : g 0 = 0 := by simp [g]
        rw [hg0, zero_add] at hShift
        rw [hShift]; exact tsum_congr fun n => by simp [fS, eZ]
      rw [hL, hR]; ring
    rw [hEq2]
    have hBound := tsum_exp_neg_mul_sq_ge2_le (by positivity : (0 : ℝ) < 3 / (2 * β))
    have hSqrt : 1 / Real.sqrt (3 / (2 * β)) ≤ Real.sqrt β := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_mul hβ.le,
        show β * (3 / (2 * β)) = 3 / 2 by field_simp [hβ.ne']]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    calc 2 * ∑' n : ℕ, g n ≤ 2 * (2 / Real.sqrt (3 / (2 * β))) :=
          mul_le_mul_of_nonneg_left hBound (by norm_num)
      _ = 4 * (1 / Real.sqrt (3 / (2 * β))) := by ring
      _ ≤ 4 * Real.sqrt β := mul_le_mul_of_nonneg_left hSqrt (by norm_num)
  calc _ ≤ ∑' k : ℤ, ((if k ∈ ({-1, 0, 1} : Finset ℤ) then 1 else 0) +
          (if 2 ≤ k.natAbs then Real.exp (-(3 / (2 * β)) * (k : ℝ) ^ 2) else 0)) :=
        hSumA.tsum_le_tsum (gauss1D_major hβ hbLo hbHi) (hSumF.add hSumC)
    _ = 3 + ∑' k : ℤ, (if 2 ≤ k.natAbs then Real.exp (-(3 / (2 * β)) * (k : ℝ) ^ 2) else 0) := by
        rw [hSumF.tsum_add hSumC, hFVal]
    _ ≤ 3 + 4 * Real.sqrt β := by linarith

/-- Representative-uniform single-cube contraction ratio:
for EVERY `β > 0`, integer `b ∈ [-2, 3]`, and angle `θ : ℝ`:
`‖∑'_{k : ℤ} exp(-(6 k² + 2 b k)/(2β)) * exp(i θ k)‖ ≤ exp(-δ) * ∑'_{k : ℤ} exp(-(6 k² + 2 b k)/(2β))`,
with `δ = exp(-3 / β) * (1 - cos θ) / (2 * (3 + 4 √β))`. -/
theorem norm_tsum_gauss1D_phase_le {β : ℝ} (hβ : 0 < β) {b : ℤ} (hbLo : -2 ≤ b) (hbHi : b ≤ 3)
    (θ : ℝ) :
    let a : ℤ → ℝ := fun k => Real.exp (-((6 * (k : ℝ) ^ 2 + 2 * (b : ℝ) * (k : ℝ)) / (2 * β)))
    ‖∑' k : ℤ, (a k : ℂ) * Complex.exp (Complex.I * ((θ * (k : ℝ) : ℝ) : ℂ))‖ ≤
      Real.exp (-(Real.exp (-3 / β) * (1 - Real.cos θ) / (2 * (3 + 4 * Real.sqrt β)))) *
        ∑' k : ℤ, a k := by
  intro a
  have hSumA : Summable a := summable_gauss1D hβ hbLo hbHi
  let s : ℤ := if 0 ≤ b then -1 else 1
  have hsNe0 : s ≠ 0 := by dsimp only [s]; split_ifs <;> decide
  have ha0 : a 0 = 1 := by simp [a]
  have hasLo : Real.exp (-3 / β) ≤ a s := by
    dsimp only [a, s]; refine Real.exp_le_exp.mpr ?_
    split_ifs with hb0
    · have hQ : 6 * ((-1 : ℤ) : ℝ) ^ 2 + 2 * (b : ℝ) * ((-1 : ℤ) : ℝ) ≤ 6 := by
        push_cast; linarith [show (0 : ℝ) ≤ (b : ℝ) by exact_mod_cast hb0]
      have hDiv := div_le_div_of_nonneg_right hQ (by positivity : (0 : ℝ) ≤ 2 * β)
      linarith [show -3 / β = -(6 / (2 * β)) by field_simp [hβ.ne']; ring]
    · have hQ : 6 * ((1 : ℤ) : ℝ) ^ 2 + 2 * (b : ℝ) * ((1 : ℤ) : ℝ) ≤ 6 := by
        push_cast; linarith [show (b : ℝ) ≤ 0 by exact_mod_cast (show b ≤ 0 by omega)]
      have hDiv := div_le_div_of_nonneg_right hQ (by positivity : (0 : ℝ) ≤ 2 * β)
      linarith [show -3 / β = -(6 / (2 * β)) by field_simp [hβ.ne']; ring]
  have hasHi : a s ≤ 1 := by
    dsimp only [a, s]; refine Real.exp_le_one_iff.mpr ?_
    rw [neg_nonpos]; refine div_nonneg ?_ (by positivity)
    split_ifs with hb0
    · push_cast; linarith [show (b : ℝ) ≤ 3 by exact_mod_cast hbHi]
    · push_cast; linarith [show (-2 : ℝ) ≤ (b : ℝ) by exact_mod_cast hbLo]
  let fC : ℤ → ℂ := fun k => (a k : ℂ) * Complex.exp (Complex.I * ((θ * (k : ℝ) : ℝ) : ℂ))
  have hfNorm : ∀ k : ℤ, ‖fC k‖ = a k := fun k => by
    dsimp only [fC]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hSumFC : Summable fC := Summable.of_norm (hSumA.congr fun k => (hfNorm k).symm)
  let P : Finset ℤ := {0, s}
  have hSplitFC : ∑' k : ℤ, fC k = (fC 0 + fC s) + ∑' k : ↑(P : Set ℤ)ᶜ, fC k.1 := by
    rw [← hSumFC.sum_add_tsum_compl (s := P), Finset.sum_pair hsNe0.symm]
  have hSplitA : ∑' k : ℤ, a k = (a 0 + a s) + ∑' k : ↑(P : Set ℤ)ᶜ, a k.1 := by
    rw [← hSumA.sum_add_tsum_compl (s := P), Finset.sum_pair hsNe0.symm]
  have hRestLe : ‖∑' k : ↑(P : Set ℤ)ᶜ, fC k.1‖ ≤ ∑' k : ↑(P : Set ℤ)ᶜ, a k.1 := by
    have hSR : Summable (fun k : ↑(P : Set ℤ)ᶜ => a k.1) := hSumA.comp_injective Subtype.val_injective
    have hSFC : Summable (fun k : ↑(P : Set ℤ)ᶜ => ‖fC k.1‖) := hSR.congr fun k => (hfNorm k.1).symm
    exact (norm_tsum_le_tsum_norm hSFC).trans_eq (tsum_congr fun k => hfNorm k.1)
  have hPairDeficit : (1 + a s) - ‖fC 0 + fC s‖ ≥ (Real.exp (-3 / β) / 2) * (1 - Real.cos θ) := by
    set r : ℝ := a s; set L : ℝ := ‖fC 0 + fC s‖
    have hr0 : 0 < r := Real.exp_pos _
    have hCosEq : Real.cos (θ * (s : ℝ)) = Real.cos θ := by
      dsimp only [s]; split_ifs <;> simp [Real.cos_neg]
    have hLSq : L ^ 2 = (1 + r) ^ 2 - 2 * r * (1 - Real.cos θ) := by
      have hf0 : fC 0 = 1 := by simp [fC, ha0]
      have hRe : (fC 0 + fC s).re = 1 + r * Real.cos (θ * (s : ℝ)) := by
        rw [hf0, Complex.add_re, Complex.one_re]; dsimp only [fC, r]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      have hIm : (fC 0 + fC s).im = r * Real.sin (θ * (s : ℝ)) := by
        rw [hf0, Complex.add_im, Complex.one_im, zero_add]; dsimp only [fC, r]
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
      rw [show L ^ 2 = Complex.normSq (fC 0 + fC s) from (Complex.normSq_eq_norm_sq _).symm,
        Complex.normSq_apply, hRe, hIm]
      have hSC := Real.sin_sq_add_cos_sq (θ * (s : ℝ)); rw [hCosEq] at hSC ⊢; nlinarith
    have hLLe : L ≤ 1 + r := by
      have h1 : ‖fC 0 + fC s‖ ≤ ‖fC 0‖ + ‖fC s‖ := norm_add_le _ _
      rwa [hfNorm 0, hfNorm s, ha0] at h1
    have hSumLe4 : (1 + r) + L ≤ 4 := by linarith
    have hProd : ((1 + r) - L) * ((1 + r) + L) = 2 * r * (1 - Real.cos θ) := by linarith
    have hCos1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
    nlinarith [hasLo, hr0, norm_nonneg (fC 0 + fC s)]
  have hTri : ‖∑' k : ℤ, fC k‖ ≤ (∑' k : ℤ, a k) - (Real.exp (-3 / β) / 2) * (1 - Real.cos θ) := by
    rw [hSplitFC, hSplitA, ha0]
    linarith [norm_add_le (fC 0 + fC s) (∑' k : ↑(P : Set ℤ)ᶜ, fC k.1), hRestLe, hPairDeficit]
  set Z : ℝ := ∑' k : ℤ, a k
  have hZPos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) (hSumA.le_tsum 0 fun _ _ => (Real.exp_pos _).le)
  have hZLe : Z ≤ 3 + 4 * Real.sqrt β := tsum_gauss1D_le hβ hbLo hbHi
  set δ : ℝ := Real.exp (-3 / β) * (1 - Real.cos θ) / (2 * (3 + 4 * Real.sqrt β))
  have hδZ : δ * Z ≤ (Real.exp (-3 / β) / 2) * (1 - Real.cos θ) := by
    have hCos1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
    calc δ * Z ≤ δ * (3 + 4 * Real.sqrt β) := mul_le_mul_of_nonneg_left hZLe (by positivity)
      _ = (Real.exp (-3 / β) / 2) * (1 - Real.cos θ) := by
          dsimp only [δ]; field_simp [show (3 + 4 * Real.sqrt β) ≠ 0 by positivity]
  have h1mExp : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  calc ‖∑' k : ℤ, fC k‖
      ≤ Z - (Real.exp (-3 / β) / 2) * (1 - Real.cos θ) := hTri
    _ ≤ Z - δ * Z := by linarith
    _ = (1 - δ) * Z := by ring
    _ ≤ Real.exp (-δ) * Z := mul_le_mul_of_nonneg_right h1mExp hZPos.le

end
end SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop
