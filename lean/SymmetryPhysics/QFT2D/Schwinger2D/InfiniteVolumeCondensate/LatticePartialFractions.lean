/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral.JacobiThetaRect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.ZetaValues

/-!
# 1D Lattice Partial Fractions & Exact Dedekind Eta Logarithm Series

Provides the exact 1D lattice summation identities and Dedekind eta logarithm expansion used in
the finite-to-infinite-volume Kronecker decomposition of the 2D Schwinger chiral condensate:

1. **1D Massive & Massless Lattice Sums (`tsum_inv_int_sq_add_sq`, `tsum_inv_int_sq_ne_zero`):**
   - derives `∑'_{n : ℤ} (n² + c²)⁻¹ = (π / c) (1 + 2 e^{-2π c} / (1 - e^{-2π c}))` for `c > 0`
     from Mathlib's `cot_series_rep'` and `Complex.cot_pi_eq_exp_ratio`;
   - derives `∑'_{n ≠ 0} n⁻² = π² / 3` from `hasSum_zeta_two`.
2. **Exact Dedekind Eta Logarithm Series (`neg_two_mul_log_dedekindEtaRect`):**
   proves `-2 log η(iρ) = πρ / 6 + ∑'_{k : ℕ} 2 e^{-2πρ(k+1)} / ((k+1)(1 - e^{-2πρ(k+1)}))`
   for every `ρ > 0` via the Mercator series `Real.hasSum_pow_div_log_of_abs_lt_one`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate

open scoped Real BigOperators
open Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-! ### 1. 1D Lattice Partial-Fraction Sums -/

lemma summable_inv_nat_succ_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2)⁻¹) := by
  have hbase : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    rw [summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1]
    exact Real.summable_nat_pow_inv.mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hbase
  exact inv_anti₀ (by positivity) (by linarith [sq_nonneg c])

lemma summable_inv_int_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => ((n : ℝ) ^ 2 + c ^ 2)⁻¹) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ 2 + c ^ 2)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one] using summable_inv_nat_succ_sq_add_sq hc
  exact ⟨hnat, hnat.congr fun n => by simp⟩

/-- **Exact 1D Massive Lattice Sum:** for every `c > 0`,
`∑'_{n : ℤ} (n² + c²)⁻¹ = (π / c) (1 + 2 e^{-2π c} / (1 - e^{-2π c}))`. -/
theorem tsum_inv_int_sq_add_sq {c : ℝ} (hc : 0 < c) :
    (∑' n : ℤ, ((n : ℝ) ^ 2 + c ^ 2)⁻¹) =
      (Real.pi / c) * (1 + 2 * Real.exp (-2 * Real.pi * c) / (1 - Real.exp (-2 * Real.pi * c))) := by
  have hmem : (Complex.I * (c : ℂ)) ∈ Complex.integerComplement := by
    intro h
    rcases h with ⟨m, hm⟩
    have him := congrArg Complex.im hm
    simp at him
    linarith
  have hcot := cot_series_rep' hmem
  have hexp := Complex.cot_pi_eq_exp_ratio (Complex.I * (c : ℂ))
  have h2piI : 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (c : ℂ)) = ((-2 * Real.pi * c : ℝ) : ℂ) := by
    push_cast
    linear_combination 2 * (Real.pi : ℂ) * (c : ℂ) * Complex.I_mul_I
  set r : ℝ := Real.exp (-2 * Real.pi * c)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have h1sub_ne : 1 - r ≠ 0 := by linarith
  have hlhs_eval : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (Complex.I * (c : ℂ))) =
      (-Complex.I) * (((Real.pi * (1 + 2 * r / (1 - r)) : ℝ) : ℂ)) := by
    rw [hexp, h2piI, ← Complex.ofReal_exp]
    have h1subC : (1 : ℂ) - (r : ℂ) ≠ 0 := by exact_mod_cast h1sub_ne
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    change (Real.pi : ℂ) * (((r : ℂ) + 1) / (Complex.I * (1 - (r : ℂ)))) =
      (-Complex.I) * (((Real.pi * (1 + 2 * r / (1 - r)) : ℝ) : ℂ))
    push_cast
    field_simp [h1subC, hI]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hterm : ∀ n : ℕ,
      1 / (Complex.I * (c : ℂ) - ((n : ℂ) + 1)) + 1 / (Complex.I * (c : ℂ) + ((n : ℂ) + 1)) =
      (-Complex.I) * ((2 * c * (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2)⁻¹ : ℝ) : ℂ) := fun n => by
    have hden_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2 := by positivity
    have hdenC : ((((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    have hd1 : Complex.I * (c : ℂ) - ((n : ℂ) + 1) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him; linarith
    have hd2 : Complex.I * (c : ℂ) + ((n : ℂ) + 1) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him; linarith
    push_cast at hdenC ⊢
    field_simp [hd1, hd2, hdenC]
    ring_nf
    rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]
    ring
  have htsum_C :
      (∑' n : ℕ, (1 / (Complex.I * (c : ℂ) - ((n : ℂ) + 1)) +
        1 / (Complex.I * (c : ℂ) + ((n : ℂ) + 1)))) =
      (-Complex.I) * (((2 * c * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2)⁻¹ : ℝ) : ℂ)) := by
    simp_rw [hterm]
    rw [tsum_mul_left, ← Complex.ofReal_tsum, tsum_mul_left]
  rw [hlhs_eval, htsum_C] at hcot
  have hinvIc : 1 / (Complex.I * (c : ℂ)) = (-Complex.I) * (((c⁻¹ : ℝ) : ℂ)) := by
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    push_cast
    field_simp [Complex.I_ne_zero, hcC]
    rw [Complex.I_sq]
    ring
  rw [hinvIc, ← mul_sub, ← Complex.ofReal_sub] at hcot
  have hreal_eq :
      Real.pi * (1 + 2 * r / (1 - r)) - c⁻¹ =
      2 * c * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2)⁻¹ := by
    have hmul := mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) hcot
    exact Complex.ofReal_injective hmul
  have hint_split :
      (∑' n : ℤ, ((n : ℝ) ^ 2 + c ^ 2)⁻¹) =
      (c ^ 2)⁻¹ + 2 * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2)⁻¹ := by
    have hsumZ := summable_inv_int_sq_add_sq hc
    rw [tsum_int_eq_zero_add_tsum_pnat hsumZ]
    have hp1 : (∑' n : ℕ+, ((((n : ℕ) : ℤ) : ℝ) ^ 2 + c ^ 2)⁻¹) =
        ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2)⁻¹ := by
      rw [← Equiv.pnatEquivNat.symm.tsum_eq]
      exact tsum_congr fun n => by simp [Equiv.pnatEquivNat]
    have hp2 : (∑' n : ℕ+, (((-((n : ℕ) : ℤ) : ℤ) : ℝ) ^ 2 + c ^ 2)⁻¹) =
        ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2)⁻¹ := by
      rw [← Equiv.pnatEquivNat.symm.tsum_eq]
      refine tsum_congr fun n => ?_
      simp [Equiv.pnatEquivNat]; ring
    rw [hp1, hp2]; simp; ring
  rw [hint_split]
  have hdiv : 2 * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2)⁻¹ =
      (Real.pi / c) * (1 + 2 * r / (1 - r)) - (c ^ 2)⁻¹ := by
    have hmul_c : c * (2 * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2 + c ^ 2)⁻¹) =
        Real.pi * (1 + 2 * r / (1 - r)) - c⁻¹ := by
      linarith
    field_simp [hc.ne'] at hmul_c ⊢
    linarith
  linarith

/-- Exact massless 1D lattice sum `∑'_{n ≠ 0} n⁻² = π² / 3`. -/
theorem tsum_inv_int_sq_ne_zero :
    (∑' n : ℤ, if n = 0 then (0 : ℝ) else ((n : ℝ) ^ 2)⁻¹) = Real.pi ^ 2 / 3 := by
  have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hsumZ : Summable (fun n : ℤ => if n = 0 then (0 : ℝ) else ((n : ℝ) ^ 2)⁻¹) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hnat.congr fun n => by by_cases hn : n = 0 <;> simp [hn],
      hnat.congr fun n => by by_cases hn : n = 0 <;> simp [hn]⟩
  rw [tsum_int_eq_zero_add_tsum_pnat hsumZ, if_pos rfl, zero_add]
  have hpnat : (∑' n : ℕ+, if ((n : ℕ) : ℤ) = 0 then (0 : ℝ) else ((((n : ℕ) : ℤ) : ℝ) ^ 2)⁻¹) =
      Real.pi ^ 2 / 6 := by
    have h1 : (∑' n : ℕ+, if ((n : ℕ) : ℤ) = 0 then (0 : ℝ) else ((((n : ℕ) : ℤ) : ℝ) ^ 2)⁻¹) =
        ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← Equiv.pnatEquivNat.symm.tsum_eq]
      refine tsum_congr fun n => ?_
      simp only [Equiv.pnatEquivNat, Equiv.coe_fn_symm_mk, Nat.succPNat_coe,
        Int.cast_natCast, one_div]
      rw [if_neg (by positivity)]
    rw [h1]
    have hzeta := hasSum_zeta_two.tsum_eq
    have hnat1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      hnat.congr fun n => (one_div _).symm
    rw [hnat1.tsum_eq_zero_add] at hzeta
    simpa using hzeta
  have hneg :
      (∑' n : ℕ+, if -((n : ℕ) : ℤ) = 0 then (0 : ℝ) else (((-((n : ℕ) : ℤ) : ℤ) : ℝ) ^ 2)⁻¹) =
      ∑' n : ℕ+, if ((n : ℕ) : ℤ) = 0 then (0 : ℝ) else ((((n : ℕ) : ℤ) : ℝ) ^ 2)⁻¹ :=
    tsum_congr fun n => by simp
  rw [hneg, hpnat]; ring

/-! ### 2. Exact Dedekind Eta Logarithm Expansion -/

lemma summable_eta_log_series {ρ : ℝ} (hρ : 0 < ρ) :
    Summable (fun k : ℕ =>
      2 * Real.exp (-2 * Real.pi * ρ * ((k + 1 : ℕ) : ℝ)) /
        (((k + 1 : ℕ) : ℝ) * (1 - Real.exp (-2 * Real.pi * ρ * ((k + 1 : ℕ) : ℝ))))) := by
  set r : ℝ := Real.exp (-2 * Real.pi * ρ)
  have hpiρ : 0 < Real.pi * ρ := mul_pos Real.pi_pos hρ
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hdom : Summable (fun k : ℕ => (2 * r / (1 - r)) * r ^ k) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left _
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hdom
  · have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlt : Real.exp (-2 * Real.pi * ρ * ((k + 1 : ℕ) : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    have hden : 0 < 1 - Real.exp (-2 * Real.pi * ρ * ((k + 1 : ℕ) : ℝ)) := by linarith
    positivity
  · have hexp_eq : Real.exp (-2 * Real.pi * ρ * ((k + 1 : ℕ) : ℝ)) = r ^ (k + 1) := by
      dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp_eq]
    have hpow_le : r ^ (k + 1) ≤ r := by
      rw [pow_succ']
      exact mul_le_of_le_one_right hr0.le (pow_le_one₀ hr0.le hr1.le)
    have hk_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hden_ge : 1 - r ≤ ((k + 1 : ℕ) : ℝ) * (1 - r ^ (k + 1)) := by
      nlinarith [show 0 < 1 - r by linarith]
    calc 2 * r ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (1 - r ^ (k + 1)))
        ≤ 2 * r ^ (k + 1) / (1 - r) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hden_ge
      _ = (2 * r / (1 - r)) * r ^ k := by rw [pow_succ']; ring

/-- **Exact Dedekind Eta Logarithm Identity:** for every `ρ > 0`,
`-2 log η(iρ) = πρ / 6 + ∑'_{k : ℕ} 2 e^{-2πρ(k+1)} / ((k+1)(1 - e^{-2πρ(k+1)}))`. -/
theorem neg_two_mul_log_dedekindEtaRect {ρ : ℝ} (hρ : 0 < ρ) :
    -2 * Real.log (dedekindEtaRect ρ) =
      Real.pi * ρ / 6 +
        ∑' k : ℕ, 2 * Real.exp (-2 * Real.pi * ρ * ((k + 1 : ℕ) : ℝ)) /
          (((k + 1 : ℕ) : ℝ) * (1 - Real.exp (-2 * Real.pi * ρ * ((k + 1 : ℕ) : ℝ)))) := by
  set r : ℝ := Real.exp (-2 * Real.pi * ρ)
  have hpiρ : 0 < Real.pi * ρ := mul_pos Real.pi_pos hρ
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hfac_eq : ∀ m : ℕ, Real.exp (-2 * Real.pi * ρ * ((m + 1 : ℕ) : ℝ)) = r ^ (m + 1) := fun m => by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hmp : Multipliable (fun m : ℕ => 1 - r ^ (m + 1)) := by
    refine multipliable_one_add_of_summable (f := fun m : ℕ => -(r ^ (m + 1))) ?_
    refine ((summable_geometric_of_lt_one hr0.le hr1).mul_left r).congr fun m => ?_
    rw [norm_neg, Real.norm_of_nonneg (pow_nonneg hr0.le _), pow_succ']
  have hprod_pos : 0 < ∏' m : ℕ, (1 - r ^ (m + 1)) := by
    have hη := dedekindEtaRect_pos hρ
    unfold dedekindEtaRect at hη
    simp_rw [hfac_eq] at hη
    exact pos_of_mul_pos_right hη (Real.exp_pos _).le
  have hlog_prod : Real.log (∏' m : ℕ, (1 - r ^ (m + 1))) = ∑' m : ℕ, Real.log (1 - r ^ (m + 1)) := by
    have hlim : Tendsto (fun N : ℕ => Real.log (∏ m ∈ Finset.range N, (1 - r ^ (m + 1))))
        atTop (nhds (Real.log (∏' m : ℕ, (1 - r ^ (m + 1))))) :=
      (Real.continuousAt_log hprod_pos.ne').tendsto.comp hmp.hasProd.tendsto_prod_nat
    have hsum_eq : ∀ N : ℕ,
        Real.log (∏ m ∈ Finset.range N, (1 - r ^ (m + 1))) =
        ∑ m ∈ Finset.range N, Real.log (1 - r ^ (m + 1)) := fun N =>
      Real.log_prod fun m _ => by
        have hlt : r ^ (m + 1) < 1 := pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero m)
        linarith
    simp_rw [hsum_eq] at hlim
    have hsum_log : Summable (fun m : ℕ => Real.log (1 - r ^ (m + 1))) := by
      have hneg : Summable (fun m : ℕ => -Real.log (1 - r ^ (m + 1))) := by
        refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
          ((summable_geometric_of_lt_one hr0.le hr1).mul_left (r / (1 - r)))
        · have hlt : r ^ (m + 1) < 1 := pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero m)
          have hpos : 0 < 1 - r ^ (m + 1) := by linarith
          have hpow_pos : 0 < r ^ (m + 1) := pow_pos hr0 _
          linarith [Real.log_nonpos hpos.le (by linarith : 1 - r ^ (m + 1) ≤ 1)]
        · have hlt : r ^ (m + 1) < 1 := pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero m)
          have hpos : 0 < 1 - r ^ (m + 1) := by linarith
          have hinv : Real.log ((1 - r ^ (m + 1))⁻¹) ≤ (1 - r ^ (m + 1))⁻¹ - 1 :=
            Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
          rw [Real.log_inv] at hinv
          have hpow_le : r ^ (m + 1) ≤ r := by
            rw [pow_succ']; exact mul_le_of_le_one_right hr0.le (pow_le_one₀ hr0.le hr1.le)
          have hfrac : (1 - r ^ (m + 1))⁻¹ - 1 = r ^ (m + 1) / (1 - r ^ (m + 1)) := by
            field_simp [hpos.ne']; ring
          rw [hfrac] at hinv
          calc -Real.log (1 - r ^ (m + 1))
              ≤ r ^ (m + 1) / (1 - r ^ (m + 1)) := hinv
            _ ≤ r ^ (m + 1) / (1 - r) :=
                div_le_div_of_nonneg_left (pow_nonneg hr0.le _) (by linarith) (by linarith)
            _ = r / (1 - r) * r ^ m := by rw [pow_succ']; ring
      exact hneg.neg.congr fun m => neg_neg _
    exact tendsto_nhds_unique hlim hsum_log.hasSum.tendsto_sum_nat
  have hlog_eta : -2 * Real.log (dedekindEtaRect ρ) =
      Real.pi * ρ / 6 + 2 * ∑' m : ℕ, (-Real.log (1 - r ^ (m + 1))) := by
    unfold dedekindEtaRect
    simp_rw [hfac_eq]
    rw [Real.log_mul (Real.exp_pos _).ne' hprod_pos.ne', Real.log_exp, hlog_prod, tsum_neg]
    ring
  rw [hlog_eta]
  congr 1
  let g : ℕ × ℕ → ℝ := fun p => (r ^ ((p.1 + 1) * (p.2 + 1))) / ((p.2 + 1 : ℕ) : ℝ)
  have hg_nonneg : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p => by dsimp [g]; positivity
  have hg_sum : Summable g := by
    have hprod_geom : Summable (fun p : ℕ × ℕ => (r * r ^ p.1) * r ^ p.2) :=
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left r).mul_of_nonneg
        (summable_geometric_of_lt_one hr0.le hr1) (fun _ => by positivity) (fun _ => by positivity)
    refine Summable.of_nonneg_of_le hg_nonneg (fun p => ?_) hprod_geom
    dsimp [g]
    have hpow_ge : p.1 + p.2 + 1 ≤ (p.1 + 1) * (p.2 + 1) := by nlinarith
    have hpow_le : r ^ ((p.1 + 1) * (p.2 + 1)) ≤ r ^ (p.1 + p.2 + 1) :=
      pow_le_pow_of_le_one hr0.le hr1.le hpow_ge
    have hden_ge : (1 : ℝ) ≤ ((p.2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p.2)
    calc r ^ ((p.1 + 1) * (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℝ)
        ≤ r ^ ((p.1 + 1) * (p.2 + 1)) := div_le_self (pow_nonneg hr0.le _) hden_ge
      _ ≤ r ^ (p.1 + p.2 + 1) := hpow_le
      _ = (r * r ^ p.1) * r ^ p.2 := by rw [pow_succ, pow_add]; ring
  have hrow : ∀ m : ℕ, -Real.log (1 - r ^ (m + 1)) = ∑' k : ℕ, g (m, k) := fun m => by
    have habs : |r ^ (m + 1)| < 1 := by
      rw [abs_of_pos (pow_pos hr0 _)]
      exact pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero m)
    have hmerc := (Real.hasSum_pow_div_log_of_abs_lt_one habs).tsum_eq
    rw [← hmerc]
    refine tsum_congr fun k => ?_
    dsimp [g]; rw [← pow_mul, Nat.cast_add, Nat.cast_one]
  have hcol : ∀ k : ℕ, (∑' m : ℕ, g (m, k)) =
      r ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (1 - r ^ (k + 1))) := fun k => by
    have hrk0 : 0 < r ^ (k + 1) := pow_pos hr0 _
    have hrk1 : r ^ (k + 1) < 1 := pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero k)
    have hrew : (fun m : ℕ => g (m, k)) =
        fun m => (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (r ^ (k + 1)) ^ m := funext fun m => by
      dsimp [g]
      have hexp : (m + 1) * (k + 1) = (k + 1) + (k + 1) * m := by ring
      rw [hexp, pow_add, pow_mul]; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hrk0.le hrk1]
    field_simp [(by linarith : 1 - r ^ (k + 1) ≠ 0)]
  have hswap : (∑' m : ℕ, ∑' k : ℕ, g (m, k)) = ∑' k : ℕ, ∑' m : ℕ, g (m, k) := by
    have hg_swap : Summable (fun p : ℕ × ℕ => g (p.2, p.1)) :=
      hg_sum.comp_injective (Equiv.prodComm ℕ ℕ).injective
    calc (∑' m : ℕ, ∑' k : ℕ, g (m, k))
        = ∑' p : ℕ × ℕ, g p := (hg_sum.tsum_prod).symm
      _ = ∑' p : ℕ × ℕ, g (p.2, p.1) := ((Equiv.prodComm ℕ ℕ).tsum_eq g).symm
      _ = ∑' k : ℕ, ∑' m : ℕ, g (m, k) := hg_swap.tsum_prod
  simp_rw [hrow]
  rw [hswap]
  have hcol_eq : (∑' k : ℕ, ∑' m : ℕ, g (m, k)) =
      ∑' k : ℕ, r ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (1 - r ^ (k + 1))) :=
    tsum_congr hcol
  rw [hcol_eq, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [hfac_eq k]; ring

end

end SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate
