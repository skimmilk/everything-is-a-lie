/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.YangMills2DSUNCasimirAndWeyl
import EverythingIsALie.Bridge.YangMills2DSU2MigdalWitten
import Mathlib.Data.ZMod.Basic

/-!
# All-`N` Continuum 2D `SU(N)` and `PSU(N)` Yang–Mills Theory: Migdal–Witten Convergence, Exact Casimir Scaling, and `ℤ_N` Center / Discrete `θ`-Angles

Builds on `YangMills2DSUNCasimirAndWeyl` to establish the continuum Migdal–Witten partition
functions and `ℤ_N` 1-form center / discrete `θ`-angle structure of 2D `SU(N)` and `PSU(N)`
Yang–Mills theory for every `N ≥ 2`:

1. **Unconditional absolute convergence and strict positivity of `suNMigdalWittenZ N g A`:**
   for every `N ≥ 2`, genus `g : ℕ`, and continuum area `A > 0`, combining the universal Casimir
   bound `C₂(lam) ≥ (lam 0)² / 4`, the polynomial Weyl dimension bound, and shell box-counting.
2. **Exact `N = 2` and `N = 3` specializations:**
   exact agreement of `suNMigdalWittenZ 2 g A` with `YangMills2DSU2.heatKernelPartition g A`,
   and exact `SU(3)` Dynkin-label formulas `d_{(p, q)} = (p+1)(q+1)(p+q+2)/2` and
   `C₂(p, q) = (p² + pq + q² + 3p + 3q) / 3`.
3. **Exact continuum Casimir scaling:**
   `C₂(Λ^k) / C₂(fund) = k(N - k) / (N - 1)` and `C₂(adj) / C₂(fund) = 2 N² / (N² - 1) → 2`.
4. **Exact `ℤ_N` 1-form center symmetry, `N`-ality, and `PSU(N)` discrete `θ`-angle / `w₂` sectors:**
   exact discrete Fourier projection onto fixed `N`-ality `θ ∈ ℤ_N` and untwisted zero-`N`-ality
   `PSU(N)` projection at `θ = 0`, plus exact `N = 2` (`SO(3) = SU(2)/ℤ₂`) specializations.
-/

namespace EverythingIsALie.Bridge.YangMills2DSUN

open scoped BigOperators Real
open EverythingIsALie.Bridge.YangMills2DSU2

noncomputable section

/-! ### 1. Unconditional All-`N` Continuum Migdal–Witten Convergence and Positivity -/

/-- Single-representation continuum Migdal–Witten summand `d_lam^{2 - 2g} exp(-A C₂(lam))`. -/
def suNMigdalWittenTerm (N g : ℕ) (A : ℝ) (lam : Fin N → ℕ) : ℝ :=
  (suNWeylDimReal N lam) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * suNCasimir N lam)

lemma suNMigdalWittenTerm_nonneg {N : ℕ} (g : ℕ) (A : ℝ) {lam : Fin N → ℕ} (hanti : Antitone lam) :
    0 ≤ suNMigdalWittenTerm N g A lam :=
  mul_nonneg (zpow_nonneg (suNWeylDimReal_pos hanti).le _) (Real.exp_pos _).le

/-- All-`N` continuum 2D `SU(N)` Migdal–Witten partition function on a genus-`g` surface of area `A`. -/
def suNMigdalWittenZ (N g : ℕ) (A : ℝ) : ℝ :=
  ∑' lam : SUNDomPart N, suNMigdalWittenTerm N g A lam.val

private lemma summable_poly_mul_exp_neg_sq (K : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℕ => ((m : ℝ) + 1) ^ K * Real.exp (-c * (m : ℝ) ^ 2)) := by
  rw [← summable_nat_add_iff 1]
  let C : ℝ := 2 ^ K * (((K + 1).factorial : ℝ) / c ^ (K + 1))
  have hdom : Summable (fun n : ℕ => C * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hdom
  set m : ℕ := n + 1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  set x : ℝ := c * (m : ℝ) ^ 2
  have hx : 0 < x := by positivity
  have hexp_ge : x ^ (K + 1) / ((K + 1).factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx.le (K + 1)
  have hexp_le : Real.exp (-x) ≤ ((K + 1).factorial : ℝ) / x ^ (K + 1) := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hexp_ge (by positivity : (0 : ℝ) ≤ ((K + 1).factorial : ℝ))
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))] at hmul
    linarith
  have hpoly : ((m : ℝ) + 1) ^ K ≤ 2 ^ K * (m : ℝ) ^ K := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) K
  have hpow_le : (m : ℝ) ^ K / (m : ℝ) ^ (2 * (K + 1)) ≤ 1 / (m : ℝ) ^ 2 := by
    have heq : (m : ℝ) ^ (2 * (K + 1)) = (m : ℝ) ^ K * ((m : ℝ) ^ K * (m : ℝ) ^ 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hmk : (1 : ℝ) ≤ (m : ℝ) ^ K := one_le_pow₀ hm1
    have hmul := mul_le_mul_of_nonneg_right hmk (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ K * (m : ℝ) ^ 2)
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc ((m : ℝ) + 1) ^ K * Real.exp (-c * (m : ℝ) ^ 2)
      = ((m : ℝ) + 1) ^ K * Real.exp (-x) := by simp only [x, neg_mul]
    _ ≤ (2 ^ K * (m : ℝ) ^ K) * (((K + 1).factorial : ℝ) / x ^ (K + 1)) :=
        mul_le_mul hpoly hexp_le (Real.exp_pos _).le (by positivity)
    _ = C * ((m : ℝ) ^ K / (m : ℝ) ^ (2 * (K + 1))) := by
        simp only [C, x, mul_pow, ← pow_mul]; ring
    _ ≤ C * (1 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-- **Unconditional Absolute Summability of All-`N` Continuum Migdal–Witten Series:**
for every `N ≥ 2`, every genus `g : ℕ`, and every continuum area `A > 0`,
`lam ↦ (suNWeylDimReal N lam)^{2 - 2g} exp(-A C₂(lam))` is summable over `SUNDomPart N`. -/
theorem summable_suN_migdalWitten {N : ℕ} (hN : 2 ≤ N) (g : ℕ) {A : ℝ} (hA : 0 < A) :
    Summable (fun lam : SUNDomPart N => suNMigdalWittenTerm N g A lam.val) := by
  let e : (Σ m : ℕ, SUNDomPartShell N hN m) ≃ SUNDomPart N :=
    Equiv.sigmaFiberEquiv (fun lam : SUNDomPart N => lam.val ⟨0, by omega⟩)
  rw [← e.summable_iff]
  refine (summable_sigma_of_nonneg (fun p => suNMigdalWittenTerm_nonneg g A p.2.1.antitone)).mpr ?_
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  let K : ℕ := (N - 1) + 2 * (N * (N - 1) / 2)
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun p => suNMigdalWittenTerm_nonneg g A p.1.antitone)
    (fun m => ?_) (summable_poly_mul_exp_neg_sq K (show (0 : ℝ) < A / 4 by linarith))
  rw [tsum_fintype]
  have hterm : ∀ p : SUNDomPartShell N hN m,
      suNMigdalWittenTerm N g A p.1.val ≤
        ((m : ℝ) + 1) ^ (2 * (N * (N - 1) / 2)) * Real.exp (-(A / 4) * (m : ℝ) ^ 2) := fun p => by
    unfold suNMigdalWittenTerm
    have hd1 : 1 ≤ suNWeylDimReal N p.1.val := suNWeylDimReal_ge_one p.1.antitone
    have hz : (suNWeylDimReal N p.1.val) ^ (2 - 2 * (g : ℤ)) ≤ (suNWeylDimReal N p.1.val) ^ 2 := by
      simpa using zpow_le_zpow_right₀ hd1 (show (2 - 2 * (g : ℤ)) ≤ (2 : ℤ) by omega)
    have hd_poly : (suNWeylDimReal N p.1.val) ^ 2 ≤ ((m : ℝ) + 1) ^ (2 * (N * (N - 1) / 2)) := by
      have h1 := suNWeylDimReal_le_poly (by omega) p.1
      rw [p.2, add_comm] at h1
      calc (suNWeylDimReal N p.1.val) ^ 2
          ≤ (((m : ℝ) + 1) ^ (N * (N - 1) / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = ((m : ℝ) + 1) ^ (2 * (N * (N - 1) / 2)) := by rw [← pow_mul, mul_comm]
    have hexp : Real.exp (-A * suNCasimir N p.1.val) ≤ Real.exp (-(A / 4) * (m : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hc := suNCasimir_ge_quarter_sq hN p.1; rw [p.2] at hc; nlinarith
    exact mul_le_mul (le_trans hz hd_poly) hexp (Real.exp_pos _).le (by positivity)
  calc ∑ p : SUNDomPartShell N hN m, suNMigdalWittenTerm N g A p.1.val
      ≤ ∑ _p : SUNDomPartShell N hN m,
          ((m : ℝ) + 1) ^ (2 * (N * (N - 1) / 2)) * Real.exp (-(A / 4) * (m : ℝ) ^ 2) :=
        Finset.sum_le_sum fun p _ => hterm p
    _ = (Fintype.card (SUNDomPartShell N hN m) : ℝ) *
          (((m : ℝ) + 1) ^ (2 * (N * (N - 1) / 2)) * Real.exp (-(A / 4) * (m : ℝ) ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((m : ℝ) + 1) ^ (N - 1) *
          (((m : ℝ) + 1) ^ (2 * (N * (N - 1) / 2)) * Real.exp (-(A / 4) * (m : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_suNDomPartShell_le hN m
    _ = ((m : ℝ) + 1) ^ K * Real.exp (-(A / 4) * (m : ℝ) ^ 2) := by
        simp only [K, pow_add]; ring

/-- Strict positivity `0 < suNMigdalWittenZ N g A` (in fact `1 ≤ suNMigdalWittenZ N g A`)
for every `N ≥ 2`, `g : ℕ`, and `A > 0`. -/
theorem suNMigdalWittenZ_pos {N : ℕ} (hN : 2 ≤ N) (g : ℕ) {A : ℝ} (hA : 0 < A) :
    0 < suNMigdalWittenZ N g A := by
  have hsum := summable_suN_migdalWitten hN g hA
  have h0 : suNMigdalWittenTerm N g A (0 : SUNDomPart N).val = 1 := by
    simp [suNMigdalWittenTerm, suNWeylDimReal_zero, suNCasimir_zero]
  have hle : (1 : ℝ) ≤ suNMigdalWittenZ N g A := by
    rw [← h0]; exact hsum.le_tsum (0 : SUNDomPart N) fun lam _ => suNMigdalWittenTerm_nonneg g A lam.antitone
  linarith

/-! ### 2. Exact `N = 2` (`SU(2)`) and `N = 3` (`SU(3)`) Specializations -/

/-- Explicit bijection `ℕ ≃ SUNDomPart 2` sending `n ↦ ![n, 0]`. -/
def su2DomPartEquiv : ℕ ≃ SUNDomPart 2 where
  toFun n :=
    { val := ![n, 0]
      antitone a b hab := by fin_cases a <;> fin_cases b <;> simp_all
      last_zero _ := rfl }
  invFun lam := lam.val 0
  left_inv _ := rfl
  right_inv lam := by
    ext i; fin_cases i
    · rfl
    · exact (lam.last_zero (by omega)).symm

@[simp] lemma su2DomPartEquiv_val (n : ℕ) : (su2DomPartEquiv n).val = ![n, 0] := rfl

theorem suNCasimir_two (n : ℕ) : suNCasimir 2 ![n, 0] = su2Casimir n := by
  unfold suNCasimir su2Casimir; simp [Fin.sum_univ_two]; ring

theorem suNWeylDimReal_two (n : ℕ) : suNWeylDimReal 2 ![n, 0] = (n : ℝ) + 1 := by
  unfold suNWeylDimReal; simp [Fin.prod_univ_two]

theorem suNMigdalWittenZ_two_eq_heatKernelPartition (g : ℕ) {A : ℝ} (hA : 0 < A) :
    suNMigdalWittenZ 2 g A = heatKernelPartition g A := by
  unfold suNMigdalWittenZ
  rw [← su2DomPartEquiv.tsum_eq]
  have hcongr : (fun n : ℕ => suNMigdalWittenTerm 2 g A (su2DomPartEquiv n).val) =
      fun n : ℕ => ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * su2Casimir n) :=
    funext fun n => by simp [suNMigdalWittenTerm, suNWeylDimReal_two, suNCasimir_two]
  rw [hcongr, (hasSum_heatKernelPartition g hA).tsum_eq]

theorem suNCasimir_three (p q : ℕ) :
    suNCasimir 3 ![p + q, q, 0] =
      ((p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2 + 3 * (p : ℝ) + 3 * (q : ℝ)) / 3 := by
  unfold suNCasimir; simp [Fin.sum_univ_three]; ring

theorem suNWeylDimReal_three (p q : ℕ) :
    suNWeylDimReal 3 ![p + q, q, 0] =
      ((p : ℝ) + 1) * ((q : ℝ) + 1) * ((p : ℝ) + (q : ℝ) + 2) / 2 := by
  unfold suNWeylDimReal; simp [Fin.prod_univ_three]; ring

/-! ### 3. Exact Continuum Casimir Scaling -/

theorem suN_casimir_scaling_antisym {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) :
    suNCasimir N (antisymPart N k) / suNCasimir N (fundPart N) =
      (k : ℝ) * ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1) := by
  rw [suNCasimir_antisym (by omega) hk, suNCasimir_fund hN]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hNp1 : (N : ℝ) + 1 ≠ 0 := by linarith
  have hsq : (N : ℝ) ^ 2 - 1 = ((N : ℝ) - 1) * ((N : ℝ) + 1) := by ring
  rw [hsq]; field_simp [hN0, hNm1, hNp1]

theorem suN_casimir_scaling_adj {N : ℕ} (hN : 2 ≤ N) :
    suNCasimir N (adjPart N) / suNCasimir N (fundPart N) =
      2 * (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 - 1) := by
  rw [suNCasimir_adj hN, suNCasimir_fund hN]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsq : (N : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [hN0, hsq]

theorem tendsto_suN_casimir_scaling_adj :
    Filter.Tendsto (fun N : ℕ => suNCasimir N (adjPart N) / suNCasimir N (fundPart N))
      Filter.atTop (nhds 2) := by
  have hsq_atTop : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun N : ℕ => by
      have h : N ≤ N * N := Nat.le_mul_self N
      have hc : (N : ℝ) ≤ ((N * N : ℕ) : ℝ) := Nat.cast_le.mpr h
      simpa [sq] using hc) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hinv : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ) ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsq_atTop
  have h1 : Filter.Tendsto (fun N : ℕ => (2 : ℝ) / (1 - (1 : ℝ) / (N : ℝ) ^ 2)) Filter.atTop (nhds 2) := by
    have hdiv := Filter.Tendsto.div (tendsto_const_nhds (x := (2 : ℝ)))
      (tendsto_const_nhds.sub hinv) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, div_one] at hdiv
    exact hdiv.congr fun _ => rfl
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  rw [suN_casimir_scaling_adj hN]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsq : (N : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [hN0, hsq]

/-- Bundled exact continuum Casimir scaling theorem for all `N ≥ 2`. -/
theorem suN_casimir_scaling {N : ℕ} (hN : 2 ≤ N) :
    (∀ k ≤ N, suNCasimir N (antisymPart N k) / suNCasimir N (fundPart N) =
      (k : ℝ) * ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1)) ∧
    (suNCasimir N (adjPart N) / suNCasimir N (fundPart N) = 2 * (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 - 1)) :=
  ⟨fun _ hk => suN_casimir_scaling_antisym hN hk, suN_casimir_scaling_adj hN⟩

/-! ### 4. Exact `ℤ_N` 1-Form Center Symmetry, `N`-ality, and `PSU(N)` Discrete `θ`-Angle / `w₂` Sectors -/

/-- `N`-ality `(∑_i lam_i) mod N ∈ ZMod N` recording the action of the center `ℤ_N ⊂ SU(N)`. -/
def nAlity (N : ℕ) (lam : Fin N → ℕ) : ZMod N := ((∑ i : Fin N, lam i : ℕ) : ZMod N)

theorem nAlity_zero (N : ℕ) : nAlity N 0 = 0 := by simp [nAlity]

theorem nAlity_fund {N : ℕ} (hN : 1 ≤ N) : nAlity N (fundPart N) = 1 := by
  unfold nAlity
  let i₀ : Fin N := ⟨0, by omega⟩
  rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [fundPart, show i.1 ≠ 0 from fun h => hi (Fin.ext h)])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [fundPart, i₀]

theorem nAlity_adj {N : ℕ} (hN : 2 ≤ N) : nAlity N (adjPart N) = 0 := by
  unfold nAlity
  have hsum : ∑ i : Fin N, adjPart N i = N := by
    let i₀ : Fin N := ⟨0, by omega⟩
    let iL : Fin N := ⟨N - 1, by omega⟩
    have hne : i₀ ≠ iL := fun h => by have := congrArg Fin.val h; dsimp [i₀, iL] at this; omega
    have hpt : ∀ i : Fin N, adjPart N i + (if i = iL then 1 else 0) = 1 + (if i = i₀ then 1 else 0) := fun i => by
      unfold adjPart
      by_cases h0 : i = i₀
      · subst h0; simp [i₀, hne]
      · by_cases hL : i = iL
        · subst hL; have hL0 : N - 1 ≠ 0 := by omega
          simp [iL, hL0, hne.symm]
        · have hi0 : i.1 ≠ 0 := fun h => h0 (Fin.ext h)
          have hiL : i.1 < N - 1 := by have := i.isLt; have : i.1 ≠ N - 1 := fun h => hL (Fin.ext h); omega
          simp [h0, hL, hi0, hiL]
    have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun i _ => hpt i
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
    omega
  rw [hsum, ZMod.natCast_self]

theorem nAlity_antisym {N k : ℕ} (hk : k ≤ N) : nAlity N (antisymPart N k) = (k : ZMod N) := by
  unfold nAlity
  have hsum : ∑ i : Fin N, antisymPart N k i = k := by
    rw [show (∑ i : Fin N, antisymPart N k i) = (Finset.univ.filter (fun i : Fin N => i.1 < k)).card by
      rw [Finset.card_filter]; exact Finset.sum_congr rfl fun i _ => by simp [antisymPart],
      card_filter_val_lt_fin hk]
  rw [hsum]

/-- `w₂ ∈ ℤ_N` Stiefel–Whitney twist phase `exp(2π i w₂ · n(lam) / N)`. -/
def psuNTwistPhase (N : ℕ) (w₂ : ZMod N) (lam : Fin N → ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((w₂.val * (nAlity N lam).val : ℕ) : ℂ) / (N : ℂ))

/-- Fixed-`w₂ ∈ ℤ_N` continuum `PSU(N)` Migdal–Witten partition function on `Σ_g`. -/
def psuNMigdalWittenZ (N g : ℕ) (A : ℝ) (w₂ : ZMod N) : ℂ :=
  ∑' lam : SUNDomPart N,
    psuNTwistPhase N w₂ lam.val * (suNMigdalWittenTerm N g A lam.val : ℂ)

/-- Discrete `θ`-angle (`θ ∈ ℤ_N`) `PSU(N)` partition function obtained by summing over `w₂ ∈ ℤ_N`. -/
def psuNThetaPartitionZ (N g : ℕ) [NeZero N] (A : ℝ) (θ : ZMod N) : ℂ :=
  (1 / (N : ℂ)) * ∑ w₂ : ZMod N,
    Complex.exp (-2 * Real.pi * Complex.I * ((w₂.val * θ.val : ℕ) : ℂ) / (N : ℂ)) *
      psuNMigdalWittenZ N g A w₂

lemma norm_psuNTwistPhase (N : ℕ) (w₂ : ZMod N) (lam : Fin N → ℕ) :
    ‖psuNTwistPhase N w₂ lam‖ = 1 := by
  unfold psuNTwistPhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((w₂.val * (nAlity N lam).val : ℕ) : ℂ) / (N : ℂ) =
      (((2 * Real.pi * ((w₂.val * (nAlity N lam).val : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma summable_psuN_migdalWitten {N : ℕ} (hN : 2 ≤ N) (g : ℕ) {A : ℝ} (hA : 0 < A) (w₂ : ZMod N) :
    Summable (fun lam : SUNDomPart N =>
      psuNTwistPhase N w₂ lam.val * (suNMigdalWittenTerm N g A lam.val : ℂ)) := by
  refine Summable.of_norm_bounded (summable_suN_migdalWitten hN g hA) fun lam => ?_
  rw [norm_mul, norm_psuNTwistPhase, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (suNMigdalWittenTerm_nonneg g A lam.antitone)]

private lemma sum_zmod_exp_ortho {N : ℕ} [NeZero N] (hN : 2 ≤ N) (r : ZMod N) :
    ∑ w₂ : ZMod N, Complex.exp (2 * Real.pi * Complex.I * ((w₂.val * r.val : ℕ) : ℂ) / (N : ℂ)) =
      if r = 0 then (N : ℂ) else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) / (N : ℂ))
  have hpow : ∀ w₂ : ZMod N,
      Complex.exp (2 * Real.pi * Complex.I * ((w₂.val * r.val : ℕ) : ℂ) / (N : ℂ)) = ζ ^ w₂.val := fun w₂ => by
    simp only [ζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hreindex : (∑ w₂ : ZMod N, ζ ^ w₂.val) = ∑ k ∈ Finset.range N, ζ ^ k := by
    refine Finset.sum_bij (fun (w₂ : ZMod N) _ => w₂.val)
      (fun w₂ _ => Finset.mem_range.mpr (ZMod.val_lt w₂))
      (fun _ _ _ _ h => ZMod.val_injective N h)
      (fun k hk => ⟨(k : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
      (fun _ _ => rfl)
  simp_rw [hpow]; rw [hreindex]
  by_cases hr : r = 0
  · subst hr; simp [ζ]
  · rw [if_neg hr]
    have hr_pos : 0 < r.val := Nat.pos_of_ne_zero fun h => hr ((ZMod.val_eq_zero r).mp h)
    have hr_lt : r.val < N := ZMod.val_lt r
    have hζN : ζ ^ N = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (r.val : ℂ) / (N : ℂ)) =
          (r.val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hN0]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have heq : ((r.val : ℂ) / (N : ℂ)) = (m : ℂ) := by
        apply mul_right_cancel₀ h2pi
        calc ((r.val : ℂ) / (N : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)
            = 2 * (Real.pi : ℂ) * Complex.I * (r.val : ℂ) / (N : ℂ) := by ring
          _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
      have hmulC : (r.val : ℂ) = (m : ℂ) * (N : ℂ) := by
        have := congrArg (· * (N : ℂ)) heq
        rwa [div_mul_cancel₀ _ hN0] at this
      have hmulZ : (r.val : ℤ) = m * (N : ℤ) := by exact_mod_cast hmulC
      have hltZ : (0 : ℤ) < (r.val : ℤ) ∧ (r.val : ℤ) < (N : ℤ) := by omega
      have hm_pos : 0 < m := by nlinarith
      nlinarith
    have hgeom := geom_sum_mul ζ N
    rw [hζN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ1)

/-- **Exact Discrete `θ`-Angle Fourier Projection (`PSU(N)`):**
for every `N ≥ 2`, `g : ℕ`, `A > 0`, and discrete `θ`-angle `θ ∈ ℤ_N`,
summing the `w₂`-twisted partition functions against `exp(-2π i w₂ θ / N)` projects strictly onto
representations of `N`-ality `θ`. -/
theorem psuN_theta_proj_eq_nAlity {N : ℕ} [NeZero N] (hN : 2 ≤ N) (g : ℕ) {A : ℝ} (hA : 0 < A) (θ : ZMod N) :
    psuNThetaPartitionZ N g A θ =
      ∑' lam : SUNDomPart N,
        if nAlity N lam.val = θ then (suNMigdalWittenTerm N g A lam.val : ℂ) else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold psuNThetaPartitionZ psuNMigdalWittenZ
  have hmul_in : ∀ w₂ : ZMod N,
      Complex.exp (-2 * Real.pi * Complex.I * ((w₂.val * θ.val : ℕ) : ℂ) / (N : ℂ)) *
        (∑' lam : SUNDomPart N, psuNTwistPhase N w₂ lam.val * (suNMigdalWittenTerm N g A lam.val : ℂ)) =
      ∑' lam : SUNDomPart N,
        Complex.exp (-2 * Real.pi * Complex.I * ((w₂.val * θ.val : ℕ) : ℂ) / (N : ℂ)) *
          psuNTwistPhase N w₂ lam.val * (suNMigdalWittenTerm N g A lam.val : ℂ) := fun w₂ => by
    rw [← tsum_mul_left]; congr 1; ext lam; ring
  simp_rw [hmul_in]
  have hsum_each : ∀ w₂ ∈ (Finset.univ : Finset (ZMod N)),
      Summable (fun lam : SUNDomPart N =>
        Complex.exp (-2 * Real.pi * Complex.I * ((w₂.val * θ.val : ℕ) : ℂ) / (N : ℂ)) *
          psuNTwistPhase N w₂ lam.val * (suNMigdalWittenTerm N g A lam.val : ℂ)) := fun w₂ _ =>
    ((summable_psuN_migdalWitten hN g hA w₂).mul_left _).congr fun _ => by ring
  rw [← Summable.tsum_finsetSum hsum_each, ← tsum_mul_left]
  refine tsum_congr fun lam => ?_
  have hphase_eq : ∀ w₂ : ZMod N,
      Complex.exp (-2 * Real.pi * Complex.I * ((w₂.val * θ.val : ℕ) : ℂ) / (N : ℂ)) *
        psuNTwistPhase N w₂ lam.val =
      Complex.exp (2 * Real.pi * Complex.I * ((w₂.val * (nAlity N lam.val - θ).val : ℕ) : ℂ) / (N : ℂ)) := fun w₂ => by
    unfold psuNTwistPhase; rw [← Complex.exp_add]
    have hmod : ((w₂.val * (nAlity N lam.val - θ).val : ℕ) : ℤ) ≡
        (w₂.val : ℤ) * ((nAlity N lam.val).val - (θ.val : ℤ)) [ZMOD (N : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; push_cast; simp
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have hdiff : -2 * (Real.pi : ℂ) * Complex.I * ((w₂.val * θ.val : ℕ) : ℂ) / (N : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((w₂.val * (nAlity N lam.val).val : ℕ) : ℂ) / (N : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((w₂.val * (nAlity N lam.val - θ).val : ℕ) : ℂ) / (N : ℂ) -
        (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have hqC : ((w₂.val * (nAlity N lam.val - θ).val : ℕ) : ℂ) -
          (w₂.val : ℂ) * (((nAlity N lam.val).val : ℂ) - (θ.val : ℂ)) = (N : ℂ) * (q : ℂ) := by
        exact_mod_cast hq
      have hrew : ((w₂.val * (nAlity N lam.val - θ).val : ℕ) : ℂ) =
          (w₂.val : ℂ) * (((nAlity N lam.val).val : ℂ) - (θ.val : ℂ)) + (N : ℂ) * (q : ℂ) := by
        linear_combination hqC
      rw [hrew]; push_cast; field_simp [hN0]; ring
    rw [hdiff, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  simp_rw [← Finset.sum_mul, hphase_eq, sum_zmod_exp_ortho hN (nAlity N lam.val - θ), sub_eq_zero]
  split_ifs <;> simp [hN0]

/-- **Exact Untwisted `PSU(N) = SU(N)/ℤ_N` Discrete Fourier Projection:**
`(1 / N) ∑_{w₂ ∈ ℤ_N} Z_{PSU(N)}(Σ_g, A; w₂)` sums strictly over zero-`N`-ality representations. -/
theorem psuN_untwisted_avg_eq_zero_nAlity {N : ℕ} [NeZero N] (hN : 2 ≤ N) (g : ℕ) {A : ℝ} (hA : 0 < A) :
    (1 / (N : ℂ)) * ∑ w₂ : ZMod N, psuNMigdalWittenZ N g A w₂ =
      ∑' lam : SUNDomPart N,
        if nAlity N lam.val = 0 then (suNMigdalWittenTerm N g A lam.val : ℂ) else 0 := by
  have h := psuN_theta_proj_eq_nAlity hN g hA (0 : ZMod N)
  simpa [psuNThetaPartitionZ] using h

/-! #### Exact `N = 2` (`SO(3) = SU(2)/ℤ₂`) Specializations -/

theorem psuNMigdalWittenZ_two_zero (g : ℕ) {A : ℝ} (hA : 0 < A) :
    psuNMigdalWittenZ 2 g A 0 = (heatKernelPartition g A : ℂ) := by
  unfold psuNMigdalWittenZ psuNTwistPhase
  simp only [ZMod.val_zero, zero_mul, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul]
  rw [← Complex.ofReal_tsum]
  exact congrArg ((↑) : ℝ → ℂ) (suNMigdalWittenZ_two_eq_heatKernelPartition g hA)

theorem psuNMigdalWittenZ_two_one (g : ℕ) (A : ℝ) :
    psuNMigdalWittenZ 2 g A 1 =
      ∑' n : ℕ, (-1 : ℂ) ^ n *
        ((((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * su2Casimir n) : ℝ) : ℂ) := by
  unfold psuNMigdalWittenZ
  rw [← su2DomPartEquiv.tsum_eq]
  refine tsum_congr fun n => ?_
  have hterm : suNMigdalWittenTerm 2 g A (su2DomPartEquiv n).val =
      ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * su2Casimir n) := by
    simp [suNMigdalWittenTerm, suNWeylDimReal_two, suNCasimir_two]
  rw [hterm]; congr 1
  unfold psuNTwistPhase nAlity
  have hsum : (∑ i : Fin 2, (su2DomPartEquiv n).val i) = n := by simp [Fin.sum_univ_two]
  rw [hsum, ZMod.val_one, one_mul, ZMod.val_natCast]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (k + k) % 2 = 0 := by omega
    rw [hmod]; simp [show (-1 : ℂ) ^ (k + k) = 1 by rw [← two_mul, pow_mul]; norm_num]
  · have hmod : (2 * k + 1) % 2 = 1 := by omega
    rw [hmod, Nat.cast_one, mul_one, Nat.cast_ofNat,
      show 2 * (Real.pi : ℂ) * Complex.I / (2 : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
    simp [pow_add, pow_mul]

/-- Untwisted `SO(3) = SU(2)/ℤ₂` (`θ = 0`) partition function sums strictly over integer spins
(odd dimensions `2k + 1` and Casimir `k(k + 1) = su2Casimir (2k)`). -/
theorem psuN_two_untwisted_eq_integer_spins (g : ℕ) {A : ℝ} (hA : 0 < A) :
    (1 / (2 : ℂ)) * ∑ w₂ : ZMod 2, psuNMigdalWittenZ 2 g A w₂ =
      ∑' k : ℕ,
        (((((2 * k : ℕ) : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * su2Casimir (2 * k)) : ℝ) : ℂ) := by
  have havg := psuN_untwisted_avg_eq_zero_nAlity (le_refl 2) g hA
  rw [Nat.cast_ofNat] at havg
  rw [havg, ← su2DomPartEquiv.tsum_eq]
  have hite : (fun n : ℕ =>
      if nAlity 2 (su2DomPartEquiv n).val = 0 then (suNMigdalWittenTerm 2 g A (su2DomPartEquiv n).val : ℂ) else 0) =
      fun n : ℕ => if Even n then (suNMigdalWittenTerm 2 g A (su2DomPartEquiv n).val : ℂ) else 0 := by
    ext n
    have hna : nAlity 2 (su2DomPartEquiv n).val = (n : ZMod 2) := by simp [nAlity, Fin.sum_univ_two]
    simp only [hna, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  rw [hite]
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp only at h; omega
  have heq : (∑' k : ℕ, if Even (2 * k) then (suNMigdalWittenTerm 2 g A (su2DomPartEquiv (2 * k)).val : ℂ) else 0) =
      ∑' n : ℕ, if Even n then (suNMigdalWittenTerm 2 g A (su2DomPartEquiv n).val : ℂ) else 0 :=
    hinj.tsum_eq (f := fun n : ℕ => if Even n then (suNMigdalWittenTerm 2 g A (su2DomPartEquiv n).val : ℂ) else 0) fun n hn => by
      by_contra hnot; exact Function.mem_support.mp hn (if_neg fun ⟨k, hk⟩ => hnot ⟨k, by dsimp; omega⟩)
  rw [← heq]
  exact tsum_congr fun k => by simp [suNMigdalWittenTerm, suNWeylDimReal_two, suNCasimir_two]

/-! ### 5. Master Summary Theorem -/

/-- Master summary of all-`N` (`N ≥ 2`) continuum 2D `SU(N)` and `PSU(N)` Yang–Mills theory:
universal Casimir bound, strict mass-gap minimum, polynomial Weyl bound, unconditional
Migdal–Witten convergence and positivity, exact continuum Casimir scaling, and exact `ℤ_N`
discrete Fourier projection for `PSU(N)` `θ`-angles and `w₂` sectors. -/
theorem yang_mills_2d_suN_continuum_migdal_witten_master {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    (∀ lam : SUNDomPart N, (1 / 4 : ℝ) * (lam.val ⟨0, by omega⟩ : ℝ) ^ 2 ≤ suNCasimir N lam.val) ∧
    (∀ lam : SUNDomPart N, lam ≠ 0 →
      suNCasimir N (fundPart N) ≤ suNCasimir N lam.val ∧
      suNCasimir N (fundPart N) = ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) ∧
    (∀ lam : SUNDomPart N,
      1 ≤ suNWeylDimReal N lam.val ∧
      suNWeylDimReal N lam.val ≤ (1 + (lam.val ⟨0, by omega⟩ : ℝ)) ^ (N * (N - 1) / 2)) ∧
    (∀ (g : ℕ) (A : ℝ), 0 < A →
      Summable (fun lam : SUNDomPart N => suNMigdalWittenTerm N g A lam.val) ∧
      0 < suNMigdalWittenZ N g A) ∧
    ((∀ k ≤ N, suNCasimir N (antisymPart N k) / suNCasimir N (fundPart N) =
        (k : ℝ) * ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1)) ∧
      suNCasimir N (adjPart N) / suNCasimir N (fundPart N) = 2 * (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 - 1)) ∧
    (∀ (g : ℕ) (A : ℝ), 0 < A →
      (1 / (N : ℂ)) * ∑ w₂ : ZMod N, psuNMigdalWittenZ N g A w₂ =
        ∑' lam : SUNDomPart N,
          if nAlity N lam.val = 0 then (suNMigdalWittenTerm N g A lam.val : ℂ) else 0) :=
  ⟨fun lam => suNCasimir_ge_quarter_sq hN lam,
   fun _ hne => ⟨suNCasimir_ge_fund_of_ne_zero hN hne, suNCasimir_fund hN⟩,
   fun lam => ⟨suNWeylDimReal_ge_one lam.antitone, suNWeylDimReal_le_poly (by omega) lam⟩,
   fun g _ hA => ⟨summable_suN_migdalWitten hN g hA, suNMigdalWittenZ_pos hN g hA⟩,
   suN_casimir_scaling hN,
   fun g _ hA => psuN_untwisted_avg_eq_zero_nAlity hN g hA⟩

end
end EverythingIsALie.Bridge.YangMills2DSUN
