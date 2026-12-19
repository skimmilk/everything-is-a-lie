/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.YangMills2DSUNCasimirAndWeyl
import EverythingIsALie.Bridge.YangMills2DFrobeniusDim
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Young Diagrams, Exact `U(N)` / `SU(N)` Casimir `1 / N` Decomposition, and Gross–Taylor `Ω`-Factors

Builds on `YangMills2DFrobeniusDim` and `YangMills2DSUNCasimirAndWeyl` to establish:

1. **Young diagrams `YoungPart n`:**
   `n`-box partitions `lam : Fin n → ℕ` with `Antitone lam` and `∑ i, lam i = n`, finiteness,
   and canonical embeddings `toFinN` (and `toSUNDomPart` for `n < N`).
2. **Exact box-content sum `kappaYoung` and `U(N)` / `SU(N)` Casimir `1 / N` decomposition:**
   `kappaYoung lam = ∑_{(i, j) ∈ lam} (j - i)`, `uNCasimir N lam = n * N / 2 + kappaYoung lam`,
   `suNCasimir N lam = n * N / 2 + kappaYoung lam - n² / (2 N)`, and `'t Hooft`-scaled forms.
3. **Exact Weyl–hook–content factorization and Gross–Taylor `Ω`-factor asymptotics:**
   `suNWeylDimReal N lam = (symRepDim lam / n!) * contentProd N lam = (symRepDim lam / n!) * N^n * omegaFactor N lam`,
   `HasDerivAt (omegaPoly lam) (kappaYoung lam) 0`, `omegaFactor N (padPart N lam) → 1`, and
   `N * (omegaFactor N (padPart N lam) - 1) → kappaYoung lam` as `N → ∞`.
-/

namespace EverythingIsALie.Bridge.YangMills2DGrossTaylor

open scoped BigOperators
open Filter Topology EverythingIsALie.Bridge.YangMills2DSUN

noncomputable section

/-! ### 1. Young Diagrams and Box-Content Sum `κ_R` -/

/-- A Young diagram (integer partition) of `n` boxes encoded as an antitone tuple `Fin n → ℕ`. -/
@[ext]
structure YoungPart (n : ℕ) where
  val : Fin n → ℕ
  antitone : Antitone val
  sum_eq : ∑ i : Fin n, val i = n

instance (n : ℕ) : DecidableEq (YoungPart n) := fun a b =>
  decidable_of_iff (a.val = b.val) YoungPart.ext_iff.symm

private def youngPartToBox (n : ℕ) (R : YoungPart n) : Fin n → Fin (n + 1) := fun i =>
  ⟨R.val i, Nat.lt_succ_of_le
    (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) R.sum_eq.le)⟩

private lemma youngPartToBox_injective (n : ℕ) : Function.Injective (youngPartToBox n) :=
  fun _ _ h => YoungPart.ext (funext fun i => congrArg Fin.val (congrFun h i))

instance (n : ℕ) : Fintype (YoungPart n) :=
  Fintype.ofInjective (youngPartToBox n) (youngPartToBox_injective n)

/-- Canonical embedding of an `n`-box Young diagram into `Fin N → ℕ`. -/
def YoungPart.toFinN {n : ℕ} (N : ℕ) (R : YoungPart n) : Fin N → ℕ := padPart N R.val

lemma YoungPart.toFinN_antitone {n : ℕ} (N : ℕ) (R : YoungPart n) :
    Antitone (R.toFinN N) := padPart_antitone R.antitone

lemma YoungPart.sum_toFinN {n N : ℕ} (h : n ≤ N) (R : YoungPart n) :
    ∑ i : Fin N, R.toFinN N i = n := by rw [YoungPart.toFinN, sum_padPart h, R.sum_eq]

/-- When `n < N`, every `n`-box Young diagram embeds into `SUNDomPart N` with vanishing last row. -/
def YoungPart.toSUNDomPart {n N : ℕ} (h : n < N) (R : YoungPart n) : SUNDomPart N where
  val := R.toFinN N
  antitone := R.toFinN_antitone N
  last_zero _ := by unfold YoungPart.toFinN padPart; simp [show ¬(N - 1 < n) by omega]

/-- Twice the box-content sum `2 κ_R = ∑_i lam_i (lam_i + 1 - 2 (i + 1))`. -/
def twoContentSum {N : ℕ} (lam : Fin N → ℕ) : ℤ :=
  ∑ i : Fin N, (lam i : ℤ) * ((lam i : ℤ) + 1 - 2 * ((i.1 : ℤ) + 1))

lemma two_dvd_twoContentSum {N : ℕ} (lam : Fin N → ℕ) : (2 : ℤ) ∣ twoContentSum lam := by
  refine Finset.dvd_sum fun i _ => ?_
  rw [show (lam i : ℤ) * ((lam i : ℤ) + 1 - 2 * ((i.1 : ℤ) + 1)) =
      (lam i : ℤ) * ((lam i : ℤ) + 1) - 2 * ((lam i : ℤ) * ((i.1 : ℤ) + 1)) by ring]
  refine dvd_sub ?_ (dvd_mul_right 2 _)
  rcases Nat.even_or_odd (lam i) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨(k : ℤ) * ((lam i : ℤ) + 1), by push_cast [hk]; ring⟩
  · exact ⟨(lam i : ℤ) * ((k : ℤ) + 1), by push_cast [hk]; ring⟩

/-- Exact Young-diagram content sum `κ_R = ∑_{(i, j) ∈ R} (j - i)`. -/
def kappaYoung {N : ℕ} (lam : Fin N → ℕ) : ℤ := twoContentSum lam / 2

lemma two_mul_kappaYoung {N : ℕ} (lam : Fin N → ℕ) : 2 * kappaYoung lam = twoContentSum lam :=
  Int.mul_ediv_cancel' (two_dvd_twoContentSum lam)

private lemma two_mul_sum_range_sub (k i : ℕ) :
    2 * ∑ j ∈ Finset.range k, ((j : ℤ) - (i : ℤ)) =
      (k : ℤ) * ((k : ℤ) + 1 - 2 * ((i : ℤ) + 1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]; ring

/-- Exact box-content identity `κ_R = ∑_i ∑_{j < lam_i} (j - i)`. -/
theorem kappaYoung_eq_box_sum {N : ℕ} (lam : Fin N → ℕ) :
    kappaYoung lam = ∑ i : Fin N, ∑ j ∈ Finset.range (lam i), ((j : ℤ) - (i.1 : ℤ)) := by
  have h2 : 2 * kappaYoung lam =
      2 * ∑ i : Fin N, ∑ j ∈ Finset.range (lam i), ((j : ℤ) - (i.1 : ℤ)) := by
    rw [two_mul_kappaYoung, twoContentSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (two_mul_sum_range_sub (lam i) i.1).symm
  omega

lemma kappaYoung_padPart {n N : ℕ} (h : n ≤ N) (lam : Fin n → ℕ) :
    kappaYoung (padPart N lam) = kappaYoung lam := by
  unfold kappaYoung twoContentSum; congr 1
  exact sum_padPart_of_zero h lam (fun i x => (x : ℤ) * ((x : ℤ) + 1 - 2 * ((i : ℤ) + 1))) (fun _ => by simp)

/-! ### 2. Exact `U(N)` / `SU(N)` Quadratic Casimir Gross–Taylor Decomposition -/

/-- Exact `U(N)` quadratic Casimir eigenvalue `C₂^{U(N)}(lam)`. -/
def uNCasimir (N : ℕ) (lam : Fin N → ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, (lam i : ℝ) * ((lam i : ℝ) + (N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1))

/-- **Exact Gross–Taylor `U(N)` Casimir decomposition:**
`C₂^{U(N)}(lam) = n * N / 2 + κ(lam)`. -/
theorem uNCasimir_eq_gross_taylor (N : ℕ) (lam : Fin N → ℕ) :
    uNCasimir N lam =
      ((∑ i : Fin N, lam i : ℕ) : ℝ) * (N : ℝ) / 2 + (kappaYoung lam : ℝ) := by
  have hkappa : (twoContentSum lam : ℝ) = 2 * (kappaYoung lam : ℝ) := by
    exact_mod_cast (two_mul_kappaYoung lam).symm
  have hsum : ∑ i : Fin N, (lam i : ℝ) * ((lam i : ℝ) + (N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) =
      ((∑ i : Fin N, lam i : ℕ) : ℝ) * (N : ℝ) + (twoContentSum lam : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_mul, twoContentSum, Int.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  unfold uNCasimir; rw [hsum, hkappa]; ring

lemma suNCasimir_eq_uNCasimir_sub (N : ℕ) (lam : Fin N → ℕ) :
    suNCasimir N lam = uNCasimir N lam - ((∑ i : Fin N, lam i : ℕ) : ℝ) ^ 2 / (2 * (N : ℝ)) := by
  unfold suNCasimir uNCasimir; rw [Nat.cast_sum]; ring

/-- **Exact Gross–Taylor `SU(N)` Casimir decomposition:**
`C₂^{SU(N)}(lam) = n * N / 2 + κ(lam) - n² / (2 N)`. -/
theorem suNCasimir_eq_gross_taylor (N : ℕ) (lam : Fin N → ℕ) :
    suNCasimir N lam =
      ((∑ i : Fin N, lam i : ℕ) : ℝ) * (N : ℝ) / 2 + (kappaYoung lam : ℝ) -
        ((∑ i : Fin N, lam i : ℕ) : ℝ) ^ 2 / (2 * (N : ℝ)) := by
  rw [suNCasimir_eq_uNCasimir_sub, uNCasimir_eq_gross_taylor]

/-- `'t Hooft`-scaled `U(N)` Casimir: Nambu–Goto area `(t / 2) n` plus branch-point `(t / N) κ_R`. -/
theorem thooft_uNCasimir_eq {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (lam : Fin N → ℕ) :
    (t / (N : ℝ)) * uNCasimir N lam =
      (t / 2) * ((∑ i : Fin N, lam i : ℕ) : ℝ) + (t / (N : ℝ)) * (kappaYoung lam : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [uNCasimir_eq_gross_taylor]; field_simp [hN0]

/-- `'t Hooft`-scaled `SU(N)` Casimir: Nambu–Goto area plus branch points minus `U(1)` tubes. -/
theorem thooft_suNCasimir_eq {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (lam : Fin N → ℕ) :
    (t / (N : ℝ)) * suNCasimir N lam =
      (t / 2) * ((∑ i : Fin N, lam i : ℕ) : ℝ) + (t / (N : ℝ)) * (kappaYoung lam : ℝ) -
        (t / (2 * (N : ℝ) ^ 2)) * ((∑ i : Fin N, lam i : ℕ) : ℝ) ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [suNCasimir_eq_gross_taylor]; field_simp [hN0]

/-! ### 3. Exact Weyl–Hook–Content Factorization and Gross–Taylor `Ω`-Factor Asymptotics -/

/-- Exact content product polynomial `∏_{(i, j) ∈ lam} (N + j - i)`. -/
def contentProd (N : ℕ) (lam : Fin N → ℕ) : ℝ :=
  ∏ i : Fin N, ∏ j ∈ Finset.range (lam i), ((N : ℝ) + (j : ℝ) - (i.1 : ℝ))

/-- Exact Gross–Taylor `Ω`-factor `Ω_lam(1 / N) = ∏_{(i, j) ∈ lam} (1 + (j - i) / N)`. -/
def omegaFactor (N : ℕ) (lam : Fin N → ℕ) : ℝ :=
  ∏ i : Fin N, ∏ j ∈ Finset.range (lam i), (1 + ((j : ℝ) - (i.1 : ℝ)) / (N : ℝ))

/-- Continuous polynomial `Ω_lam(x) = ∏_{(i, j) ∈ lam} (1 + (j - i) x)`. -/
def omegaPoly {n : ℕ} (lam : Fin n → ℕ) (x : ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.range (lam i), (1 + ((j : ℝ) - (i.1 : ℝ)) * x)

private lemma prod_range_add_one_div_fact (a k : ℕ) :
    ∏ j ∈ Finset.range k, ((a : ℝ) + (j : ℝ) + 1) =
      (((a + k).factorial : ℕ) : ℝ) / (a.factorial : ℝ) := by
  induction k with
  | zero => simp [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a) : (a.factorial : ℝ) ≠ 0)]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.add_succ, Nat.factorial_succ]
    have ha : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    push_cast; field_simp [ha]

lemma contentProd_eq_fact_ratio (N : ℕ) (lam : Fin N → ℕ) :
    contentProd N lam =
      (shiftedFactProd N lam : ℝ) / ((∏ i : Fin N, (N - 1 - i.1).factorial : ℕ) : ℝ) := by
  unfold contentProd shiftedFactProd
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hcast : ∀ j : ℕ, (N : ℝ) + (j : ℝ) - (i.1 : ℝ) = ((N - 1 - i.1 : ℕ) : ℝ) + (j : ℝ) + 1 := fun j => by
    have hsub : N - 1 - i.1 = N - (i.1 + 1) := by have := i.isLt; omega
    rw [hsub, Nat.cast_sub i.isLt, Nat.cast_succ]; ring
  simp_rw [hcast, prod_range_add_one_div_fact]; congr 1; unfold shiftedRow; rw [Nat.add_comm]

lemma contentProd_eq_pow_mul_omegaFactor {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℕ) :
    contentProd N lam = (N : ℝ) ^ (∑ i : Fin N, lam i) * omegaFactor N lam := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold contentProd omegaFactor
  have hpt : ∀ i : Fin N,
      (∏ j ∈ Finset.range (lam i), ((N : ℝ) + (j : ℝ) - (i.1 : ℝ))) =
        (N : ℝ) ^ (lam i) * ∏ j ∈ Finset.range (lam i), (1 + ((j : ℝ) - (i.1 : ℝ)) / (N : ℝ)) := fun i => by
    have hpow : (N : ℝ) ^ (lam i) = ∏ _j ∈ Finset.range (lam i), (N : ℝ) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by field_simp [hN0]; ring
  simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- **Exact Weyl–Hook–Content Factorization:**
`suNWeylDimReal N lam = (symRepDim lam / n!) * contentProd N lam`. -/
theorem suNWeylDimReal_eq_contentProd_mul_symRepDim {N : ℕ} {lam : Fin N → ℕ}
    (hanti : Antitone lam) :
    suNWeylDimReal N lam =
      (symRepDim lam : ℝ) / ((∑ i : Fin N, lam i).factorial : ℝ) * contentProd N lam := by
  have hweyl : suNWeylDimReal N lam =
      (vandermondeNat N lam : ℝ) / ((∏ i : Fin N, (N - 1 - i.1).factorial : ℕ) : ℝ) := by
    unfold suNWeylDimReal; rw [← prod_lt_sub_eq_fact N]; unfold vandermondeNat
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with h
    · have hlt := shiftedRow_strictAnti hanti h
      have hij : i.1 < j.1 := h; have hjN : j.1 < N := j.isLt
      have hsub1 : ((shiftedRow N lam i - shiftedRow N lam j : ℕ) : ℝ) =
          ((lam i : ℝ) - (lam j : ℝ)) + ((j.1 : ℝ) - (i.1 : ℝ)) := by
        rw [Nat.cast_sub hlt.le]; unfold shiftedRow
        rw [Nat.cast_add, Nat.cast_add,
          Nat.cast_sub (by omega : i.1 ≤ N - 1), Nat.cast_sub (by omega : j.1 ≤ N - 1),
          Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
      rw [hsub1, Nat.cast_sub hij.le]
    · simp
  have hdim : (symRepDim lam : ℝ) =
      (((∑ i : Fin N, lam i).factorial : ℕ) : ℝ) * (vandermondeNat N lam : ℝ) /
        (shiftedFactProd N lam : ℝ) := by
    have hr := congrArg (Rat.cast (K := ℝ)) (symRepDim_cast_eq_rat hanti)
    simpa [symRepDimRat, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] using hr
  have hnfac : (((∑ i : Fin N, lam i).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsfac : (shiftedFactProd N lam : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
  have hbfac : ((∏ i : Fin N, (N - 1 - i.1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
  rw [hweyl, contentProd_eq_fact_ratio, hdim]; field_simp [hnfac, hsfac, hbfac]

/-- **Exact Gross–Taylor `Ω`-Factorization of the Weyl Dimension:**
`suNWeylDimReal N lam = (symRepDim lam / n!) * N^n * omegaFactor N lam`. -/
theorem suNWeylDimReal_eq_gross_taylor_omega {N : ℕ} (hN : 1 ≤ N) {lam : Fin N → ℕ}
    (hanti : Antitone lam) :
    suNWeylDimReal N lam =
      (symRepDim lam : ℝ) / ((∑ i : Fin N, lam i).factorial : ℝ) *
        (N : ℝ) ^ (∑ i : Fin N, lam i) * omegaFactor N lam := by
  rw [suNWeylDimReal_eq_contentProd_mul_symRepDim hanti,
    contentProd_eq_pow_mul_omegaFactor hN, mul_assoc]

lemma omegaFactor_padPart_eq_omegaPoly {n N : ℕ} (h : n ≤ N) (lam : Fin n → ℕ) :
    omegaFactor N (padPart N lam) = omegaPoly lam (1 / (N : ℝ)) := by
  unfold omegaFactor omegaPoly
  rw [prod_padPart_of_one h lam
    (fun i k => ∏ j ∈ Finset.range k, (1 + ((j : ℝ) - (i : ℝ)) / (N : ℝ))) (fun _ => by simp)]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring

lemma omegaPoly_zero {n : ℕ} (lam : Fin n → ℕ) : omegaPoly lam 0 = 1 := by simp [omegaPoly]

private lemma hasDerivAt_prod_one_add_mul {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ) :
    HasDerivAt (fun x : ℝ => ∏ a ∈ s, (1 + c a * x)) (∑ a ∈ s, c a) 0 := by
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | @insert a s ha ih =>
    have h1 : HasDerivAt (fun x : ℝ => 1 + c a * x) (c a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (c a)).const_add 1
    have hmul := h1.mul ih
    have hval : (∏ b ∈ s, (1 + c b * (0 : ℝ))) = 1 := by simp
    have hval1 : 1 + c a * (0 : ℝ) = 1 := by ring
    have hfn : (fun x : ℝ => ∏ b ∈ insert a s, (1 + c b * x)) =
        (fun x : ℝ => 1 + c a * x) * (fun x : ℝ => ∏ b ∈ s, (1 + c b * x)) :=
      funext fun x => Finset.prod_insert ha
    have hder : c a * (∏ b ∈ s, (1 + c b * (0 : ℝ))) + (1 + c a * (0 : ℝ)) * (∑ b ∈ s, c b) =
        ∑ b ∈ insert a s, c b := by
      rw [Finset.sum_insert ha, hval, hval1]; ring
    rw [hfn, ← hder]; exact hmul

/-- Exact derivative of the `Ω`-polynomial at `x = 0` equals the content sum `κ_R`. -/
theorem hasDerivAt_omegaPoly_zero {n : ℕ} (lam : Fin n → ℕ) :
    HasDerivAt (omegaPoly lam) (kappaYoung lam : ℝ) 0 := by
  have hsum : (∑ p ∈ (Finset.univ : Finset (Fin n)).sigma (fun i => Finset.range (lam i)),
        ((p.2 : ℝ) - (p.1.1 : ℝ))) = (kappaYoung lam : ℝ) := by
    rw [Finset.sum_sigma, kappaYoung_eq_box_sum]; push_cast; rfl
  convert hasDerivAt_prod_one_add_mul
    ((Finset.univ : Finset (Fin n)).sigma (fun i => Finset.range (lam i)))
    (fun p => (p.2 : ℝ) - (p.1.1 : ℝ)) using 1
  · ext x; unfold omegaPoly; rw [Finset.prod_sigma]
  · exact hsum.symm

/-- Leading `N → ∞` limit of the Gross–Taylor `Ω`-factor: `Ω_R(1 / N) → 1`. -/
theorem tendsto_omegaFactor_one {n : ℕ} (lam : Fin n → ℕ) :
    Tendsto (fun N : ℕ => omegaFactor N (padPart N lam)) atTop (nhds 1) := by
  have hlim : Tendsto (fun N : ℕ => omegaPoly lam (1 / (N : ℝ))) atTop (nhds 1) := by
    have h := (hasDerivAt_omegaPoly_zero lam).continuousAt.tendsto.comp
      tendsto_one_div_atTop_nhds_zero_nat
    rwa [omegaPoly_zero] at h
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop n] with N hN
  exact (omegaFactor_padPart_eq_omegaPoly hN lam).symm

/-- Subleading `1 / N` asymptotic of the Gross–Taylor `Ω`-factor:
`N * (Ω_R(1 / N) - 1) → κ_R` as `N → ∞`. -/
theorem tendsto_omegaFactor_sub_one_mul_N {n : ℕ} (lam : Fin n → ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) * (omegaFactor N (padPart N lam) - 1))
      atTop (nhds (kappaYoung lam : ℝ)) := by
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_omegaPoly_zero lam)
  have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhdsWithin 0 ({0}ᶜ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_atTop_nhds_zero_nat ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact Set.mem_compl_singleton_iff.mpr (by positivity)
  refine (hslope.comp hinv).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max n 1)] with N hN
  have hn : n ≤ N := le_trans (le_max_left _ _) hN
  simp only [Function.comp_apply, zero_add, omegaPoly_zero,
    omegaFactor_padPart_eq_omegaPoly hn lam, smul_eq_mul, one_div, inv_inv]

end
end EverythingIsALie.Bridge.YangMills2DGrossTaylor
