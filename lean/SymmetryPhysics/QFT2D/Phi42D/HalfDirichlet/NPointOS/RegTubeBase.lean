/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.PolytubeLaplace

/-!
# Multivariate Power Series Holomorphy and Real-Slice Identity Theorem

Provides the complex-analytic infrastructure for joint multi-variable polydisc analytic
continuation on `RightPolytube (LCIdx d)` and `ForwardTube2D d`:

1. `summable_one_add_pow_mul_pow` & `tsum_one_add_pow_mul_pow_le`: elementary Cauchy-product
   bound `∑' n, (1 + n)^D * ρ^n ≤ 2^(D*(D+1)/2) * (1 - ρ)⁻¹^(D+1)` for `0 ≤ ρ < 1`.
2. `summable_multiIdx_poly_pow` & `tsum_multiIdx_poly_pow_le`: product bound over `ι → ℕ`.
3. `differentiableOn_multiPowerSeries` & `norm_multiPowerSeries_le`: joint `ℂ`-Fréchet
   holomorphy and quantitative norm bound for Banach-space-valued multivariable power series
   on open polydiscs.
4. `multivar_eqOn_of_realBox` & `lc_eqOn_of_realBox`: multivariable identity theorem on open
   convex domains from agreement on a non-empty open real-coordinate box.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open Filter Complex

noncomputable section

/-! ### 1. Elementary Power-Series Bounds on `ℕ` and `ι → ℕ` -/

lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    have hmul : 0 ≤ f a * ∑ i ∈ s, f i := mul_nonneg hfa hsum_nn
    nlinarith

/-- Elementary Cauchy-product bound for `∑' n, (1 + n)^D * ρ^n` on `[0, 1)`. -/
theorem summable_and_tsum_one_add_pow_mul_pow_le (D : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ => (1 + (n : ℝ)) ^ D * ρ ^ n) ∧
    (∑' n : ℕ, (1 + (n : ℝ)) ^ D * ρ ^ n) ≤ (2 : ℝ) ^ (D * (D + 1) / 2) * (1 - ρ)⁻¹ ^ (D + 1) := by
  induction D with
  | zero =>
    refine ⟨by simpa using summable_geometric_of_lt_one hρ0 hρ1, ?_⟩
    simp [tsum_geometric_of_lt_one hρ0 hρ1]
  | succ D ih =>
    rcases ih with ⟨hsumD, hbdD⟩
    have hgeom : Summable (fun n : ℕ => ρ ^ n) := summable_geometric_of_lt_one hρ0 hρ1
    have hsumD_norm : Summable (fun n : ℕ => ‖(1 + (n : ℝ)) ^ D * ρ ^ n‖) :=
      hsumD.congr fun n => (Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hρ0 n))).symm
    have hgeom_norm : Summable (fun n : ℕ => ‖ρ ^ n‖) :=
      hgeom.congr fun n => (Real.norm_of_nonneg (pow_nonneg hρ0 n)).symm
    have hcauchy : Summable (fun n : ℕ => ∑ m ∈ Finset.antidiagonal n, ((1 + (m.1 : ℝ)) ^ D * ρ ^ m.1) * ρ ^ m.2) :=
      summable_sum_mul_antidiagonal_of_summable_norm' (f := fun n : ℕ => (1 + (n : ℝ)) ^ D * ρ ^ n)
        (g := fun n : ℕ => ρ ^ n) hsumD_norm hsumD hgeom_norm hgeom
    have hdom (n : ℕ) : (1 + (n : ℝ)) ^ (D + 1) * ρ ^ n ≤
        (2 : ℝ) ^ (D + 1) * ∑ m ∈ Finset.antidiagonal n, ((1 + (m.1 : ℝ)) ^ D * ρ ^ m.1) * ρ ^ m.2 := by
      have hsum_eq : ∑ m ∈ Finset.antidiagonal n, ((1 + (m.1 : ℝ)) ^ D * ρ ^ m.1) * ρ ^ m.2 =
          (∑ k ∈ Finset.range (n + 1), (1 + (k : ℝ)) ^ D) * ρ ^ n := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => ((1 + (a : ℝ)) ^ D * ρ ^ a) * ρ ^ b),
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkn]
      rw [hsum_eq, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 n)
      let k0 : ℕ := n / 2
      have hsub : Finset.Icc k0 n ⊆ Finset.range (n + 1) := fun k hk =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
      have hle_sum : ∑ k ∈ Finset.Icc k0 n, (1 + (k : ℝ)) ^ D ≤ ∑ k ∈ Finset.range (n + 1), (1 + (k : ℝ)) ^ D :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      have hterm_ge : ∀ k ∈ Finset.Icc k0 n, (1 + (n : ℝ)) ^ D ≤ (2 : ℝ) ^ D * (1 + (k : ℝ)) ^ D := fun k hk => by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ D
        have hkn : n / 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hnat : 1 + n ≤ 2 * (1 + k) := by omega
        exact_mod_cast hnat
      have hcard : (1 + (n : ℝ)) ≤ 2 * ((Finset.Icc k0 n).card : ℝ) := by
        rw [Nat.card_Icc]
        have hnat : 1 + n ≤ 2 * (n + 1 - k0) := by dsimp [k0]; omega
        exact_mod_cast hnat
      have h1 : ((Finset.Icc k0 n).card : ℝ) * (1 + (n : ℝ)) ^ D ≤
          (2 : ℝ) ^ D * ∑ k ∈ Finset.Icc k0 n, (1 + (k : ℝ)) ^ D := by
        rw [Finset.mul_sum]
        calc ((Finset.Icc k0 n).card : ℝ) * (1 + (n : ℝ)) ^ D
            = ∑ _k ∈ Finset.Icc k0 n, (1 + (n : ℝ)) ^ D := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.Icc k0 n, (2 : ℝ) ^ D * (1 + (k : ℝ)) ^ D := Finset.sum_le_sum hterm_ge
      calc (1 + (n : ℝ)) ^ (D + 1)
          = (1 + (n : ℝ)) * (1 + (n : ℝ)) ^ D := by rw [pow_succ']
        _ ≤ (2 * ((Finset.Icc k0 n).card : ℝ)) * (1 + (n : ℝ)) ^ D :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * (((Finset.Icc k0 n).card : ℝ) * (1 + (n : ℝ)) ^ D) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ D * ∑ k ∈ Finset.Icc k0 n, (1 + (k : ℝ)) ^ D) :=
            mul_le_mul_of_nonneg_left h1 zero_le_two
        _ ≤ 2 * ((2 : ℝ) ^ D * ∑ k ∈ Finset.range (n + 1), (1 + (k : ℝ)) ^ D) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_sum (by positivity)) zero_le_two
        _ = (2 : ℝ) ^ (D + 1) * ∑ k ∈ Finset.range (n + 1), (1 + (k : ℝ)) ^ D := by rw [pow_succ', mul_assoc]
    have hsum_succ : Summable (fun n : ℕ => (1 + (n : ℝ)) ^ (D + 1) * ρ ^ n) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hdom (hcauchy.mul_left _)
    refine ⟨hsum_succ, ?_⟩
    have htsum_le := Summable.tsum_le_tsum hdom hsum_succ (hcauchy.mul_left _)
    rw [tsum_mul_left] at htsum_le
    have hprod_eq : (∑' n : ℕ, ∑ m ∈ Finset.antidiagonal n, ((1 + (m.1 : ℝ)) ^ D * ρ ^ m.1) * ρ ^ m.2) =
        (∑' n : ℕ, (1 + (n : ℝ)) ^ D * ρ ^ n) * (∑' n : ℕ, ρ ^ n) :=
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsumD_norm hgeom_norm).symm
    rw [hprod_eq, tsum_geometric_of_lt_one hρ0 hρ1] at htsum_le
    have hexp : (D + 1) + D * (D + 1) / 2 = (D + 1) * (D + 2) / 2 := by
      have hmul : (D + 1) * (D + 2) = 2 * (D + 1) + D * (D + 1) := by ring
      rw [hmul, Nat.mul_add_div zero_lt_two]
    calc ∑' n : ℕ, (1 + (n : ℝ)) ^ (D + 1) * ρ ^ n
        ≤ (2 : ℝ) ^ (D + 1) * ((∑' n : ℕ, (1 + (n : ℝ)) ^ D * ρ ^ n) * (1 - ρ)⁻¹) := htsum_le
      _ ≤ (2 : ℝ) ^ (D + 1) * (((2 : ℝ) ^ (D * (D + 1) / 2) * (1 - ρ)⁻¹ ^ (D + 1)) * (1 - ρ)⁻¹) := by
          have hinv_nn : 0 ≤ (1 - ρ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hρ1.le)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbdD hinv_nn) (by positivity)
      _ = (2 : ℝ) ^ ((D + 1) + D * (D + 1) / 2) * (1 - ρ)⁻¹ ^ (D + 2) := by
          rw [pow_add, pow_succ]; ring
      _ = (2 : ℝ) ^ ((D + 1) * (D + 2) / 2) * (1 - ρ)⁻¹ ^ (D + 2) := by rw [hexp]

/-- Product-of-`tsum` lemma for non-negative functions on `ι → ℕ` with finite `ι`. -/
lemma summable_and_tsum_pi_prod {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ)
    (hf0 : ∀ i n, 0 ≤ f i n) (hsum : ∀ i, Summable (f i)) :
    Summable (fun ν : ι → ℕ => ∏ i : ι, f i (ν i)) ∧
    (∑' ν : ι → ℕ, ∏ i : ι, f i (ν i)) = ∏ i : ι, ∑' n : ℕ, f i n := by
  have hfin : ∀ (m : ℕ) (g : Fin m → ℕ → ℝ), (∀ i n, 0 ≤ g i n) → (∀ i, Summable (g i)) →
      Summable (fun ν : Fin m → ℕ => ∏ i : Fin m, g i (ν i)) ∧
      (∑' ν : Fin m → ℕ, ∏ i : Fin m, g i (ν i)) = ∏ i : Fin m, ∑' n : ℕ, g i n := by
    intro m
    induction m with
    | zero =>
      intro g _ _
      refine ⟨(hasSum_fintype _).summable, ?_⟩
      rw [tsum_fintype]; simp
    | succ m ih =>
      intro g hg0 hgs
      rcases ih (fun i => g i.succ) (fun i => hg0 i.succ) (fun i => hgs i.succ) with ⟨hsum_tl, htsum_tl⟩
      let e : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) :=
        { toFun := fun ν => (ν 0, fun i => ν i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun ν => by ext i; refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun p => by ext <;> rfl }
      have hg0_norm : Summable (fun n : ℕ => ‖g 0 n‖) :=
        (hgs 0).congr fun n => (Real.norm_of_nonneg (hg0 0 n)).symm
      have htl_norm : Summable (fun ν : Fin m → ℕ => ‖∏ i : Fin m, g i.succ (ν i)‖) :=
        hsum_tl.congr fun ν => (Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hg0 i.succ (ν i))).symm
      have hprod_sum : Summable (fun p : ℕ × (Fin m → ℕ) => g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i)) :=
        summable_mul_of_summable_norm (f := g 0) (g := fun ν : Fin m → ℕ => ∏ i : Fin m, g i.succ (ν i))
          hg0_norm htl_norm
      have hcomp : (fun ν : Fin (m + 1) → ℕ => ∏ i : Fin (m + 1), g i (ν i)) =
          (fun p : ℕ × (Fin m → ℕ) => g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i)) ∘ e :=
        funext fun ν => Fin.prod_univ_succ _
      refine ⟨hcomp ▸ hprod_sum.comp_injective e.injective, ?_⟩
      rw [hcomp]
      have hts := e.tsum_eq (fun p : ℕ × (Fin m → ℕ) => g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i))
      change (∑' ν : Fin (m + 1) → ℕ, (fun p : ℕ × (Fin m → ℕ) => g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i)) (e ν)) = _
      rw [hts, ← tsum_mul_tsum_of_summable_norm (f := g 0)
        (g := fun ν : Fin m → ℕ => ∏ i : Fin m, g i.succ (ν i)) hg0_norm htl_norm,
        htsum_tl, Fin.prod_univ_succ]
  let eι := Fintype.equivFin ι
  let eFun : (ι → ℕ) ≃ (Fin (Fintype.card ι) → ℕ) := Equiv.arrowCongr eι (Equiv.refl ℕ)
  rcases hfin (Fintype.card ι) (fun i => f (eι.symm i)) (fun i => hf0 (eι.symm i))
    (fun i => hsum (eι.symm i)) with ⟨hs, ht⟩
  have hcomp : (fun ν : ι → ℕ => ∏ i : ι, f i (ν i)) =
      (fun μ : Fin (Fintype.card ι) → ℕ => ∏ i : Fin (Fintype.card ι), f (eι.symm i) (μ i)) ∘ eFun :=
    funext fun ν => (Equiv.prod_comp eι.symm (fun i => f i (ν i))).symm.trans
      (Finset.prod_congr rfl fun i _ => by simp [eFun])
  refine ⟨hcomp ▸ hs.comp_injective eFun.injective, ?_⟩
  rw [hcomp]
  have hts := eFun.tsum_eq (fun μ : Fin (Fintype.card ι) → ℕ => ∏ i : Fin (Fintype.card ι), f (eι.symm i) (μ i))
  change (∑' ν : ι → ℕ, (fun μ : Fin (Fintype.card ι) → ℕ => ∏ i : Fin (Fintype.card ι), f (eι.symm i) (μ i)) (eFun ν)) = _
  rw [hts, ht, Equiv.prod_comp eι.symm (fun i => ∑' n : ℕ, f i n)]

/-- Multi-index polynomial-times-geometric summability and quantitative product bound. -/
theorem summable_and_tsum_multiIdx_poly_pow {ι : Type*} [Fintype ι] (D : ℕ) (ρ : ι → ℝ)
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i < 1) :
    Summable (fun ν : ι → ℕ => (1 + (∑ i : ι, (ν i : ℝ))) ^ D * ∏ i : ι, ρ i ^ (ν i)) ∧
    (∑' ν : ι → ℕ, (1 + (∑ i : ι, (ν i : ℝ))) ^ D * ∏ i : ι, ρ i ^ (ν i)) ≤
      ∏ i : ι, ((2 : ℝ) ^ (D * (D + 1) / 2) * (1 - ρ i)⁻¹ ^ (D + 1)) := by
  have h1d (i : ι) := summable_and_tsum_one_add_pow_mul_pow_le D (hρ0 i) (hρ1 i)
  have hprod := summable_and_tsum_pi_prod (fun i n => (1 + (n : ℝ)) ^ D * ρ i ^ n)
    (fun i n => by have := hρ0 i; positivity) (fun i => (h1d i).1)
  have hdom (ν : ι → ℕ) : (1 + (∑ i : ι, (ν i : ℝ))) ^ D * ∏ i : ι, ρ i ^ (ν i) ≤
      ∏ i : ι, ((1 + (ν i : ℝ)) ^ D * ρ i ^ (ν i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => pow_nonneg (hρ0 i) _)
    exact pow_le_pow_left₀ (by positivity)
      (one_add_sum_le_prod_one_add Finset.univ (fun i => (ν i : ℝ)) fun i _ => Nat.cast_nonneg _) D
  have hs : Summable (fun ν : ι → ℕ => (1 + (∑ i : ι, (ν i : ℝ))) ^ D * ∏ i : ι, ρ i ^ (ν i)) :=
    Summable.of_nonneg_of_le (fun ν => mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => pow_nonneg (hρ0 i) _))
      hdom hprod.1
  refine ⟨hs, (Summable.tsum_le_tsum hdom hs hprod.1).trans ?_⟩
  rw [hprod.2]
  exact Finset.prod_le_prod (fun i _ => tsum_nonneg fun n => by have := hρ0 i; positivity)
    fun i _ => (h1d i).2

/-! ### 2. Banach-Space Multivariate Power Series: Holomorphy and Norm Bounds -/

section PowerSeries

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Monomial Fréchet derivative for `w ↦ (∏ i, (w i - w₀ i) ^ (ν i)) • v`. -/
lemma hasFDerivAt_monomial_smul (w₀ : ι → ℂ) (ν : ι → ℕ) (v : E) (w : ι → ℂ) :
    HasFDerivAt (fun z : ι → ℂ => (∏ i : ι, (z i - w₀ i) ^ (ν i)) • v)
      ((∑ i : ι, ((∏ j ∈ Finset.univ.erase i, (w j - w₀ j) ^ (ν j)) *
        ((ν i : ℂ) * (w i - w₀ i) ^ (ν i - 1))) • (ContinuousLinearMap.proj (R := ℂ) i)).smulRight v) w := by
  have hcoord (i : ι) :
      HasFDerivAt (fun z : ι → ℂ => (z i - w₀ i) ^ (ν i))
        (((ν i : ℂ) * (w i - w₀ i) ^ (ν i - 1)) • (ContinuousLinearMap.proj (R := ℂ) i)) w := by
    have hproj : HasFDerivAt (fun z : ι → ℂ => z i - w₀ i) (ContinuousLinearMap.proj (R := ℂ) i) w :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).hasFDerivAt).sub_const (w₀ i)
    have hpow : HasDerivAt (fun u : ℂ => u ^ (ν i)) ((ν i : ℂ) * (w i - w₀ i) ^ (ν i - 1)) (w i - w₀ i) :=
      hasDerivAt_pow (ν i) (w i - w₀ i)
    exact hpow.comp_hasFDerivAt w hproj
  have hprod : HasFDerivAt (fun z : ι → ℂ => ∏ i : ι, (z i - w₀ i) ^ (ν i))
      (∑ i : ι, (∏ j ∈ Finset.univ.erase i, (w j - w₀ j) ^ (ν j)) •
        (((ν i : ℂ) * (w i - w₀ i) ^ (ν i - 1)) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i))) w :=
    HasFDerivAt.finsetProd fun i _ => hcoord i
  have hsimp : (∑ i : ι, (∏ j ∈ Finset.univ.erase i, (w j - w₀ j) ^ (ν j)) •
        (((ν i : ℂ) * (w i - w₀ i) ^ (ν i - 1)) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i))) =
      ∑ i : ι, ((∏ j ∈ Finset.univ.erase i, (w j - w₀ j) ^ (ν j)) *
        ((ν i : ℂ) * (w i - w₀ i) ^ (ν i - 1))) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i) :=
    Finset.sum_congr rfl fun i _ => smul_smul _ _ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i)
  rw [hsimp] at hprod
  exact hprod.smul_const v

/-- **Joint Holomorphy and Quantitative Norm Bound for Multivariate Power Series:**
if `‖c ν‖ ≤ M * (1 + ∑ ν)^D * ∏ i, (r i)⁻¹^(ν i)` with `r i > 0`, then
`F w := ∑' ν, (∏ i, (w i - w₀ i)^(ν i)) • c ν` is `ℂ`-Fréchet differentiable on the open polydisc
`{w | ∀ i, ‖w i - w₀ i‖ < r i}`, with the explicit quantitative bound on `‖F w‖`. -/
theorem multiPowerSeries_differentiableOn_and_bound
    (w₀ : ι → ℂ) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (c : (ι → ℕ) → E) (M : ℝ) (hM : 0 ≤ M) (D : ℕ)
    (hc : ∀ ν : ι → ℕ, ‖c ν‖ ≤ M * (1 + (∑ i : ι, (ν i : ℝ))) ^ D * ∏ i : ι, (r i)⁻¹ ^ (ν i)) :
    DifferentiableOn ℂ (fun w : ι → ℂ => ∑' ν : ι → ℕ, (∏ i : ι, (w i - w₀ i) ^ (ν i)) • c ν)
      {w | ∀ i, ‖w i - w₀ i‖ < r i} ∧
    (∀ w : ι → ℂ, (∀ i, ‖w i - w₀ i‖ < r i) →
      Summable (fun ν : ι → ℕ => (∏ i : ι, (w i - w₀ i) ^ (ν i)) • c ν) ∧
      ‖∑' ν : ι → ℕ, (∏ i : ι, (w i - w₀ i) ^ (ν i)) • c ν‖ ≤
        M * ∏ i : ι, ((2 : ℝ) ^ (D * (D + 1) / 2) * (1 - ‖w i - w₀ i‖ / r i)⁻¹ ^ (D + 1))) := by
  have hpoint (w : ι → ℂ) (hw : ∀ i, ‖w i - w₀ i‖ < r i) :
      Summable (fun ν : ι → ℕ => (∏ i : ι, (w i - w₀ i) ^ (ν i)) • c ν) ∧
      ‖∑' ν : ι → ℕ, (∏ i : ι, (w i - w₀ i) ^ (ν i)) • c ν‖ ≤
        M * ∏ i : ι, ((2 : ℝ) ^ (D * (D + 1) / 2) * (1 - ‖w i - w₀ i‖ / r i)⁻¹ ^ (D + 1)) := by
    let ρ : ι → ℝ := fun i => ‖w i - w₀ i‖ / r i
    have hρ0 : ∀ i, 0 ≤ ρ i := fun i => div_nonneg (norm_nonneg _) (hr i).le
    have hρ1 : ∀ i, ρ i < 1 := fun i => (div_lt_one (hr i)).mpr (hw i)
    have hmaj := summable_and_tsum_multiIdx_poly_pow D ρ hρ0 hρ1
    have hterm_le (ν : ι → ℕ) :
        ‖(∏ i : ι, (w i - w₀ i) ^ (ν i)) • c ν‖ ≤
          M * ((1 + (∑ i : ι, (ν i : ℝ))) ^ D * ∏ i : ι, ρ i ^ (ν i)) := by
      rw [norm_smul, norm_prod]
      have hprod_eq : (∏ i : ι, ‖(w i - w₀ i) ^ (ν i)‖) * (∏ i : ι, (r i)⁻¹ ^ (ν i)) =
          ∏ i : ι, ρ i ^ (ν i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by
          dsimp only [ρ]; rw [norm_pow, ← mul_pow, div_eq_mul_inv]
      calc (∏ i : ι, ‖(w i - w₀ i) ^ (ν i)‖) * ‖c ν‖
          ≤ (∏ i : ι, ‖(w i - w₀ i) ^ (ν i)‖) * (M * (1 + (∑ i : ι, (ν i : ℝ))) ^ D * ∏ i : ι, (r i)⁻¹ ^ (ν i)) :=
            mul_le_mul_of_nonneg_left (hc ν) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ = M * ((1 + (∑ i : ι, (ν i : ℝ))) ^ D * ((∏ i : ι, ‖(w i - w₀ i) ^ (ν i)‖) * ∏ i : ι, (r i)⁻¹ ^ (ν i))) := by ring
        _ = M * ((1 + (∑ i : ι, (ν i : ℝ))) ^ D * ∏ i : ι, ρ i ^ (ν i)) := by rw [hprod_eq]
    have hsum_norm : Summable (fun ν : ι → ℕ => ‖(∏ i : ι, (w i - w₀ i) ^ (ν i)) • c ν‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hmaj.1.mul_left M)
    refine ⟨hsum_norm.of_norm, ?_⟩
    calc ‖∑' ν : ι → ℕ, (∏ i : ι, (w i - w₀ i) ^ (ν i)) • c ν‖
        ≤ ∑' ν : ι → ℕ, ‖(∏ i : ι, (w i - w₀ i) ^ (ν i)) • c ν‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' ν : ι → ℕ, M * ((1 + (∑ i : ι, (ν i : ℝ))) ^ D * ∏ i : ι, ρ i ^ (ν i)) :=
          Summable.tsum_le_tsum hterm_le hsum_norm (hmaj.1.mul_left M)
      _ = M * ∑' ν : ι → ℕ, ((1 + (∑ i : ι, (ν i : ℝ))) ^ D * ∏ i : ι, ρ i ^ (ν i)) := tsum_mul_left
      _ ≤ M * ∏ i : ι, ((2 : ℝ) ^ (D * (D + 1) / 2) * (1 - ρ i)⁻¹ ^ (D + 1)) :=
          mul_le_mul_of_nonneg_left hmaj.2 hM
  refine ⟨fun w hw => ?_, hpoint⟩
  by_cases hne : IsEmpty ι
  · have hconst : (fun z : ι → ℂ => ∑' ν : ι → ℕ, (∏ i : ι, (z i - w₀ i) ^ (ν i)) • c ν) =
        fun _ => ∑' ν : ι → ℕ, c ν := funext fun z => by
      congr 1; funext ν; simp [Finset.univ_eq_empty]
    rw [hconst]; exact differentiableWithinAt_const _
  · rw [not_isEmpty_iff] at hne
    have hδ_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun i : ι => (r i - ‖w i - w₀ i‖) / 2) := by
      rw [Finset.lt_inf'_iff]; intro i _; linarith [hw i]
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : ι => (r i - ‖w i - w₀ i‖) / 2)
    have hδ_le (i : ι) : δ ≤ (r i - ‖w i - w₀ i‖) / 2 := Finset.inf'_le _ (Finset.mem_univ i)
    let r_min : ℝ := Finset.univ.inf' Finset.univ_nonempty r
    have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff _).mpr fun i _ => hr i
    have hr_min_le (i : ι) : r_min ≤ r i := Finset.inf'_le _ (Finset.mem_univ i)
    let ρ : ι → ℝ := fun i => (‖w i - w₀ i‖ + δ) / r i
    have hρ0 (i : ι) : 0 ≤ ρ i := div_nonneg (by positivity) (hr i).le
    have hρ_pos (i : ι) : 0 < ρ i := div_pos (by linarith [norm_nonneg (w i - w₀ i)]) (hr i)
    have hρ1 (i : ι) : ρ i < 1 := (div_lt_one (hr i)).mpr (by linarith [hδ_le i, hw i])
    let ρ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ
    have hρ_min_pos : 0 < ρ_min := (Finset.lt_inf'_iff _).mpr fun i _ => hρ_pos i
    have hρ_min_le (i : ι) : ρ_min ≤ ρ i := Finset.inf'_le _ (Finset.mem_univ i)
    let f' (ν : ι → ℕ) (z : ι → ℂ) : (ι → ℂ) →L[ℂ] E :=
      ((∑ i : ι, ((∏ j ∈ Finset.univ.erase i, (z j - w₀ j) ^ (ν j)) *
        ((ν i : ℂ) * (z i - w₀ i) ^ (ν i - 1))) • (ContinuousLinearMap.proj (R := ℂ) i)).smulRight (c ν))
    let u (ν : ι → ℕ) : ℝ :=
      (M * (r_min⁻¹ * ρ_min⁻¹)) * ((1 + (∑ i : ι, (ν i : ℝ))) ^ (D + 1) * ∏ i : ι, ρ i ^ (ν i))
    have hu : Summable u := (summable_and_tsum_multiIdx_poly_pow (D + 1) ρ hρ0 hρ1).1.mul_left _
    have hf'_le (ν : ι → ℕ) (z : ι → ℂ) (hz : z ∈ Metric.ball w δ) : ‖f' ν z‖ ≤ u ν := by
      have hz_i (i : ι) : ‖z i - w₀ i‖ ≤ ρ i * r i := by
        have h1 : ‖z i - w i‖ ≤ ‖z - w‖ := norm_le_pi_norm (z - w) i
        have h2 : ‖z - w‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have h3 : ‖z i - w₀ i‖ ≤ ‖z i - w i‖ + ‖w i - w₀ i‖ := by
          simpa using norm_sub_le_norm_sub_add_norm_sub (z i) (w i) (w₀ i)
        have hmul : ρ i * r i = ‖w i - w₀ i‖ + δ := div_mul_cancel₀ _ (hr i).ne'
        linarith
      have hterm_norm : ‖f' ν z‖ ≤
          (∑ i : ι, (ν i : ℝ) * (∏ j ∈ Finset.univ.erase i, (ρ j * r j) ^ (ν j)) * (ρ i * r i) ^ (ν i - 1)) * ‖c ν‖ := by
        dsimp only [f']
        have hsmul_bd (L : (ι → ℂ) →L[ℂ] ℂ) : ‖L.smulRight (c ν)‖ ≤ ‖L‖ * ‖c ν‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x => by
            rw [ContinuousLinearMap.smulRight_apply, norm_smul]
            calc ‖L x‖ * ‖c ν‖ ≤ (‖L‖ * ‖x‖) * ‖c ν‖ :=
                  mul_le_mul_of_nonneg_right (L.le_opNorm x) (norm_nonneg _)
              _ = ‖L‖ * ‖c ν‖ * ‖x‖ := by ring
        refine (hsmul_bd _).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul]
        have hproj : ‖(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using norm_le_pi_norm x i
        refine (mul_le_mul_of_nonneg_left hproj (norm_nonneg _)).trans ?_
        rw [mul_one, norm_mul, norm_mul, norm_prod, Complex.norm_natCast, norm_pow]
        have hp1 : ∏ j ∈ Finset.univ.erase i, ‖(z j - w₀ j) ^ (ν j)‖ ≤
            ∏ j ∈ Finset.univ.erase i, (ρ j * r j) ^ (ν j) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => by
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz_i j) _
        have hp2 : ‖z i - w₀ i‖ ^ (ν i - 1) ≤ (ρ i * r i) ^ (ν i - 1) :=
          pow_le_pow_left₀ (norm_nonneg _) (hz_i i) _
        calc (∏ j ∈ Finset.univ.erase i, ‖(z j - w₀ j) ^ (ν j)‖) * ((ν i : ℝ) * ‖z i - w₀ i‖ ^ (ν i - 1))
            ≤ (∏ j ∈ Finset.univ.erase i, (ρ j * r j) ^ (ν j)) * ((ν i : ℝ) * (ρ i * r i) ^ (ν i - 1)) :=
              mul_le_mul hp1 (mul_le_mul_of_nonneg_left hp2 (Nat.cast_nonneg _))
                (by positivity) (Finset.prod_nonneg fun j _ => pow_nonneg (mul_nonneg (hρ0 j) (hr j).le) _)
          _ = (ν i : ℝ) * (∏ j ∈ Finset.univ.erase i, (ρ j * r j) ^ (ν j)) * (ρ i * r i) ^ (ν i - 1) := by ring
      have hsum_le : (∑ i : ι, (ν i : ℝ) * (∏ j ∈ Finset.univ.erase i, (ρ j * r j) ^ (ν j)) * (ρ i * r i) ^ (ν i - 1)) ≤
          (r_min⁻¹ * ρ_min⁻¹) * (∑ i : ι, (ν i : ℝ)) * ∏ i : ι, (ρ i * r i) ^ (ν i) := by
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h0 : ν i = 0
        · simp [h0]
        · have hpos : 1 ≤ ν i := Nat.pos_of_ne_zero h0
          have hpow : (ρ i * r i) ^ (ν i - 1) = (ρ i * r i)⁻¹ * (ρ i * r i) ^ (ν i) := by
            have hne' : ρ i * r i ≠ 0 := (mul_pos (hρ_pos i) (hr i)).ne'
            have hsucc : (ρ i * r i) * (ρ i * r i) ^ (ν i - 1) = (ρ i * r i) ^ (ν i) := by
              rw [← pow_succ', Nat.sub_add_cancel hpos]
            rw [← hsucc, inv_mul_cancel_left₀ hne']
          have hinv_le : (ρ i * r i)⁻¹ ≤ r_min⁻¹ * ρ_min⁻¹ := by
            rw [mul_inv, mul_comm (ρ i)⁻¹]
            exact mul_le_mul (inv_anti₀ hr_min_pos (hr_min_le i)) (inv_anti₀ hρ_min_pos (hρ_min_le i))
              (inv_nonneg.mpr (hρ0 i)) (inv_nonneg.mpr hr_min_pos.le)
          have hprod_all : (∏ j ∈ Finset.univ.erase i, (ρ j * r j) ^ (ν j)) * (ρ i * r i) ^ (ν i) =
              ∏ j : ι, (ρ j * r j) ^ (ν j) := by
            rw [mul_comm]; exact Finset.mul_prod_erase Finset.univ (fun j => (ρ j * r j) ^ (ν j)) (Finset.mem_univ i)
          calc (ν i : ℝ) * (∏ j ∈ Finset.univ.erase i, (ρ j * r j) ^ (ν j)) * (ρ i * r i) ^ (ν i - 1)
              = (ρ i * r i)⁻¹ * ((ν i : ℝ) * ((∏ j ∈ Finset.univ.erase i, (ρ j * r j) ^ (ν j)) * (ρ i * r i) ^ (ν i))) := by
                rw [hpow]; ring
            _ = (ρ i * r i)⁻¹ * ((ν i : ℝ) * ∏ j : ι, (ρ j * r j) ^ (ν j)) := by rw [hprod_all]
            _ ≤ (r_min⁻¹ * ρ_min⁻¹) * ((ν i : ℝ) * ∏ j : ι, (ρ j * r j) ^ (ν j)) :=
                mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (Nat.cast_nonneg _)
                  (Finset.prod_nonneg fun j _ => pow_nonneg (mul_nonneg (hρ0 j) (hr j).le) _))
            _ = r_min⁻¹ * ρ_min⁻¹ * ((ν i : ℝ) * ∏ j : ι, (ρ j * r j) ^ (ν j)) := by ring
      have hprod_cancel : (∏ i : ι, (ρ i * r i) ^ (ν i)) * (∏ i : ι, (r i)⁻¹ ^ (ν i)) = ∏ i : ι, ρ i ^ (ν i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by rw [← mul_pow, mul_inv_cancel_right₀ (hr i).ne']
      calc ‖f' ν z‖
          ≤ ((r_min⁻¹ * ρ_min⁻¹) * (∑ i : ι, (ν i : ℝ)) * ∏ i : ι, (ρ i * r i) ^ (ν i)) *
              (M * (1 + (∑ i : ι, (ν i : ℝ))) ^ D * ∏ i : ι, (r i)⁻¹ ^ (ν i)) :=
            hterm_norm.trans (mul_le_mul hsum_le (hc ν) (norm_nonneg _) (by
              have := Finset.prod_nonneg (s := Finset.univ) fun i _ => pow_nonneg (mul_nonneg (hρ0 i) (hr i).le) (ν i)
              positivity))
        _ = (M * (r_min⁻¹ * ρ_min⁻¹)) * ((∑ i : ι, (ν i : ℝ)) * (1 + (∑ i : ι, (ν i : ℝ))) ^ D *
              ((∏ i : ι, (ρ i * r i) ^ (ν i)) * ∏ i : ι, (r i)⁻¹ ^ (ν i))) := by ring
        _ = (M * (r_min⁻¹ * ρ_min⁻¹)) * ((∑ i : ι, (ν i : ℝ)) * (1 + (∑ i : ι, (ν i : ℝ))) ^ D * ∏ i : ι, ρ i ^ (ν i)) := by
            rw [hprod_cancel]
        _ ≤ u ν := by
            dsimp only [u]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
              (Finset.prod_nonneg fun i _ => pow_nonneg (hρ0 i) _)) (by positivity)
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hfd := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball w δ).isPreconnected
      (fun ν z _ => hasFDerivAt_monomial_smul w₀ ν (c ν) z) hf'_le
      (Metric.mem_ball_self hδ_pos) (hpoint w hw).1 (Metric.mem_ball_self hδ_pos)
    exact hfd.differentiableAt.differentiableWithinAt

end PowerSeries

/-! ### 3. 1D Derivative Chains on `[0, 1]` and Degree-Slice Partial Sums -/

/-- If `g : ℕ → ℝ → E` satisfies `HasDerivAt (g k) (g (k + 1) s) s` on an open interval
`Ioo a' b'` containing `Icc 0 1`, then `g 0` is `C^∞` on `Icc 0 1` and
`iteratedDerivWithin k (g 0) (Icc 0 1) s = g k s` for all `k` and `s ∈ Icc 0 1`. -/
lemma iteratedDerivWithin_Icc_of_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℕ → ℝ → E) {a' b' : ℝ} (ha' : a' < 0) (hb' : 1 < b')
    (hchain : ∀ k : ℕ, ∀ s ∈ Set.Ioo a' b', HasDerivAt (g k) (g (k + 1) s) s) :
    (∀ k : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin k (g 0) (Set.Icc 0 1) s = g k s) ∧
    (∀ n : ℕ, ContDiffOn ℝ n (g 0) (Set.Icc 0 1)) := by
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo a' b' := fun s hs => ⟨lt_of_lt_of_le ha' hs.1, lt_of_le_of_lt hs.2 hb'⟩
  have hiter : ∀ k : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin k (g 0) (Set.Icc 0 1) s = g k s := by
    intro k; induction k with
    | zero => intro s _; simp [iteratedDerivWithin_zero]
    | succ k ih =>
      intro s hs
      rw [iteratedDerivWithin_succ]
      have hcongr : derivWithin (iteratedDerivWithin k (g 0) (Set.Icc 0 1)) (Set.Icc 0 1) s =
          derivWithin (g k) (Set.Icc 0 1) s :=
        derivWithin_congr ih (ih s hs)
      rw [hcongr]
      exact (hchain k s (hsub hs)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  have hcd : ∀ n : ℕ, ContDiffOn ℝ n (g 0) (Set.Icc 0 1) := by
    intro n
    have hcd_all : ∀ k : ℕ, ContDiffOn ℝ k (g 0) (Set.Ioo a' b') := by
      intro k
      suffices h : ∀ m : ℕ, ∀ j : ℕ, ContDiffOn ℝ m (g j) (Set.Ioo a' b') from h k 0
      intro m; induction m with
      | zero =>
        intro j
        rw [Nat.cast_zero, contDiffOn_zero]
        exact fun s hs => (hchain j s hs).continuousAt.continuousWithinAt
      | succ m ih =>
        intro j
        have hdiff : ∀ s ∈ Set.Ioo a' b', DifferentiableAt ℝ (g j) s := fun s hs => (hchain j s hs).differentiableAt
        have hderiv : Set.EqOn (deriv (g j)) (g (j + 1)) (Set.Ioo a' b') := fun s hs => (hchain j s hs).deriv
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        exact ⟨fun s hs => (hdiff s hs).differentiableWithinAt, fun h => absurd h (by simp), (ih (j + 1)).congr hderiv⟩
    exact (hcd_all n).mono hsub
  exact ⟨hiter, hcd⟩

/-- Grouping a summable series on `ι → ℕ` by total degree `∑ ν = N` gives convergence
of the degree-truncated partial sums `∑ N < K, ∑_{∑ ν = N} f ν` to `∑' ν, f ν`. -/
lemma tendsto_sum_degree_slices {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] {f : (ι → ℕ) → E} (hf : Summable f) :
    Tendsto
      (fun K : ℕ => ∑ N ∈ Finset.range K,
        ∑ ν ∈ ((Fintype.piFinset fun _ : ι => Finset.range (N + 1)).filter fun ν => (∑ i : ι, ν i) = N), f ν)
      atTop (𝓝 (∑' ν : ι → ℕ, f ν)) := by
  let S (N : ℕ) : Finset (ι → ℕ) :=
    (Fintype.piFinset fun _ : ι => Finset.range (N + 1)).filter fun ν => (∑ i : ι, ν i) = N
  have hmemS (N : ℕ) (ν : ι → ℕ) : ν ∈ S N ↔ (∑ i : ι, ν i) = N := by
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
    intro hsum i
    have hle : ν i ≤ ∑ i' : ι, ν i' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let B (K : ℕ) : Finset (ι → ℕ) := (Finset.range K).biUnion S
  have hsum_eq (K : ℕ) :
      (∑ N ∈ Finset.range K, ∑ ν ∈ S N, f ν) = ∑ ν ∈ B K, f ν := by
    rw [Finset.sum_biUnion]
    intro a _ b _ hab
    change Disjoint (S a) (S b)
    rw [Finset.disjoint_left]
    intro ν ha hb
    rw [hmemS] at ha hb
    exact hab (ha.symm.trans hb)
  have hfun_eq : (fun K : ℕ => ∑ N ∈ Finset.range K, ∑ ν ∈ S N, f ν) = fun K => ∑ ν ∈ B K, f ν :=
    funext hsum_eq
  change Tendsto (fun K : ℕ => ∑ N ∈ Finset.range K, ∑ ν ∈ S N, f ν) atTop (𝓝 (∑' ν, f ν))
  rw [hfun_eq]
  have hhas : HasSum f (∑' ν, f ν) := hf.hasSum
  rw [HasSum] at hhas
  refine hhas.comp ?_
  change Tendsto B atTop atTop
  rw [Filter.tendsto_atTop_atTop]
  intro T
  let K0 : ℕ := T.sup (fun ν => ∑ i : ι, ν i) + 1
  refine ⟨K0, fun K hK => ?_⟩
  intro ν hν
  rw [Finset.mem_biUnion]
  refine ⟨∑ i : ι, ν i, Finset.mem_range.mpr ?_, (hmemS _ ν).mpr rfl⟩
  have hle : (∑ i : ι, ν i) ≤ T.sup (fun ν => ∑ i : ι, ν i) := Finset.le_sup hν
  omega

/-- Multinomial upper bound on degree-`k` slice sums of non-negative products. -/
lemma sum_sliceSet_prod_le {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (k : ℕ) :
    (∑ ν ∈ ((Fintype.piFinset fun _ : ι => Finset.range (k + 1)).filter fun ν => (∑ i : ι, ν i) = k),
      ∏ i : ι, a i ^ (ν i)) ≤ (∑ i : ι, a i) ^ k := by
  let S (n : ℕ) : Finset (ι → ℕ) :=
    (Fintype.piFinset fun _ : ι => Finset.range (n + 1)).filter fun ν => (∑ i : ι, ν i) = n
  have hmemS (n : ℕ) (ν : ι → ℕ) : ν ∈ S n ↔ (∑ i : ι, ν i) = n := by
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
    intro hsum i
    have hle : ν i ≤ ∑ i' : ι, ν i' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  change (∑ ν ∈ S k, ∏ i : ι, a i ^ (ν i)) ≤ _
  induction k with
  | zero =>
    have hs0 : S 0 = {0} := by
      ext ν; rw [hmemS, Finset.mem_singleton]
      constructor
      · intro h0; ext i; exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h0.le)
      · intro h0; subst h0; simp
    rw [hs0]; simp
  | succ k ih =>
    rw [pow_succ]
    refine (le_trans ?_ (mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg fun i _ => ha i)))
    rw [Finset.sum_mul]
    have hexp : ∑ ν ∈ S k, (∏ i' : ι, a i' ^ (ν i')) * ∑ i : ι, a i =
        ∑ i : ι, ∑ ν ∈ S k, ∏ i' : ι, a i' ^ (Function.update ν i (ν i + 1) i') := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ν _ => ?_
      have h1 := (Finset.mul_prod_erase Finset.univ (fun i' => a i' ^ (ν i')) (Finset.mem_univ i)).symm
      have h2 := (Finset.mul_prod_erase Finset.univ (fun i' => a i' ^ (Function.update ν i (ν i + 1) i'))
        (Finset.mem_univ i)).symm
      rw [h1, h2, Function.update_self, pow_succ]
      have hr : ∏ x ∈ Finset.univ.erase i, a x ^ (Function.update ν i (ν i + 1) x) =
          ∏ x ∈ Finset.univ.erase i, a x ^ (ν x) :=
        Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
      rw [hr]; ring
    rw [hexp]
    have hcover : ∀ μ ∈ S (k + 1),
        ∏ i' : ι, a i' ^ (μ i') ≤ ∑ i : ι, if 0 < μ i then ∏ i' : ι, a i' ^ (μ i') else 0 := fun μ hμ => by
      have hpos_sum : 0 < ∑ i : ι, μ i := by rw [(hmemS (k + 1) μ).mp hμ]; omega
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_sum.ne'
      have hsingle := Finset.single_le_sum (s := Finset.univ)
        (f := fun i : ι => if 0 < μ i then ∏ i' : ι, a i' ^ (μ i') else 0)
        (fun i _ => by split_ifs; exact Finset.prod_nonneg fun x _ => pow_nonneg (ha x) _; exact le_rfl)
        (Finset.mem_univ i₀)
      simpa [Nat.pos_of_ne_zero hi₀] using hsingle
    refine (Finset.sum_le_sum hcover).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_filter]
    refine le_of_eq (Finset.sum_nbij' (fun μ => Function.update μ i (μ i - 1))
      (fun ν => Function.update ν i (ν i + 1)) ?_ ?_ ?_ ?_ ?_)
    · intro μ hμ
      rcases Finset.mem_filter.mp hμ with ⟨hμS, hμpos⟩
      rw [hmemS] at hμS ⊢
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      have hr : ∑ x ∈ Finset.univ.erase i, Function.update μ i (μ i - 1) x = ∑ x ∈ Finset.univ.erase i, μ x :=
        Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
      rw [hr]; have htot := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i); omega
    · intro ν hν
      rw [Finset.mem_filter, hmemS]; rw [hmemS] at hν
      refine ⟨?_, by simp⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      have hr : ∑ x ∈ Finset.univ.erase i, Function.update ν i (ν i + 1) x = ∑ x ∈ Finset.univ.erase i, ν x :=
        Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
      rw [hr, ← hν, ← Finset.add_sum_erase Finset.univ ν (Finset.mem_univ i)]; omega
    · intro μ hμ; have hμpos : 0 < μ i := (Finset.mem_filter.mp hμ).2
      ext i'; by_cases h : i' = i
      · subst h; simp; omega
      · simp [h]
    · intro ν _; ext i'; by_cases h : i' = i <;> simp [h]
    · intro μ hμ; have hμpos : 0 < μ i := (Finset.mem_filter.mp hμ).2
      refine Finset.prod_congr rfl fun i' _ => ?_
      by_cases h : i' = i
      · subst h; simp only [Function.update_self]; rw [Nat.sub_add_cancel hμpos]
      · simp [h]

end

end SymmetryPhysics.QFT2D.Phi42D
