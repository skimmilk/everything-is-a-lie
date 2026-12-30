/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D.FreeScalarEqualTimeBase

/-!
# Sharp-Time (`t = 0`) Free Massive Klein–Gordon `EqualTimeScalarField4D` Witness (`m > 0`)

Completes the non-vacuous sanity witness `freeScalarEqualTimeField` showing that the 4D free
massive Klein–Gordon field (`freeScalarStandardWightmanField hm`, `m > 0`) satisfies
`EqualTimeScalarField4D`:

1. **Uniform Finite-Particle Sector Norm Bounds (`bosonCreate_bound_of_bdd`,
   `bosonAnnihil_bound_of_bdd`):** Proves `‖a†(ψ) Φ‖ ≤ √(N + 1) · ‖ψ‖ · ‖Φ‖` and
   `‖a(ψ) Φ‖ ≤ √N · ‖ψ‖ · ‖Φ‖` on the subspace of vectors supported in sectors `< N`.
2. **Strong `n`-Fold Fock-Space Sharp-Time Convergence (`freeScalar_sharp_time_word_tendsto`):**
   Inductively proves strong Hilbert-space convergence of `φ(timeBump1D hε ⊗ f₀) ⋯ φ(timeBump1D hε ⊗ f_{n-1}) Ω`
   to `φ₀(f₀) ⋯ φ₀(f_{n-1}) Ω` as `ε → 0⁺`.
3. **Full `EqualTimeScalarField4D` Instance & Non-Triviality Witness
   (`freeScalarEqualTimeField`, `freeScalarEqualTimeField_nontrivial`):** Derives exact 3D
   Euclidean covariance (`euclid3D_covariant`) and sharp-time `n`-point convergence
   (`sharp_time_tendsto`) for all `n : ℕ`, together with an explicit non-vanishing equal-time
   2-point witness.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open MeasureTheory Filter Topology Metric Complex
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Uniform Finite-Particle Sector Norm Bounds & Strong Convergence -/

private lemma bosonCreate_bound_of_bdd {m : ℝ} {N : ℕ} (ψ : Lp ℂ 2 (onShellMeasure m))
    (Φ : BosonicFockDom m) (hN : ∀ k, N ≤ k → Φ k = 0) :
    (∀ k, N + 1 ≤ k → bosonCreate m ψ Φ k = 0) ∧
    ‖fockDomEmbed m (bosonCreate m ψ Φ)‖ ≤ Real.sqrt (N + 1 : ℝ) * ‖ψ‖ * ‖fockDomEmbed m Φ‖ := by
  have hsupp_sub : Φ.support ⊆ Finset.range N := fun k hk =>
    Finset.mem_range.mpr (by by_contra hle; push Not at hle; exact (DFinsupp.mem_support_iff.mp hk) (hN k hle))
  have hzero : ∀ k, N + 1 ≤ k → bosonCreate m ψ Φ k = 0 := fun k hk => by
    have hsum : Φ = ∑ n ∈ Finset.range N, DFinsupp.single n (Φ n) := by
      conv_lhs => rw [← DFinsupp.sum_single (f := Φ)]
      exact Finset.sum_subset hsupp_sub fun n _ hn => by
        rw [DFinsupp.notMem_support_iff.mp hn, DFinsupp.single_zero]
    rw [hsum, map_sum, DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [createOp_single, DFinsupp.single_eq_of_ne (by have := Finset.mem_range.mp hn; omega)]
  refine ⟨hzero, ?_⟩
  have hsq : ‖fockDomEmbed m (bosonCreate m ψ Φ)‖ ^ 2 ≤
      (Real.sqrt (N + 1 : ℝ) * ‖ψ‖ * ‖fockDomEmbed m Φ‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      bosonicFockHilbert_norm_sq_eq_tsum, bosonicFockHilbert_norm_sq_eq_tsum]
    have hts1 : ∑' k : ℕ, ‖(fockDomEmbed m (bosonCreate m ψ Φ)) k‖ ^ 2 =
        ∑ k ∈ Finset.range (N + 1), ‖(bosonCreate m ψ Φ k).1‖ ^ 2 :=
      tsum_eq_sum fun k hk => by
        have hge : N + 1 ≤ k := Nat.le_of_not_lt (mt Finset.mem_range.mpr hk)
        change ‖(bosonCreate m ψ Φ k).1‖ ^ 2 = 0; rw [hzero k hge]; simp
    have hts2 : ∑' k : ℕ, ‖(fockDomEmbed m Φ) k‖ ^ 2 = ∑ k ∈ Finset.range N, ‖(Φ k).1‖ ^ 2 :=
      tsum_eq_sum fun k hk => by
        have hge : N ≤ k := Nat.le_of_not_lt (mt Finset.mem_range.mpr hk)
        change ‖(Φ k).1‖ ^ 2 = 0; rw [hN k hge]; simp
    rw [hts1, hts2, Finset.mul_sum]
    have hval : ∀ k : ℕ, bosonCreate m ψ Φ (k + 1) = createSector (onShellMeasure m) true ψ (Φ k) := fun k => by
      have hsum : Φ = ∑ n ∈ Finset.range (max N (k + 1)), DFinsupp.single n (Φ n) := by
        conv_lhs => rw [← DFinsupp.sum_single (f := Φ)]
        exact Finset.sum_subset (hsupp_sub.trans (Finset.range_mono (le_max_left _ _))) fun n _ hn => by
          rw [DFinsupp.notMem_support_iff.mp hn, DFinsupp.single_zero]
      conv_lhs => rw [hsum]
      rw [map_sum, DFinsupp.finsetSum_apply]
      rw [Finset.sum_eq_single k]
      · rw [createOp_single, DFinsupp.single_eq_same]
      · intro n _ hnk; rw [createOp_single, DFinsupp.single_eq_of_ne (by omega)]
      · intro hk; exact (hk (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)))).elim
    have hval0 : bosonCreate m ψ Φ 0 = 0 := by
      have hsum : Φ = ∑ n ∈ Finset.range N, DFinsupp.single n (Φ n) := by
        conv_lhs => rw [← DFinsupp.sum_single (f := Φ)]
        exact Finset.sum_subset hsupp_sub fun n _ hn => by
          rw [DFinsupp.notMem_support_iff.mp hn, DFinsupp.single_zero]
      rw [hsum, map_sum, DFinsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun n _ => by rw [createOp_single, DFinsupp.single_eq_of_ne (Nat.succ_ne_zero n).symm]
    rw [Finset.sum_range_succ', hval0, ZeroMemClass.coe_zero, norm_zero, zero_pow two_ne_zero, add_zero]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [hval k]
    have hle := norm_createSector_le (onShellMeasure m) true ψ (Φ k)
    have hkN : (k + 1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Finset.mem_range.mp hk).le
    have hsqk : ‖(createSector (onShellMeasure m) true ψ (Φ k)).1‖ ^ 2 ≤
        (k + 1 : ℝ) * ‖ψ‖ ^ 2 * ‖(Φ k).1‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at this; exact this
    exact hsqk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkN (sq_nonneg _)) (sq_nonneg _))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma bosonAnnihil_bound_of_bdd {m : ℝ} {N : ℕ} (ψ : Lp ℂ 2 (onShellMeasure m))
    (Φ : BosonicFockDom m) (hN : ∀ k, N ≤ k → Φ k = 0) :
    (∀ k, N ≤ k → bosonAnnihil m ψ Φ k = 0) ∧
    ‖fockDomEmbed m (bosonAnnihil m ψ Φ)‖ ≤ Real.sqrt (N : ℝ) * ‖ψ‖ * ‖fockDomEmbed m Φ‖ := by
  have hsupp_sub : Φ.support ⊆ Finset.range N := fun k hk =>
    Finset.mem_range.mpr (by by_contra hle; push Not at hle; exact (DFinsupp.mem_support_iff.mp hk) (hN k hle))
  have hval : ∀ k : ℕ, bosonAnnihil m ψ Φ k = annihilSector (onShellMeasure m) true ψ (Φ (k + 1)) := fun k => by
    have hsum : Φ = ∑ n ∈ Finset.range (max N (k + 2)), DFinsupp.single n (Φ n) := by
      conv_lhs => rw [← DFinsupp.sum_single (f := Φ)]
      exact Finset.sum_subset (hsupp_sub.trans (Finset.range_mono (le_max_left _ _))) fun n _ hn => by
        rw [DFinsupp.notMem_support_iff.mp hn, DFinsupp.single_zero]
    conv_lhs => rw [hsum]
    rw [map_sum, DFinsupp.finsetSum_apply]
    rw [Finset.sum_eq_single (k + 1)]
    · rw [annihilOp_single_succ, DFinsupp.single_eq_same]
    · intro n _ hnk
      cases n with
      | zero => rw [annihilOp_single_zero, DFinsupp.zero_apply]
      | succ j => rw [annihilOp_single_succ, DFinsupp.single_eq_of_ne (by omega)]
    · intro hk; exact (hk (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self (k + 1)) (le_max_right _ _)))).elim
  have hzero : ∀ k, N ≤ k → bosonAnnihil m ψ Φ k = 0 := fun k hk => by
    rw [hval k, hN (k + 1) (by omega), map_zero]
  refine ⟨hzero, ?_⟩
  have hsq : ‖fockDomEmbed m (bosonAnnihil m ψ Φ)‖ ^ 2 ≤
      (Real.sqrt (N : ℝ) * ‖ψ‖ * ‖fockDomEmbed m Φ‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
      bosonicFockHilbert_norm_sq_eq_tsum, bosonicFockHilbert_norm_sq_eq_tsum]
    have hts1 : ∑' k : ℕ, ‖(fockDomEmbed m (bosonAnnihil m ψ Φ)) k‖ ^ 2 =
        ∑ k ∈ Finset.range N, ‖(bosonAnnihil m ψ Φ k).1‖ ^ 2 :=
      tsum_eq_sum fun k hk => by
        have hge : N ≤ k := Nat.le_of_not_lt (mt Finset.mem_range.mpr hk)
        change ‖(bosonAnnihil m ψ Φ k).1‖ ^ 2 = 0; rw [hzero k hge]; simp
    have hts2 : ∑' k : ℕ, ‖(fockDomEmbed m Φ) k‖ ^ 2 = ∑ k ∈ Finset.range N, ‖(Φ k).1‖ ^ 2 :=
      tsum_eq_sum fun k hk => by
        have hge : N ≤ k := Nat.le_of_not_lt (mt Finset.mem_range.mpr hk)
        change ‖(Φ k).1‖ ^ 2 = 0; rw [hN k hge]; simp
    rw [hts1, hts2, Finset.mul_sum]
    cases N with
    | zero => simp
    | succ M =>
      have hM0 : bosonAnnihil m ψ Φ M = 0 := by rw [hval M, hN (M + 1) le_rfl, map_zero]
      rw [Finset.sum_range_succ, hM0, ZeroMemClass.coe_zero, norm_zero, zero_pow two_ne_zero, add_zero]
      rw [Finset.sum_range_succ']
      refine (Finset.sum_le_sum fun k hk => ?_).trans (le_add_of_nonneg_right (by positivity))
      rw [hval k]
      have hle := norm_annihilSector_le (onShellMeasure m) true ψ (Φ (k + 1))
      have hkM : (k + 1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Finset.mem_range.mp hk).le
      have hsqk : ‖(annihilSector (onShellMeasure m) true ψ (Φ (k + 1))).1‖ ^ 2 ≤
          (k + 1 : ℝ) * ‖ψ‖ ^ 2 * ‖(Φ (k + 1)).1‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hle 2
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at this; exact this
      exact hsqk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkM (sq_nonneg _)) (sq_nonneg _))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma tendsto_fock_create_step {m : ℝ} {N : ℕ}
    {ψp : ℝ → Lp ℂ 2 (onShellMeasure m)} {ψp0 : Lp ℂ 2 (onShellMeasure m)}
    {Φ : ℝ → BosonicFockDom m} {Φ0 : BosonicFockDom m}
    (hψp : Tendsto ψp (𝓝[>] (0 : ℝ)) (𝓝 ψp0))
    (hΦ : Tendsto (fun ε => fockDomEmbed m (Φ ε)) (𝓝[>] (0 : ℝ)) (𝓝 (fockDomEmbed m Φ0)))
    (hN : ∀ ε, 0 < ε → ∀ k, N ≤ k → Φ ε k = 0)
    (hN0 : ∀ k, N ≤ k → Φ0 k = 0) :
    Tendsto (fun ε => fockDomEmbed m (bosonCreate m (ψp ε) (Φ ε))) (𝓝[>] (0 : ℝ))
      (𝓝 (fockDomEmbed m (bosonCreate m ψp0 Φ0))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrhs : Tendsto (fun ε => Real.sqrt (N + 1 : ℝ) * ‖ψp ε - ψp0‖ * ‖fockDomEmbed m (Φ ε)‖ +
      Real.sqrt (N + 1 : ℝ) * ‖ψp0‖ * ‖fockDomEmbed m (Φ ε) - fockDomEmbed m Φ0‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun ε => ‖ψp ε - ψp0‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hψp
    have h2 : Tendsto (fun ε => ‖fockDomEmbed m (Φ ε)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖fockDomEmbed m Φ0‖) := hΦ.norm
    have h3 : Tendsto (fun ε => ‖fockDomEmbed m (Φ ε) - fockDomEmbed m Φ0‖) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hΦ
    simpa using ((h1.const_mul (Real.sqrt (N + 1 : ℝ))).mul h2).add (h3.const_mul (Real.sqrt (N + 1 : ℝ) * ‖ψp0‖))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hrhs
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hsplit : fockDomEmbed m (bosonCreate m (ψp ε) (Φ ε)) - fockDomEmbed m (bosonCreate m ψp0 Φ0) =
      fockDomEmbed m (bosonCreate m (ψp ε - ψp0) (Φ ε)) + fockDomEmbed m (bosonCreate m ψp0 (Φ ε - Φ0)) := by
    rw [← map_sub, ← map_add]; congr 1
    have h1 : bosonCreate m (ψp ε) (Φ ε) = bosonCreate m (ψp ε - ψp0) (Φ ε) + bosonCreate m ψp0 (Φ ε) := by
      simpa [sub_add_cancel] using bosonCreate_add_psi (ψp ε - ψp0) ψp0 (Φ ε)
    rw [h1, map_sub]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (bosonCreate_bound_of_bdd (ψp ε - ψp0) (Φ ε) (hN ε hε)).2 ?_)
  have hdiff_bdd : ∀ k, N ≤ k → (Φ ε - Φ0) k = 0 := fun k hk => by
    simp [hN ε hε k hk, hN0 k hk]
  simpa only [map_sub] using (bosonCreate_bound_of_bdd ψp0 (Φ ε - Φ0) hdiff_bdd).2

private lemma tendsto_fock_annihil_step {m : ℝ} {N : ℕ}
    {ψn : ℝ → Lp ℂ 2 (onShellMeasure m)} {ψn0 : Lp ℂ 2 (onShellMeasure m)}
    {Φ : ℝ → BosonicFockDom m} {Φ0 : BosonicFockDom m}
    (hψn : Tendsto ψn (𝓝[>] (0 : ℝ)) (𝓝 ψn0))
    (hΦ : Tendsto (fun ε => fockDomEmbed m (Φ ε)) (𝓝[>] (0 : ℝ)) (𝓝 (fockDomEmbed m Φ0)))
    (hN : ∀ ε, 0 < ε → ∀ k, N ≤ k → Φ ε k = 0)
    (hN0 : ∀ k, N ≤ k → Φ0 k = 0) :
    Tendsto (fun ε => fockDomEmbed m (bosonAnnihil m (ψn ε) (Φ ε))) (𝓝[>] (0 : ℝ))
      (𝓝 (fockDomEmbed m (bosonAnnihil m ψn0 Φ0))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrhs : Tendsto (fun ε => Real.sqrt (N : ℝ) * ‖ψn ε - ψn0‖ * ‖fockDomEmbed m (Φ ε)‖ +
      Real.sqrt (N : ℝ) * ‖ψn0‖ * ‖fockDomEmbed m (Φ ε) - fockDomEmbed m Φ0‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun ε => ‖ψn ε - ψn0‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hψn
    have h2 : Tendsto (fun ε => ‖fockDomEmbed m (Φ ε)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖fockDomEmbed m Φ0‖) := hΦ.norm
    have h3 : Tendsto (fun ε => ‖fockDomEmbed m (Φ ε) - fockDomEmbed m Φ0‖) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hΦ
    simpa using ((h1.const_mul (Real.sqrt (N : ℝ))).mul h2).add (h3.const_mul (Real.sqrt (N : ℝ) * ‖ψn0‖))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hrhs
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hsplit : fockDomEmbed m (bosonAnnihil m (ψn ε) (Φ ε)) - fockDomEmbed m (bosonAnnihil m ψn0 Φ0) =
      fockDomEmbed m (bosonAnnihil m (ψn ε - ψn0) (Φ ε)) + fockDomEmbed m (bosonAnnihil m ψn0 (Φ ε - Φ0)) := by
    rw [← map_sub, ← map_add]; congr 1
    have h1 : bosonAnnihil m (ψn ε) (Φ ε) = bosonAnnihil m (ψn ε - ψn0) (Φ ε) + bosonAnnihil m ψn0 (Φ ε) := by
      simpa [sub_add_cancel] using bosonAnnihil_add_psi (ψn ε - ψn0) ψn0 (Φ ε)
    rw [h1, map_sub]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (bosonAnnihil_bound_of_bdd (ψn ε - ψn0) (Φ ε) (hN ε hε)).2 ?_)
  have hdiff_bdd : ∀ k, N ≤ k → (Φ ε - Φ0) k = 0 := fun k hk => by
    simp [hN ε hε k hk, hN0 k hk]
  simpa only [map_sub] using (bosonAnnihil_bound_of_bdd ψn0 (Φ ε - Φ0) hdiff_bdd).2

private lemma tendsto_fock_field_step {m : ℝ} {N : ℕ}
    {ψp ψn : ℝ → Lp ℂ 2 (onShellMeasure m)} {ψp0 ψn0 : Lp ℂ 2 (onShellMeasure m)}
    {Φ : ℝ → BosonicFockDom m} {Φ0 : BosonicFockDom m}
    (hψp : Tendsto ψp (𝓝[>] (0 : ℝ)) (𝓝 ψp0))
    (hψn : Tendsto ψn (𝓝[>] (0 : ℝ)) (𝓝 ψn0))
    (hΦ : Tendsto (fun ε => fockDomEmbed m (Φ ε)) (𝓝[>] (0 : ℝ)) (𝓝 (fockDomEmbed m Φ0)))
    (hN : ∀ ε, 0 < ε → ∀ k, N ≤ k → Φ ε k = 0)
    (hN0 : ∀ k, N ≤ k → Φ0 k = 0) :
    Tendsto (fun ε => fockDomEmbed m (bosonAnnihil m (ψn ε) (Φ ε) + bosonCreate m (ψp ε) (Φ ε)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (fockDomEmbed m (bosonAnnihil m ψn0 Φ0 + bosonCreate m ψp0 Φ0))) := by
  have h := (tendsto_fock_annihil_step hψn hΦ hN hN0).add (tendsto_fock_create_step hψp hΦ hN hN0)
  rw [← map_add] at h
  exact h.congr fun ε => (map_add (fockDomEmbed m) _ _).symm

/-! ### Section 2: Strong `n`-Fold Convergence & `freeScalarEqualTimeField` -/

private def freeScalarFockWord4D {m : ℝ} (hm : 0 < m) :
    ∀ {n : ℕ}, (Fin n → TestFn4D) → BosonicFockDom m
  | 0, _ => bosonVac m
  | _ + 1, g => freeScalarField hm (schwartzToFreeTestFn hm (g 0)) (freeScalarFockWord4D hm fun j => g j.succ)

private def freeScalarFockWord3D {m : ℝ} (hm : 0 < m) :
    ∀ {n : ℕ}, (Fin n → TestFn3D) → BosonicFockDom m
  | 0, _ => bosonVac m
  | _ + 1, f => freeScalarEqualTimeFock hm (f 0) (freeScalarFockWord3D hm fun j => f j.succ)

private lemma fockDomEmbed_freeScalarFockWord4D {m : ℝ} (hm : 0 < m) :
    ∀ {n : ℕ} (g : Fin n → TestFn4D),
      fockDomEmbed m (freeScalarFockWord4D hm g) =
        (evalPureStarWord (freeScalarPureWightmanField hm)
          (List.ofFn fun j => (false, (0 : Fin 1), g j)) : BosonicFockHilbert m)
  | 0, _ => rfl
  | n + 1, g => by
    have ih := fockDomEmbed_freeScalarFockWord4D hm (fun j : Fin n => g j.succ)
    rw [List.ofFn_succ]
    have hsub : fockDomEquiv m (freeScalarFockWord4D hm fun j => g j.succ) =
        evalPureStarWord (freeScalarPureWightmanField hm)
          (List.ofFn fun j : Fin n => (false, (0 : Fin 1), g j.succ)) := Subtype.ext ih
    change fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm (g 0))
        (freeScalarFockWord4D hm fun j => g j.succ)) =
      (freeScalarDomainOp hm (g 0) (evalPureStarWord (freeScalarPureWightmanField hm)
        (List.ofFn fun j : Fin n => (false, (0 : Fin 1), g j.succ))) : BosonicFockHilbert m)
    rw [← hsub]; change fockDomEmbed m _ = fockDomEmbed m (freeScalarField hm _ ((fockDomEquiv m).symm (fockDomEquiv m _)))
    rw [(fockDomEquiv m).symm_apply_apply]

private lemma freeScalarEqualTimeOp_coe {m : ℝ} (hm : 0 < m) (f : TestFn3D) (ψ : bosonicFockDomain m) :
    (freeScalarEqualTimeOp hm f ψ : BosonicFockHilbert m) =
      fockDomEmbed m (freeScalarEqualTimeFock hm f ((fockDomEquiv m).symm ψ)) :=
  fockDomEquiv_coe m _

private lemma fockDomEmbed_freeScalarFockWord3D {m : ℝ} (hm : 0 < m) :
    ∀ {n : ℕ} (f : Fin n → TestFn3D),
      fockDomEmbed m (freeScalarFockWord3D hm f) =
        (evalEqualTimeWordAux (freeScalarEqualTimeOp hm)
          ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ f : BosonicFockHilbert m)
  | 0, _ => rfl
  | n + 1, f => by
    have ih := fockDomEmbed_freeScalarFockWord3D hm (fun j : Fin n => f j.succ)
    have hsub : fockDomEquiv m (freeScalarFockWord3D hm fun j => f j.succ) =
        evalEqualTimeWordAux (freeScalarEqualTimeOp hm)
          ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ (fun j => f j.succ) := Subtype.ext ih
    simp only [evalEqualTimeWordAux]
    rw [freeScalarEqualTimeOp_coe, ← hsub, (fockDomEquiv m).symm_apply_apply]; rfl

private lemma freeScalar_sharp_time_fock_tendsto {m : ℝ} (hm : 0 < m) (f : TestFn3D) (Φ : BosonicFockDom m) :
    Tendsto
      (fun ε : ℝ =>
        if hε : 0 < ε then
          fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm (timeSpaceProd (timeBump1D hε) f)) Φ)
        else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (fockDomEmbed m (freeScalarEqualTimeFock hm f Φ))) := by
  let N : ℕ := Φ.support.sup id + 1
  have hN0 : ∀ k, N ≤ k → Φ k = 0 := fun k hk =>
    DFinsupp.notMem_support_iff.mp fun hmem => by
      have hle : k ≤ Φ.support.sup id := Finset.le_sup (f := id) hmem; omega
  have hstep := tendsto_fock_field_step (N := N) (Φ := fun _ => Φ) (Φ0 := Φ)
    (tendsto_posShellLp_timeBump1D hm f) (tendsto_negShellLp_timeBump1D hm f)
    tendsto_const_nhds (fun _ _ => hN0) hN0
  refine hstep.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [dif_pos hε]; rfl

private lemma freeScalar_sharp_time_fockWord_tendsto {m : ℝ} (hm : 0 < m) (n : ℕ) :
    ∀ (f : Fin n → TestFn3D),
      (∀ ε, (hε : 0 < ε) → ∀ k, n + 1 ≤ k →
        freeScalarFockWord4D hm (fun j => timeSpaceProd (timeBump1D hε) (f j)) k = 0) ∧
      (∀ k, n + 1 ≤ k → freeScalarFockWord3D hm f k = 0) ∧
      Tendsto
        (fun ε : ℝ =>
          if hε : 0 < ε then
            fockDomEmbed m (freeScalarFockWord4D hm fun j => timeSpaceProd (timeBump1D hε) (f j))
          else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (fockDomEmbed m (freeScalarFockWord3D hm f))) := by
  induction n with
  | zero =>
    intro f
    have hvac0 : ∀ k, 1 ≤ k → bosonVac m k = 0 := fun k hk => DFinsupp.single_eq_of_ne (by omega)
    refine ⟨fun _ _ k hk => hvac0 k hk, fun k hk => hvac0 k hk, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [dif_pos hε]; rfl
  | succ n ih =>
    intro f
    obtain ⟨hN_ih, hN0_ih, htend_ih⟩ := ih (fun j => f j.succ)
    let Φ_ε : ℝ → BosonicFockDom m := fun ε =>
      if hε : 0 < ε then
        freeScalarFockWord4D hm fun j : Fin n => timeSpaceProd (timeBump1D hε) (f j.succ)
      else 0
    let Φ0 : BosonicFockDom m := freeScalarFockWord3D hm fun j => f j.succ
    have hΦ_tend : Tendsto (fun ε => fockDomEmbed m (Φ_ε ε)) (𝓝[>] (0 : ℝ)) (𝓝 (fockDomEmbed m Φ0)) := by
      refine htend_ih.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [Φ_ε, dif_pos hε]
    have hN_Φ : ∀ ε, 0 < ε → ∀ k, n + 1 ≤ k → Φ_ε ε k = 0 := fun ε hε k hk => by
      simp only [Φ_ε, dif_pos hε]; exact hN_ih ε hε k hk
    have hstep := tendsto_fock_field_step (N := n + 1) (Φ := Φ_ε) (Φ0 := Φ0)
      (tendsto_posShellLp_timeBump1D hm (f 0)) (tendsto_negShellLp_timeBump1D hm (f 0))
      hΦ_tend hN_Φ hN0_ih
    refine ⟨fun ε hε k hk => ?_, fun k hk => ?_, ?_⟩
    · change (bosonAnnihil m (negShellLp hm (schwartzToFreeTestFn hm (timeSpaceProd (timeBump1D hε) (f 0))))
          (freeScalarFockWord4D hm fun j : Fin n => timeSpaceProd (timeBump1D hε) (f j.succ)) +
        bosonCreate m (posShellLp hm (schwartzToFreeTestFn hm (timeSpaceProd (timeBump1D hε) (f 0))))
          (freeScalarFockWord4D hm fun j : Fin n => timeSpaceProd (timeBump1D hε) (f j.succ))) k = 0
      rw [DFinsupp.add_apply, (bosonAnnihil_bound_of_bdd _ _ (hN_ih ε hε)).1 k (by omega),
        (bosonCreate_bound_of_bdd _ _ (hN_ih ε hε)).1 k hk, add_zero]
    · change (bosonAnnihil m (negShellLp3D hm (f 0)) Φ0 + bosonCreate m (posShellLp3D hm (f 0)) Φ0) k = 0
      rw [DFinsupp.add_apply, (bosonAnnihil_bound_of_bdd _ _ hN0_ih).1 k (by omega),
        (bosonCreate_bound_of_bdd _ _ hN0_ih).1 k hk, add_zero]
    · refine hstep.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [Φ_ε, dif_pos hε]; rfl

private lemma fockDomPoincareAct_freeScalarEqualTimeFock {m : ℝ} (hm : 0 < m)
    (R : SU2) (a : Fin 3 → ℝ) (f : TestFn3D) (Φ : BosonicFockDom m) :
    bosonicFockPoincareRep hm (euclid3DToPoincare R a) (fockDomEmbed m (freeScalarEqualTimeFock hm f Φ)) =
      fockDomEmbed m (freeScalarEqualTimeFock hm (euclid3DTestAct R a f)
        (fockDomPoincareAct hm (euclid3DToPoincare R a) Φ)) := by
  let g := euclid3DToPoincare R a
  let U := bosonicFockPoincareRep hm g
  have hlhs : Tendsto (fun ε : ℝ =>
      U (if hε : 0 < ε then
        fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm (timeSpaceProd (timeBump1D hε) f)) Φ)
      else 0))
      (𝓝[>] (0 : ℝ)) (𝓝 (U (fockDomEmbed m (freeScalarEqualTimeFock hm f Φ)))) :=
    (U.continuous.tendsto _).comp (freeScalar_sharp_time_fock_tendsto hm f Φ)
  have hrhs := freeScalar_sharp_time_fock_tendsto hm (euclid3DTestAct R a f) (fockDomPoincareAct hm g Φ)
  refine tendsto_nhds_unique (hlhs.congr' ?_) hrhs
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [dif_pos hε, U]
  rw [bosonicFockPoincareRep_fockDomEmbed, fockDomPoincareAct_freeScalarField,
    poincareTestAct_euclid3D_timeSpaceProd]

private lemma freeScalarEqualTimeOp_euclid3D_covariant {m : ℝ} (hm : 0 < m)
    (R : SU2) (a : Fin 3 → ℝ) (f : TestFn3D) (ψ : bosonicFockDomain m) :
    bosonicFockPoincareRep hm (euclid3DToPoincare R a) (freeScalarEqualTimeOp hm f ψ : BosonicFockHilbert m) =
      (freeScalarEqualTimeOp hm (euclid3DTestAct R a f)
        ⟨bosonicFockPoincareRep hm (euclid3DToPoincare R a) (ψ : BosonicFockHilbert m),
          bosonicFockDomain_poincare_inv hm (euclid3DToPoincare R a) ψ.2⟩ : BosonicFockHilbert m) := by
  have hsymm_u : (fockDomEquiv m).symm
      ⟨bosonicFockPoincareRep hm (euclid3DToPoincare R a) (ψ : BosonicFockHilbert m),
        bosonicFockDomain_poincare_inv hm (euclid3DToPoincare R a) ψ.2⟩ =
      fockDomPoincareAct hm (euclid3DToPoincare R a) ((fockDomEquiv m).symm ψ) := by
    refine fockDomEmbed_injective m ?_
    have h1 : fockDomEmbed m ((fockDomEquiv m).symm
        ⟨bosonicFockPoincareRep hm (euclid3DToPoincare R a) (ψ : BosonicFockHilbert m),
          bosonicFockDomain_poincare_inv hm (euclid3DToPoincare R a) ψ.2⟩) =
        bosonicFockPoincareRep hm (euclid3DToPoincare R a) (ψ : BosonicFockHilbert m) :=
      congr_arg Subtype.val ((fockDomEquiv m).apply_symm_apply _)
    have h2 : fockDomEmbed m ((fockDomEquiv m).symm ψ) = (ψ : BosonicFockHilbert m) :=
      congr_arg Subtype.val ((fockDomEquiv m).apply_symm_apply ψ)
    exact calc fockDomEmbed m ((fockDomEquiv m).symm
          ⟨bosonicFockPoincareRep hm (euclid3DToPoincare R a) (ψ : BosonicFockHilbert m),
            bosonicFockDomain_poincare_inv hm (euclid3DToPoincare R a) ψ.2⟩)
        = bosonicFockPoincareRep hm (euclid3DToPoincare R a) (ψ : BosonicFockHilbert m) := h1
      _ = bosonicFockPoincareRep hm (euclid3DToPoincare R a) (fockDomEmbed m ((fockDomEquiv m).symm ψ)) :=
          congr_arg (bosonicFockPoincareRep hm (euclid3DToPoincare R a)) h2.symm
      _ = fockDomEmbed m (fockDomPoincareAct hm (euclid3DToPoincare R a) ((fockDomEquiv m).symm ψ)) :=
          bosonicFockPoincareRep_fockDomEmbed hm _ _
  let ψ' : bosonicFockDomain m :=
    ⟨bosonicFockPoincareRep hm (euclid3DToPoincare R a) (ψ : BosonicFockHilbert m),
      bosonicFockDomain_poincare_inv hm (euclid3DToPoincare R a) ψ.2⟩
  have hA : bosonicFockPoincareRep hm (euclid3DToPoincare R a) (freeScalarEqualTimeOp hm f ψ : BosonicFockHilbert m) =
      bosonicFockPoincareRep hm (euclid3DToPoincare R a)
        (fockDomEmbed m (freeScalarEqualTimeFock hm f ((fockDomEquiv m).symm ψ))) :=
    congr_arg (bosonicFockPoincareRep hm (euclid3DToPoincare R a)) (freeScalarEqualTimeOp_coe hm f ψ)
  have hB := fockDomPoincareAct_freeScalarEqualTimeFock hm R a f ((fockDomEquiv m).symm ψ)
  have hC : fockDomEmbed m (freeScalarEqualTimeFock hm (euclid3DTestAct R a f)
        (fockDomPoincareAct hm (euclid3DToPoincare R a) ((fockDomEquiv m).symm ψ))) =
      fockDomEmbed m (freeScalarEqualTimeFock hm (euclid3DTestAct R a f) ((fockDomEquiv m).symm ψ')) :=
    congr_arg (fun Φ => fockDomEmbed m (freeScalarEqualTimeFock hm (euclid3DTestAct R a f) Φ)) hsymm_u.symm
  have hD : fockDomEmbed m (freeScalarEqualTimeFock hm (euclid3DTestAct R a f) ((fockDomEquiv m).symm ψ')) =
      (freeScalarEqualTimeOp hm (euclid3DTestAct R a f) ψ' : BosonicFockHilbert m) :=
    (freeScalarEqualTimeOp_coe hm (euclid3DTestAct R a f) ψ').symm
  exact hA.trans (hB.trans (hC.trans hD))

/-- **Mandatory Non-Vacuous Sanity Witness (`freeScalarEqualTimeField`):**
The 4D free massive Klein–Gordon field (`freeScalarStandardWightmanField hm`, `m > 0`) satisfies
`EqualTimeScalarField4D`, with exact 3D Euclidean covariance and sharp-time `n`-point convergence
for every `n : ℕ`. -/
def freeScalarEqualTimeField {m : ℝ} (hm : 0 < m) :
    EqualTimeScalarField4D (freeScalarStandardWightmanField hm) where
  φ₀ := freeScalarEqualTimeOp hm
  euclid3D_covariant := freeScalarEqualTimeOp_euclid3D_covariant hm
  sharp_time_tendsto := fun n f => by
    have hvec := (freeScalar_sharp_time_fockWord_tendsto hm n f).2.2
    have hinner := (((continuous_const (y := bosonicFockVac m)).inner (𝕜 := ℂ) continuous_id).tendsto _).comp hvec
    rw [fockDomEmbed_freeScalarFockWord3D hm f] at hinner
    refine hinner.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp_apply, dif_pos hε]
    rw [fockDomEmbed_freeScalarFockWord4D hm]
    exact (wightmanDist_prodSchwartz (freeScalarStandardWightmanField hm)
      (fun _ => false) (fun _ => 0) _).symm

/-- Non-triviality sanity witness: the sharp-time free scalar 2-point function is strictly positive
on a compactly supported 3D smooth bump test function. -/
theorem freeScalarEqualTimeField_nontrivial {m : ℝ} (hm : 0 < m) :
    ∃ f : TestFn3D, equalTimeWightman (freeScalarEqualTimeField hm) 2 ![conjTestFn3D f, f] ≠ 0 := by
  let raw3 : (Fin 3 → ℝ) → ℝ := fun y => Real.smoothTransition (1 - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2))
  have hraw3_cd : ContDiff ℝ (⊤ : ℕ∞) raw3 :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (contDiff_const.sub (((((contDiff_apply ℝ ℝ (0 : Fin 3)).pow 2).add
        ((contDiff_apply ℝ ℝ (1 : Fin 3)).pow 2)).add ((contDiff_apply ℝ ℝ (2 : Fin 3)).pow 2))))
  have hraw3_zero : ∀ y : Fin 3 → ℝ, 1 ≤ ‖y‖ → raw3 y = 0 := fun y hy => by
    have hsq : 1 ≤ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
      have hex : ∃ i : Fin 3, 1 ≤ |y i| := by
        by_contra hall; push Not at hall
        exact (not_le_of_gt ((pi_norm_lt_iff zero_lt_one).mpr fun i => by simpa using hall i)) hy
      rcases hex with ⟨i, hi⟩
      have h1 : 1 ≤ y i ^ 2 := by rw [← sq_abs (y i)]; nlinarith [abs_nonneg (y i)]
      have h2 : y i ^ 2 ≤ ∑ j : Fin 3, y j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
      rw [Fin.sum_univ_three] at h2; linarith
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  let f : TestFn3D :=
    { toFun := fun y => (raw3 y : ℂ)
      smooth' := Complex.ofRealCLM.contDiff.comp hraw3_cd
      decay' := fun k n => by
        have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => (raw3 y : ℂ)) :=
          Complex.ofRealCLM.contDiff.comp hraw3_cd
        have hcont : Continuous fun y : Fin 3 → ℝ =>
            ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun z : Fin 3 → ℝ => (raw3 z : ℂ)) y‖ :=
          (continuous_norm.pow k).mul ((hcd.continuous_iteratedFDeriv (m := n) (WithTop.coe_le_coe.mpr le_top)).norm)
        obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin 3 → ℝ) 2).exists_bound_of_continuousOn hcont.continuousOn
        refine ⟨max C 0, fun y => ?_⟩
        by_cases hy : ‖y‖ ≤ 2
        · have hbd := hC y (by rwa [Metric.mem_closedBall, dist_zero_right])
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg y) k) (norm_nonneg _))] at hbd
          exact hbd.trans (le_max_left _ _)
        · push Not at hy
          have hev : (fun z : Fin 3 → ℝ => (raw3 z : ℂ)) =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
            Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds (show (1 : ℝ) < ‖y‖ by linarith))
              fun z hz => by simp [hraw3_zero z hz.le]
          rw [(hev.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
          exact le_max_right _ _ }
  refine ⟨f, fun hzero => ?_⟩
  have hreal_f : conjTestFn3D f = f := by
    ext y; change star (raw3 y : ℂ) = (raw3 y : ℂ); simp
  have hf2 : equalTimeWightman (freeScalarEqualTimeField hm) 2 ![conjTestFn3D f, f] =
      ⟪posShellLp3D hm f, posShellLp3D hm f⟫_ℂ := by
    have hword := (fockDomEmbed_freeScalarFockWord3D hm ![conjTestFn3D f, f]).symm
    change ⟪fockDomEmbed m (bosonVac m),
      (evalEqualTimeWordAux (freeScalarEqualTimeOp hm)
        ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ ![conjTestFn3D f, f] : BosonicFockHilbert m)⟫_ℂ = _
    rw [hword, fockDomEmbed_inner]
    change fockInner (onShellMeasure m) (bosonVac m)
      (freeScalarEqualTimeFock hm (conjTestFn3D f) (freeScalarEqualTimeFock hm f (bosonVac m))) = _
    rw [hreal_f]
    simp only [freeScalarEqualTimeFock, LinearMap.add_apply, annihilOp_vac, zero_add,
      fockInner_add_right, ← fockInner_createOp_left, fockInner_create_vac_create_vac,
      negShellLp3D, hreal_f]
    have hcr2 : fockInner (onShellMeasure m) (bosonVac m)
        (bosonCreate m (posShellLp3D hm f) (bosonCreate m (posShellLp3D hm f) (bosonVac m))) = 0 := by
      rw [← fockInner_annihilOp_left, annihilOp_vac, fockInner_zero_left]
    rw [hcr2, add_zero]
  rw [hf2, inner_self_eq_zero] at hzero
  have hae : (fun q : Fin 3 → ℝ => fourier3D f q) =ᵐ[onShellMeasure m] 0 := by
    filter_upwards [(memLp_fourier3D_onShell hm f).coeFn_toLp, Lp.ext_iff.mp hzero,
      Lp.coeFn_zero ℂ 2 (onShellMeasure m)] with q h1 h2 h3
    have h1' : posShellLp3D hm f q = fourier3D f q := h1
    rw [← h1', h2, h3]
  have hcont : Continuous (fourier3D f) := by
    rw [show fourier3D f = ⇑(fourier3DSchwartz f) from funext fun q => (fourier3DSchwartz_apply f q).symm]
    exact (fourier3DSchwartz f).continuous
  have hf0_pos : 0 < ∫ y : Fin 3 → ℝ, raw3 y :=
    hraw3_cd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt; exact hy (hraw3_zero y hgt.le))
      (fun _ => Real.smoothTransition.nonneg _) (x := 0)
      (by simp [raw3, Real.smoothTransition.one_of_one_le le_rfl])
  have hf0_ne : fourier3D f 0 ≠ 0 := by
    have h0 : fourier3D f 0 = ((∫ y : Fin 3 → ℝ, raw3 y : ℝ) : ℂ) := by
      unfold fourier3D; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      have hint : Integrable raw3 volume :=
        hraw3_cd.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun y hy => by
            rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt; exact hy (hraw3_zero y hgt.le))
      exact Complex.ofRealCLM.integral_comp_comm hint
    rw [h0]; exact Complex.ofReal_ne_zero.mpr hf0_pos.ne'
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne.preimage hcont) 0 hf0_ne
  have hmeas_pos : 0 < onShellMeasure m (Metric.ball 0 r) := by
    rw [onShellMeasure, lorentzInvMeasure, withDensity_apply _ Metric.isOpen_ball.measurableSet]
    have hsub : ∀ p ∈ Metric.ball (0 : Fin 3 → ℝ) r,
        ENNReal.ofReal (invEnergyDensity m (fun _ => r)) ≤ ENNReal.ofReal (invEnergyDensity m p) := fun p hp => by
      refine ENNReal.ofReal_le_ofReal ?_
      unfold invEnergyDensity massShellEnergy
      refine one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two)
      have hle (i : Fin 3) : p i ^ 2 ≤ r ^ 2 := by
        have hp_lt : ‖p‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hp
        have hi : |p i| < r := by simpa [Real.norm_eq_abs] using (norm_le_pi_norm p i).trans_lt hp_lt
        rw [← sq_abs (p i)]; nlinarith [abs_nonneg (p i)]
      simp only [Fin.sum_univ_three]; linarith [hle 0, hle 1, hle 2]
    have hpos_c : 0 < ENNReal.ofReal (invEnergyDensity m (fun _ => r)) :=
      ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm _)
    have hvol_pos : 0 < volume (Metric.ball (0 : Fin 3 → ℝ) r) := Metric.measure_ball_pos volume 0 hr_pos
    calc 0 < ENNReal.ofReal (invEnergyDensity m (fun _ => r)) * volume (Metric.ball (0 : Fin 3 → ℝ) r) :=
          ENNReal.mul_pos hpos_c.ne' hvol_pos.ne'
      _ = ∫⁻ _ in Metric.ball (0 : Fin 3 → ℝ) r, ENNReal.ofReal (invEnergyDensity m (fun _ => r)) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ p in Metric.ball (0 : Fin 3 → ℝ) r, ENNReal.ofReal (invEnergyDensity m p) :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet hsub
  have hzero_ball : onShellMeasure m (Metric.ball 0 r) = 0 :=
    measure_mono_null (fun q hq => hball hq) (ae_iff.mp hae)
  exact hmeas_pos.ne' hzero_ball

end
end SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D
