/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.FiniteTempModel
import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.LargeBetaDeconfinement
import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.SmallBetaConfinement
import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.SmallBetaPeriodicLimit

/-!
# 4D Finite-Temperature `ℤ_N` Polyakov-Loop Confinement-to-Deconfinement Transition (Master)

Unifies the complete machine-checked proof of the 4D finite-temperature confinement-to-deconfinement
phase transition for 4D `ℤ_N` (`N ≥ 2`) Wilson lattice gauge theory on `S¹_{N_τ} × Λ_3` at every
fixed temporal extent `N_τ ≥ 1`:

1. **Exact `ℤ_N` Center Symmetry & Finite-Box Vanishing (`FiniteTempModel.lean`):**
   for every `N_τ ≥ 1`, `N ≥ 2`, `β ∈ ℝ`, and spatial box `Λ_3`, global center shifts preserve
   every plaquette action while rotating `P(x) ↦ ω^k P(x)`, forcing `⟨P(x)⟩ = 0` identically under
   both free and periodic spatial boundary conditions.
2. **Small-`β` Confined Phase (`SmallBetaConfinement.lean`, `SmallBetaPeriodicLimit.lean`):**
   for every `0 ≤ β ≤ betaConf N` (`betaConf N = log(1 + 1 / (2^34 (N - 1)))`):
   - `freeExpect` and `perExpect` Polyakov two-point correlators converge as `L → ∞` to the same
     `ℤ³`-translation-invariant infinite-volume limit `freePolyakovTwoPtInf Nτ N β x y`;
   - exponential decay `‖⟨P(x) P(y)†⟩‖ ≤ 2^{24 N_τ + 1} · exp(-m_conf(β, N_τ, N) ‖x - y‖_1)`
     holds uniformly in `L` and in the infinite-volume limit, with explicit `N_τ`-linear lower
     bound on the Polyakov-loop correlation decay rate
     `m_conf(β, N_τ, N) = smallBetaDecayRateLowerBound Nτ N β = N_τ · (-log(qConf N β)) > 0`;
   - center symmetry remains unbroken even under symmetry-breaking cold BC `ω_k`:
     `coldMagInf Nτ N β = 0` and `coldPolyakovInf Nτ N β k x = 0`.
3. **Large-`β` Deconfined Phase & Spontaneous `ℤ_N` Breaking (`LargeBetaDeconfinement.lean`):**
   for every `β ≥ betaDeconf Nτ N`
   (`betaDeconf Nτ N = log(11059200 · N_τ · (N - 1)²) / (1 - cos(2π / N))`):
   - under cold BC `ω_k`, `Re(ω_k⁻¹ ⟨P(x)⟩_{B_L, ω_k}) ≥ 1/2` uniformly in `L`, giving
     `coldMagInf Nτ N β ≥ 1/2` and `N` pairwise distinct `ℤ³`-translation-invariant infinite-volume
     states `coldPolyakovInf Nτ N β k`;
   - under both symmetric free and periodic spatial BCs, uniform long-range order holds:
     `Re ⟨P(x) P(y)†⟩ ≥ 1/2` uniformly in `L` and spatial separation, and
     `freePolyakovTwoPtInfRe Nτ N β x y ≥ 1/2`.
4. **Critical Deconfinement Coupling (`criticalDeconfCoupling`):**
   the sharp order-parameter threshold `β_c(N_τ, N)` lies strictly in
   `[betaConf N, betaDeconf Nτ N]`, separating unbroken `coldMagInf = 0` (`β < β_c`) from broken
   `coldMagInf > 0` (`β > β_c`).
5. **Non-Vacuous Concrete Benchmarks:**
   explicit instantiations at `(N = 2, N_τ = 1)`, `(N = 2, N_τ = 2)`, `(N = 3, N_τ = 1)`, and
   `(N = 3, N_τ = 2)` at `β_small = 1 / 2^36` and `β_large = 20`.

## Scope

- All theorems in this directory apply strictly to the **4D abelian `ℤ_N` (`N ≥ 2`) Wilson lattice
  gauge theory** on `S¹_{N_τ} × Λ_3`; continuous non-abelian `SU(N)` gauge groups are not proved
  here.
- Fixing `N_τ ≥ 1` and varying the bare lattice coupling `β` is a **fixed-`N_τ` lattice phase
  transition** (not a continuum-limit physical temperature `T = 1 / (N_τ a(β))`).
- Dependence on `(N_τ, N)`:
  - `betaConf N = log(1 + 1 / (2^34 (N - 1)))` is independent of `N_τ` and scales as `O(1 / N)`;
  - the small-`β` correlation decay-rate lower bound
    `smallBetaDecayRateLowerBound Nτ N β = N_τ · (-log(qConf N β))` scales linearly in `N_τ` and
    as `N_τ |log β|` as `β → 0⁺`;
  - `betaDeconf Nτ N = log(11059200 · N_τ · (N - 1)²) / (1 - cos(2π / N))` grows logarithmically
    in `N_τ` and as `O(N² log N)` in `N`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real
open Filter

noncomputable section

/-! ### 1. Critical Deconfinement Coupling `β_c(N_τ, N)` -/

/-- Critical deconfinement coupling `β_c(N_τ, N) := inf { β ≥ 0 | coldMagInf Nτ N β > 0 }`. -/
def criticalDeconfCoupling (Nτ N : ℕ) [NeZero Nτ] [NeZero N] : ℝ :=
  sInf { β : ℝ | 0 ≤ β ∧ 0 < coldMagInf Nτ N β }

private lemma coldMagInf_nonneg {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ coldMagInf Nτ N β := by
  have h0 : coldMagInf Nτ N 0 = 0 :=
    coldMagInf_eq_zero_smallBeta hN le_rfl (betaConf_pos hN).le
  exact h0 ▸ coldMagInf_mono_beta hN le_rfl hβ

theorem criticalDeconfCoupling_mem_Icc {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N) :
    betaConf N ≤ criticalDeconfCoupling Nτ N ∧ criticalDeconfCoupling Nτ N ≤ betaDeconf Nτ N := by
  set S : Set ℝ := { β : ℝ | 0 ≤ β ∧ 0 < coldMagInf Nτ N β }
  have hMemDeconf : betaDeconf Nτ N ∈ S :=
    ⟨(betaDeconf_pos hN).le, lt_of_lt_of_le (by norm_num) (coldMagInf_ge_half hN le_rfl)⟩
  have hBdd : BddBelow S := ⟨0, fun _ h => h.1⟩
  refine ⟨le_csInf ⟨betaDeconf Nτ N, hMemDeconf⟩ fun β hβ => ?_, csInf_le hBdd hMemDeconf⟩
  by_contra hLt
  push Not at hLt
  have hZero := coldMagInf_eq_zero_smallBeta (Nτ := Nτ) (N := N) hN hβ.1 hLt.le
  linarith [hβ.2]

theorem coldMagInf_eq_zero_of_lt_critical {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (h0 : 0 ≤ β) (hLt : β < criticalDeconfCoupling Nτ N) :
    coldMagInf Nτ N β = 0 := by
  have hGe := coldMagInf_nonneg (Nτ := Nτ) (N := N) hN h0
  by_contra hne
  have hPos : 0 < coldMagInf Nτ N β := lt_of_le_of_ne hGe (Ne.symm hne)
  have hBdd : BddBelow { b : ℝ | 0 ≤ b ∧ 0 < coldMagInf Nτ N b } := ⟨0, fun _ h => h.1⟩
  have hLe : criticalDeconfCoupling Nτ N ≤ β := csInf_le hBdd ⟨h0, hPos⟩
  linarith

theorem coldMagInf_pos_of_gt_critical {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hGt : criticalDeconfCoupling Nτ N < β) :
    0 < coldMagInf Nτ N β := by
  set S : Set ℝ := { b : ℝ | 0 ≤ b ∧ 0 < coldMagInf Nτ N b }
  have hNe : S.Nonempty := ⟨betaDeconf Nτ N, (betaDeconf_pos hN).le,
    lt_of_lt_of_le (by norm_num) (coldMagInf_ge_half hN le_rfl)⟩
  rcases exists_lt_of_csInf_lt hNe hGt with ⟨β', hβ'S, hβ'Lt⟩
  exact lt_of_lt_of_le hβ'S.2 (coldMagInf_mono_beta hN hβ'S.1 hβ'Lt.le)

/-! ### 2. Master Unification Theorem -/

/-- **Master Theorem (4D Finite-Temperature `ℤ_N` Polyakov-Loop Confinement-to-Deconfinement
Phase Transition):**
for every fixed temporal extent `N_τ ≥ 1` and gauge group order `N ≥ 2`, on the 4D finite-temperature
`ℤ_N` Wilson lattice gauge theory (`S¹_{N_τ} × Λ_3`):
1. **Exact Center Symmetry & Finite-Box Vanishing:** `⟨P(x)⟩_{free, L} = 0` and
   `⟨P(x)⟩_{per, L} = 0` identically for every `β ∈ ℝ`, box size `L`, and site `x`.
2. **Small-`β` Confined Phase (`0 < β ≤ betaConf N`):**
   - both free-BC and periodic-BC Polyakov two-point correlators converge as `L → ∞` to the same
     `ℤ³`-translation-invariant infinite-volume correlator `freePolyakovTwoPtInf Nτ N β x y`;
   - `‖freePolyakovTwoPtInf Nτ N β x y‖ ≤ 2^{24 N_τ + 1} · exp(-smallBetaDecayRateLowerBound Nτ N β · ‖x - y‖_1)`
     with `smallBetaDecayRateLowerBound Nτ N β > 0`;
   - `coldMagInf Nτ N β = 0` and `coldPolyakovInf Nτ N β k x = 0` (unbroken center symmetry).
3. **Large-`β` Deconfined Phase (`β ≥ betaDeconf Nτ N`):**
   - `coldMagInf Nτ N β ≥ 1/2`, producing `N` pairwise distinct `ℤ³`-translation-invariant
     infinite-volume states `coldPolyakovInf Nτ N β k` (`k : ZMod N`);
   - uniform long-range order `freePolyakovTwoPtInfRe Nτ N β x y ≥ 1/2` and
     `Re ⟨P(x) P(y)†⟩_{per, L} ≥ 1/2` for every `L ≥ 1` and pair of sites.
4. **Critical Coupling Window:** `0 < betaConf N ≤ criticalDeconfCoupling Nτ N ≤ betaDeconf Nτ N`. -/
theorem finiteTemp_ZN_deconfinement_transition_4D (Nτ N : ℕ) [NeZero Nτ] [NeZero N] (hN : 2 ≤ N) :
    (∀ (L : ℕ) (β : ℝ) {x : SpatialSite}, x ∈ spatialBox L →
      freeExpect Nτ L N β (fun A => polyakovLoop A x) = 0) ∧
    (∀ (L : ℕ) [NeZero L] (β : ℝ) (x : TorusSite L),
      perExpect Nτ L N β (fun A => torusPolyakovLoop A x) = 0) ∧
    (0 < betaConf N ∧ betaConf N ≤ criticalDeconfCoupling Nτ N ∧
      criticalDeconfCoupling Nτ N ≤ betaDeconf Nτ N) ∧
    (∀ (β : ℝ), 0 < β → β ≤ betaConf N →
      0 < smallBetaDecayRateLowerBound Nτ N β ∧
      coldMagInf Nτ N β = 0 ∧
      (∀ (k : ZMod N) (x : SpatialSite), coldPolyakovInf Nτ N β k x = 0) ∧
      (∀ x y : SpatialSite,
        ‖freePolyakovTwoPtInf Nτ N β x y‖ ≤
          (2 : ℝ) ^ (24 * Nτ + 1) * Real.exp (-smallBetaDecayRateLowerBound Nτ N β * (l1Dist3 x y : ℝ))) ∧
      (∀ x y : SpatialSite,
        Tendsto (fun L : ℕ =>
          perExpect Nτ (L + 1) N β (fun A =>
            torusPolyakovLoop A (projSiteTorus (L + 1) x) *
              starRingEnd ℂ (torusPolyakovLoop A (projSiteTorus (L + 1) y))))
          atTop (nhds (freePolyakovTwoPtInf Nτ N β x y)))) ∧
    (∀ (β : ℝ), betaDeconf Nτ N ≤ β →
      1 / 2 ≤ coldMagInf Nτ N β ∧
      (∀ {k₁ k₂ : ZMod N}, k₁ ≠ k₂ → ∀ x : SpatialSite,
        coldPolyakovInf Nτ N β k₁ x ≠ coldPolyakovInf Nτ N β k₂ x) ∧
      (∀ x y : SpatialSite, 1 / 2 ≤ freePolyakovTwoPtInfRe Nτ N β x y) ∧
      (∀ (L : ℕ) [NeZero L] (x y : TorusSite L),
        1 / 2 ≤ (perExpect Nτ L N β (fun A =>
          torusPolyakovLoop A x * starRingEnd ℂ (torusPolyakovLoop A y))).re)) := by
  refine ⟨fun L β _ hx => freeExpect_polyakovLoop_eq_zero hN β hx,
    fun L _ β x => perExpect_polyakovLoop_eq_zero hN β x,
    ⟨betaConf_pos hN, criticalDeconfCoupling_mem_Icc hN⟩,
    fun β h0 h1 => ⟨smallBetaDecayRateLowerBound_pos hN h0 h1,
      coldMagInf_eq_zero_smallBeta hN h0.le h1,
      coldPolyakovInf_eq_zero_smallBeta hN h0.le h1,
      freePolyakovTwoPtInf_smallBeta_exp_decay hN h0 h1,
      tendsto_perExpect_polyakovTwoPt_smallBeta hN h0.le h1⟩,
    fun β hβ => ⟨coldMagInf_ge_half hN hβ,
      fun hne x => coldPolyakovInf_pairwise_distinct hN hβ hne x,
      freePolyakovTwoPtInfRe_ge_half hN hβ,
      fun L _ x y => perExpect_polyakovTwoPt_re_ge_half hN hβ x y⟩⟩

/-! ### 3. Concrete Non-Vacuous Benchmarks (`N ∈ {2, 3}`, `N_τ ∈ {1, 2}`) -/

private lemma betaSmall_le_betaConf {N : ℕ} (hN2 : 2 ≤ N) (hN3 : N ≤ 3) :
    (1 / 2 ^ 36 : ℝ) ≤ betaConf N := by
  unfold betaConf
  rw [← Real.log_exp (1 / 2 ^ 36 : ℝ)]
  refine Real.log_le_log (Real.exp_pos _) ?_
  have h1 : 1 - (1 / 2 ^ 36 : ℝ) ≤ Real.exp (-(1 / 2 ^ 36 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 ^ 36 : ℝ))]
  rw [Real.exp_neg] at h1
  have hExpLe : Real.exp (1 / 2 ^ 36 : ℝ) ≤ (1 - (1 / 2 ^ 36 : ℝ))⁻¹ := by
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 - (1 / 2 ^ 36 : ℝ)) h1
  have hNm1 : ((N - 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : N - 1 ≤ 2)
  have hNm1Pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hDiv : (1 : ℝ) / ((2 ^ 34 : ℝ) * 2) ≤ 1 / ((2 ^ 34 : ℝ) * ((N - 1 : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have hNum : (1 - (1 / 2 ^ 36 : ℝ))⁻¹ ≤ 1 + 1 / ((2 ^ 34 : ℝ) * 2) := by norm_num
  linarith

private lemma betaDeconf_le_twenty {Nτ N : ℕ} [NeZero Nτ]
    (hNτ : Nτ ≤ 2) (hN2 : 2 ≤ N) (hN3 : N ≤ 3) :
    betaDeconf Nτ N ≤ 20 := by
  unfold betaDeconf
  have hGapGe : (3 / 2 : ℝ) ≤ 1 - Real.cos (2 * Real.pi / (N : ℝ)) := by
    have hCases : N = 2 ∨ N = 3 := by omega
    rcases hCases with rfl | rfl
    · have : 2 * Real.pi / (2 : ℝ) = Real.pi := by ring
      rw [Nat.cast_ofNat, this, Real.cos_pi]; norm_num
    · rw [Nat.cast_ofNat, show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have hLogLe : Real.log (11059200 * (Nτ : ℝ) * ((N - 1 : ℕ) : ℝ) ^ 2) ≤ 27 := by
    rw [← Real.log_exp 27]
    refine Real.log_le_log (by
      have h1 : (0 : ℝ) < (Nτ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Nτ))
      have h2 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
      positivity) ?_
    have hE2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hPow : (2 : ℝ) ^ 27 ≤ Real.exp 27 := by
      have := pow_le_pow_left₀ (by norm_num) hE2 27
      simpa [← Real.exp_nat_mul] using this
    have hNτR : (Nτ : ℝ) ≤ 2 := by exact_mod_cast hNτ
    have hNm1R : ((N - 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : N - 1 ≤ 2)
    have hProd : 11059200 * (Nτ : ℝ) * ((N - 1 : ℕ) : ℝ) ^ 2 ≤ 11059200 * 2 * 2 ^ 2 := by
      have hNτ0 : (0 : ℝ) ≤ (Nτ : ℝ) := Nat.cast_nonneg _
      have hNm10 : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hNum : (11059200 : ℝ) * 2 * 2 ^ 2 ≤ (2 : ℝ) ^ 27 := by norm_num
    linarith
  have hGapPos : (0 : ℝ) < 1 - Real.cos (2 * Real.pi / (N : ℝ)) := by linarith
  rw [div_le_iff₀ hGapPos]
  linarith

/-- Non-vacuous witness: strict phase separation between `β_small = 1 / 2^36` (confined) and
`β_large = 20` (deconfined) for any `(N_τ, N)` with `N_τ ∈ {1, 2}` and `N ∈ {2, 3}`. -/
private lemma benchmark_phase_separation (Nτ N : ℕ) [NeZero Nτ] [NeZero N]
    (hNτ : Nτ ≤ 2) (hN2 : 2 ≤ N) (hN3 : N ≤ 3) :
    0 < smallBetaDecayRateLowerBound Nτ N (1 / 2 ^ 36) ∧
    coldMagInf Nτ N (1 / 2 ^ 36) = 0 ∧
    1 / 2 ≤ coldMagInf Nτ N 20 ∧
    (∀ x y : SpatialSite,
      ‖freePolyakovTwoPtInf Nτ N (1 / 2 ^ 36) x y‖ ≤
        (2 : ℝ) ^ (24 * Nτ + 1) *
          Real.exp (-smallBetaDecayRateLowerBound Nτ N (1 / 2 ^ 36) * (l1Dist3 x y : ℝ))) ∧
    (∀ x y : SpatialSite, 1 / 2 ≤ freePolyakovTwoPtInfRe Nτ N 20 x y) ∧
    (∀ {k₁ k₂ : ZMod N}, k₁ ≠ k₂ → ∀ x : SpatialSite,
      coldPolyakovInf Nτ N 20 k₁ x ≠ coldPolyakovInf Nτ N 20 k₂ x) := by
  have hSmall : (1 / 2 ^ 36 : ℝ) ≤ betaConf N := betaSmall_le_betaConf hN2 hN3
  have hLarge : betaDeconf Nτ N ≤ 20 := betaDeconf_le_twenty hNτ hN2 hN3
  have hPos : (0 : ℝ) < 1 / 2 ^ 36 := by norm_num
  exact ⟨smallBetaDecayRateLowerBound_pos hN2 hPos hSmall,
    coldMagInf_eq_zero_smallBeta hN2 hPos.le hSmall,
    coldMagInf_ge_half hN2 hLarge,
    freePolyakovTwoPtInf_smallBeta_exp_decay hN2 hPos hSmall,
    freePolyakovTwoPtInfRe_ge_half hN2 hLarge,
    fun hne x => coldPolyakovInf_pairwise_distinct hN2 hLarge hne x⟩

/-- Concrete non-vacuous benchmark for 4D finite-temperature `ℤ₂` LGT at `N_τ = 1`. -/
theorem benchmark_Z2_Ntau1 :
    0 < smallBetaDecayRateLowerBound 1 2 (1 / 2 ^ 36) ∧
    coldMagInf 1 2 (1 / 2 ^ 36) = 0 ∧
    1 / 2 ≤ coldMagInf 1 2 20 ∧
    (∀ x y : SpatialSite,
      ‖freePolyakovTwoPtInf 1 2 (1 / 2 ^ 36) x y‖ ≤
        (2 : ℝ) ^ 25 * Real.exp (-smallBetaDecayRateLowerBound 1 2 (1 / 2 ^ 36) * (l1Dist3 x y : ℝ))) ∧
    (∀ x y : SpatialSite, 1 / 2 ≤ freePolyakovTwoPtInfRe 1 2 20 x y) ∧
    coldPolyakovInf 1 2 20 0 0 ≠ coldPolyakovInf 1 2 20 1 0 := by
  rcases benchmark_phase_separation 1 2 (by omega) (by omega) (by omega) with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h3, by simpa using h4, h5, h6 (by decide) 0⟩

/-- Concrete non-vacuous benchmark for 4D finite-temperature `ℤ₂` LGT at `N_τ = 2`. -/
theorem benchmark_Z2_Ntau2 :
    0 < smallBetaDecayRateLowerBound 2 2 (1 / 2 ^ 36) ∧
    coldMagInf 2 2 (1 / 2 ^ 36) = 0 ∧
    1 / 2 ≤ coldMagInf 2 2 20 ∧
    (∀ x y : SpatialSite,
      ‖freePolyakovTwoPtInf 2 2 (1 / 2 ^ 36) x y‖ ≤
        (2 : ℝ) ^ 49 * Real.exp (-smallBetaDecayRateLowerBound 2 2 (1 / 2 ^ 36) * (l1Dist3 x y : ℝ))) ∧
    (∀ x y : SpatialSite, 1 / 2 ≤ freePolyakovTwoPtInfRe 2 2 20 x y) ∧
    coldPolyakovInf 2 2 20 0 0 ≠ coldPolyakovInf 2 2 20 1 0 := by
  rcases benchmark_phase_separation 2 2 (by omega) (by omega) (by omega) with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h3, by simpa using h4, h5, h6 (by decide) 0⟩

/-- Concrete non-vacuous benchmark for 4D finite-temperature `ℤ₃` LGT (`SU(3)` center) at `N_τ = 1`. -/
theorem benchmark_Z3_Ntau1 :
    0 < smallBetaDecayRateLowerBound 1 3 (1 / 2 ^ 36) ∧
    coldMagInf 1 3 (1 / 2 ^ 36) = 0 ∧
    1 / 2 ≤ coldMagInf 1 3 20 ∧
    (∀ x y : SpatialSite,
      ‖freePolyakovTwoPtInf 1 3 (1 / 2 ^ 36) x y‖ ≤
        (2 : ℝ) ^ 25 * Real.exp (-smallBetaDecayRateLowerBound 1 3 (1 / 2 ^ 36) * (l1Dist3 x y : ℝ))) ∧
    (∀ x y : SpatialSite, 1 / 2 ≤ freePolyakovTwoPtInfRe 1 3 20 x y) ∧
    coldPolyakovInf 1 3 20 0 0 ≠ coldPolyakovInf 1 3 20 1 0 ∧
    coldPolyakovInf 1 3 20 1 0 ≠ coldPolyakovInf 1 3 20 2 0 ∧
    coldPolyakovInf 1 3 20 0 0 ≠ coldPolyakovInf 1 3 20 2 0 := by
  rcases benchmark_phase_separation 1 3 (by omega) (by omega) (by omega) with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h3, by simpa using h4, h5, h6 (by decide) 0, h6 (by decide) 0, h6 (by decide) 0⟩

/-- Concrete non-vacuous benchmark for 4D finite-temperature `ℤ₃` LGT (`SU(3)` center) at `N_τ = 2`. -/
theorem benchmark_Z3_Ntau2 :
    0 < smallBetaDecayRateLowerBound 2 3 (1 / 2 ^ 36) ∧
    coldMagInf 2 3 (1 / 2 ^ 36) = 0 ∧
    1 / 2 ≤ coldMagInf 2 3 20 ∧
    (∀ x y : SpatialSite,
      ‖freePolyakovTwoPtInf 2 3 (1 / 2 ^ 36) x y‖ ≤
        (2 : ℝ) ^ 49 * Real.exp (-smallBetaDecayRateLowerBound 2 3 (1 / 2 ^ 36) * (l1Dist3 x y : ℝ))) ∧
    (∀ x y : SpatialSite, 1 / 2 ≤ freePolyakovTwoPtInfRe 2 3 20 x y) ∧
    coldPolyakovInf 2 3 20 0 0 ≠ coldPolyakovInf 2 3 20 1 0 ∧
    coldPolyakovInf 2 3 20 1 0 ≠ coldPolyakovInf 2 3 20 2 0 ∧
    coldPolyakovInf 2 3 20 0 0 ≠ coldPolyakovInf 2 3 20 2 0 := by
  rcases benchmark_phase_separation 2 3 (by omega) (by omega) (by omega) with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h3, by simpa using h4, h5, h6 (by decide) 0, h6 (by decide) 0, h6 (by decide) 0⟩

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
