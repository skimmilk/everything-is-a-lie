/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SmallBetaSUNShift
import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SmallBetaSUNPerLimit
import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.LargeBetaSUNStates

/-!
# 4D Finite-Temperature Continuous `SU(N)` Wilson Lattice Gauge Theory: Confinement-to-Deconfinement Phase Transition at Fixed `N_τ`

Master module assembling the machine-checked finite-temperature confinement-to-deconfinement phase
transition for continuous `SU(N)` (`N ≥ 2`) Wilson lattice gauge theory on `S¹_{N_τ} × Λ_3` at fixed
temporal extent `N_τ ≥ 1`, with anisotropic plaquette couplings `(β_t, β_s)` and **all spatial
plaquettes retained** throughout every estimate.

## Proved Results

1. **Exact `ℤ_N` Center Symmetry and Global Flat Non-Central Configuration (All `β_t, β_s ∈ ℝ`):**
   - Exact finite-box and finite-torus vanishing of the fundamental Polyakov loop:
     `⟨P(x)⟩_{free, L} = 0` (`sunFreeExpect_polyakovLoop_eq_zero`) and
     `⟨P(x)⟩_{per, L} = 0` (`sunPerExpect_polyakovLoop_eq_zero`).
   - Exact `ℤ_N` center covariance of cold-BC expectations (`sunColdExpect_polyakovLoop_sector`)
     and reality of two-point Polyakov correlators via charge conjugation.
   - Explicit global flat non-central torus configuration `flatNoncentralConfig` (`U_flat`,
     `flatNoncentralConfig_all_plaq_one_and_polyakov_zero`): attains `U_p = 1` on every plaquette
     (maximizing the Wilson action for all `β_t, β_s ≥ 0`, including isotropic `β_t = β_s = β`)
     while `W_x ∈ badRegion N (sectorRadius1 N)` and `P(x) = 0` at every site.

2. **Small-`β` Confined Phase (`0 ≤ β_t, β_s`, `0 < max β_t β_s ≤ sunBetaConf`, including isotropic
   `β_t = β_s = β`):**
   Proved via the high-temperature polymer cluster expansion on `S¹_{N_τ} × Λ_3`:
   - Uniform exponential decay of free-BC (`sunFreeExpect_polyakovTwoPt_smallBeta_exp_decay`) and
     periodic-BC (`sunPerExpect_polyakovTwoPt_smallBeta_exp_decay`) Polyakov two-point correlators,
     with an explicit `N_τ`-linear **lower bound on the Polyakov-loop correlation decay rate**
     `sunDecayRateLowerBound Nτ (max βt βs) > 0` (not claimed to equal the physical string tension).
   - Existence of a `ℤ³`-translation-invariant infinite-volume limit `sunFreePolyakovTwoPtInf`
     (`tendsto_sunFreeExpect_polyakovTwoPt`, `sunFreePolyakovTwoPtInf_shift`) to which periodic-BC
     correlators also converge (`tendsto_sunPerExpect_polyakovTwoPt_smallBeta`), preserving the
     exponential decay bound (`sunFreePolyakovTwoPtInf_exp_decay`).
   - Infinite-volume vanishing of symmetry-breaking cold-BC Polyakov expectations:
     `⟨P(x)⟩_{B_L, ω_k} → 0` as `L → ∞` (`tendsto_sunColdExpect_polyakovLoop_zero`).

3. **Large-`β_t` Anisotropic Deconfined Phase (`β_s ≥ 0`, `β_t ≥ sunBetaDeconf Nτ N βs`,
   `M ≥ 2 * N + 2`):**
   Proved via **anisotropic `(β_t, β_s)` spatial site-plane reflection-positivity chessboard
   inequalities and 3D plaquette-connected Peierls contour bounds with full spatial plaquettes
   retained** (this is a chessboard + Peierls contour proof, not the infrared-bound / Gaussian-domination
   method of Borgs–Seiler 1983):
   - **Uniform small-fluctuation and sector-separation bounds:** single-site off-central probability
     `ℙ(W_x ∈ badRegion) ≤ 1 / (16 * N)` (`sunPer_badSite_prob_le`) and two-site sector-disagreement
     probability `≤ 1 / (16 * N)` (`sunPer_diffSector_prob_le`), uniformly in spatial volume `M ≥ 2 * N + 2`.
   - **Uniform periodic long-range order:** `1 / 2 ≤ Re ⟨P(x) P(y)†⟩_{per, 2M}` for all
     `M ≥ 2 * N + 2`, `x, y ∈ (ZMod (2 * M))³` (`sunPerExpect_polyakovTwoPt_re_ge_half`).
   - **Spontaneous `ℤ_N` center-symmetry breaking without correlation-inequality monotonicity:**
     by sequential compactness on the countable product of Polyakov-loop monomials along a strictly
     increasing subsequence `M_n → ∞`, extracts `N` pairwise distinct, normalized, bounded,
     `ℤ³`-translation-invariant states `ω_k` (`k : ZMod N`) on the algebra of Polyakov loops
     satisfying `ω_k(P(x)) = ω^k ω_0(P(x))` and `1 / 2 ≤ Re(conj(ω^k) · ω_k(P(x)))` for every
     `x ∈ ℤ³` (`exists_N_distinct_translation_invariant_states`). Realization by a probability
     measure on all infinite-volume link variables and the infinite-volume Gibbs/DLR condition are
     not proved here.

## Coupling Region and Scope Boundaries

- **Anisotropic deconfinement regime:** Retaining all spatial plaquettes introduces an
  `exp(48 * N_τ * β_s)` factor against the algebraic `β_t^{-(N - 1)}` off-central suppression, so
  `sunBetaDeconf Nτ N βs` grows as `C(N_τ, N) * exp(48 * N_τ * β_s)` in `β_s`
  (`sunBetaDeconfBad_le_sunBetaDeconf`). The deconfined phase proved here therefore requires `β_t`
  large relative to `exp(48 * N_τ * β_s)`; the isotropic diagonal `β_t = β_s → ∞` is not covered by
  these chessboard/contour estimates.
- **Polyakov-loop algebra states vs. full-link Gibbs/DLR measures:** The extracted functionals `ω_k`
  are limiting states on the algebra of finite-support Polyakov-loop monomials; realization by a
  full-link infinite-volume probability measure and the infinite-volume Gibbs/DLR condition are not
  proved here.
- **Fixed-`N_τ` lattice result:** All statements are proved at fixed lattice temporal extent
  `N_τ ≥ 1` and lattice spacing `a = 1`. Nothing is claimed about the continuum limit
  `N_τ → ∞`, `β → ∞`, the intermediate coupling interval `(sunBetaConf, sunBetaDeconf Nτ N βs)`,
  or the order of the deconfinement transition.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory Filter
open scoped BigOperators Matrix Real

noncomputable section

/-- **Master Theorem: 4D Finite-Temperature Continuous `SU(N)` (`N ≥ 2`) Wilson Lattice Gauge Theory
Confinement-to-Deconfinement Phase Transition at Fixed `N_τ ≥ 1` (Full Spatial Plaquettes Retained).**

Packages:
1. Exact `ℤ_N` center symmetry (finite-box and finite-torus vanishing for all `β_t, β_s ∈ ℝ`) and
   the global flat non-central action maximizer `flatNoncentralConfig`;
2. Small-`β` confined phase (`0 ≤ β_t, β_s`, `0 < max β_t β_s ≤ sunBetaConf`): uniform exponential
   decay with `N_τ`-linear decay-rate lower bound `sunDecayRateLowerBound Nτ (max βt βs) > 0`,
   convergence of free-BC and periodic-BC correlators to the same `ℤ³`-translation-invariant
   infinite-volume limit, and cold-BC Polyakov-loop vanishing `⟨P(x)⟩_{B_L, ω_k} → 0`;
3. Large-`β_t` anisotropic deconfined phase (`β_s ≥ 0`, `β_t ≥ sunBetaDeconf Nτ N βs`, where
   `sunBetaDeconf` scales as `C(N_τ, N) * exp(48 * N_τ * β_s)`): uniform off-central suppression
   `ℙ(W_x ∈ badRegion) ≤ 1 / (16 * N)`, uniform periodic long-range order
   `Re ⟨P(x) P(y)†⟩_{per, 2M} ≥ 1 / 2` for all `M ≥ 2 * N + 2`, and sequential-compactness
   extraction of `N` pairwise distinct, normalized, bounded, `ℤ³`-translation-invariant states on
   the algebra of Polyakov loops with `Re(conj(ω^k) · ω_k(P(x))) ≥ 1 / 2` (realization by a
   full-link infinite-volume probability measure and the Gibbs/DLR condition are not proved here). -/
theorem finiteTempSUNDeconfinement4D_master (Nτ N : ℕ) [NeZero Nτ] [NeZero N] (hN : 2 ≤ N) :
    -- 1. Exact `ℤ_N` center symmetry & global flat non-central configuration (`U_flat`)
    (∀ (L : ℕ) (βt βs : ℝ) (x : SpatialSite), x ∈ spatialBox L →
      sunFreeExpect Nτ L N βt βs (fun U => sunPolyakovLoop N U x) = 0) ∧
    (∀ (L : ℕ) [NeZero L] (βt βs : ℝ) (x : TorusSite L),
      sunPerExpect Nτ L N βt βs (fun U => sunTorusPolyakovLoop N U x) = 0) ∧
    (∀ (L : ℕ) [NeZero L] (βt βs : ℝ), 0 ≤ βt → 0 ≤ βs →
      (∀ p : TorusPlaq Nτ L, sunTorusPlaqHol (flatNoncentralConfig Nτ L N hN) p = 1) ∧
      (∀ U : SUNTorusConfig Nτ L N,
        sunTorusAnisoWeight N βt βs U ≤ sunTorusAnisoWeight N βt βs (flatNoncentralConfig Nτ L N hN)) ∧
      (∀ x : TorusSite L, sunTorusPolyakovLoop N (flatNoncentralConfig Nτ L N hN) x = 0)) ∧
    -- 2. Small-`β` confined phase (`0 < max β_t β_s ≤ sunBetaConf`, including isotropic `β_t = β_s`)
    (0 < sunBetaConf ∧
      ∀ (βt βs : ℝ), 0 ≤ βt → 0 ≤ βs → 0 < max βt βs → max βt βs ≤ sunBetaConf →
        0 < sunDecayRateLowerBound Nτ (max βt βs) ∧
        (∀ x y : SpatialSite,
          Tendsto (fun L : ℕ => sunFreeExpect Nτ L N βt βs
            (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y)))
            atTop (nhds (sunFreePolyakovTwoPtInf Nτ N βt βs x y)) ∧
          Tendsto (fun L : ℕ =>
            haveI : NeZero (L + 1) := ⟨Nat.succ_ne_zero L⟩
            sunPerExpect Nτ (L + 1) N βt βs
              (fun U => sunTorusPolyakovLoop N U (projSiteTorus (L + 1) x) *
                starRingEnd ℂ (sunTorusPolyakovLoop N U (projSiteTorus (L + 1) y))))
            atTop (nhds (sunFreePolyakovTwoPtInf Nτ N βt βs x y)) ∧
          (∀ v : SpatialSite,
            sunFreePolyakovTwoPtInf Nτ N βt βs (shiftSite3 v x) (shiftSite3 v y) =
              sunFreePolyakovTwoPtInf Nτ N βt βs x y) ∧
          ‖sunFreePolyakovTwoPtInf Nτ N βt βs x y‖ ≤
            (2 : ℝ) ^ (24 * Nτ + 1) *
              Real.exp (-sunDecayRateLowerBound Nτ (max βt βs) * (l1Dist3 x y : ℝ))) ∧
        (∀ (k : ZMod N) (x : SpatialSite),
          Tendsto (fun L : ℕ => sunColdExpect Nτ L N βt βs k (fun U => sunPolyakovLoop N U x))
            atTop (nhds 0))) ∧
    -- 3. Large-`β_t` anisotropic deconfined phase (`β_s ≥ 0`, `β_t ≥ sunBetaDeconf Nτ N βs`)
    (∀ (βs : ℝ), 0 ≤ βs →
      1 ≤ sunBetaDeconf Nτ N βs ∧
      sunBetaDeconfBad Nτ N βs ≤ sunBetaDeconf Nτ N βs ∧
      ∀ (βt : ℝ), sunBetaDeconf Nτ N βs ≤ βt →
        (∀ (M : ℕ) [NeZero M], 2 * N + 2 ≤ M →
          (∀ x : TorusSite (2 * M),
            sunPerExpectR Nτ (2 * M) N βt βs
              ({ U | sunTorusPolyakovHol U x ∈ badRegion N (sectorRadius2 N) }.indicator 1) ≤
              1 / (16 * (N : ℝ))) ∧
          (∀ x y : TorusSite (2 * M),
            (1 / 2 : ℝ) ≤ (sunPerExpect Nτ (2 * M) N βt βs (fun U =>
              sunTorusPolyakovLoop N U x * starRingEnd ℂ (sunTorusPolyakovLoop N U y))).re)) ∧
        (∃ (φ : ℕ → ℕ) (ω : ZMod N → PolyakovMonomial → ℂ),
          StrictMono φ ∧
          (∀ k m, Tendsto (fun n =>
            haveI : NeZero (φ n + (2 * N + 2)) := ⟨by omega⟩
            sunSectorStateFinite Nτ (φ n + (2 * N + 2)) N βt βs k m) atTop (nhds (ω k m))) ∧
          (∀ k, ω k 0 = 1) ∧
          (∀ k m, ‖ω k m‖ ≤ 1) ∧
          (∀ k v m, ω k (shiftPolyakovMonomial v m) = ω k m) ∧
          (∀ k x, ω k (polyakovSingleMonomial x) = znChar N k * ω 0 (polyakovSingleMonomial x)) ∧
          (∀ k x, (1 / 2 : ℝ) ≤ (starRingEnd ℂ (znChar N k) * ω k (polyakovSingleMonomial x)).re) ∧
          (∀ j k : ZMod N, j ≠ k → ω j ≠ ω k))) := by
  refine ⟨fun L βt βs x hx => sunFreeExpect_polyakovLoop_eq_zero hN βt βs hx,
    fun L _ βt βs x => sunPerExpect_polyakovLoop_eq_zero hN βt βs x,
    fun L _ βt βs hβt hβs => ?_,
    ⟨sunBetaConf_pos, fun βt βs hβt hβs hPos hMax => ?_⟩,
    fun βs hβs => ⟨sunBetaDeconf_ge_one Nτ N βs, sunBetaDeconfBad_le_sunBetaDeconf Nτ N βs,
      fun βt hβt => ⟨fun M _ hM =>
        ⟨fun x => sunPer_badSite_prob_le hN hM hβs hβt x,
         fun x y => sunPerExpect_polyakovTwoPt_re_ge_half hN hM hβs hβt x y⟩,
        exists_N_distinct_translation_invariant_states hN hβs hβt⟩⟩⟩
  · have hFlat := flatNoncentralConfig_all_plaq_one_and_polyakov_zero Nτ L N hN hβt hβs
    exact ⟨hFlat.1, hFlat.2.1, hFlat.2.2.2⟩
  · exact ⟨sunDecayRateLowerBound_pos hPos hMax,
      fun x y => ⟨tendsto_sunFreeExpect_polyakovTwoPt hN hβt hβs hMax x y,
        tendsto_sunPerExpect_polyakovTwoPt_smallBeta hN hβt hβs hMax x y,
        fun v => sunFreePolyakovTwoPtInf_shift hN hβt hβs hMax x y v,
        sunFreePolyakovTwoPtInf_exp_decay hN hβt hβs hPos hMax x y⟩,
      fun k x => tendsto_sunColdExpect_polyakovLoop_zero hN hβt hβs hMax k x⟩

/-! ### Non-Vacuous Concrete Witnesses for `SU(2)` and `SU(3)` at `N_τ = 1, 2` -/

/-- Non-vacuous witness instantiating both the confined phase (`β_t = β_s = sunBetaConf / 2`)
and the anisotropic deconfined phase (`β_s = 1`, `β_t = sunBetaDeconf Nτ N 1`) for concrete
`(N_τ, N)`. -/
theorem witness_concrete_confined_and_deconfined (Nτ N : ℕ) [NeZero Nτ] [NeZero N] (hN : 2 ≤ N) :
    -- Confined isotropic point `β = sunBetaConf / 2`:
    (0 < sunDecayRateLowerBound Nτ (sunBetaConf / 2) ∧
      ∀ x y : SpatialSite,
        ‖sunFreePolyakovTwoPtInf Nτ N (sunBetaConf / 2) (sunBetaConf / 2) x y‖ ≤
          (2 : ℝ) ^ (24 * Nτ + 1) *
            Real.exp (-sunDecayRateLowerBound Nτ (sunBetaConf / 2) * (l1Dist3 x y : ℝ))) ∧
    -- Anisotropic deconfined point `(β_t, β_s) = (sunBetaDeconf Nτ N 1, 1)` with full spatial plaquettes:
    (1 ≤ sunBetaDeconf Nτ N 1 ∧
      (∀ (M : ℕ) [NeZero M], 2 * N + 2 ≤ M → ∀ x y : TorusSite (2 * M),
        (1 / 2 : ℝ) ≤ (sunPerExpect Nτ (2 * M) N (sunBetaDeconf Nτ N 1) 1 (fun U =>
          sunTorusPolyakovLoop N U x * starRingEnd ℂ (sunTorusPolyakovLoop N U y))).re) ∧
      (∃ (φ : ℕ → ℕ) (ω : ZMod N → PolyakovMonomial → ℂ),
        StrictMono φ ∧
        (∀ k m, Tendsto (fun n =>
          haveI : NeZero (φ n + (2 * N + 2)) := ⟨by omega⟩
          sunSectorStateFinite Nτ (φ n + (2 * N + 2)) N (sunBetaDeconf Nτ N 1) 1 k m)
          atTop (nhds (ω k m))) ∧
        (∀ k, ω k 0 = 1) ∧
        (∀ k m, ‖ω k m‖ ≤ 1) ∧
        (∀ k v m, ω k (shiftPolyakovMonomial v m) = ω k m) ∧
        (∀ k x, ω k (polyakovSingleMonomial x) = znChar N k * ω 0 (polyakovSingleMonomial x)) ∧
        (∀ k x, (1 / 2 : ℝ) ≤ (starRingEnd ℂ (znChar N k) * ω k (polyakovSingleMonomial x)).re) ∧
        (∀ j k : ZMod N, j ≠ k → ω j ≠ ω k))) := by
  have hConfPos : 0 < sunBetaConf / 2 := by linarith [sunBetaConf_pos]
  have hConfLe : sunBetaConf / 2 ≤ sunBetaConf := by linarith [sunBetaConf_pos]
  have hMaxEq : max (sunBetaConf / 2) (sunBetaConf / 2) = sunBetaConf / 2 := max_self _
  refine ⟨⟨sunDecayRateLowerBound_pos hConfPos hConfLe, fun x y => by
      have h := sunFreePolyakovTwoPtInf_exp_decay (Nτ := Nτ) (N := N) hN hConfPos.le hConfPos.le
        (by rwa [hMaxEq]) (by rwa [hMaxEq]) x y
      rwa [hMaxEq] at h⟩,
    sunBetaDeconf_ge_one Nτ N 1,
    fun M _ hM x y => sunPerExpect_polyakovTwoPt_re_ge_half hN hM zero_le_one le_rfl x y,
    exists_N_distinct_translation_invariant_states (Nτ := Nτ) (N := N) hN
      (βs := 1) (βt := sunBetaDeconf Nτ N 1) zero_le_one le_rfl⟩

/-- Non-vacuous witness for 4D finite-temperature `SU(2)` Wilson LGT at `N_τ = 1`. -/
theorem witness_SU2_Ntau1 :
    (0 < sunDecayRateLowerBound 1 (sunBetaConf / 2)) ∧
    (1 ≤ sunBetaDeconf 1 2 1) ∧
    (∃ (φ : ℕ → ℕ) (ω : ZMod 2 → PolyakovMonomial → ℂ),
      StrictMono φ ∧
      (∀ k m, Tendsto (fun n =>
        haveI : NeZero (φ n + (2 * 2 + 2)) := ⟨by omega⟩
        sunSectorStateFinite 1 (φ n + (2 * 2 + 2)) 2 (sunBetaDeconf 1 2 1) 1 k m)
        atTop (nhds (ω k m))) ∧
      (∀ k v m, ω k (shiftPolyakovMonomial v m) = ω k m) ∧
      (∀ k x, (1 / 2 : ℝ) ≤ (starRingEnd ℂ (znChar 2 k) * ω k (polyakovSingleMonomial x)).re) ∧
      ω 0 ≠ ω 1) := by
  have h := witness_concrete_confined_and_deconfined 1 2 (by omega)
  rcases h.2.2.2 with ⟨φ, ω, hMono, hLim, _, _, hS, _, hA, hD⟩
  exact ⟨h.1.1, h.2.1, φ, ω, hMono, hLim, hS, hA, hD 0 1 (by decide)⟩

/-- Non-vacuous witness for 4D finite-temperature `SU(2)` Wilson LGT at `N_τ = 2`. -/
theorem witness_SU2_Ntau2 :
    (0 < sunDecayRateLowerBound 2 (sunBetaConf / 2)) ∧
    (1 ≤ sunBetaDeconf 2 2 1) ∧
    (∃ (φ : ℕ → ℕ) (ω : ZMod 2 → PolyakovMonomial → ℂ),
      StrictMono φ ∧
      (∀ k m, Tendsto (fun n =>
        haveI : NeZero (φ n + (2 * 2 + 2)) := ⟨by omega⟩
        sunSectorStateFinite 2 (φ n + (2 * 2 + 2)) 2 (sunBetaDeconf 2 2 1) 1 k m)
        atTop (nhds (ω k m))) ∧
      (∀ k v m, ω k (shiftPolyakovMonomial v m) = ω k m) ∧
      (∀ k x, (1 / 2 : ℝ) ≤ (starRingEnd ℂ (znChar 2 k) * ω k (polyakovSingleMonomial x)).re) ∧
      ω 0 ≠ ω 1) := by
  have h := witness_concrete_confined_and_deconfined 2 2 (by omega)
  rcases h.2.2.2 with ⟨φ, ω, hMono, hLim, _, _, hS, _, hA, hD⟩
  exact ⟨h.1.1, h.2.1, φ, ω, hMono, hLim, hS, hA, hD 0 1 (by decide)⟩

/-- Non-vacuous witness for 4D finite-temperature `SU(3)` Wilson LGT at `N_τ = 1`. -/
theorem witness_SU3_Ntau1 :
    (0 < sunDecayRateLowerBound 1 (sunBetaConf / 2)) ∧
    (1 ≤ sunBetaDeconf 1 3 1) ∧
    (∃ (φ : ℕ → ℕ) (ω : ZMod 3 → PolyakovMonomial → ℂ),
      StrictMono φ ∧
      (∀ k m, Tendsto (fun n =>
        haveI : NeZero (φ n + (2 * 3 + 2)) := ⟨by omega⟩
        sunSectorStateFinite 1 (φ n + (2 * 3 + 2)) 3 (sunBetaDeconf 1 3 1) 1 k m)
        atTop (nhds (ω k m))) ∧
      (∀ k v m, ω k (shiftPolyakovMonomial v m) = ω k m) ∧
      (∀ k x, (1 / 2 : ℝ) ≤ (starRingEnd ℂ (znChar 3 k) * ω k (polyakovSingleMonomial x)).re) ∧
      ω 0 ≠ ω 1 ∧ ω 1 ≠ ω 2 ∧ ω 2 ≠ ω 0) := by
  have h := witness_concrete_confined_and_deconfined 1 3 (by omega)
  rcases h.2.2.2 with ⟨φ, ω, hMono, hLim, _, _, hS, _, hA, hD⟩
  exact ⟨h.1.1, h.2.1, φ, ω, hMono, hLim, hS, hA, hD 0 1 (by decide), hD 1 2 (by decide), hD 2 0 (by decide)⟩

/-- Non-vacuous witness for 4D finite-temperature `SU(3)` Wilson LGT at `N_τ = 2`. -/
theorem witness_SU3_Ntau2 :
    (0 < sunDecayRateLowerBound 2 (sunBetaConf / 2)) ∧
    (1 ≤ sunBetaDeconf 2 3 1) ∧
    (∃ (φ : ℕ → ℕ) (ω : ZMod 3 → PolyakovMonomial → ℂ),
      StrictMono φ ∧
      (∀ k m, Tendsto (fun n =>
        haveI : NeZero (φ n + (2 * 3 + 2)) := ⟨by omega⟩
        sunSectorStateFinite 2 (φ n + (2 * 3 + 2)) 3 (sunBetaDeconf 2 3 1) 1 k m)
        atTop (nhds (ω k m))) ∧
      (∀ k v m, ω k (shiftPolyakovMonomial v m) = ω k m) ∧
      (∀ k x, (1 / 2 : ℝ) ≤ (starRingEnd ℂ (znChar 3 k) * ω k (polyakovSingleMonomial x)).re) ∧
      ω 0 ≠ ω 1 ∧ ω 1 ≠ ω 2 ∧ ω 2 ≠ ω 0) := by
  have h := witness_concrete_confined_and_deconfined 2 3 (by omega)
  rcases h.2.2.2 with ⟨φ, ω, hMono, hLim, _, _, hS, _, hA, hD⟩
  exact ⟨h.1.1, h.2.1, φ, ω, hMono, hLim, hS, hA, hD 0 1 (by decide), hD 1 2 (by decide), hD 2 0 (by decide)⟩

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
