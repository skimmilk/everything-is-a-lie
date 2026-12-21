/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.SUN.D4ReflectionPositivity
import EverythingIsALie.LatticeGauge.SU2.D4TransferGap

/-!
# All-Rank 4D Finite-Volume `SU(N)` Wilson Transfer Operator: Doeblin Spectral-Gap Lower Bound & Vacuum

Instantiates the Birkhoff–Hopf / Doeblin Perron–Frobenius spectral-gap engine
(`LatticeSU2D4PerronFrobenius`, `LatticeSU2D4TransferGap`) on the all-rank 4D `SU(N)` Wilson
transfer kernel (`LatticeSUND4TransferKernel`) and unifies it with 4D `SU(N)` lattice
Osterwalder–Schrader reflection positivity (`LatticeSUND4ReflectionPositivity`) for **every
`CompactSU N`** (`N : ℕ`, in particular `N ≥ 2` and `SU(3)` QCD):

1. **4D `SU(N)` Perron–Frobenius Vacuum & Gauge Invariance:** Unique strictly positive continuous
   `L²`-normalized vacuum `wilsonVacuumSUN3D N β > 0` with simple top eigenvalue
   `wilsonTopEigSUN3D N β > 0`, exact 3D local gauge invariance `wilsonVacuumSUN3D_gauge_invariant`,
   and exact rank-1 projection at `β = 0`.
2. **Strict Finite-Volume Doeblin Spectral-Gap Lower Bound & Exponential Decay:** Explicit
   Doeblin spectral-gap lower bound `finiteVolGapLowerBoundSUN3D N β Lx Ly Lz > 0`
   (for `0 < N`, `β ≠ 0`, and nontrivial `(Lx, Ly, Lz)`), universal exponential decay on `φ₀^⊥`
   (`transferOpSUN3D_exists_strict_gap`), connected temporal correlator decay
   (`transferOpSUN3D_connected_correlator_exp_decay`), nonnegative subleading eigenvalue bounds
   `0 ≤ ev ≤ spectralContractionSUN3D * λ₀` (`transferOpSUN3D_subleading_eig_bounds`), and unified
   master theorem `lattice_suN_d4_transfer_gap_master`.
3. **Concrete `SU(3)` QCD Sanity Checks:** Verifies `N = 3` on a `1 × 1 × 1` spatial box at
   `β = 0` and `β = 1`, together with `N = 3` 4D OS reflection positivity.

**Scope boundary:** Strictly finite-volume 4D `SU(N)` lattice transfer operator, vacuum, Doeblin
spectral-gap lower bound, and OS reflection positivity for every `N : ℕ` and `β ≥ 0`. Here
`(m / M)² = exp(-4 N |β| (#plaquettes + #links))` vanishes exponentially with spatial volume:
this is a general Doeblin contraction bound for any strictly positive continuous kernel on a
compact space, not a Yang–Mills mass gap. The thermodynamic limit `L → ∞`, continuum scaling
`β → ∞`, and 4D Yang–Mills mass gap remain open.
-/

namespace EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Matrix Real InnerProductSpace

noncomputable section

/-! ### 1. 4D `SU(N)` Wilson Vacuum, Gauge Invariance, Doeblin Spectral-Gap Lower Bound & Decay -/

section WilsonTransferGapSUN4D
variable {N Lx Ly Lz : ℕ}

/-- Unique strictly positive `L²`-normalized Perron–Frobenius vacuum
`φ₀ ∈ C(SpatialConfigSUN3D N Lx Ly Lz, ℝ)` of `transferOpSUN3D N β`. -/
def wilsonVacuumSUN3D (N : ℕ) (β : ℝ) : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ) :=
  pfGroundState (spatialHaarSUN3D N Lx Ly Lz) (continuous_wilsonKernelSUN3D N β)
    (wilsonKernelSUNMin_pos N β Lx Ly Lz) (wilsonKernelSUNMin_le_wilsonKernelSUNMax N β Lx Ly Lz)
    (wilsonKernelSUNMin_le_wilsonKernelSUN3D N β) (wilsonKernelSUN3D_le_wilsonKernelSUNMax N β)

/-- Top Perron–Frobenius eigenvalue `λ₀(N, β, Lx, Ly, Lz) > 0` of `transferOpSUN3D N β`. -/
def wilsonTopEigSUN3D (N : ℕ) (β : ℝ) : ℝ :=
  pfTopEig (spatialHaarSUN3D N Lx Ly Lz) (continuous_wilsonKernelSUN3D N β)
    (wilsonKernelSUNMin_pos N β Lx Ly Lz) (wilsonKernelSUNMin_le_wilsonKernelSUNMax N β Lx Ly Lz)
    (wilsonKernelSUNMin_le_wilsonKernelSUN3D N β) (wilsonKernelSUN3D_le_wilsonKernelSUNMax N β)

/-- Uniform Doeblin spectral contraction factor `1 - (m / M)² ∈ [0, 1)`. -/
def spectralContractionSUN3D (N : ℕ) (β : ℝ) (Lx Ly Lz : ℕ) : ℝ :=
  1 - (wilsonKernelSUNMin N β Lx Ly Lz / wilsonKernelSUNMax N β Lx Ly Lz) ^ 2

/-- Explicit finite-volume 4D `SU(N)` Doeblin spectral-gap lower bound `-log (1 - (m / M)²)`. -/
def finiteVolGapLowerBoundSUN3D (N : ℕ) (β : ℝ) (Lx Ly Lz : ℕ) : ℝ :=
  -Real.log (spectralContractionSUN3D N β Lx Ly Lz)

theorem spectralContractionSUN3D_nonneg (N : ℕ) (β : ℝ) (Lx Ly Lz : ℕ) :
    0 ≤ spectralContractionSUN3D N β Lx Ly Lz := by
  unfold spectralContractionSUN3D
  have h1 := (div_le_one (wilsonKernelSUNMax_pos N β Lx Ly Lz)).mpr
    (wilsonKernelSUNMin_le_wilsonKernelSUNMax N β Lx Ly Lz)
  have h0 := div_pos (wilsonKernelSUNMin_pos N β Lx Ly Lz) (wilsonKernelSUNMax_pos N β Lx Ly Lz)
  nlinarith

theorem spectralContractionSUN3D_lt_one (N : ℕ) (β : ℝ) (Lx Ly Lz : ℕ) :
    spectralContractionSUN3D N β Lx Ly Lz < 1 := by
  unfold spectralContractionSUN3D
  linarith [pow_pos (div_pos (wilsonKernelSUNMin_pos N β Lx Ly Lz)
    (wilsonKernelSUNMax_pos N β Lx Ly Lz)) 2]

theorem spectralContractionSUN3D_pos {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : β ≠ 0)
    (hL : 0 < Lx ∨ 0 < Ly ∨ 0 < Lz) : 0 < spectralContractionSUN3D N β Lx Ly Lz := by
  unfold spectralContractionSUN3D
  have hlt := (div_lt_one (wilsonKernelSUNMax_pos N β Lx Ly Lz)).mpr
    (wilsonKernelSUNMin_lt_wilsonKernelSUNMax hN hβ hL)
  have h0 := div_pos (wilsonKernelSUNMin_pos N β Lx Ly Lz) (wilsonKernelSUNMax_pos N β Lx Ly Lz)
  nlinarith

/-- Strict positivity of the Doeblin spectral-gap lower bound `finiteVolGapLowerBoundSUN3D`
for every `N ≥ 1`, nonzero `β`, and nontrivial `(Lx, Ly, Lz)`. -/
theorem finiteVolGapLowerBoundSUN3D_pos {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : β ≠ 0)
    (hL : 0 < Lx ∨ 0 < Ly ∨ 0 < Lz) : 0 < finiteVolGapLowerBoundSUN3D N β Lx Ly Lz :=
  neg_pos.mpr (Real.log_neg (spectralContractionSUN3D_pos hN hβ hL)
    (spectralContractionSUN3D_lt_one N β Lx Ly Lz))

theorem exp_neg_finiteVolGapLowerBoundSUN3D {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : β ≠ 0)
    (hL : 0 < Lx ∨ 0 < Ly ∨ 0 < Lz) (n : ℕ) :
    Real.exp (-((n : ℝ) * finiteVolGapLowerBoundSUN3D N β Lx Ly Lz)) =
      (spectralContractionSUN3D N β Lx Ly Lz) ^ n := by
  unfold finiteVolGapLowerBoundSUN3D
  rw [show -((n : ℝ) * -Real.log (spectralContractionSUN3D N β Lx Ly Lz)) =
      (n : ℝ) * Real.log (spectralContractionSUN3D N β Lx Ly Lz) by ring,
    Real.exp_nat_mul, Real.exp_log (spectralContractionSUN3D_pos hN hβ hL)]

theorem wilsonVacuumSUN3D_pos (N : ℕ) (β : ℝ) (U : SpatialConfigSUN3D N Lx Ly Lz) :
    0 < wilsonVacuumSUN3D N β U := pfGroundState_pos _ _ _ _ _ _ U

theorem wilsonVacuumSUN3D_norm_sq (N : ℕ) (β : ℝ) :
    ∫ U, (wilsonVacuumSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β U) ^ 2
      ∂(spatialHaarSUN3D N Lx Ly Lz) = 1 := pfGroundState_norm_sq _ _ _ _ _ _

theorem wilsonTopEigSUN3D_bounds (N : ℕ) (β : ℝ) :
    wilsonKernelSUNMin N β Lx Ly Lz ≤ wilsonTopEigSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β ∧
      wilsonTopEigSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β ≤ wilsonKernelSUNMax N β Lx Ly Lz :=
  pfTopEig_bounds _ _ _ _ _ _

theorem wilsonVacuumSUN3D_eig (N : ℕ) (β : ℝ) :
    transferOpSUN3D N β (wilsonVacuumSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β) =
      wilsonTopEigSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β • wilsonVacuumSUN3D N β :=
  pfGroundState_eig _ _ _ _ _ _

theorem wilsonVacuumSUN3D_unique_pos (N : ℕ) (β : ℝ) {ψ : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ)}
    {ev : ℝ} (hψ_pos : ∀ U, 0 < ψ U)
    (hψ_norm : ∫ U, (ψ U) ^ 2 ∂(spatialHaarSUN3D N Lx Ly Lz) = 1)
    (heig : transferOpSUN3D N β ψ = ev • ψ) :
    ψ = wilsonVacuumSUN3D N β ∧ ev = wilsonTopEigSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β :=
  pfGroundState_unique_pos _ _ (wilsonKernelSUN3D_symm N β) _ _ _ _ hψ_pos hψ_norm heig

theorem wilsonTopEigSUN3D_simple (N : ℕ) (β : ℝ) {ψ : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ)}
    (heig : transferOpSUN3D N β ψ = wilsonTopEigSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β • ψ) :
    ψ = (∫ U, ψ U * wilsonVacuumSUN3D N β U ∂(spatialHaarSUN3D N Lx Ly Lz)) •
      wilsonVacuumSUN3D N β :=
  pfTopEig_simple _ _ (wilsonKernelSUN3D_symm N β) _ _ _ _ heig

/-- **Exact Local 3D Gauge Invariance of the `SU(N)` Perron–Frobenius Vacuum:**
`φ₀(g · U) = φ₀(U)` for every local 3D gauge transformation `g : Site3D → CompactSU N`. -/
theorem wilsonVacuumSUN3D_gauge_invariant (N : ℕ) (β : ℝ) (g : Site3D Lx Ly Lz → CompactSU N)
    (U : SpatialConfigSUN3D N Lx Ly Lz) :
    wilsonVacuumSUN3D N β (spatialGaugeActSUN3D N g U) = wilsonVacuumSUN3D N β U := by
  let ψ : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ) :=
    (wilsonVacuumSUN3D N β).comp ⟨spatialGaugeActSUN3D N g, spatialGaugeActSUN3D_continuous N g⟩
  have hψ_pos : ∀ W, 0 < ψ W := fun W => wilsonVacuumSUN3D_pos N β _
  have hψ_norm : ∫ W, (ψ W) ^ 2 ∂(spatialHaarSUN3D N Lx Ly Lz) = 1 := by
    have hmp := mp_integral_comp (measurePreserving_spatialGaugeActSUN3D N g)
      (g := fun W => (wilsonVacuumSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β W) ^ 2)
      ((wilsonVacuumSUN3D N β).continuous.pow 2)
    exact hmp.trans (wilsonVacuumSUN3D_norm_sq N β)
  have hψ_eig : transferOpSUN3D N β ψ =
      wilsonTopEigSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β • ψ := by
    ext W
    change ∫ V, wilsonKernelSUN3D N β W V * wilsonVacuumSUN3D N β (spatialGaugeActSUN3D N g V)
      ∂(spatialHaarSUN3D N Lx Ly Lz) =
      wilsonTopEigSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β *
        wilsonVacuumSUN3D N β (spatialGaugeActSUN3D N g W)
    have hK : ∀ V, wilsonKernelSUN3D N β W V =
        wilsonKernelSUN3D N β (spatialGaugeActSUN3D N g W) (spatialGaugeActSUN3D N g V) := fun V =>
      (wilsonKernelSUN3D_gauge_invariant N β g W V).symm
    simp_rw [hK]
    have hmp := mp_integral_comp (measurePreserving_spatialGaugeActSUN3D N g)
      (g := fun V => wilsonKernelSUN3D N β (spatialGaugeActSUN3D N g W) V *
        wilsonVacuumSUN3D N β V)
      (((continuous_wilsonKernelSUN3D N β).comp (continuous_const.prodMk continuous_id)).mul
        (wilsonVacuumSUN3D N β).continuous)
    rw [hmp]
    exact congrArg (fun f : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ) => f (spatialGaugeActSUN3D N g W))
      (wilsonVacuumSUN3D_eig N β)
  exact congrArg (fun f : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ) => f U)
    (wilsonVacuumSUN3D_unique_pos N β hψ_pos hψ_norm hψ_eig).1

/-- **Exact `β = 0` Rank-1 Behavior:** `transferOpSUN3D N 0` projects onto constants, `φ₀ ≡ 1`, `λ₀ = 1`, `T_0 f = 0` on `1^⊥`. -/
theorem transferOpSUN3D_beta_zero_apply (N : ℕ) (f : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ))
    (U : SpatialConfigSUN3D N Lx Ly Lz) :
    transferOpSUN3D N 0 f U = ∫ V, f V ∂(spatialHaarSUN3D N Lx Ly Lz) := by
  simp [transferOpSUN3D_apply, wilsonKernelSUN3D_beta_zero]

theorem wilsonVacuumSUN3D_beta_zero (N : ℕ) :
    wilsonVacuumSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N 0 = 1 ∧
      wilsonTopEigSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N 0 = 1 := by
  have h := wilsonVacuumSUN3D_unique_pos (Lx := Lx) (Ly := Ly) (Lz := Lz) N 0
    (ψ := (1 : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ))) (ev := 1)
    (fun _ => zero_lt_one) (by simp) (by ext U; simp [wilsonKernelSUN3D_beta_zero])
  exact ⟨h.1.symm, h.2.symm⟩

theorem transferOpSUN3D_beta_zero_orth (N : ℕ) {f : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ)}
    (horth : ∫ U, f U * wilsonVacuumSUN3D N 0 U ∂(spatialHaarSUN3D N Lx Ly Lz) = 0) :
    transferOpSUN3D N 0 f = 0 := by
  rw [(wilsonVacuumSUN3D_beta_zero N).1] at horth
  ext U; simp only [transferOpSUN3D_beta_zero_apply, ContinuousMap.zero_apply]; simpa using horth

/-- **Strict Finite-Volume Spectral Contraction on `φ₀^⊥`** for every `N : ℕ`, `β : ℝ`, and finite `(Lx, Ly, Lz)`. -/
theorem transferOpSUN3D_orth_contraction (N : ℕ) (β : ℝ) {f : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ)}
    (horth : ∫ U, f U * wilsonVacuumSUN3D N β U ∂(spatialHaarSUN3D N Lx Ly Lz) = 0) (n : ℕ) :
    Real.sqrt (∫ U, ((transferOpSUN3D N β)^[n] f U) ^ 2 ∂(spatialHaarSUN3D N Lx Ly Lz)) ≤
      (spectralContractionSUN3D N β Lx Ly Lz) ^ n *
        (wilsonTopEigSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β) ^ n *
        Real.sqrt (∫ U, (f U) ^ 2 ∂(spatialHaarSUN3D N Lx Ly Lz)) :=
  kernelOpC_iterate_decay _ _ (wilsonKernelSUN3D_symm N β) _ _ _ _ horth n

/-- **Universal Strictly Positive Finite-Volume Decay Rate** for ALL `N : ℕ`, ALL `β : ℝ`, and ALL finite `(Lx, Ly, Lz)`. -/
theorem transferOpSUN3D_exists_strict_gap (N : ℕ) (β : ℝ) :
    ∃ γ > 0, ∀ f : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ),
      (∫ U, f U * wilsonVacuumSUN3D N β U ∂(spatialHaarSUN3D N Lx Ly Lz) = 0) →
      ∀ n : ℕ, Real.sqrt (∫ U, ((transferOpSUN3D N β)^[n] f U) ^ 2 ∂(spatialHaarSUN3D N Lx Ly Lz)) ≤
        Real.exp (-((n : ℝ) * γ)) * (wilsonTopEigSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β) ^ n *
          Real.sqrt (∫ U, (f U) ^ 2 ∂(spatialHaarSUN3D N Lx Ly Lz)) := by
  by_cases hpos : 0 < spectralContractionSUN3D N β Lx Ly Lz
  · refine ⟨finiteVolGapLowerBoundSUN3D N β Lx Ly Lz,
      neg_pos.mpr (Real.log_neg hpos (spectralContractionSUN3D_lt_one N β Lx Ly Lz)), fun f horth n => ?_⟩
    rw [show Real.exp (-((n : ℝ) * finiteVolGapLowerBoundSUN3D N β Lx Ly Lz)) =
        (spectralContractionSUN3D N β Lx Ly Lz) ^ n by
      unfold finiteVolGapLowerBoundSUN3D
      rw [show -((n : ℝ) * -Real.log (spectralContractionSUN3D N β Lx Ly Lz)) =
          (n : ℝ) * Real.log (spectralContractionSUN3D N β Lx Ly Lz) by ring,
        Real.exp_nat_mul, Real.exp_log hpos]]
    exact transferOpSUN3D_orth_contraction N β horth n
  · have hzero : spectralContractionSUN3D N β Lx Ly Lz = 0 :=
      le_antisymm (not_lt.mp hpos) (spectralContractionSUN3D_nonneg N β Lx Ly Lz)
    refine ⟨1, zero_lt_one, fun f horth n => ?_⟩
    have hdec := transferOpSUN3D_orth_contraction N β horth n
    rw [hzero] at hdec
    cases n with
    | zero => simp at hdec ⊢
    | succ k =>
      simp only [zero_pow (Nat.succ_ne_zero k), zero_mul] at hdec
      have hlam : 0 ≤ wilsonTopEigSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β :=
        (lt_of_lt_of_le (wilsonKernelSUNMin_pos N β Lx Ly Lz) (wilsonTopEigSUN3D_bounds N β).1).le
      exact hdec.trans (by positivity)

/-- **Exponential Decay of Connected Temporal Correlators** with explicit Doeblin lower bound
`finiteVolGapLowerBoundSUN3D N β Lx Ly Lz > 0` for every `N ≥ 1`, `β ≠ 0`, and nontrivial `(Lx, Ly, Lz)`. -/
theorem transferOpSUN3D_connected_correlator_exp_decay {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : β ≠ 0)
    (hL : 0 < Lx ∨ 0 < Ly ∨ 0 < Lz) (f : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ))
    {g : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ)}
    (horth : ∫ U, g U * wilsonVacuumSUN3D N β U ∂(spatialHaarSUN3D N Lx Ly Lz) = 0) (n : ℕ) :
    |∫ U, f U * ((transferOpSUN3D N β)^[n] g U) ∂(spatialHaarSUN3D N Lx Ly Lz)| /
        (wilsonTopEigSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β) ^ n ≤
      Real.exp (-((n : ℝ) * finiteVolGapLowerBoundSUN3D N β Lx Ly Lz)) *
        Real.sqrt (∫ U, (f U) ^ 2 ∂(spatialHaarSUN3D N Lx Ly Lz)) *
        Real.sqrt (∫ U, (g U) ^ 2 ∂(spatialHaarSUN3D N Lx Ly Lz)) := by
  rw [exp_neg_finiteVolGapLowerBoundSUN3D hN hβ hL n]
  exact kernelOpC_connected_correlator_decay _ _ (wilsonKernelSUN3D_symm N β) _ _ _ _ f horth n

private lemma continuous_eq_zero_of_integral_sq_zero_suN {f : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ)}
    (h0 : ∫ U, (f U) ^ 2 ∂(spatialHaarSUN3D N Lx Ly Lz) = 0) : f = 0 := by
  ext x; by_contra hne
  have hpos : 0 < (f x) ^ 2 := sq_pos_of_ne_zero hne
  let S : Set (SpatialConfigSUN3D N Lx Ly Lz) := {y | (f x) ^ 2 / 2 < (f y) ^ 2}
  have hS_open : IsOpen S := isOpen_lt continuous_const (f.continuous.pow 2)
  have hxS : x ∈ S := show (f x) ^ 2 / 2 < (f x) ^ 2 by linarith
  have hS_meas : spatialHaarSUN3D N Lx Ly Lz S ≠ 0 :=
    hS_open.measure_ne_zero (spatialHaarSUN3D N Lx Ly Lz) ⟨x, hxS⟩
  have hS_real_pos : 0 < (spatialHaarSUN3D N Lx Ly Lz).real S := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.mpr hS_meas, measure_lt_top _ S⟩
  have hmono : ∫ y, S.indicator (fun _ => (f x) ^ 2 / 2) y ∂(spatialHaarSUN3D N Lx Ly Lz) ≤
      ∫ y, (f y) ^ 2 ∂(spatialHaarSUN3D N Lx Ly Lz) :=
    integral_mono ((integrable_const _).indicator hS_open.measurableSet)
      (integrable_of_continuous_compact (f.continuous.pow 2)) fun y => by
        by_cases hy : y ∈ S
        · rw [Set.indicator_of_mem hy]; exact (show (f x) ^ 2 / 2 < (f y) ^ 2 from hy).le
        · rw [Set.indicator_of_notMem hy]; exact sq_nonneg _
  rw [integral_indicator_const _ hS_open.measurableSet, smul_eq_mul, h0] at hmono
  nlinarith

/-- **Exact Nonnegative Subleading Eigenvalue Gap (`β ≥ 0`):** every eigenvalue `ev ≠ λ₀` of
`transferOpSUN3D N β` satisfies `0 ≤ ev ≤ spectralContractionSUN3D N β Lx Ly Lz * λ₀ < λ₀`. -/
theorem transferOpSUN3D_subleading_eig_bounds (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {ψ : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ)} {ev : ℝ} (hψ : ψ ≠ 0)
    (heig : transferOpSUN3D N β ψ = ev • ψ)
    (hne : ev ≠ wilsonTopEigSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β) :
    0 ≤ ev ∧
      ev ≤ spectralContractionSUN3D N β Lx Ly Lz *
        wilsonTopEigSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β := by
  have habs := kernelOpC_subleading_eig_le _ _ (wilsonKernelSUN3D_symm N β) _ _ _ _ hψ heig hne
  have hpd := transferOpSUN3D_pos_def N hβ ψ; rw [heig] at hpd
  have heq : (∫ U, ψ U * (ev • ψ) U ∂(spatialHaarSUN3D N Lx Ly Lz)) =
      ev * ∫ U, (ψ U) ^ 2 ∂(spatialHaarSUN3D N Lx Ly Lz) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
      change ψ U * (ev * ψ U) = _; ring)
  rw [heq] at hpd
  have hnorm_pos : 0 < ∫ U, (ψ U) ^ 2 ∂(spatialHaarSUN3D N Lx Ly Lz) :=
    lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _)
      (fun h0 => hψ (continuous_eq_zero_of_integral_sq_zero_suN h0.symm))
  exact ⟨nonneg_of_mul_nonneg_left hpd hnorm_pos, (le_abs_self ev).trans habs⟩

/-- **Master Theorem: All-Rank 4D Finite-Volume `SU(N)` Wilson Transfer Operator, Vacuum,
Gauge Invariance, Doeblin Spectral-Gap Lower Bound & 4D OS Reflection Positivity.** -/
theorem lattice_suN_d4_transfer_gap_master (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (∀ f g : Lp ℝ 2 (spatialHaarSUN3D N Lx Ly Lz),
      ⟪f, transferOpL2_SUN3D N β g⟫_ℝ = ⟪transferOpL2_SUN3D N β f, g⟫_ℝ) ∧
    (∀ f : Lp ℝ 2 (spatialHaarSUN3D N Lx Ly Lz), 0 ≤ ⟪f, transferOpL2_SUN3D N β f⟫_ℝ) ∧
    (∀ f : Lp ℝ 2 (spatialHaarSUN3D N Lx Ly Lz),
      ‖transferOpL2_SUN3D N β f‖ ≤ wilsonKernelSUNMax N β Lx Ly Lz * ‖f‖) ∧
    (∀ U, 0 < wilsonVacuumSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β U) ∧
    (∫ U, (wilsonVacuumSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β U) ^ 2
      ∂(spatialHaarSUN3D N Lx Ly Lz) = 1) ∧
    (transferOpSUN3D N β (wilsonVacuumSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β) =
      wilsonTopEigSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β • wilsonVacuumSUN3D N β) ∧
    (∀ g U, wilsonVacuumSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β (spatialGaugeActSUN3D N g U) =
      wilsonVacuumSUN3D N β U) ∧
    (spectralContractionSUN3D N β Lx Ly Lz < 1) ∧
    (∃ γ > 0, ∀ f : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ),
      (∫ U, f U * wilsonVacuumSUN3D N β U ∂(spatialHaarSUN3D N Lx Ly Lz) = 0) →
      ∀ n : ℕ, Real.sqrt (∫ U, ((transferOpSUN3D N β)^[n] f U) ^ 2 ∂(spatialHaarSUN3D N Lx Ly Lz)) ≤
        Real.exp (-((n : ℝ) * γ)) * (wilsonTopEigSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β) ^ n *
          Real.sqrt (∫ U, (f U) ^ 2 ∂(spatialHaarSUN3D N Lx Ly Lz))) ∧
    (∀ (T : ℕ) (F : SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ),
      Continuous F → SupportedInPosHalfSUN4D F → 0 ≤ osExpectSUN_4D N β F F) :=
  ⟨transferOpL2_SUN3D_symm N β, transferOpL2_SUN3D_pos_def N hβ, transferOpL2_SUN3D_norm_le N β,
   wilsonVacuumSUN3D_pos N β, wilsonVacuumSUN3D_norm_sq N β, wilsonVacuumSUN3D_eig N β,
   wilsonVacuumSUN3D_gauge_invariant N β, spectralContractionSUN3D_lt_one N β Lx Ly Lz,
   transferOpSUN3D_exists_strict_gap N β,
   fun _ _ hFc hFs => suN_4d_os_reflection_positivity N hβ hFc hFs⟩

end WilsonTransferGapSUN4D

/-! ### 2. Concrete `SU(3)` QCD Sanity Checks (`N = 3`, `1 × 1 × 1` Spatial Box) -/

/-- Concrete `N = 3` (`SU(3)` QCD) sanity check on a `1 × 1 × 1` spatial box at `β = 0`
(exact rank-1 projection) and `β = 1` (strict finite-volume Doeblin spectral-gap lower bound
`finiteVolGapLowerBoundSUN3D > 0`), plus 4D `SU(3)` OS reflection positivity. -/
example :
    wilsonVacuumSUN3D (Lx := 1) (Ly := 1) (Lz := 1) 3 0 = 1 ∧
    wilsonTopEigSUN3D (Lx := 1) (Ly := 1) (Lz := 1) 3 0 = 1 ∧
    0 < finiteVolGapLowerBoundSUN3D 3 1 1 1 1 ∧
    spectralContractionSUN3D 3 1 1 1 1 < 1 ∧
    0 ≤ osExpectSUN_4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 0) 3 1 (fun _ => 1) (fun _ => 1) :=
  ⟨(wilsonVacuumSUN3D_beta_zero 3).1, (wilsonVacuumSUN3D_beta_zero 3).2,
   finiteVolGapLowerBoundSUN3D_pos (by decide) (by norm_num) (Or.inl Nat.zero_lt_one),
   spectralContractionSUN3D_lt_one 3 1 1 1 1,
   suN_4d_os_reflection_positivity 3 (by norm_num) continuous_const (fun _ _ _ _ _ => rfl)⟩

end
end EverythingIsALie.LatticeGauge.SUND4
