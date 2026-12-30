/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.SmallBetaAnalyticity
import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.SmallBetaObservables
import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.LargeKappaAnalyticity
import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.LargeKappaObservables

/-!
# 4D `ℤ₂` Gauge–Higgs Fradkin–Shenker–Osterwalder–Seiler Analyticity Path

Assembles the two overlapping complex polymer expansions (`SmallBetaAnalyticity.lean` and
`LargeKappaAnalyticity.lean`) and local-observable / clustering theorems (`SmallBetaObservables.lean`
and `LargeKappaObservables.lean`) into the unified 4D Fradkin–Shenker–Osterwalder–Seiler theorem:

1. **Single Connected Open Domain `OpenRegionFS` Containing the L-Shaped Region `RegionFS`:**
   - `StripSmallBeta = {(β, κ) | 0 ≤ β ∧ 2^36 * tanh β < 1 ∧ 0 ≤ κ}` (all `κ ≥ 0`),
   - `StripLargeKappa = {(β, κ) | 0 ≤ β ∧ 2^36 * exp (-2κ) < 1}` (all `β ≥ 0`),
   - explicit thresholds `betaSmallThresh = 1 / 2^38` and `kappaLargeThresh = 20`,
   - nonempty overlap `StripSmallBeta ∩ StripLargeKappa` (e.g. `(1 / 2^38, 20)`).
2. **Joint Real Analyticity & BC Independence of Infinite-Volume Free-Energy Density:**
   `procaFreeEnergyDensity` and `ghFreeEnergyDensity` agree on `OpenSmallBeta ∩ OpenLargeKappa`,
   are jointly real-analytic (`AnalyticOnNhd ℝ`, `AnalyticOn ℝ`, `ContDiffOn ℝ ⊤`) on the connected
   open set `OpenRegionFS`, exist as thermodynamic limits independent of free, cold, and arbitrary
   fixed boundary conditions across ALL of `OpenRegionFS`, and satisfy the exact `β = 0` identity
   `procaFreeEnergyDensity (0, κ) = 4 * Real.log (2 * Real.cosh κ)` per site for all `κ ∈ ℝ`.
3. **Connecting Paths (Piecewise-Linear L-Path & Real-Analytic Polynomial Curve):**
   Connects the small-`β`/small-`κ` corner `(1 / 2^38, 1 / 100)` (or `(1 / 2^38, 0)`) to the deep
   Higgs point `(100, 20)` inside `RegionFS`, with `ghFreeEnergyDensity ∘ γ` real-analytic on `[0, 1]`.
4. **Gauge-Invariant Local Expectations & Uniform Decay Rate at Least `1` Along the Path:**
   Infinite-volume expectations of all gauge-invariant local observables (`localGaugeInvObsOfProca`)
   agree on the overlap, satisfy free/cold BC equality across all of `RegionFS` (plus arbitrary
   fixed-BC, periodic 4-torus, and DLR uniqueness on `StripSmallBeta`, and arbitrary fixed-BC
   convergence on `2^36 * exp (-2κ + 12β) < 1`), and obey uniform exponential clustering with
   strictly positive decay rate `m = 1` and `(β, κ)`-independent prefactor along the entire path.

## Scope

- For `κ > 0`, the fundamental Wilson loop obeys a perimeter law throughout the phase diagram
  (`FradkinShenker.Z2Base`); "confining" refers strictly to the small-`β`, small-`κ` corner rather
  than an area law.
- This formalization proves analyticity and uniform exponential clustering on the connected domain
  `RegionFS ⊂ OpenRegionFS`. It does not rule out phase transitions outside `OpenRegionFS` (such as
  in the large-`β`, small-`κ` complement or at the `κ = 0` pure-gauge deconfinement transition).
- While the free-energy density is independent of all fixed boundary conditions everywhere on
  `OpenRegionFS`, uniform-in-`β ≥ 0` convergence of finite-box local expectations under arbitrary
  frustrated fixed boundary conditions at `β ≫ κ` is not proved here (heuristically, boundary
  frustration competes with bulk flips on small boxes `L < 6 β / κ`); uniform-in-`β ≥ 0`
  local-observable convergence on `StripLargeKappa` is proved for free and cold (`+1`) boundary
  conditions, with arbitrary fixed-BC convergence proved on the explicit sub-region
  `2^36 * exp (-2κ + 12β) < 1` and across all of `StripSmallBeta`.
-/

open scoped BigOperators Real Topology NNReal ENNReal
open Set Metric Filter MeasureTheory

namespace SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4)
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.SU2D4Bulk (IsBoxExhaustion)
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
open SymmetryPhysics.LatticeGauge.FradkinShenkerZ2

noncomputable section

local instance instTopZMod2Master : TopologicalSpace (ZMod 2) := ⊥
local instance instDiscZMod2Master : DiscreteTopology (ZMod 2) := ⟨rfl⟩
local instance instBorelZMod2Master : BorelSpace (ZMod 2) :=
  ⟨le_antisymm
    (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
    (fun _ _ => MeasurableSpace.measurableSet_top)⟩

/-! ### 1. Explicit Thresholds, Connected Open Domain & Physical L-Shaped Region -/

/-- Explicit small-`β` threshold (`β₀ = 2^{-38}`). -/
def betaSmallThresh : ℝ := (1 : ℝ) / (2 : ℝ) ^ 38

/-- Explicit large-`κ` threshold (`κ₀ = 20`). -/
def kappaLargeThresh : ℝ := 20

/-- Unified open complex domain `OmegaSmallBeta ∪ OmegaLargeKappa ⊂ ℂ × ℂ`. -/
def OmegaFS : Set (ℂ × ℂ) := OmegaSmallBeta ∪ OmegaLargeKappa

/-- Open real slice of `OmegaSmallBeta`. -/
def OpenSmallBeta : Set (ℝ × ℝ) := {p | ((p.1 : ℂ), (p.2 : ℂ)) ∈ OmegaSmallBeta}

/-- Open real slice of `OmegaLargeKappa`. -/
def OpenLargeKappa : Set (ℝ × ℝ) := {p | ((p.1 : ℂ), (p.2 : ℂ)) ∈ OmegaLargeKappa}

/-- Connected open real domain `OpenSmallBeta ∪ OpenLargeKappa ⊂ ℝ × ℝ`. -/
def OpenRegionFS : Set (ℝ × ℝ) := OpenSmallBeta ∪ OpenLargeKappa

/-- Physical L-shaped Fradkin–Shenker region `StripSmallBeta ∪ StripLargeKappa ⊂ [0, ∞)²`. -/
def RegionFS : Set (ℝ × ℝ) := StripSmallBeta ∪ StripLargeKappa

lemma isOpen_omegaFS : IsOpen OmegaFS := isOpen_omegaSmallBeta.union isOpen_omegaLargeKappa

lemma isOpen_openSmallBeta : IsOpen OpenSmallBeta :=
  isOpen_omegaSmallBeta.preimage (Complex.continuous_ofReal.prodMap Complex.continuous_ofReal)

lemma isOpen_openLargeKappa : IsOpen OpenLargeKappa :=
  isOpen_omegaLargeKappa.preimage (Complex.continuous_ofReal.prodMap Complex.continuous_ofReal)

lemma isOpen_openRegionFS : IsOpen OpenRegionFS := isOpen_openSmallBeta.union isOpen_openLargeKappa

lemma regionFS_subset_openRegionFS : RegionFS ⊆ OpenRegionFS := fun _ hp =>
  hp.elim (fun h => Or.inl (stripSmallBeta_subset_omegaSmallBeta h))
    (fun h => Or.inr (stripLargeKappa_subset_omegaLargeKappa h))

lemma real_tanh_mono {u v : ℝ} (h : u ≤ v) : Real.tanh u ≤ Real.tanh v := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos u) (Real.cosh_pos v), Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp (u - v) ≤ Real.exp (v - u) := Real.exp_le_exp.mpr (by linarith)
  have hSub : ∀ a b : ℝ, Real.exp a * Real.exp (-b) = Real.exp (a - b) := fun a b => by rw [← Real.exp_add, sub_eq_add_neg]
  nlinarith [(Real.exp_add u v).symm, (Real.exp_add v u).symm, hSub u v, hSub v u,
    (Real.exp_add (-u) (-v)).symm, (Real.exp_add (-v) (-u)).symm,
    show u + v = v + u by ring, show -u + -v = -v + -u by ring]

lemma real_tanh_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  have hD : ∀ u : ℝ, HasDerivAt (fun s => s * Real.cosh s - Real.sinh s) (u * Real.sinh u) u := fun u => by
    have hC : HasDerivAt Real.cosh (Real.sinh u) u :=
      ((((Real.hasDerivAt_exp u).add ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))).div_const 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall Real.cosh_eq)).congr_deriv (by rw [Real.sinh_eq]; ring)
    have hS : HasDerivAt Real.sinh (Real.cosh u) u :=
      ((((Real.hasDerivAt_exp u).sub ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))).div_const 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall Real.sinh_eq)).congr_deriv (by rw [Real.cosh_eq]; ring)
    exact (((hasDerivAt_id u).mul hC).sub hS).congr_deriv (by simp only [id_eq]; ring)
  have hMono : MonotoneOn (fun u => u * Real.cosh u - Real.sinh u) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun u _ => (hD u).continuousAt.continuousWithinAt)
      (fun u _ => (hD u).differentiableAt.differentiableWithinAt) fun u hu => by
        rw [(hD u).deriv]
        have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
        exact mul_nonneg hu0 (by rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -u ≤ u by linarith)])
  have h1 := hMono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [zero_mul, Real.sinh_zero, sub_self] at h1
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x)]; linarith

lemma mem_stripSmallBeta_of_le_thresh {β κ : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ betaSmallThresh) (hκ : 0 ≤ κ) :
    (β, κ) ∈ StripSmallBeta := by
  refine ⟨hβ0, ?_, hκ⟩
  calc (2 : ℝ) ^ 36 * Real.tanh β ≤ (2 : ℝ) ^ 36 * β :=
        mul_le_mul_of_nonneg_left (real_tanh_le_self_of_nonneg hβ0) (by positivity)
    _ ≤ (2 : ℝ) ^ 36 * betaSmallThresh := mul_le_mul_of_nonneg_left hβ (by positivity)
    _ < 1 := by unfold betaSmallThresh; norm_num

lemma mem_stripLargeKappa_of_ge_thresh {β κ : ℝ} (hβ0 : 0 ≤ β) (hκ : 19 ≤ κ) :
    (β, κ) ∈ StripLargeKappa := by
  refine ⟨hβ0, ?_⟩
  have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hPow : (2 : ℝ) ^ 36 ≤ Real.exp 36 := by
    calc (2 : ℝ) ^ 36 ≤ (Real.exp 1) ^ 36 := pow_le_pow_left₀ (by norm_num) h2le 36
      _ = Real.exp 36 := by rw [← Real.exp_nat_mul]; norm_num
  have hExpLt : Real.exp 36 * Real.exp (-2 * κ) < 1 := by
    rw [← Real.exp_add, Real.exp_lt_one_iff]; linarith
  exact (mul_le_mul_of_nonneg_right hPow (Real.exp_pos _).le).trans_lt hExpLt

lemma mem_stripLargeKappa_of_ge_kappaThresh {β κ : ℝ} (hβ0 : 0 ≤ β) (hκ : kappaLargeThresh ≤ κ) :
    (β, κ) ∈ StripLargeKappa :=
  mem_stripLargeKappa_of_ge_thresh hβ0 (by unfold kappaLargeThresh at hκ; linarith)

/-! ### 2. Overlap Agreement & Unified Jointly Real-Analytic Free-Energy Density -/

/-- Both polymer expansions yield the exact same per-site free-energy density on the entire open
real overlap `OpenSmallBeta ∩ OpenLargeKappa`. -/
theorem procaFreeEnergy_agree_on_overlap {p : ℝ × ℝ}
    (h1 : p ∈ OpenSmallBeta) (h2 : p ∈ OpenLargeKappa) :
    procaFreeEnergySmallBeta p = procaFreeEnergyLargeKappa p := by
  let LSeq : ℕ → (Fin 4 → ℕ) := fun k _ => k + 1
  have hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop := fun _ => tendsto_add_atTop_nat 1
  exact tendsto_nhds_unique (tendsto_freeEnergySmallBeta_of_mem_omega h1 LSeq hGrow).1
    (tendsto_freeEnergyLargeKappa_of_mem_omega h2 LSeq hGrow).1

/-- Unified infinite-volume unitary-gauge (Proca) free-energy density per site on `OpenRegionFS`. -/
def procaFreeEnergyDensity (p : ℝ × ℝ) : ℝ :=
  @ite ℝ (p ∈ OpenSmallBeta) (Classical.propDecidable _)
    (procaFreeEnergySmallBeta p) (procaFreeEnergyLargeKappa p)

/-- Unified infinite-volume full 4D `ℤ₂` gauge–Higgs free-energy density per site on `OpenRegionFS`. -/
def ghFreeEnergyDensity (p : ℝ × ℝ) : ℝ :=
  Real.log 2 + procaFreeEnergyDensity p

lemma procaFreeEnergyDensity_eq_smallBeta {p : ℝ × ℝ} (hp : p ∈ OpenSmallBeta) :
    procaFreeEnergyDensity p = procaFreeEnergySmallBeta p := by
  unfold procaFreeEnergyDensity; exact if_pos hp

lemma procaFreeEnergyDensity_eq_largeKappa {p : ℝ × ℝ} (hp : p ∈ OpenLargeKappa) :
    procaFreeEnergyDensity p = procaFreeEnergyLargeKappa p := by
  unfold procaFreeEnergyDensity; split_ifs with h1
  · exact procaFreeEnergy_agree_on_overlap h1 hp
  · rfl

lemma ghFreeEnergyDensity_eq_smallBeta {p : ℝ × ℝ} (hp : p ∈ OpenSmallBeta) :
    ghFreeEnergyDensity p = ghFreeEnergySmallBeta p := by
  unfold ghFreeEnergyDensity ghFreeEnergySmallBeta; rw [procaFreeEnergyDensity_eq_smallBeta hp]

lemma ghFreeEnergyDensity_eq_largeKappa {p : ℝ × ℝ} (hp : p ∈ OpenLargeKappa) :
    ghFreeEnergyDensity p = ghFreeEnergyLargeKappa p := by
  unfold ghFreeEnergyDensity ghFreeEnergyLargeKappa; rw [procaFreeEnergyDensity_eq_largeKappa hp]

/-- **Joint Real Analyticity Across the Connected Open Domain `OpenRegionFS`:**
Both `procaFreeEnergyDensity` and `ghFreeEnergyDensity` are jointly real-analytic (`AnalyticOnNhd ℝ`,
`AnalyticOn ℝ`, and `ContDiffOn ℝ ⊤`) on `OpenRegionFS`. -/
theorem analyticOnNhd_ghFreeEnergyDensity :
    AnalyticOnNhd ℝ procaFreeEnergyDensity OpenRegionFS ∧
    AnalyticOnNhd ℝ ghFreeEnergyDensity OpenRegionFS ∧
    ContDiffOn ℝ ⊤ procaFreeEnergyDensity OpenRegionFS ∧
    ContDiffOn ℝ ⊤ ghFreeEnergyDensity OpenRegionFS := by
  have hAn1 := (analyticOnNhd_real_of_complex analyticOnNhd_smallBetaC.2.1 isOpen_openSmallBeta
    (fun _ h => h) (fun _ h => procaFreeEnergySmallBeta_eq_re h)).1
  have hAn2 := (analyticOnNhd_real_of_complex analyticOnNhd_largeKappaC.2.1 isOpen_openLargeKappa
    (fun _ h => h) (fun _ h => procaFreeEnergyLargeKappa_eq_re h)).1
  have hAnProca : AnalyticOnNhd ℝ procaFreeEnergyDensity OpenRegionFS := fun p hp => by
    rcases hp with h1 | h2
    · exact (hAn1 p h1).congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨OpenSmallBeta, isOpen_openSmallBeta.mem_nhds h1, fun q hq => (procaFreeEnergyDensity_eq_smallBeta hq).symm⟩)
    · exact (hAn2 p h2).congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨OpenLargeKappa, isOpen_openLargeKappa.mem_nhds h2, fun q hq => (procaFreeEnergyDensity_eq_largeKappa hq).symm⟩)
  have hAnGH : AnalyticOnNhd ℝ ghFreeEnergyDensity OpenRegionFS :=
    analyticOnNhd_const.add hAnProca
  exact ⟨hAnProca, hAnGH, hAnProca.contDiffOn isOpen_openRegionFS.uniqueDiffOn,
    hAnGH.contDiffOn isOpen_openRegionFS.uniqueDiffOn⟩

/-- **Thermodynamic Limit & Full Fixed-BC Independence of Free-Energy Density Across `OpenRegionFS`:**
For EVERY `(β, κ) ∈ OpenRegionFS` (hence all of `RegionFS`), EVERY growing box sequence, and EVERY
fixed boundary condition `(E_bdry k, U_bdry k)`, `(1 / ∏ L_k) log Z` converges to the unified
free-energy density. -/
theorem tendsto_freeEnergyDensity_all_bc {β κ : ℝ} (hp : (β, κ) ∈ OpenRegionFS)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => Real.log (partitionFnProca4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (procaFreeEnergyDensity (β, κ))) ∧
    Tendsto (fun k => Real.log (partitionFnGH4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (ghFreeEnergyDensity (β, κ))) ∧
    (∀ (E_bdry : ∀ k, Finset (Link4D (LSeq k))) (_ : ∀ k, E_bdry k ⊆ boxBoundaryLinks (LSeq k))
      (U_bdry : ∀ k, Z2Config4D (LSeq k)),
      Tendsto (fun k => Real.log (partitionFnProcaBC4D (LSeq k) (E_bdry k) (U_bdry k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
        atTop (𝓝 (procaFreeEnergyDensity (β, κ))) ∧
      Tendsto (fun k => Real.log (partitionFnGHBC4D (LSeq k) (E_bdry k) (U_bdry k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
        atTop (𝓝 (ghFreeEnergyDensity (β, κ)))) := by
  rcases hp with h1 | h2
  · rw [procaFreeEnergyDensity_eq_smallBeta h1, ghFreeEnergyDensity_eq_smallBeta h1]
    exact tendsto_freeEnergySmallBeta_of_mem_omega h1 LSeq hGrow
  · rw [procaFreeEnergyDensity_eq_largeKappa h2, ghFreeEnergyDensity_eq_largeKappa h2]
    exact tendsto_freeEnergyLargeKappa_of_mem_omega h2 LSeq hGrow

/-- **Exact `β = 0` Benchmark in Unitary Gauge:** `procaFreeEnergyDensity (0, κ) = 4 * log (2 cosh κ)`
and `ghFreeEnergyDensity (0, κ) = log 2 + 4 * log (2 cosh κ)` per site for ALL `κ ∈ ℝ`. -/
theorem procaFreeEnergyDensity_zero_beta (κ : ℝ) :
    procaFreeEnergyDensity (0, κ) = 4 * Real.log (2 * Real.cosh κ) ∧
    ghFreeEnergyDensity (0, κ) = Real.log 2 + 4 * Real.log (2 * Real.cosh κ) := by
  have hMem : ((0 : ℝ), κ) ∈ OpenSmallBeta := by
    refine ⟨by simp, by simp, ?_⟩
    rw [ctanh_ofReal, Real.tanh_zero, Complex.ofReal_zero, norm_zero, mul_zero]; exact zero_lt_one
  rw [procaFreeEnergyDensity_eq_smallBeta hMem, ghFreeEnergyDensity_eq_smallBeta hMem]
  exact freeEnergySmallBeta_zero_beta κ

/-! ### 3. Connectedness, Piecewise-Linear L-Path & Real-Analytic Polynomial Path -/

/-- Explicit piecewise-linear L-path connecting `(β_c, κ_c)` to `(β_H, κ_H)` via `(β_c, κ_H)`. -/
def fradkinShenkerLPath (β_c κ_c β_H κ_H : ℝ) (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 / 2 then (β_c, κ_c + (2 * t) * (κ_H - κ_c))
  else (β_c + (2 * t - 1) * (β_H - β_c), κ_H)

theorem fradkinShenkerLPath_props {β_c κ_c β_H κ_H : ℝ}
    (hc : (β_c, κ_c) ∈ StripSmallBeta) (hH : (β_H, κ_H) ∈ StripLargeKappa)
    (hκH : 0 ≤ κ_H) :
    fradkinShenkerLPath β_c κ_c β_H κ_H 0 = (β_c, κ_c) ∧
    fradkinShenkerLPath β_c κ_c β_H κ_H (1 / 2) = (β_c, κ_H) ∧
    fradkinShenkerLPath β_c κ_c β_H κ_H 1 = (β_H, κ_H) ∧
    Continuous (fradkinShenkerLPath β_c κ_c β_H κ_H) ∧
    Set.MapsTo (fradkinShenkerLPath β_c κ_c β_H κ_H) (Set.Icc 0 1) RegionFS := by
  have h0 : fradkinShenkerLPath β_c κ_c β_H κ_H 0 = (β_c, κ_c) := by
    unfold fradkinShenkerLPath; rw [if_pos (by norm_num)]; simp
  have hHalf : fradkinShenkerLPath β_c κ_c β_H κ_H (1 / 2) = (β_c, κ_H) := by
    unfold fradkinShenkerLPath; rw [if_pos le_rfl]; norm_num
  have h1 : fradkinShenkerLPath β_c κ_c β_H κ_H 1 = (β_H, κ_H) := by
    unfold fradkinShenkerLPath; rw [if_neg (by norm_num)]; norm_num
  have hCont : Continuous (fradkinShenkerLPath β_c κ_c β_H κ_H) := by
    unfold fradkinShenkerLPath
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · exact continuous_const.prodMk (continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const))
    · exact (continuous_const.add (((continuous_const.mul continuous_id).sub continuous_const).mul continuous_const)).prodMk continuous_const
    · intro t ht; subst ht; ext <;> ring
  have hMaps : Set.MapsTo (fradkinShenkerLPath β_c κ_c β_H κ_H) (Set.Icc 0 1) RegionFS := fun t ht => by
    unfold fradkinShenkerLPath; split_ifs with hle
    · refine Or.inl ⟨hc.1, hc.2.1, ?_⟩
      have ht0 : 0 ≤ t := ht.1; have hκc0 : 0 ≤ κ_c := hc.2.2
      nlinarith
    · refine Or.inr ⟨?_, hH.2⟩
      have ht1 : t ≤ 1 := ht.2; have hβc0 : 0 ≤ β_c := hc.1; have hβH0 : 0 ≤ β_H := hH.1
      nlinarith
  exact ⟨h0, hHalf, h1, hCont, hMaps⟩

/-- **Path-Connectedness of `RegionFS` and Connectedness of `OpenRegionFS`.** -/
theorem isPathConnected_regionFS_and_isConnected_openRegionFS :
    IsPathConnected RegionFS ∧ IsConnected OpenRegionFS := by
  have hCorner1 : (betaSmallThresh, kappaLargeThresh) ∈ StripSmallBeta :=
    mem_stripSmallBeta_of_le_thresh (by unfold betaSmallThresh; positivity) le_rfl (by unfold kappaLargeThresh; norm_num)
  have hCorner2 : (betaSmallThresh, kappaLargeThresh) ∈ StripLargeKappa :=
    mem_stripLargeKappa_of_ge_kappaThresh (by unfold betaSmallThresh; positivity) le_rfl
  have hPathR : IsPathConnected RegionFS := by
    refine ⟨(betaSmallThresh, kappaLargeThresh), Or.inl hCorner1, fun p hp => ?_⟩
    rcases hp with hS | hL
    · refine ⟨{ toFun := fun t => (betaSmallThresh + (t : ℝ) * (p.1 - betaSmallThresh),
                    kappaLargeThresh + (t : ℝ) * (p.2 - kappaLargeThresh)),
                continuous_toFun := by fun_prop,
                source' := by simp,
                target' := by simp }, fun t => Or.inl ?_⟩
      have ht0 : 0 ≤ (t : ℝ) := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hβ0 : 0 ≤ betaSmallThresh + (t : ℝ) * (p.1 - betaSmallThresh) := by
        have hp1 : 0 ≤ p.1 := hS.1
        have hbt : 0 ≤ betaSmallThresh := by unfold betaSmallThresh; positivity
        nlinarith
      have hκ0 : 0 ≤ kappaLargeThresh + (t : ℝ) * (p.2 - kappaLargeThresh) := by
        have hp2 : 0 ≤ p.2 := hS.2.2
        have hkt : 0 ≤ kappaLargeThresh := by unfold kappaLargeThresh; norm_num
        nlinarith
      have hTanhMax : Real.tanh (betaSmallThresh + (t : ℝ) * (p.1 - betaSmallThresh)) ≤
          max (Real.tanh betaSmallThresh) (Real.tanh p.1) := by
        rcases le_total betaSmallThresh p.1 with hle | hle
        · exact (real_tanh_mono (by nlinarith)).trans (le_max_right _ _)
        · exact (real_tanh_mono (by nlinarith)).trans (le_max_left _ _)
      refine ⟨hβ0, ?_, hκ0⟩
      calc (2 : ℝ) ^ 36 * Real.tanh (betaSmallThresh + (t : ℝ) * (p.1 - betaSmallThresh))
          ≤ (2 : ℝ) ^ 36 * max (Real.tanh betaSmallThresh) (Real.tanh p.1) :=
            mul_le_mul_of_nonneg_left hTanhMax (by positivity)
        _ = max ((2 : ℝ) ^ 36 * Real.tanh betaSmallThresh) ((2 : ℝ) ^ 36 * Real.tanh p.1) := by
            rw [mul_max_of_nonneg _ _ (by positivity)]
        _ < 1 := max_lt hCorner1.2.1 hS.2.1
    · refine ⟨{ toFun := fun t => (betaSmallThresh + (t : ℝ) * (p.1 - betaSmallThresh),
                    kappaLargeThresh + (t : ℝ) * (p.2 - kappaLargeThresh)),
                continuous_toFun := by fun_prop,
                source' := by simp,
                target' := by simp }, fun t => Or.inr ?_⟩
      have ht0 : 0 ≤ (t : ℝ) := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hβ0 : 0 ≤ betaSmallThresh + (t : ℝ) * (p.1 - betaSmallThresh) := by
        have hp1 : 0 ≤ p.1 := hL.1
        have hbt : 0 ≤ betaSmallThresh := by unfold betaSmallThresh; positivity
        nlinarith
      have hExpMax : Real.exp (-2 * (kappaLargeThresh + (t : ℝ) * (p.2 - kappaLargeThresh))) ≤
          max (Real.exp (-2 * kappaLargeThresh)) (Real.exp (-2 * p.2)) := by
        rcases le_total kappaLargeThresh p.2 with hle | hle
        · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_left _ _)
        · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_right _ _)
      refine ⟨hβ0, ?_⟩
      calc (2 : ℝ) ^ 36 * Real.exp (-2 * (kappaLargeThresh + (t : ℝ) * (p.2 - kappaLargeThresh)))
          ≤ max ((2 : ℝ) ^ 36 * Real.exp (-2 * kappaLargeThresh)) ((2 : ℝ) ^ 36 * Real.exp (-2 * p.2)) := by
            rw [← mul_max_of_nonneg _ _ (by positivity)]
            exact mul_le_mul_of_nonneg_left hExpMax (by positivity)
        _ < 1 := max_lt hCorner2.2 hL.2
  have hConnOpen : IsConnected OpenRegionFS := by
    have hConv1 : Convex ℝ OpenSmallBeta := fun x hx y hy a b ha hb hab => by
      refine ⟨by simp, by simp, ?_⟩
      have hx' : (2 : ℝ) ^ 36 * |Real.tanh x.1| < 1 := by
        have := hx.2.2; rwa [ctanh_ofReal, Complex.norm_real, Real.norm_eq_abs] at this
      have hy' : (2 : ℝ) ^ 36 * |Real.tanh y.1| < 1 := by
        have := hy.2.2; rwa [ctanh_ofReal, Complex.norm_real, Real.norm_eq_abs] at this
      have hBnd : |Real.tanh (a * x.1 + b * y.1)| ≤ max |Real.tanh x.1| |Real.tanh y.1| := by
        have hEq1 : a * x.1 + b * y.1 - x.1 = b * (y.1 - x.1) := by rw [show a = 1 - b by linarith]; ring
        have hEq2 : a * x.1 + b * y.1 - y.1 = a * (x.1 - y.1) := by rw [show b = 1 - a by linarith]; ring
        rw [abs_le]; constructor
        · rcases le_total x.1 y.1 with hle | hle
          · have hMin : x.1 ≤ a * x.1 + b * y.1 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hle)]
            linarith [real_tanh_mono hMin, (abs_le.mp (le_max_left |Real.tanh x.1| |Real.tanh y.1|)).1]
          · have hMin : y.1 ≤ a * x.1 + b * y.1 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hle)]
            linarith [real_tanh_mono hMin, (abs_le.mp (le_max_right |Real.tanh x.1| |Real.tanh y.1|)).1]
        · rcases le_total x.1 y.1 with hle | hle
          · have hMax : a * x.1 + b * y.1 ≤ y.1 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hle)]
            linarith [real_tanh_mono hMax, (abs_le.mp (le_max_right |Real.tanh x.1| |Real.tanh y.1|)).2]
          · have hMax : a * x.1 + b * y.1 ≤ x.1 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hle)]
            linarith [real_tanh_mono hMax, (abs_le.mp (le_max_left |Real.tanh x.1| |Real.tanh y.1|)).2]
      rw [ctanh_ofReal, Complex.norm_real, Real.norm_eq_abs]
      change (2 : ℝ) ^ 36 * |Real.tanh (a * x.1 + b * y.1)| < 1
      calc (2 : ℝ) ^ 36 * |Real.tanh (a * x.1 + b * y.1)|
          ≤ max ((2 : ℝ) ^ 36 * |Real.tanh x.1|) ((2 : ℝ) ^ 36 * |Real.tanh y.1|) := by
            rw [← mul_max_of_nonneg _ _ (by positivity)]
            exact mul_le_mul_of_nonneg_left hBnd (by positivity)
        _ < 1 := max_lt hx' hy'
    have hConv2 : Convex ℝ OpenLargeKappa := fun x hx y hy a b ha hb hab => by
      have hx1 : -(1 / 12 : ℝ) < x.1 := by simpa using hx.1
      have hy1 : -(1 / 12 : ℝ) < y.1 := by simpa using hy.1
      have hx2 : (2 : ℝ) ^ 36 * Real.exp (-2 * x.2) < 1 := by simpa using hx.2
      have hy2 : (2 : ℝ) ^ 36 * Real.exp (-2 * y.2) < 1 := by simpa using hy.2
      have hBetaGt : -(1 / 12 : ℝ) < a * x.1 + b * y.1 := by
        rcases le_total x.1 y.1 with hle | hle
        · have : x.1 ≤ a * x.1 + b * y.1 := by nlinarith [mul_le_mul_of_nonneg_left hle hb]
          linarith
        · have : y.1 ≤ a * x.1 + b * y.1 := by nlinarith [mul_le_mul_of_nonneg_left hle ha]
          linarith
      refine ⟨by change -(1 / 12 : ℝ) < ((a * x.1 + b * y.1 : ℝ) : ℂ).re; simpa using hBetaGt, ?_⟩
      change (2 : ℝ) ^ 36 * Real.exp (-2 * ((a * x.2 + b * y.2 : ℝ) : ℂ).re) < 1
      simp only [Complex.ofReal_re]
      have hExpMax : Real.exp (-2 * (a * x.2 + b * y.2)) ≤ max (Real.exp (-2 * x.2)) (Real.exp (-2 * y.2)) := by
        have hEq1 : a * x.2 + b * y.2 - x.2 = b * (y.2 - x.2) := by rw [show a = 1 - b by linarith]; ring
        have hEq2 : a * x.2 + b * y.2 - y.2 = a * (x.2 - y.2) := by rw [show b = 1 - a by linarith]; ring
        rcases le_total x.2 y.2 with hle | hle
        · have : x.2 ≤ a * x.2 + b * y.2 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hle)]
          exact (Real.exp_le_exp.mpr (by linarith)).trans (le_max_left _ _)
        · have : y.2 ≤ a * x.2 + b * y.2 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hle)]
          exact (Real.exp_le_exp.mpr (by linarith)).trans (le_max_right _ _)
      calc (2 : ℝ) ^ 36 * Real.exp (-2 * (a * x.2 + b * y.2))
          ≤ max ((2 : ℝ) ^ 36 * Real.exp (-2 * x.2)) ((2 : ℝ) ^ 36 * Real.exp (-2 * y.2)) := by
            rw [← mul_max_of_nonneg _ _ (by positivity)]
            exact mul_le_mul_of_nonneg_left hExpMax (by positivity)
        _ < 1 := max_lt hx2 hy2
    have hInter : (OpenSmallBeta ∩ OpenLargeKappa).Nonempty :=
      ⟨(betaSmallThresh, kappaLargeThresh),
        stripSmallBeta_subset_omegaSmallBeta hCorner1, stripLargeKappa_subset_omegaLargeKappa hCorner2⟩
    refine ⟨⟨_, Or.inl hInter.some_mem.1⟩, fun u v hu hv huv hsu hsv => ?_⟩
    obtain ⟨x, hx1, hx2⟩ := hInter
    rcases huv (Or.inl hx1) with hxu | hxv
    · obtain ⟨y, hy1 | hy2, hyv⟩ := hsv
      · exact (hConv1.isPreconnected u v hu hv (subset_union_left.trans huv) ⟨x, hx1, hxu⟩ ⟨y, hy1, hyv⟩).mono
          (inter_subset_inter_left _ subset_union_left)
      · exact (hConv2.isPreconnected u v hu hv (subset_union_right.trans huv) ⟨x, hx2, hxu⟩ ⟨y, hy2, hyv⟩).mono
          (inter_subset_inter_left _ subset_union_right)
    · obtain ⟨y, hy1 | hy2, hyu⟩ := hsu
      · exact (hConv1.isPreconnected u v hu hv (subset_union_left.trans huv) ⟨y, hy1, hyu⟩ ⟨x, hx1, hxv⟩).mono
          (inter_subset_inter_left _ subset_union_left)
      · exact (hConv2.isPreconnected u v hu hv (subset_union_right.trans huv) ⟨y, hy2, hyu⟩ ⟨x, hx2, hxv⟩).mono
          (inter_subset_inter_left _ subset_union_right)
  exact ⟨hPathR, hConnOpen⟩

/-- Smooth polynomial real-analytic connecting curve from `(β_c, κ_c)` to `(β_H, κ_H)` hugging the
L-shaped region `RegionFS`. -/
def fradkinShenkerAnalyticPath (β_c κ_c β_H κ_H : ℝ) (N : ℕ) (t : ℝ) : ℝ × ℝ :=
  (β_c + t ^ N * (β_H - β_c), κ_c + (1 - (1 - t) ^ N) * (κ_H - κ_c))

/-- Explicit concrete benchmark curve joining `(1 / 2^38, 1 / 100)` to `(100, 20)` inside `RegionFS`,
along which both `procaFreeEnergyDensity` and `ghFreeEnergyDensity` are real-analytic on `[0, 1]`. -/
theorem analyticOnNhd_benchmark_path :
    let γ := fradkinShenkerAnalyticPath betaSmallThresh (1 / 100) 100 kappaLargeThresh 46
    γ 0 = (betaSmallThresh, 1 / 100) ∧
    γ 1 = (100, kappaLargeThresh) ∧
    Set.MapsTo γ (Set.Icc 0 1) RegionFS ∧
    AnalyticOnNhd ℝ (procaFreeEnergyDensity ∘ γ) (Set.Icc 0 1) ∧
    AnalyticOnNhd ℝ (ghFreeEnergyDensity ∘ γ) (Set.Icc 0 1) ∧
    ContDiffOn ℝ ⊤ (ghFreeEnergyDensity ∘ γ) (Set.Icc 0 1) := by
  intro γ
  have h0 : γ 0 = (betaSmallThresh, 1 / 100) := by unfold γ fradkinShenkerAnalyticPath; norm_num
  have h1 : γ 1 = (100, kappaLargeThresh) := by unfold γ fradkinShenkerAnalyticPath; norm_num
  have hMaps : Set.MapsTo γ (Set.Icc 0 1) RegionFS := fun t ht => by
    unfold γ fradkinShenkerAnalyticPath
    have ht0 : 0 ≤ t := ht.1; have ht1 : t ≤ 1 := ht.2
    have hβc0 : 0 ≤ betaSmallThresh := by unfold betaSmallThresh; positivity
    have hβDiff : 0 ≤ (100 : ℝ) - betaSmallThresh := by unfold betaSmallThresh; norm_num
    have hκDiff : 0 ≤ kappaLargeThresh - (1 / 100 : ℝ) := by unfold kappaLargeThresh; norm_num
    have hβNonneg : 0 ≤ betaSmallThresh + t ^ 46 * (100 - betaSmallThresh) :=
      add_nonneg hβc0 (mul_nonneg (pow_nonneg ht0 46) hβDiff)
    by_cases hHalf : t ≤ 1 / 2
    · refine Or.inl ⟨hβNonneg, ?_, ?_⟩
      · have htPow : t ^ 46 ≤ (1 / 2 : ℝ) ^ 46 := pow_le_pow_left₀ ht0 hHalf 46
        have hβLe : betaSmallThresh + t ^ 46 * (100 - betaSmallThresh) ≤ (1 : ℝ) / (2 : ℝ) ^ 37 := by
          have h1 : t ^ 46 * (100 - betaSmallThresh) ≤ (1 / 2 : ℝ) ^ 46 * (100 - betaSmallThresh) :=
            mul_le_mul_of_nonneg_right htPow hβDiff
          unfold betaSmallThresh at h1 ⊢; norm_num at h1 ⊢; linarith
        calc (2 : ℝ) ^ 36 * Real.tanh (betaSmallThresh + t ^ 46 * (100 - betaSmallThresh))
            ≤ (2 : ℝ) ^ 36 * (betaSmallThresh + t ^ 46 * (100 - betaSmallThresh)) :=
              mul_le_mul_of_nonneg_left (real_tanh_le_self_of_nonneg hβNonneg) (by positivity)
          _ ≤ (2 : ℝ) ^ 36 * ((1 : ℝ) / (2 : ℝ) ^ 37) := mul_le_mul_of_nonneg_left hβLe (by positivity)
          _ < 1 := by norm_num
      · have h1m : (1 - t) ^ 46 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        dsimp only; nlinarith
    · push Not at hHalf
      have h1mPow : (1 - t) ^ 46 ≤ (1 / 2 : ℝ) ^ 46 := pow_le_pow_left₀ (by linarith) (by linarith) 46
      have hκGe : 19 ≤ (1 / 100 : ℝ) + (1 - (1 - t) ^ 46) * (kappaLargeThresh - 1 / 100) := by
        have h1 : (1 - t) ^ 46 * (kappaLargeThresh - 1 / 100) ≤ (1 / 2 : ℝ) ^ 46 * (kappaLargeThresh - 1 / 100) :=
          mul_le_mul_of_nonneg_right h1mPow hκDiff
        unfold kappaLargeThresh at h1 ⊢; norm_num at h1 ⊢; linarith
      exact Or.inr (mem_stripLargeKappa_of_ge_thresh hβNonneg hκGe)
  have hγAn : AnalyticOnNhd ℝ γ Set.univ := fun t _ => by
    unfold γ fradkinShenkerAnalyticPath
    have h1 : AnalyticAt ℝ (fun s : ℝ => betaSmallThresh + s ^ 46 * (100 - betaSmallThresh)) t :=
      analyticAt_const.add ((analyticAt_id.pow 46).mul analyticAt_const)
    have h2 : AnalyticAt ℝ (fun s : ℝ => (1 / 100 : ℝ) + (1 - (1 - s) ^ 46) * (kappaLargeThresh - 1 / 100)) t :=
      analyticAt_const.add ((analyticAt_const.sub ((analyticAt_const.sub analyticAt_id).pow 46)).mul analyticAt_const)
    have hSum : AnalyticAt ℝ (fun s : ℝ =>
        ContinuousLinearMap.inl ℝ ℝ ℝ (betaSmallThresh + s ^ 46 * (100 - betaSmallThresh)) +
        ContinuousLinearMap.inr ℝ ℝ ℝ ((1 / 100 : ℝ) + (1 - (1 - s) ^ 46) * (kappaLargeThresh - 1 / 100))) t :=
      (((ContinuousLinearMap.inl ℝ ℝ ℝ).analyticAt _).comp h1).add
        (((ContinuousLinearMap.inr ℝ ℝ ℝ).analyticAt _).comp h2)
    exact hSum.congr (Filter.Eventually.of_forall fun s => by ext <;> simp)
  have hAnProca : AnalyticOnNhd ℝ (procaFreeEnergyDensity ∘ γ) (Set.Icc 0 1) := fun t ht =>
    AnalyticAt.comp (g := procaFreeEnergyDensity) (f := γ)
      (analyticOnNhd_ghFreeEnergyDensity.1 (γ t) (regionFS_subset_openRegionFS (hMaps ht)))
      (hγAn t (Set.mem_univ t))
  have hAnGH : AnalyticOnNhd ℝ (ghFreeEnergyDensity ∘ γ) (Set.Icc 0 1) := fun t ht =>
    AnalyticAt.comp (g := ghFreeEnergyDensity) (f := γ)
      (analyticOnNhd_ghFreeEnergyDensity.2.1 (γ t) (regionFS_subset_openRegionFS (hMaps ht)))
      (hγAn t (Set.mem_univ t))
  exact ⟨h0, h1, hMaps, hAnProca, hAnGH, hAnGH.contDiffOn (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))⟩

/-! ### 4. Unified Gauge-Invariant Expectations, Uniform Decay Rate at Least `1` & Master Theorem -/

/-- Unified infinite-volume expectation of a local observable across `RegionFS`. -/
def ghInfExpect (β κ : ℝ) (F : LocalLinkObsG (ZMod 2)) : ℝ :=
  @ite ℝ ((β, κ) ∈ StripSmallBeta) (Classical.propDecidable _)
    (ghInfExpectSmallBeta β κ F) (ghInfExpectLargeKappa β κ F)

lemma ghInfExpect_eq_smallBeta {β κ : ℝ} (h : (β, κ) ∈ StripSmallBeta) (F : LocalLinkObsG (ZMod 2)) :
    ghInfExpect β κ F = ghInfExpectSmallBeta β κ F := by
  unfold ghInfExpect; exact if_pos h

lemma ghInfExpect_eq_largeKappa {β κ : ℝ} (h : (β, κ) ∈ StripLargeKappa) (F : LocalLinkObsG (ZMod 2)) :
    ghInfExpect β κ F = ghInfExpectLargeKappa β κ F := by
  unfold ghInfExpect; split_ifs with h1
  · exact (ghInfExpectLargeKappa_eq_smallBeta h1 h F).symm
  · rfl

/-- `(β, κ)`-independent exponential-clustering prefactor valid across all of `RegionFS`. -/
def uniformGapPrefactor (A B : LocalLinkObsG (ZMod 2)) : ℝ :=
  max (A.bound * B.bound * multiPlaqGapPrefactor A.supp.card B.supp.card)
      (152 * Real.exp 1 * A.bound * B.bound * (A.supp.card : ℝ))

/-- **Unified Local Expectations & Uniform Decay Rate at Least `1` Across ALL of `RegionFS`:**
For EVERY `(β, κ) ∈ RegionFS`, EVERY bounded continuous local observable `F` (lifted to a
gauge-invariant observable `localGaugeInvObsOfProca` on `(U, φ)`), and EVERY pair `A, B`:
1. Free-BC gauge-invariant expectations converge to `ghInfExpect β κ F` along EVERY box exhaustion.
2. Cold (`+1`) fixed-BC expectations converge to `ghInfExpect β κ F` along EVERY box exhaustion.
3. Truncated correlations decay exponentially in `linkSetDistZ4 A.supp B.supp` at uniform strictly
   positive decay rate `m = 1 > 0` with `(β, κ)`-independent prefactor `uniformGapPrefactor A B`. -/
theorem ghInfExpect_limit_and_uniform_clustering {β κ : ℝ} (hMem : (β, κ) ∈ RegionFS) :
    (∀ (F : LocalLinkObsG (ZMod 2)) {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo L →
      Tendsto (fun k => expectGH4D_full (L k) β κ (localGaugeInvObsOfProca (lo k) (L k) F))
        atTop (𝓝 (ghInfExpect β κ F))) ∧
    (∀ (F : LocalLinkObsG (ZMod 2)) {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo L →
      ∀ (E_bdry : ∀ k, Finset (Link4D (L k))), (∀ k, E_bdry k ⊆ boxBoundaryLinks (L k)) →
      ∀ (ω_ext : ℕ → LinkZ4 → ZMod 2),
      Tendsto (fun k => expectProcaBC4D (lo k) (L k) (E_bdry k) (fun _ => 0) (ω_ext k) β κ F)
        atTop (𝓝 (ghInfExpect β κ F))) ∧
    (∀ (A B : LocalLinkObsG (ZMod 2)),
      |ghInfExpect β κ (localLinkObsMul A B) - ghInfExpect β κ A * ghInfExpect β κ B| ≤
        uniformGapPrefactor A B * Real.exp (-(linkSetDistZ4 A.supp B.supp : ℝ))) := by
  rcases hMem with hS | hL
  · refine ⟨fun F {lo L} hExh => ?_, fun F {lo L} hExh E_bdry hEsub ω_ext => ?_, fun A B => ?_⟩
    · rw [ghInfExpect_eq_smallBeta hS]; exact (tendsto_ghExpectSmallBeta_free_bc_torus_and_dlr hS F).1 hExh
    · rw [ghInfExpect_eq_smallBeta hS]
      exact (tendsto_ghExpectSmallBeta_free_bc_torus_and_dlr hS F).2.1 hExh E_bdry hEsub (fun _ _ => 0) ω_ext
    · rw [ghInfExpect_eq_smallBeta hS, ghInfExpect_eq_smallBeta hS, ghInfExpect_eq_smallBeta hS]
      exact (ghConnCorrSmallBeta_exp_decay hS A B).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · refine ⟨fun F {lo L} hExh => ?_, fun F {lo L} hExh E_bdry hEsub ω_ext => ?_, fun A B => ?_⟩
    · rw [ghInfExpect_eq_largeKappa hL]; exact (tendsto_ghExpectLargeKappa_free_and_cold hL F).1 hExh
    · rw [ghInfExpect_eq_largeKappa hL]
      exact (tendsto_ghExpectLargeKappa_free_and_cold hL F).2 hExh E_bdry hEsub ω_ext
    · rw [ghInfExpect_eq_largeKappa hL, ghInfExpect_eq_largeKappa hL, ghInfExpect_eq_largeKappa hL]
      exact (ghConnCorrLargeKappa_uniform_gap_one hL A B).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

/-- **Master Theorem — 4D `ℤ₂` Gauge–Higgs Fradkin–Shenker–Osterwalder–Seiler Analyticity Path:**
Packages connectedness, joint real analyticity, BC-independent free-energy limit, exact `β = 0`
unitary-gauge benchmark, concrete confining/overlap/Higgs witnesses, smooth real-analytic connecting
curve, and uniform mass-gap `m = 1` exponential clustering of gauge-invariant observables. -/
theorem fradkin_shenker_analyticity_master :
    IsOpen OpenRegionFS ∧
    IsConnected OpenRegionFS ∧
    IsPathConnected RegionFS ∧
    RegionFS ⊆ OpenRegionFS ∧
    AnalyticOnNhd ℝ procaFreeEnergyDensity OpenRegionFS ∧
    AnalyticOnNhd ℝ ghFreeEnergyDensity OpenRegionFS ∧
    (∀ κ : ℝ, procaFreeEnergyDensity (0, κ) = 4 * Real.log (2 * Real.cosh κ)) ∧
    ((betaSmallThresh, 0) ∈ StripSmallBeta ∧
     (betaSmallThresh, 1 / 100) ∈ StripSmallBeta ∧
     (betaSmallThresh, kappaLargeThresh) ∈ StripSmallBeta ∩ StripLargeKappa ∧
     (100, kappaLargeThresh) ∈ StripLargeKappa) ∧
    (let γ := fradkinShenkerAnalyticPath betaSmallThresh (1 / 100) 100 kappaLargeThresh 46
     γ 0 = (betaSmallThresh, 1 / 100) ∧
     γ 1 = (100, kappaLargeThresh) ∧
     Set.MapsTo γ (Set.Icc 0 1) RegionFS ∧
     AnalyticOnNhd ℝ (ghFreeEnergyDensity ∘ γ) (Set.Icc 0 1) ∧
     ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ A B : LocalLinkObsG (ZMod 2),
       |ghInfExpect (γ t).1 (γ t).2 (localLinkObsMul A B) -
        ghInfExpect (γ t).1 (γ t).2 A * ghInfExpect (γ t).1 (γ t).2 B| ≤
         uniformGapPrefactor A B * Real.exp (-(linkSetDistZ4 A.supp B.supp : ℝ))) := by
  have hB0 : 0 ≤ betaSmallThresh := by unfold betaSmallThresh; positivity
  have hK0 : 0 ≤ kappaLargeThresh := by unfold kappaLargeThresh; norm_num
  have hBench := analyticOnNhd_benchmark_path
  refine ⟨isOpen_openRegionFS,
    isPathConnected_regionFS_and_isConnected_openRegionFS.2,
    isPathConnected_regionFS_and_isConnected_openRegionFS.1,
    regionFS_subset_openRegionFS,
    analyticOnNhd_ghFreeEnergyDensity.1,
    analyticOnNhd_ghFreeEnergyDensity.2.1,
    fun κ => (procaFreeEnergyDensity_zero_beta κ).1,
    ⟨mem_stripSmallBeta_of_le_thresh hB0 le_rfl le_rfl,
     mem_stripSmallBeta_of_le_thresh hB0 le_rfl (by norm_num),
     ⟨mem_stripSmallBeta_of_le_thresh hB0 le_rfl hK0, mem_stripLargeKappa_of_ge_kappaThresh hB0 le_rfl⟩,
     mem_stripLargeKappa_of_ge_kappaThresh (by norm_num) le_rfl⟩,
    ⟨hBench.1, hBench.2.1, hBench.2.2.1, hBench.2.2.2.2.1, fun t ht A B =>
      (ghInfExpect_limit_and_uniform_clustering (hBench.2.2.1 ht)).2.2 A B⟩⟩

end
end SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
