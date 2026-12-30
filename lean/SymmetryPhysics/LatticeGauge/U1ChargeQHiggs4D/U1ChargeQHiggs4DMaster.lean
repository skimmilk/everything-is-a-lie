/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D.PhaseSeparation
import SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D.KappaLimit
import SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D.Q1Clustering

/-!
# 4D `U(1)` Charge-`q` Lattice Gauge–Higgs Phase Dichotomy (`q = 1` vs. `q ≥ 2`)

Master synthesis uniting all results for the 4D compact `U(1)` Villain gauge theory at coupling
`β ≥ 0` coupled to a unit-modulus charge-`q` cosine Higgs field at coupling `κ` on the same
unified action (`u1ChargeQFullZ`, `u1ChargeQFullWilsonExpect`, `u1ChargeQBulkWilson`):

1. **Exact Gauge Invariance & Unitary Gauge Fixing (`∀ q ≥ 1`):**
   Local `U(1)` gauge invariance reduces the full gauge–Higgs partition function and every closed
   Wilson-loop expectation identically to unitary gauge `φ = 0`.
2. **Part A (`q = 1` — Connected Real Analyticity, Uniform `m = 1` Clustering & Screening for `κ > 0`):**
   - `OpenRegionU1FS` is an open path-connected domain containing
     `RegionU1FS = StripSmallBetaU1 ∪ WedgeHiggsU1`, bridging the small-`β` strip
     `0 < β ≤ 1 / 200` (all `κ ∈ ℝ`) to arbitrarily large `β > 0` in the Higgs wedge
     `κ ≥ 2 ^ 58 * (β ^ 2 + 1)`.
   - The infinite-volume per-site free-energy density `u1Q1FreeEnergyDensity` is jointly
     real-analytic (`AnalyticOnNhd ℝ` and `ContDiffOn ℝ ⊤`) on `OpenRegionU1FS`, equals the
     thermodynamic limit of `(1 / ∏ L_k) log Z_full(L_k + 1, 1, β, κ)` along every growing box
     sequence, and satisfies the exact `β = 0` check `4 * Real.log (z1HiggsR κ)` together with the
     right-limit `u1Q1FreeEnergyDensity (β, κ) → 4 * Real.log (z1HiggsR κ)` as `β → 0⁺`.
   - Along the explicit degree-80 real-analytic polynomial curve `u1Q1BenchmarkCurve` from
     `(1 / 210, 1 / 100)` to `(170, 1 / 100 + 2 ^ 76)` inside `RegionU1FS`,
     `u1Q1FreeEnergyDensity ∘ u1Q1BenchmarkCurve` is real-analytic on `[0, 1]`.
   - Throughout `OpenRegionU1FS`, connected correlations of arbitrary bounded continuous local
     observables obey volume-uniform exponential clustering with decay rate `m = 1`.
   - For every `β > 0` and every `κ > 0`, the fundamental charge-1 Wilson loop obeys a perimeter
     law with vanishing string tension (`u1ChargeQUpperStringTension 1 β κ 1 = 0`).
3. **Part B (`q ≥ 2` — Exact `ℤ_q` 1-Form Symmetry, Finite-Volume `κ → ∞` `ℤ_q` Villain Limit,
   Loop-Charge Dichotomy & Genuine Finite-`κ` Phase Separation):**
   - Exact unbroken `ℤ_q` 1-form center symmetry for all `β, κ`, with explicit nontriviality
     witness `znChar q 1 1 ≠ 1` for every `q ≥ 2`.
   - Taken in finite volume `Λ_L` first, as `κ → ∞` every continuous observable and every Wilson
     loop converges to 4D `ℤ_q` Villain lattice gauge theory defined by restricting the `U(1)`
     Villain plaquette weight `villainWeightU1 β` to `znToU1 q : ZMod q →+ U1` at the exact same
     coupling `β`.
   - **Loop-charge dichotomy at small `β` (`0 < β ≤ 1 / 210`):** for every `κ ≥ 0` (including
     arbitrarily large `κ`) and every loop charge `r` not divisible by `q` (`(r : ZMod q) ≠ 0`),
     the bulk Wilson loop obeys an area law with `1 / (4β) ≤ u1ChargeQLowerStringTension q β κ r`;
     by contrast, charge-`q` loops (`r = q`) obey a perimeter law with vanishing string tension for
     every `κ > 0`.
   - **Large-`β` perimeter law (`170 ≤ β`):** for every `κ ≥ 0` and every `r : ℤ`, the bulk Wilson
     loop obeys a perimeter law with vanishing string tension.
   - **Genuine finite-`κ` phase separation:** for every `q ≥ 2`, every `κ ≥ 0`, and every
     `(r : ZMod q) ≠ 0`, `u1ChargeQCriticalCoupling q κ r ∈ [1 / 210, 170]` sharply separates
     strictly positive upper string tension (`0 < β < β_c`) from exact vanishing string tension
     (`β > β_c`), and any curve from `β ≤ 1 / 210` to `β ≥ 170` (including `u1Q1BenchmarkCurve`
     itself!) crosses from positive string tension to zero string tension.

## Scope
- **Charge-1 phase structure:** The `q = 1` model does NOT have a single phase across all
  `(β, κ) ∈ [0, ∞)²`: at large `β` and small `κ`, 4D `U(1)` Higgs has a Coulomb phase with a
  massless photon, which lies outside `OpenRegionU1FS`. Joint real analyticity and `m = 1`
  exponential clustering are proved strictly on `OpenRegionU1FS`. Moreover, the `q = 1` perimeter
  law strictly requires `κ > 0` (at `κ = 0`, small `β ≤ 1 / 210` obeys an area law).
- **Large-`β` perimeter law for `q ≥ 2`:** The perimeter law for `W_1` at `β ≥ 170` (uniform in
  `κ ≥ 0`) does NOT distinguish the small-`κ` Coulomb phase from the large-`κ` `ℤ_q`-Higgs phase;
  separating those two deconfined phases is outside the scope of this formalization.
- **Limit order for `κ → ∞`:** The `κ → ∞` reduction to 4D `ℤ_q` Villain gauge theory (at exact
  coupling `β`) is proved in finite volume `Λ_L` first; exchanging `κ → ∞` with `Λ_L → ℤ⁴` is not
  claimed.
- **Nature of the `q ≥ 2` transition:** No claim is made about the order of the phase transition,
  uniqueness of `β_c(q, κ, r)` as a function of `r`, or regularity of `β_c(q, κ, r)` in `κ`.
-/

open scoped BigOperators Real Topology NNReal ENNReal
open Set Metric Filter Complex MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.SU2D4Coupled
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong (U1)
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

noncomputable section

/-- **Master Theorem — 4D `U(1)` Charge-`q` Lattice Gauge–Higgs Phase Dichotomy (`q = 1` vs. `q ≥ 2`):**
Unites gauge invariance, `q = 1` connected joint real analyticity, `β = 0` check, connecting
polynomial curve, volume-uniform `m = 1` clustering, `q = 1` perimeter screening for `κ > 0`,
`q ≥ 2` nontrivial `ℤ_q` 1-form symmetry, exact finite-volume `κ → ∞` reduction to 4D `ℤ_q`
Villain gauge theory at exact coupling `β`, small-`β` loop-charge dichotomy, large-`β` perimeter
law, and genuine finite-`κ` phase separation with sharp critical threshold `β_c(q, κ, r) ∈ [1/210, 170]`. -/
theorem u1_charge_q_higgs_4d_phase_dichotomy_master :
    -- (1) Exact local `U(1)` gauge invariance & unitary gauge fixing (`∀ q ≥ 1`)
    (∀ (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ), u1ChargeQFullZ L q β κ = u1ChargeQUnitaryZ L q β κ) ∧
    (∀ (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) (r : ℤ) (J : BCochain ℤ L 1),
      bdAdj ℤ L 0 J = 0 → u1ChargeQFullWilsonExpect L q β κ r J = u1ChargeQUnitaryWilsonExpect L q β κ r J) ∧
    -- (2) Part A (`q = 1`): open path-connected domain, joint real analyticity, thermodynamic limit & `β = 0` check
    (IsOpen OpenRegionU1FS ∧ IsPathConnected OpenRegionU1FS ∧ IsConnected OpenRegionU1FS ∧
      RegionU1FS ⊆ OpenRegionU1FS ∧
      AnalyticOnNhd ℝ u1Q1FreeEnergyDensity OpenRegionU1FS ∧
      ContDiffOn ℝ ⊤ u1Q1FreeEnergyDensity OpenRegionU1FS) ∧
    (∀ (β κ : ℝ), (β, κ) ∈ OpenRegionU1FS →
      ∀ (LSeq : ℕ → (Fin 4 → ℕ)), (∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) →
        Tendsto (fun k => Real.log (u1ChargeQFullZ (Lplus1 (LSeq k)) 1 β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
          atTop (𝓝 (u1Q1FreeEnergyDensity (β, κ)))) ∧
    (∀ (κ : ℝ),
      (∀ (LSeq : ℕ → (Fin 4 → ℕ)), (∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) →
        Tendsto (fun k => Real.log (u1ChargeQFullZ (Lplus1 (LSeq k)) 1 0 κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
          atTop (𝓝 (4 * Real.log (z1HiggsR κ)))) ∧
      Tendsto (fun β : ℝ => u1Q1FreeEnergyDensity (β, κ)) (𝓝[>] 0) (𝓝 (4 * Real.log (z1HiggsR κ)))) ∧
    -- (3) Part A (`q = 1`): explicit real-analytic curve & volume-uniform `m = 1` exponential clustering
    (u1Q1BenchmarkCurve 0 = (1 / 210, 1 / 100) ∧
      u1Q1BenchmarkCurve 1 = (170, 1 / 100 + (2 : ℝ) ^ 76) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, u1Q1BenchmarkCurve t ∈ RegionU1FS) ∧
      AnalyticOnNhd ℝ (u1Q1FreeEnergyDensity ∘ u1Q1BenchmarkCurve) (Set.Icc 0 1)) ∧
    (∀ {β κ : ℝ}, (β, κ) ∈ OpenRegionU1FS →
      ∀ (L : Fin 4 → ℕ) (P₁ P₂ : Finset (Plaq4D' L)) (f₁ f₂ : LinkCfg U1 L → ℝ),
        Continuous f₁ → Continuous f₂ → (∀ U, |f₁ U| ≤ 1) → (∀ U, |f₂ U| ≤ 1) →
        (∀ U V, (∀ e ∈ plaqSetEdges P₁, U e = V e) → f₁ U = f₁ V) →
        (∀ U V, (∀ e ∈ plaqSetEdges P₂, U e = V e) → f₂ U = f₂ V) →
        |ppConnCorr (μU1Higgs κ) (etaPlaq4D L β) f₁ f₂| ≤
          multiPlaqGapPrefactor P₁.card P₂.card * Real.exp (-(plaqSetDist4D P₁ P₂ : ℝ))) ∧
    -- (4) Part A (`q = 1`) & general charge-`q` screening (`∀ q ≥ 1, β > 0, κ > 0`) vs. `κ = 0` pure `U(1)` area law
    (∀ (q : ℕ) [NeZero q] {β κ : ℝ}, 0 < β → 0 < κ →
      u1ChargeQLowerStringTension q β κ (q : ℤ) = 0 ∧
      u1ChargeQUpperStringTension q β κ (q : ℤ) = 0 ∧
      Tendsto (u1ChargeQSquareLoopLogArea q β κ (q : ℤ)) atTop (nhds 0)) ∧
    -- (5) Part B (`q ≥ 2`): exact `ℤ_q` 1-form center symmetry (nontrivial for `q ≥ 2`) & finite-volume `κ → ∞` `ℤ_q` Villain limit
    (∀ (L : Fin 4 → ℕ) (q : ℕ) [NeZero q] (β κ : ℝ) (η : BCochain (ZMod q) L 1),
      bd (ZMod q) L 1 η = 0 → ∀ A φ,
        u1ChargeQFullWeight L q β κ (oneFormShift L q η A) φ = u1ChargeQFullWeight L q β κ A φ) ∧
    (∀ (q : ℕ) (hq : 2 ≤ q),
      letI : NeZero q := ⟨by omega⟩
      let L : Fin 4 → ℕ := fun _ => 2
      ∃ (η : BCochain (ZMod q) L 1) (J : BCochain ℤ L 1),
        bd (ZMod q) L 1 η = 0 ∧
        (∀ β κ A φ, u1ChargeQFullWeight L q β κ (oneFormShift L q η A) φ = u1ChargeQFullWeight L q β κ A φ) ∧
        (∏ e : BoxCell L 1, znChar q ((1 * J e : ℤ) : ZMod q) (η e)) = znChar q 1 1 ∧
        znChar q 1 1 ≠ 1) ∧
    (∀ (L : Fin 4 → ℕ) (q : ℕ) [NeZero q] {β : ℝ}, 0 < β →
      (∀ (F : BoxConfig4D L → ℝ), Continuous F →
        Tendsto (fun κ : ℝ =>
          (∫ A : BoxConfig4D L, F A * u1ChargeQUnitaryWeight L q β κ A ∂(μBox4D L)) /
            u1ChargeQUnitaryZ L q β κ)
          atTop (nhds ((∑ a : ZNBoxConfig L q, F (fun e => znToU1 q (a e)) * znFreeWeight L q β a) /
            (∑ a : ZNBoxConfig L q, znFreeWeight L q β a)))) ∧
      (∀ (r : ℤ) (J : BCochain ℤ L 1),
        Tendsto (fun κ : ℝ => u1ChargeQUnitaryWilsonExpectRe L q β κ r J) atTop
          (nhds (znFreeWilsonExpectRe L q β (fun e => ((r * J e : ℤ) : ZMod q)))))) ∧
    -- (6) Part B (`q ≥ 2`): small-`β` area law for `(r : ZMod q) ≠ 0`, large-`β` perimeter law, & sharp finite-`κ` threshold
    (∀ (q : ℕ) [NeZero q] {β κ : ℝ}, 0 < β → β ≤ 1 / 210 → 0 ≤ κ → ∀ {r : ℤ}, (r : ZMod q) ≠ 0 →
      1 / (4 * β) ≤ u1ChargeQLowerStringTension q β κ r ∧
      (∀ (v₀ : SiteZ4U1) (R T : ℕ), 1 ≤ R → 1 ≤ T →
        0 < u1ChargeQBulkWilson q β κ v₀ r R T ∧
        u1ChargeQBulkWilson q β κ v₀ r R T ≤ Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ)))) ∧
    (∀ (q : ℕ) [NeZero q] {β κ : ℝ}, 170 ≤ β → 0 ≤ κ → ∀ (r : ℤ),
      u1ChargeQLowerStringTension q β κ r = 0 ∧
      u1ChargeQUpperStringTension q β κ r = 0 ∧
      Tendsto (u1ChargeQSquareLoopLogArea q β κ r) atTop (nhds 0)) ∧
    (∀ (q : ℕ) [NeZero q] {κ : ℝ}, 0 ≤ κ → ∀ {r : ℤ}, (r : ZMod q) ≠ 0 →
      (1 : ℝ) / 210 ≤ u1ChargeQCriticalCoupling q κ r ∧ u1ChargeQCriticalCoupling q κ r ≤ 170 ∧
      (∀ β : ℝ, 0 < β → β < u1ChargeQCriticalCoupling q κ r → 0 < u1ChargeQUpperStringTension q β κ r) ∧
      (∀ β : ℝ, u1ChargeQCriticalCoupling q κ r < β →
        u1ChargeQLowerStringTension q β κ r = 0 ∧ u1ChargeQUpperStringTension q β κ r = 0 ∧
        Tendsto (u1ChargeQSquareLoopLogArea q β κ r) atTop (nhds 0))) := by
  refine ⟨u1ChargeQFullZ_eq_unitaryZ,
    fun L q β κ r J hJ => u1ChargeQFullWilsonExpect_eq_unitary L q β κ r hJ,
    ⟨isOpen_openRegionU1FS, isPathConnected_regionU1FS_and_openRegionU1FS.2.1,
      isPathConnected_regionU1FS_and_openRegionU1FS.2.2, regionU1FS_subset_openRegionU1FS,
      analyticOnNhd_u1Q1FreeEnergyDensity.1, analyticOnNhd_u1Q1FreeEnergyDensity.2⟩,
    fun _ _ hp LSeq hGrow => tendsto_u1Q1FreeEnergyDensity hp LSeq hGrow,
    fun κ => ⟨fun LSeq hGrow => tendsto_u1Q1FreeEnergy_beta_zero κ LSeq hGrow,
      tendsto_u1Q1FreeEnergyDensity_nhdsWithin_zero κ⟩,
    ⟨u1Q1BenchmarkCurve_zero, u1Q1BenchmarkCurve_one, fun _ ht => u1Q1BenchmarkCurve_mem_region ht,
      u1Q1BenchmarkCurve_analytic⟩,
    fun hp L P₁ P₂ f₁ f₂ hf₁C hf₂C hf₁1 hf₂1 hf₁D hf₂D =>
      u1Q1_uniform_exp_clustering hp L P₁ P₂ f₁ f₂ hf₁C hf₂C hf₁1 hf₂1 hf₁D hf₂D,
    fun q _ _ _ hβ hκ => by
      have h := u1ChargeQ_charge_q_perimeter_law q hβ hκ
      exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    fun L q _ β κ _ hFlat A φ => u1ChargeQFullWeight_oneFormShift L q β κ hFlat A φ,
    fun _ hq => oneFormShift_nontrivial_of_ge_two hq,
    fun L q _ _ hβ => ⟨fun F hF => tendsto_u1ChargeQ_to_znVillain_expect L q hβ F hF,
      fun r J => tendsto_u1ChargeQ_wilson_to_znVillain L q hβ r J⟩,
    fun q _ _ _ hβ hSmall hκ _ hr => by
      have h := u1ChargeQ_small_beta_area_law q hβ hSmall hκ hr
      exact ⟨h.1, h.2.2⟩,
    fun q _ _ _ hβ hκ r => by
      have h := u1ChargeQ_large_beta_perimeter_law q hβ hκ r
      exact ⟨h.1, h.2.1, h.2.2.1⟩,
    fun q _ _ hκ _ hr => u1ChargeQCriticalCoupling_sharp_threshold q hκ hr⟩

/-- **Concrete Non-Vacuous Sanity Witnesses (`q = 1, 2, 3`):**
Demonstrates directly at `β_small = 1 / 210`, `β_large = 170`, `κ_small = 1 / 100`, and
`κ_H = 1 / 100 + 2 ^ 76`:
1. **`q = 1`:** `u1Q1BenchmarkCurve` connects `(1/210, 1/100)` to `(170, κ_H)` inside `OpenRegionU1FS`
   with real-analytic free-energy density; at `(1/210, 1/100)` (`κ > 0`), `W_1` has zero string
   tension (`σ_upper = 0`), whereas at `κ = 0` and `β = 1/210`, `W_1` obeys the pure-`U(1)` area law
   (`≤ exp(-(210 / 4) R T)`).
2. **`q = 2` and `q = 3`:** Both possess nontrivial `ℤ_q` 1-form symmetry (`znChar q 1 1 ≠ 1`),
   converge in finite volume as `κ → ∞` to 4D `ℤ_q` Villain at `β = 1/210`, exhibit the sharp
   loop-charge dichotomy at `(1/210, κ_H)` (`52 < σ_lower(r = 1)` while `σ_upper(r = q) = 0`),
   obey the perimeter law (`σ_upper(r = 1) = 0`) at `(170, κ_H)`, satisfy
   `1/210 ≤ β_c(q, κ_H, 1) ≤ 170`, and experience mandatory phase separation (`52 < σ_lower(γ 0)`
   vs. `σ_upper(γ 1) = 0`) along the exact same polynomial curve `u1Q1BenchmarkCurve` on which `q = 1`
   is real-analytic. -/
theorem u1_charge_q_higgs_4d_sanity_witness :
    let κH : ℝ := 1 / 100 + (2 : ℝ) ^ 76
    -- Witness 1: `q = 1` analytic curve, `κ > 0` screening, and `κ = 0` area-law contrast
    (((1 / 210 : ℝ), (1 / 100 : ℝ)) ∈ OpenRegionU1FS ∧ ((170 : ℝ), κH) ∈ OpenRegionU1FS ∧
      AnalyticOnNhd ℝ (u1Q1FreeEnergyDensity ∘ u1Q1BenchmarkCurve) (Set.Icc 0 1) ∧
      u1ChargeQUpperStringTension 1 (1 / 210) (1 / 100) 1 = 0 ∧
      (∀ (v₀ : SiteZ4U1) (R T : ℕ), 1 ≤ R → 1 ≤ T →
        u1ChargeQBulkWilson 1 (1 / 210) 0 v₀ 1 R T ≤ Real.exp (-(210 / 4 : ℝ) * ((R * T : ℕ) : ℝ)))) ∧
    -- Witness 2: `q = 2` nontrivial 1-form symmetry, loop-charge dichotomy & curve separation
    (znChar 2 1 1 ≠ 1 ∧
      52 < u1ChargeQLowerStringTension 2 (1 / 210) κH 1 ∧
      u1ChargeQUpperStringTension 2 (1 / 210) κH 2 = 0 ∧
      u1ChargeQUpperStringTension 2 170 κH 1 = 0 ∧
      (1 : ℝ) / 210 ≤ u1ChargeQCriticalCoupling 2 κH 1 ∧ u1ChargeQCriticalCoupling 2 κH 1 ≤ 170 ∧
      52 < u1ChargeQLowerStringTension 2 (u1Q1BenchmarkCurve 0).1 (u1Q1BenchmarkCurve 0).2 1 ∧
      u1ChargeQUpperStringTension 2 (u1Q1BenchmarkCurve 1).1 (u1Q1BenchmarkCurve 1).2 1 = 0) ∧
    -- Witness 3: `q = 3` nontrivial 1-form symmetry, loop-charge dichotomy & curve separation
    (znChar 3 1 1 ≠ 1 ∧
      52 < u1ChargeQLowerStringTension 3 (1 / 210) κH 1 ∧
      u1ChargeQUpperStringTension 3 (1 / 210) κH 3 = 0 ∧
      u1ChargeQUpperStringTension 3 170 κH 1 = 0 ∧
      (1 : ℝ) / 210 ≤ u1ChargeQCriticalCoupling 3 κH 1 ∧ u1ChargeQCriticalCoupling 3 κH 1 ≤ 170 ∧
      52 < u1ChargeQLowerStringTension 3 (u1Q1BenchmarkCurve 0).1 (u1Q1BenchmarkCurve 0).2 1 ∧
      u1ChargeQUpperStringTension 3 (u1Q1BenchmarkCurve 1).1 (u1Q1BenchmarkCurve 1).2 1 = 0) := by
  intro κH
  have hκHpos : 0 < κH := by dsimp only [κH]; positivity
  have hβsPos : (0 : ℝ) < 1 / 210 := by norm_num
  have h52 : (52 : ℝ) < 1 / (4 * ((1 : ℝ) / 210)) := by norm_num
  have hQ1ZeroKappa : ∀ (v₀ : SiteZ4U1) (R T : ℕ), 1 ≤ R → 1 ≤ T →
      u1ChargeQBulkWilson 1 (1 / 210) 0 v₀ 1 R T ≤ Real.exp (-(210 / 4 : ℝ) * ((R * T : ℕ) : ℝ)) := fun v₀ R T hR hT => by
    have hEq : u1ChargeQBulkWilson 1 (1 / 210) 0 v₀ 1 R T = u1VillainBulkWilson (1 / 210) v₀ 1 R T := by
      have h1 := tendsto_u1ChargeQRectBulk_centeredBox 1 v₀ 1 R T hR hT hβsPos le_rfl
      have h2 := tendsto_u1VillainRectBulk_centeredBox v₀ 1 R T hR hT hβsPos
      have hSeq : (fun n => u1ChargeQRectBulkExpect 1 (centeredBoxLo n) (centeredBoxL n) v₀ 1 R T (1 / 210) 0) =
          fun n => u1VillainRectBulkExpect (centeredBoxLo n) (centeredBoxL n) v₀ 1 R T (1 / 210) :=
        funext fun n => by
          unfold u1ChargeQRectBulkExpect u1VillainRectBulkExpect
          split_ifs with hIn
          · rw [u1ChargeQUnitaryWilsonExpectRe_kappa_zero _ 1 hβsPos]
          · rfl
      rw [hSeq] at h1; exact tendsto_nhds_unique h1 h2
    rw [hEq]
    have hArea := (u1VillainBulkWilson_area_law hβsPos le_rfl v₀ one_ne_zero R T hR hT).2
    rw [show (210 / 4 : ℝ) = 1 / (4 * (1 / 210 : ℝ)) by norm_num]; exact hArea
  have hW1 : ((1 / 210 : ℝ), (1 / 100 : ℝ)) ∈ OpenRegionU1FS ∧ ((170 : ℝ), κH) ∈ OpenRegionU1FS ∧
      AnalyticOnNhd ℝ (u1Q1FreeEnergyDensity ∘ u1Q1BenchmarkCurve) (Set.Icc 0 1) ∧
      u1ChargeQUpperStringTension 1 (1 / 210) (1 / 100) 1 = 0 ∧
      (∀ (v₀ : SiteZ4U1) (R T : ℕ), 1 ≤ R → 1 ≤ T →
        u1ChargeQBulkWilson 1 (1 / 210) 0 v₀ 1 R T ≤ Real.exp (-(210 / 4 : ℝ) * ((R * T : ℕ) : ℝ))) :=
    ⟨regionU1FS_subset_openRegionU1FS (u1Q1BenchmarkCurve_zero ▸ u1Q1BenchmarkCurve_mem_region ⟨le_rfl, zero_le_one⟩),
      regionU1FS_subset_openRegionU1FS (u1Q1BenchmarkCurve_one ▸ u1Q1BenchmarkCurve_mem_region ⟨zero_le_one, le_rfl⟩),
      u1Q1BenchmarkCurve_analytic,
      (u1ChargeQ_charge_q_perimeter_law 1 hβsPos (by norm_num : (0 : ℝ) < 1 / 100)).2.2.2.1,
      hQ1ZeroKappa⟩
  have h2ne : ((1 : ℤ) : ZMod 2) ≠ 0 := by decide
  have h3ne : ((1 : ℤ) : ZMod 3) ≠ 0 := by decide
  have hC2 := u1ChargeQ_curve_phase_separation 2 h2ne u1Q1BenchmarkCurve
    (by rw [u1Q1BenchmarkCurve_zero]; norm_num) (by rw [u1Q1BenchmarkCurve_zero])
    (by rw [u1Q1BenchmarkCurve_zero]; norm_num) (by rw [u1Q1BenchmarkCurve_one])
    (by rw [u1Q1BenchmarkCurve_one]; positivity)
  have hC3 := u1ChargeQ_curve_phase_separation 3 h3ne u1Q1BenchmarkCurve
    (by rw [u1Q1BenchmarkCurve_zero]; norm_num) (by rw [u1Q1BenchmarkCurve_zero])
    (by rw [u1Q1BenchmarkCurve_zero]; norm_num) (by rw [u1Q1BenchmarkCurve_one])
    (by rw [u1Q1BenchmarkCurve_one]; positivity)
  have hT2 := u1ChargeQCriticalCoupling_sharp_threshold 2 hκHpos.le h2ne
  have hT3 := u1ChargeQCriticalCoupling_sharp_threshold 3 hκHpos.le h3ne
  refine ⟨hW1,
    ⟨znChar_one_ne_one 2 (by decide),
      lt_of_lt_of_le h52 (u1ChargeQ_small_beta_area_law 2 hβsPos le_rfl hκHpos.le h2ne).1,
      (u1ChargeQ_charge_q_perimeter_law 2 hβsPos hκHpos).2.2.2.1,
      (u1ChargeQ_large_beta_perimeter_law 2 le_rfl hκHpos.le 1).2.1,
      hT2.1, hT2.2.1,
      lt_of_lt_of_le (by rw [u1Q1BenchmarkCurve_zero]; exact h52) hC2.1, hC2.2.2⟩,
    ⟨znChar_one_ne_one 3 (by decide),
      lt_of_lt_of_le h52 (u1ChargeQ_small_beta_area_law 3 hβsPos le_rfl hκHpos.le h3ne).1,
      (u1ChargeQ_charge_q_perimeter_law 3 hβsPos hκHpos).2.2.2.1,
      (u1ChargeQ_large_beta_perimeter_law 3 le_rfl hκHpos.le 1).2.1,
      hT3.1, hT3.2.1,
      lt_of_lt_of_le (by rw [u1Q1BenchmarkCurve_zero]; exact h52) hC3.1, hC3.2.2⟩⟩

end
end SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D
