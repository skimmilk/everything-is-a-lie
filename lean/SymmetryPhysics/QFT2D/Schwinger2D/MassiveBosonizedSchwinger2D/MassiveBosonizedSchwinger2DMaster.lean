/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.SubcriticalSineGordonSymmetries
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.Critical4PiCounterterm
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeBCIndependence
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeExpClustering
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeSpontaneousCPBreaking

/-!
# Massive Bosonized 2D Schwinger / Massive Sine-Gordon Master Module

**Scope boundary (read first):** Constructing the full non-perturbative UV-cutoff-removed
continuum bosonic Gibbs measure at the critical Schwinger coupling `β² = 4π`, and proving
exact non-perturbative equivalence with the massive fermionic Schwinger model (`QED₂` at
finite fermion mass `m_f > 0`), remain open. A measure with a fixed UV cutoff (heat-kernel
smoothing `δ > 0` or lattice spacing) is NOT the continuum `β² = 4π` model.

Within those explicit boundaries, this master module unifies three machine-checked pillars:

1. **Part A — Subcritical (`0 < β² < 4π`) Continuum 2D Massive Sine-Gordon Measure on `T²`**
   (`SubcriticalSineGordonMeasure.lean`, `SubcriticalSineGordonSymmetries.lean`):
   uniform exponential integrability `sup_{δ > 0} E[exp(g V_δ)] < ∞`, `L^p` convergence
   `exp(g V_δ) → exp(g V_0)` for every `1 ≤ p < ∞`, strict positivity `0 < Z_0 < ∞`, genuine
   UV-cutoff-removed continuum probability measure `massiveSineGordonMeasure m hm β hβ g θ`,
   exact `2π`-periodicity in `θ`, `θ ↦ θ + π` sign flip, and exact CP equivariance `φ ↦ -φ`
   sending `θ ↦ -θ` (invariance at `θ = 0, π`).

2. **Part B — Critical `β² = 4π` Vacuum-Energy Counterterm & `L²`-Divergence Boundary**
   (`Critical4PiCounterterm.lean`):
   explicit proof that `β = colemanBeta = 2√π` sits strictly outside Part A with logarithmic
   `L²` divergence (`Ω(log N)` / `Ω(-log δ)`) and bare second-order free energy diverging to `-∞`;
   construction of the strictly `θ`-independent vacuum-energy counterterm
   `criticalVacEnergyCounterterm` giving a UV-finite renormalized second-order free energy with
   positive `sin² θ` piece matching infinite-volume `QED₂` (`MassiveQED2PerturbationMaster`).

3. **Part C — Fixed-Cutoff 2D Lattice Cosine Phase Diagram: Unique Vacuum vs. Spontaneous CP
   Breaking at `θ = π`** (`LatticeUniqueVacuum.lean`, `LatticeGibbsExistence.lean`,
   `LatticeBCIndependence.lean`, `LatticeExpClustering.lean`, `LatticeSpontaneousCPBreaking.lean`):
   - **Unique vacuum, existence, BC-independence, and exponential clustering (`|μ| β² < m_γ²`,
     every `κ ≥ 0, m_γ > 0, β ∈ ℝ`, including `κ = 1, β = 2√π`):** existence of a tempered
     infinite-volume `ℤ²` DLR Gibbs measure `ν` via Prokhorov compactness of `latBoxBCMeasureExt`,
     uniqueness (`z2_unique_dlr_gibbs_state`), unbroken CP symmetry (`⟨φ_x⟩ = 0` at `θ ∈ {0, π}`),
     boundary-condition-independent convergence for any exhausting boxes `V_n ↑ ℤ²` and uniformly
     bounded boundary conditions `|η_n| ≤ B`, and volume-uniform exponential clustering
     `|⟨φ_x φ_y⟩| ≤ (1 / (m_γ² - |μ| β²)) (4κ / (4κ + m_γ² - |μ| β²))^{d(x, y)}`.
   - **Subsequential infinite-volume spontaneous CP breaking & LRO at `θ = π`:** for any
     `m_γ > 0, β > 0`, at sufficiently large lattice stiffness `κ ≥ κ₀(m_γ, β)` (equivalently
     small effective sine-Gordon coupling `β² / κ` on the fixed-cutoff lattice, NOT reaching
     `β² / κ = 4π` at `κ = 1`) and `μ ≥ μ₀(κ, m_γ, β)`, volume-uniform finite-volume long-range
     order holds (`∫ φ p * φ q ≥ (π / (2 β))² / 2`), and a subsequence `4 * (sub j + 1) → ∞`
     extracts three infinite-volume correlation-function limits `S_+`, `S_-`, `S_sym` of the
     finite-volume expectations (`latCosinePlusMeasure`, `latCosineMinusMeasure`,
     `latCosineMeasure`) with `S_+ ≠ S_-`, uniform spontaneous magnetization
     `S_+^{(1)}(![z]) ≥ ssbMagConst m_γ β > 0 > -ssbMagConst m_γ β ≥ S_-^{(1)}(![z])`,
     `S_sym^{(1)}(![z]) = 0`, and uniform infinite-volume long-range order
     `S_sym^{(2)}(![x, y]) ≥ (π / (2 β))² / 2`. Note the distinction from Part C.1: `S_+`,
     `S_-`, and `S_sym` are subsequential correlation-function limits on finite-product
     observables; no infinite-volume probability measure and no Gibbs/DLR condition is proved
     for `S_+` and `S_-`.
   - **Classical vs. quantum `θ = π` threshold separation (Dempsey–Klebanov–Pufu–Zan,
     `arXiv:2311.04738`):** verifies `1 / (2 e^γ √π) < 1 / 5 < 3335 / 10000`, recording that the
     classical tree-level double-well curvature sign-change `m_γ / (2 e^γ) ≈ 0.1586 e` is strictly
     below the true continuum `QED₂` critical point `m_f ≈ 0.3335 e`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- **Unified Master Theorem — Subcritical Continuum Measure (`0 < β² < 4π`), Critical `β² = 4π`
Second-Order Counterterm & `L²`-Divergence Boundary, and 2D Lattice Cosine Phase Diagram:**
combines Parts A, B, and C into a single verified interface with explicit hypotheses for each
parameter regime. -/
theorem massiveBosonizedSchwinger2D_master :
    -- Part A: Subcritical continuum 2D massive sine-Gordon measure (`0 < β² < 4π`) on `T²`
    (∀ (m : ℝ) (hm : 0 < m) (β : ℝ) (hβ : β ^ 2 < 4 * Real.pi) (g θ : ℝ),
      0 < massiveSineGordonZ m hm β hβ g θ ∧
      IsProbabilityMeasure (massiveSineGordonMeasure m hm β hβ g θ) ∧
      massiveSineGordonMeasure m hm β hβ g (θ + 2 * Real.pi) =
        massiveSineGordonMeasure m hm β hβ g θ ∧
      (massiveSineGordonMeasure m hm β hβ g θ).map (fun ω : GFFSample => -ω) =
        massiveSineGordonMeasure m hm β hβ g (-θ)) ∧
    -- Part B: Critical `β² = 4π` `L²`-divergence boundary and renormalized second-order free energy
    (∀ (m μ e : ℝ), 0 < m → μ ≠ 0 → e ≠ 0 → ∀ θ : ℝ,
      ¬ (colemanBeta ^ 2 < 4 * Real.pi) ∧
      Tendsto (fun δ : ℝ => criticalSecondOrderFreeEnergyBare m μ δ θ)
        (nhdsWithin 0 (Set.Ioi 0)) atBot ∧
      Tendsto (fun δ : ℝ => criticalSecondOrderFreeEnergyRen m μ δ θ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (criticalSecondOrderFreeEnergyCont m μ θ)) ∧
      criticalSecondOrderFreeEnergyCont m μ θ - criticalSecondOrderFreeEnergyCont m μ 0 =
        (1 / 2) * μ ^ 2 * Real.sin θ ^ 2 * criticalNegExpIntegral m ∧
      0 < criticalNegExpIntegral m) ∧
    -- Part C.1: Uniformly convex 2D lattice regime (`|μ| β² < m_γ²`, arbitrary `κ ≥ 0, β ∈ ℝ`):
    -- existence, uniqueness, unbroken CP, BC-independence, and exponential clustering
    (∀ (κ m_γ μ β θ : ℝ), 0 ≤ κ → 0 < m_γ → |μ| * β ^ 2 < m_γ ^ 2 →
      ∃ ν : Measure (ℤ × ℤ → ℝ), IsZ2CosineDLR κ m_γ μ β θ ν ∧
        (∀ ν' : Measure (ℤ × ℤ → ℝ), IsZ2CosineDLR κ m_γ μ β θ ν' →
          ∀ (S : Finset (ℤ × ℤ)) (L : ℤ × ℤ → ℝ) (f : (ℤ × ℤ → ℝ) → ℝ),
            IsFinLipZ2 S L f → ∫ φ, f φ ∂ν' = ∫ φ, f φ ∂ν) ∧
        (∀ (B : ℝ), 0 ≤ B → ∀ (V : ℕ → Finset (ℤ × ℤ)), (∀ z, ∀ᶠ n in atTop, z ∈ V n) →
          ∀ (η : ℕ → ℤ × ℤ → ℝ), (∀ n z, |η n z| ≤ B) →
          ∀ (S : Finset (ℤ × ℤ)) (L : ℤ × ℤ → ℝ) (f : (ℤ × ℤ → ℝ) → ℝ),
            IsFinLipZ2 S L f →
            Tendsto (fun n => ∫ φ, f φ ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n)) atTop
              (nhds (∫ φ, f φ ∂ν)))) ∧
    (∀ (N : ℕ), 2 ≤ N → ∀ (κ m_γ μ β θ : ℝ), 0 ≤ κ → 0 < m_γ → |μ| * β ^ 2 < m_γ ^ 2 →
      (θ = 0 ∨ θ = Real.pi) → ∀ x y : Lat2D N,
        |∫ φ : LatField N, φ x * φ y ∂latCosineMeasure N κ m_γ μ β θ| ≤
          (1 / (m_γ ^ 2 - |μ| * β ^ 2)) *
            (4 * κ / (4 * κ + m_γ ^ 2 - |μ| * β ^ 2)) ^ torusDistL1 x y) ∧
    -- Part C.2: Subsequential infinite-volume `θ = π` spontaneous CP breaking (`S_+ ≠ S_-` & LRO)
    -- at large lattice stiffness `κ ≥ κ₀(m_γ, β)` (small effective coupling `β² / κ`) and large `μ`
    -- (correlation-function limits of finite-volume lattice expectations; no DLR measure for `S_±`)
    (∀ (m_γ β : ℝ), 0 < m_γ → 0 < β →
      ∃ κ₀ : ℝ, 0 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
        ∃ μ₀ : ℝ, 1 ≤ μ₀ ∧ 4 * κ / β ^ 2 ≤ μ₀ ∧ ∀ μ : ℝ, μ₀ ≤ μ →
          (∀ (k : ℕ), 1 ≤ k → ∀ p q : Lat2D (4 * k),
            (Real.pi / (2 * β)) ^ 2 / 2 ≤
              ∫ φ : LatField (4 * k), φ p * φ q ∂latCosineMeasure (4 * k) κ m_γ μ β Real.pi) ∧
          ∃ (sub : ℕ → ℕ) (S_plus S_minus S_sym : ∀ n : ℕ, (Fin n → ℤ × ℤ) → ℝ),
            StrictMono sub ∧
            (∀ n (x : Fin n → ℤ × ℤ),
              Tendsto (fun j => ∫ φ : LatField (4 * (sub j + 1)),
                  (∏ i : Fin n, φ (z2ToLat (sub j + 1) (by omega) (x i)))
                  ∂latCosinePlusMeasure (4 * (sub j + 1)) κ m_γ μ β)
                atTop (nhds (S_plus n x)) ∧
              Tendsto (fun j => ∫ φ : LatField (4 * (sub j + 1)),
                  (∏ i : Fin n, φ (z2ToLat (sub j + 1) (by omega) (x i)))
                  ∂latCosineMinusMeasure (4 * (sub j + 1)) κ m_γ μ β)
                atTop (nhds (S_minus n x)) ∧
              Tendsto (fun j => ∫ φ : LatField (4 * (sub j + 1)),
                  (∏ i : Fin n, φ (z2ToLat (sub j + 1) (by omega) (x i)))
                  ∂latCosineMeasure (4 * (sub j + 1)) κ m_γ μ β Real.pi)
                atTop (nhds (S_sym n x))) ∧
            S_plus ≠ S_minus ∧
            (∀ z : ℤ × ℤ, ssbMagConst m_γ β ≤ S_plus 1 ![z] ∧
              S_minus 1 ![z] ≤ -ssbMagConst m_γ β ∧ S_sym 1 ![z] = 0) ∧
            (∀ x y : ℤ × ℤ, (Real.pi / (2 * β)) ^ 2 / 2 ≤ S_sym 2 ![x, y])) ∧
    -- Part C.3: Classical vs. quantum `θ = π` threshold separation (`arXiv:2311.04738`)
    (1 / (2 * Real.exp Real.eulerMascheroniConstant * Real.sqrt Real.pi) < 1 / 5 ∧
      (1 / 5 : ℝ) < 3335 / 10000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, classical_vs_quantum_cp_threshold_separation⟩
  · intro m hm β hβ g θ
    exact ⟨massiveSineGordonZ_pos hm hβ g θ,
      isProbabilityMeasure_massiveSineGordonMeasure hm hβ g θ,
      massiveSineGordonMeasure_add_two_pi hm hβ g θ,
      massiveSineGordonMeasure_map_neg hm hβ g θ⟩
  · intro m μ e hm hμ he θ
    have h := critical_4pi_counterterm_summary hm hμ he θ
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  · intro κ m_γ μ β θ hκ hm hsub
    obtain ⟨ν, hν⟩ := exists_z2_cosine_dlr_gibbs_state (θ := θ) hκ hm hsub
    exact ⟨ν, hν, fun ν' hν' S L f hf => z2_unique_dlr_gibbs_state hκ hm hsub hν' hν hf,
      fun B hB V hV η hη S L f hf => tendsto_latBoxBCMeasureExt_independent_of_bc hκ hm hsub hB hV hη hν hf⟩
  · intro N hN κ m_γ μ β θ hκ hm hsub hθ x y
    exact (latCosine_exp_clustering hN hκ hm hsub hθ x y).2.2
  · intro m_γ β hm hβ
    obtain ⟨κ₁, hκ₁, hthr₁⟩ := latCosine_uniform_lro hm hβ
    obtain ⟨κ₂, hκ₂, hthr₂⟩ := exists_infinite_volume_cp_breaking_states hm hβ
    refine ⟨max κ₁ κ₂, le_trans hκ₁ (le_max_left _ _), fun κ hκ => ?_⟩
    obtain ⟨μ₁, hμ₁1, hμ₁κ, hlro_fv⟩ := hthr₁ κ ((le_max_left _ _).trans hκ)
    obtain ⟨μ₂, hμ₂1, hμ₂κ, hst⟩ := hthr₂ κ ((le_max_right _ _).trans hκ)
    refine ⟨max μ₁ μ₂, le_trans hμ₁1 (le_max_left _ _), le_trans hμ₁κ (le_max_left _ _), fun μ hμ => ?_⟩
    obtain ⟨sub, S_plus, S_minus, S_sym, hmono, htend, _, _, _, _, _, _, hmag, hne, hlro⟩ :=
      hst μ ((le_max_right _ _).trans hμ)
    exact ⟨fun k hk p q => hlro_fv μ ((le_max_left _ _).trans hμ) k hk p q,
      sub, S_plus, S_minus, S_sym, hmono, htend, hne, hmag, hlro⟩

/-- **Concrete Non-Vacuity Witnesses for Parts A, B, and C:**
instantiates explicit parameter choices (`β = 1` for Part A; `β = colemanBeta = 2√π` for Part B
and Part C.1 at `κ = 1, m_γ = 4, μ = 1 / 2`; `m_γ = 1, β = 1` for Part C.2) proving every
hypothesis set in `massiveBosonizedSchwinger2D_master` is non-vacuously satisfiable. -/
theorem massiveBosonizedSchwinger2D_nonvacuity_witnesses :
    -- Part A witness (`m = 1, β = 1 < 2√π, g = 1, θ = π`)
    ((1 : ℝ) ^ 2 < 4 * Real.pi) ∧
    -- Part B witness (`β = 2√π` is outside `β² < 4π` with strictly positive `θ`-difference)
    (¬ (colemanBeta ^ 2 < 4 * Real.pi) ∧
      0 < criticalSecondOrderFreeEnergyCont 1 1 (Real.pi / 2) -
          criticalSecondOrderFreeEnergyCont 1 1 0) ∧
    -- Part C.1 witness at `κ = 1, β = colemanBeta = 2√π, m_γ = 4, μ = 1 / 2, θ = π`:
    -- unique tempered `ℤ²` DLR Gibbs state exists and has unbroken CP (`∫ φ (0, 0) ∂ν = 0`)
    (∃ ν : Measure (ℤ × ℤ → ℝ), IsZ2CosineDLR 1 4 (1 / 2) colemanBeta Real.pi ν ∧
      ∫ φ : ℤ × ℤ → ℝ, φ (0, 0) ∂ν = 0) ∧
    -- Part C.2 witness (`m_γ = 1, β = 1`): strictly positive spontaneous magnetization bound
    0 < ssbMagConst 1 1 := by
  have hsub_c : |(1 / 2 : ℝ)| * colemanBeta ^ 2 < (4 : ℝ) ^ 2 := by
    rw [abs_of_pos (by norm_num), colemanBeta_sq]
    linarith [Real.pi_lt_four]
  obtain ⟨ν, hν⟩ := exists_z2_cosine_dlr_gibbs_state (κ := 1) (m_γ := 4) (μ := 1 / 2)
    (β := colemanBeta) (θ := Real.pi) zero_le_one (by norm_num) hsub_c
  refine ⟨massiveSineGordonMeasure_subcritical_witness.1,
    ⟨critical_4pi_counterterm_witness.1, critical_4pi_counterterm_witness.2.1⟩,
    ⟨ν, hν, z2_dlr_gibbs_cp_unbroken zero_le_one (by norm_num) hsub_c (Or.inr rfl) hν (0, 0)⟩,
    ssbMagConst_pos zero_lt_one zero_lt_one⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
