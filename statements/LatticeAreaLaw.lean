/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D3AreaLaw
import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D3ReflectionPositivity
import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D4AreaLaw
import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D4ReflectionPositivity
import EverythingIsALie.LatticeGauge.SU2.D3Plaquette
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Lattice Confinement: Proved 3D/4D `ℤ₂` Area Laws & Open 4D Non-Abelian Frontier

Separates the **proved** non-decoupled 3D and 4D Euclidean `ℤ₂` lattice gauge theory theorems from
the **open** 4D non-Abelian Yang–Mills frontier, proved directly on finite-volume Boltzmann measures
without closed-form decoupling shortcuts or uninterpreted hypotheses.

- **Proved 3D `ℤ₂` (`lattice3DZ2_strong_coupling_area_law_proved`,
  `uniform_string_tension_lower_bound_3dz2_proved`,
  `lattice3DZ2_os_rp_proved`):** Uniform-in-`(Lx, Ly, Lz)` 3D `ℤ₂` strong-coupling Peierls
  exponential area-law sandwich (`β₀ = 1 / 2^29`), effective string-tension lower bound, and exact
  finite-volume 3D Osterwalder–Seiler site-plane reflection positivity + OS Cauchy–Schwarz +
  non-trivial `1×1×2` OS pre-Hilbert witness (`LatticeZ2D3AreaLaw.lean`,
  `LatticeZ2D3ReflectionPositivity.lean`).
- **Proved 4D `ℤ₂` (`lattice4DZ2_area_law_and_os_rp_proved`,
  `lattice4DZ2_nondecoupling_check`):** Uniform-in-4D-volume `L : Fin 4 → ℕ` 4D `ℤ₂` Peierls
  exponential area-law sandwich (`2^44 * tanh β < 1`), exact finite-volume 4D Osterwalder–Seiler
  site-plane reflection positivity + OS Cauchy–Schwarz for all `Lx, Ly, Lz, T, β`, non-trivial
  `1×1×1×2` 4D OS pre-Hilbert & null-space witness, and 3-cube Bianchi non-decoupling / single-
  plaquette sanity checks (`LatticeZ2D4AreaLaw.lean`, `LatticeZ2D4ReflectionPositivity.lean`).
- **Open (`Remaining4DNonAbelianOpenFrontier`):** 4D non-Abelian `SU(2)`/`SU(3)` uniform-in-volume
  strong-coupling Haar area law and thermodynamic limit, infinite-volume OS reconstruction,
  continuum scaling `β → ∞`, and the 4D Yang–Mills mass gap remain open.
-/

namespace EverythingIsALie.Statements

open EverythingIsALie.LatticeGauge
open scoped BigOperators

/-! ### 1. Proved Intermediate Target: Uniform-in-Volume 3D `ℤ₂` Strong-Coupling Area Law -/

/-- Uniform-in-volume 3D `ℤ₂` strong-coupling exponential area-law sandwich directly over
`wilsonRectExpectation3D`. -/
def Lattice3DZ2StrongCouplingAreaLaw : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, 0 < β → β < β₀ →
      ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧
        ∀ (Lx Ly Lz R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1)),
          1 ≤ R → 1 ≤ T →
            Real.exp (-(Real.log (1 / Real.tanh β)) * (R * T : ℝ)) ≤
              wilsonRectExpectation3D Lx Ly Lz R T hR hT z₀ β ∧
            wilsonRectExpectation3D Lx Ly Lz R T hR hT z₀ β ≤
              C * Real.exp (-σ * (R * T : ℝ))

/-- Elementary hyperbolic bound `tanh β ≤ β` for all `β ≥ 0` via the FTC on
`x ↦ (x - 1) * exp x + (x + 1) * exp (-x)`. -/
theorem tanh_le_self_of_nonneg {β : ℝ} (hβ : 0 ≤ β) : Real.tanh β ≤ β := by
  have hDeriv : ∀ t ∈ Set.uIcc (0 : ℝ) β,
      HasDerivAt (fun x => (x - 1) * Real.exp x + (x + 1) * Real.exp (-x))
        (t * (Real.exp t - Real.exp (-t))) t := fun t _ => by
    have h1 := ((hasDerivAt_id t).sub_const 1).mul (Real.hasDerivAt_exp t)
    have hNeg : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * -1) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    exact (h1.add (((hasDerivAt_id t).add_const 1).mul hNeg)).congr_deriv (by simp only [id_eq]; ring)
  have hInt : IntervalIntegrable (fun t : ℝ => t * (Real.exp t - Real.exp (-t)))
      MeasureTheory.volume 0 β :=
    (continuous_id.mul (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg))).intervalIntegrable 0 β
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt
  have hNonneg : 0 ≤ ∫ t in (0 : ℝ)..β, t * (Real.exp t - Real.exp (-t)) :=
    intervalIntegral.integral_nonneg hβ fun t ht =>
      mul_nonneg ht.1 (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [ht.1])))
  rw [hEq] at hNonneg
  have hSub : 0 ≤ (β - 1) * Real.exp β + (β + 1) * Real.exp (-β) := by
    simpa [Real.exp_zero] using hNonneg
  rw [Real.tanh_eq, div_le_iff₀ (add_pos (Real.exp_pos β) (Real.exp_pos (-β)))]
  linarith

/-- Direct proof of the uniform-in-volume 3D `ℤ₂` strong-coupling area law with explicit
`β₀ = 1 / 2^29` via `wilsonRectExpectation3D_sandwich_3d_area_law` (`LatticeZ2D3AreaLaw.lean`). -/
theorem lattice3DZ2_strong_coupling_area_law_proved :
    Lattice3DZ2StrongCouplingAreaLaw := by
  refine ⟨1 / (2 : ℝ) ^ 29, by positivity, fun β hβ hβlt => ?_⟩
  have hTanhPos : 0 < Real.tanh β := tanh_pos_of_pos hβ
  have hHighT : (2 : ℝ) ^ 28 * Real.tanh β < 1 := by
    have h1 := mul_le_mul_of_nonneg_left (tanh_le_self_of_nonneg (le_of_lt hβ)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 28)
    have h2 := mul_lt_mul_of_pos_left hβlt (by positivity : (0 : ℝ) < (2 : ℝ) ^ 28)
    linarith [show (2 : ℝ) ^ 28 * (1 / (2 : ℝ) ^ 29) = 1 / 2 by norm_num]
  have h4096 : 4096 * Real.tanh β < 1 := by nlinarith [show (4096 : ℝ) ≤ (2 : ℝ) ^ 28 by norm_num]
  refine ⟨1 / (1 - 4096 * Real.tanh β), wegner3dStringTensionLower β,
    div_pos one_pos (by linarith), wegner3dStringTensionLower_pos hβ hHighT, fun Lx Ly Lz R T hR hT z₀ hR1 hT1 => ?_⟩
  have hSand := wilsonRectExpectation3D_sandwich_3d_area_law Lx Ly Lz R T hR1 hT1 hR hT z₀ hβ hHighT
  have hLog : Real.log (1 / Real.tanh β) = wegner2dStringTension β := by rw [one_div, Real.log_inv, wegner2dStringTension]
  simpa only [hLog] using hSand

/-- **Uniform-in-Volume 3D `ℤ₂` Effective String-Tension Lower Bound:** For `2^28 * tanh β < 1`,
`-log ⟨W(R×T)⟩ / (R*T)` is trapped uniformly in `(Lx, Ly, Lz)` inside `[σ₃(β) - log C / (RT), σ₂(β)]`. -/
def UniformStringTensionLowerBound3DZ2 : Prop :=
  ∀ β : ℝ, 0 < β → (2 : ℝ) ^ 28 * Real.tanh β < 1 →
    0 < wegner3dStringTensionLower β ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ (Lx Ly Lz R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1)),
        1 ≤ R → 1 ≤ T →
          wegner3dStringTensionLower β - Real.log C / (R * T : ℝ) ≤
            -Real.log (wilsonRectExpectation3D Lx Ly Lz R T hR hT z₀ β) / (R * T : ℝ) ∧
          -Real.log (wilsonRectExpectation3D Lx Ly Lz R T hR hT z₀ β) / (R * T : ℝ) ≤
            wegner2dStringTension β

/-- Proof of `UniformStringTensionLowerBound3DZ2` directly from the 3D Peierls sandwich. -/
theorem uniform_string_tension_lower_bound_3dz2_proved :
    UniformStringTensionLowerBound3DZ2 := by
  intro β hβ hHighT
  have hTanhPos : 0 < Real.tanh β := tanh_pos_of_pos hβ
  have h4096 : 4096 * Real.tanh β < 1 := by nlinarith [show (4096 : ℝ) ≤ (2 : ℝ) ^ 28 by norm_num]
  set C : ℝ := 1 / (1 - 4096 * Real.tanh β)
  have hCpos : 0 < C := div_pos one_pos (by linarith)
  refine ⟨wegner3dStringTensionLower_pos hβ hHighT, C, hCpos, fun Lx Ly Lz R T hR hT z₀ hR1 hT1 => ?_⟩
  have hSand := wilsonRectExpectation3D_sandwich_3d_area_law Lx Ly Lz R T hR1 hT1 hR hT z₀ hβ hHighT
  have hWpos := wilsonRectExpectation3D_pos Lx Ly Lz R T hR hT z₀ hβ
  have hRTpos : (0 : ℝ) < (R * T : ℝ) := by positivity
  have hLogLo : -wegner2dStringTension β * (R * T : ℝ) ≤
      Real.log (wilsonRectExpectation3D Lx Ly Lz R T hR hT z₀ β) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hSand.1
  have hLogHi : Real.log (wilsonRectExpectation3D Lx Ly Lz R T hR hT z₀ β) ≤
      Real.log C + -wegner3dStringTensionLower β * (R * T : ℝ) := by
    have h := Real.log_le_log hWpos hSand.2
    rw [Real.log_mul (ne_of_gt hCpos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h; exact h
  exact ⟨by rw [le_div_iff₀ hRTpos, sub_mul, div_mul_cancel₀ _ (ne_of_gt hRTpos)]; linarith,
         by rw [div_le_iff₀ hRTpos]; linarith⟩

/-! ### 2. Non-Vacuity & Anti-Degeneracy Sanity Checks -/

/-- **Non-Vacuity Check 1 (Genuinely Non-Decoupled 3D Measure):** On `1×1×1`,
`wilsonRectExpectation3D` strictly exceeds the decoupled 2D value `Real.tanh β` for `β > 0`. -/
theorem nontrivial_loop_witness_3dz2 {β : ℝ} (hβ : 0 < β) :
    wilsonRectExpectation3D 1 1 1 1 1 le_rfl le_rfl 0 β =
      (Real.tanh β + (Real.tanh β) ^ 5) / (1 + (Real.tanh β) ^ 6) ∧
    Real.tanh β < wilsonRectExpectation3D 1 1 1 1 1 le_rfl le_rfl 0 β := by
  have hEq := wilsonRectExpectation3D_unitCube_sanity β
  exact ⟨hEq, hEq ▸ (unitCube3D_strictly_exceeds_2d_area_law hβ (.xy (0, 0, 0))).2⟩

/-- **Non-Vacuity Check 2 (`0 < β` is Load-Bearing):** At `β = 0`, `wilsonRectExpectation3D`
vanishes identically, falsifying any positive exponential lower bound `exp(-σ RT)`. -/
theorem zero_beta_vanishes_3dz2 :
    wilsonRectExpectation3D 1 1 1 1 1 le_rfl le_rfl 0 0 = 0 ∧
    ¬ ∃ σ : ℝ, Real.exp (-σ * (1 * 1 : ℝ)) ≤
      wilsonRectExpectation3D 1 1 1 1 1 le_rfl le_rfl 0 0 := by
  have hZero : wilsonRectExpectation3D 1 1 1 1 1 le_rfl le_rfl 0 0 = 0 := by
    rw [wilsonRectExpectation3D_unitCube_sanity, Real.tanh_zero]; norm_num
  refine ⟨hZero, fun ⟨σ, hLe⟩ => ?_⟩
  rw [hZero] at hLe; exact absurd hLe (not_le.mpr (Real.exp_pos _))

/-- **Non-Vacuity Check 3 (`β < β₀` is Load-Bearing):** On `1×1×1`, `wilsonRectExpectation3D < 1`
for every `β > 0`, while `Real.tanh β → 1` as `β → ∞`, so `2^28 * tanh β < 1` fails at large `β`. -/
theorem large_beta_strictly_below_one_3dz2 :
    (∀ β : ℝ, 0 < β → wilsonRectExpectation3D 1 1 1 1 1 le_rfl le_rfl 0 β < 1) ∧
    Filter.Tendsto Real.tanh Filter.atTop (nhds 1) ∧
    ∃ β : ℝ, 0 < β ∧ 1 < (2 : ℝ) ^ 28 * Real.tanh β := by
  have hLtOne : ∀ β : ℝ, 0 < β → wilsonRectExpectation3D 1 1 1 1 1 le_rfl le_rfl 0 β < 1 := by
    intro β hβ; rw [wilsonRectExpectation3D_unitCube_sanity]
    set t := Real.tanh β; have ht0 := tanh_pos_of_pos hβ; have ht1 := tanh_lt_one β
    rw [div_lt_one (by positivity : 0 < 1 + t ^ 6)]
    have ht5 : t ^ 5 < 1 := pow_lt_one₀ (le_of_lt ht0) ht1 (by norm_num); nlinarith
  have hExp0 : Filter.Tendsto (fun β : ℝ => Real.exp (-2 * β)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have hTanhEq : Real.tanh = fun β : ℝ => (1 - Real.exp (-2 * β)) / (1 + Real.exp (-2 * β)) := by
    funext β; rw [Real.tanh_eq]
    have hPos : Real.exp β ≠ 0 := ne_of_gt (Real.exp_pos β)
    have hE2 : Real.exp (-2 * β) = Real.exp (-β) / Real.exp β := by rw [← Real.exp_sub]; congr 1; ring
    have hD1 : Real.exp β + Real.exp (-β) ≠ 0 := ne_of_gt (add_pos (Real.exp_pos _) (Real.exp_pos _))
    have hD2 : 1 + Real.exp (-2 * β) ≠ 0 := ne_of_gt (add_pos one_pos (Real.exp_pos _))
    rw [hE2]; field_simp [hPos, hD1, hD2]
  have hLim : Filter.Tendsto Real.tanh Filter.atTop (nhds 1) := by
    rw [hTanhEq]
    have hDiv := ((tendsto_const_nhds (x := (1 : ℝ))).sub hExp0).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hExp0) (by norm_num)
    rw [sub_zero, add_zero, div_one] at hDiv; exact hDiv
  have hLarge : ∃ β : ℝ, 0 < β ∧ 1 < (2 : ℝ) ^ 28 * Real.tanh β := by
    rcases (Filter.eventually_atTop.mp (hLim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))) with ⟨B, hB⟩
    refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right B 1), ?_⟩
    have hHalf : (1 / 2 : ℝ) < Real.tanh (max B 1) := hB _ (le_max_left B 1)
    nlinarith [show (2 : ℝ) ^ 28 ≥ 4 by norm_num]
  exact ⟨hLtOne, hLim, hLarge⟩

/-! ### 3. Proved 3D & 4D `ℤ₂` Area Law + Osterwalder–Seiler Reflection Positivity -/

/-- Exact finite-volume 3D Osterwalder–Seiler site-plane reflection positivity, OS Cauchy–Schwarz,
and `1×1×2` pre-Hilbert / null-space witness. -/
def Lattice3DZ2OSReflectionPositivity : Prop :=
  (∀ (Lx Ly T : ℕ) (β : ℝ) (F G : Z2Config3D Lx Ly (2 * T) → ℝ),
    SupportedInPosHalf F → SupportedInPosHalf G →
      0 ≤ osExpect3D β F F ∧ (osExpect3D β F G) ^ 2 ≤ osExpect3D β F F * osExpect3D β G G) ∧
  (∀ β : ℝ,
    let mk (b : ℝ) := osPreHilbertMk (z2D3MathlibBilinForm 1 1 1 b)
      (z2D3OSBilinearForm 1 1 1 b).toMathlibBilinForm_isSymm
      (z2D3OSBilinearForm 1 1 1 b).toMathlibBilinForm_pos
    ∃ fMid fPos : PosHalfObs 1 1 1,
      ‖mk β fMid‖ = 1 ∧ fPos ≠ 0 ∧ mk 0 fPos = 0 ∧ ‖mk 0 fMid‖ = 1)

theorem lattice3DZ2_os_rp_proved : Lattice3DZ2OSReflectionPositivity := by
  refine ⟨fun _ _ _ β _ _ hF hG => ⟨z2_3d_reflection_positivity β hF, z2_3d_os_cauchy_schwarz β hF hG⟩,
    fun β => ?_⟩
  have hW := z2_3d_os_prehilbert_nontrivial_witness β
  exact ⟨_, _, hW.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2⟩

/-- Combines (1) uniform-in-4D-volume `L : Fin 4 → ℕ` high-temperature Peierls exponential area-law
confinement directly on the finite-volume 4D Boltzmann measure `wilsonRectExpectation4D` for all
`0 < β` with `2^44 * tanh β < 1`, (2) exact finite-volume 4D Osterwalder–Seiler site-plane
reflection positivity and OS Cauchy–Schwarz for all `Lx, Ly, Lz, T : ℕ`, all `β : ℝ`, and all
positive-time observables `SupportedInPosHalf4D`, and (3) non-triviality of the `1×1×1×2` 4D OS
pre-Hilbert space & null-space quotient (`‖mk β fMid‖ = 1`, `fPos ≠ 0`, `mk 0 fPos = 0`). -/
def Lattice4DZ2AreaLawAndOSReflectionPositivity : Prop :=
  (∀ β : ℝ, 0 < β → (2 : ℝ) ^ 44 * Real.tanh β < 1 →
    ∃ C σ₄ : ℝ, 0 < C ∧ 0 < σ₄ ∧
      ∀ (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1)
        (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)),
        1 ≤ R → 1 ≤ T →
          Real.exp (-wegner2dStringTension β * (R * T : ℝ)) ≤
            Z2D4.wilsonRectExpectation4D L R T hR hT z₀ t₀ β ∧
          Z2D4.wilsonRectExpectation4D L R T hR hT z₀ t₀ β ≤
            C * Real.exp (-σ₄ * (R * T : ℝ))) ∧
  (∀ (Lx Ly Lz T : ℕ) (β : ℝ) (F G : Z2D4.Z2Config4D (Z2D4.symL Lx Ly Lz T) → ℝ),
    Z2D4.SupportedInPosHalf4D F → Z2D4.SupportedInPosHalf4D G →
      0 ≤ Z2D4.osExpect4D β F F ∧
      (Z2D4.osExpect4D β F G) ^ 2 ≤ Z2D4.osExpect4D β F F * Z2D4.osExpect4D β G G) ∧
  (∀ β : ℝ,
    let mk (b : ℝ) := osPreHilbertMk (Z2D4.z2D4MathlibBilinForm 1 1 1 1 b)
      (Z2D4.z2D4OSBilinearForm 1 1 1 1 b).toMathlibBilinForm_isSymm
      (Z2D4.z2D4OSBilinearForm 1 1 1 1 b).toMathlibBilinForm_pos
    ∃ fMid fPos : Z2D4.PosHalfObs4D 1 1 1 1,
      ‖mk β fMid‖ = 1 ∧ fPos ≠ 0 ∧ mk 0 fPos = 0 ∧ ‖mk 0 fMid‖ = 1)

/-- Proves `Lattice4DZ2AreaLawAndOSReflectionPositivity` directly from
`wilsonRectExpectation4D_sandwich_4d_area_law`, `z2_4d_reflection_positivity`,
`z2_4d_os_cauchy_schwarz`, and `z2_4d_os_prehilbert_nontrivial_witness`. -/
theorem lattice4DZ2_area_law_and_os_rp_proved :
    Lattice4DZ2AreaLawAndOSReflectionPositivity := by
  refine ⟨fun β hβ hHighT => ?_,
    fun _ _ _ _ β _ _ hF hG =>
      ⟨Z2D4.z2_4d_reflection_positivity β hF, Z2D4.z2_4d_os_cauchy_schwarz β hF hG⟩,
    fun β => ?_⟩
  · have hTpos : 0 < Real.tanh β := tanh_pos_of_pos hβ
    have h20 : (2 : ℝ) ^ 20 * Real.tanh β < 1 := by
      nlinarith [show (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 44 by norm_num]
    exact ⟨1 / (1 - (2 : ℝ) ^ 20 * Real.tanh β), Z2D4.wegner4dStringTensionLower β,
      div_pos one_pos (by linarith), Z2D4.wegner4dStringTensionLower_pos hβ hHighT,
      fun L R T hR hT z₀ t₀ hR1 hT1 =>
        Z2D4.wilsonRectExpectation4D_sandwich_4d_area_law L R T hR1 hT1 hR hT z₀ t₀ hβ hHighT⟩
  · have hW := Z2D4.z2_4d_os_prehilbert_nontrivial_witness β
    exact ⟨_, _, hW.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2⟩

/-- **4D Non-Vacuity & Non-Decoupling Sanity Check:**
(1) `plaqZ2_4D` is non-surjective on `![1, 1, 1, 0]` via the 3-cube Bianchi identity (non-decoupling);
(2) on `![1, 1, 0, 0]`, `wilsonRectExpectation4D` recovers exact `Real.tanh β` (vanishing at `β = 0`);
(3) the 4D high-temperature window `0 < β ∧ 2^44 * Real.tanh β < 1` is inhabited at `β = 1 / 2^45`. -/
theorem lattice4DZ2_nondecoupling_check :
    (¬ Function.Surjective (Z2D4.plaqZ2_4D (L := ![1, 1, 1, 0]))) ∧
    (∀ U : Z2D4.Z2Config4D ![1, 1, 1, 0],
      let v0 : Z2D4.Site4D ![1, 1, 1, 0] := fun _ => 0
      Z2D4.plaqZ2_4D U ⟨0, 1, ⟨v0, by decide, by decide, by decide⟩⟩ +
      Z2D4.plaqZ2_4D U ⟨0, 1, ⟨Z2D4.stepSite v0 2 (by decide), by decide, by decide, by decide⟩⟩ +
      Z2D4.plaqZ2_4D U ⟨0, 2, ⟨v0, by decide, by decide, by decide⟩⟩ +
      Z2D4.plaqZ2_4D U ⟨0, 2, ⟨Z2D4.stepSite v0 1 (by decide), by decide, by decide, by decide⟩⟩ +
      Z2D4.plaqZ2_4D U ⟨1, 2, ⟨v0, by decide, by decide, by decide⟩⟩ +
      Z2D4.plaqZ2_4D U ⟨1, 2, ⟨Z2D4.stepSite v0 0 (by decide), by decide, by decide, by decide⟩⟩ = 0) ∧
    (∀ β : ℝ, Z2D4.wilsonRectExpectation4D ![1, 1, 0, 0] 1 1 (by decide) (by decide) 0 0 β = Real.tanh β) ∧
    (0 < (1 / (2 : ℝ) ^ 45) ∧ (2 : ℝ) ^ 44 * Real.tanh (1 / (2 : ℝ) ^ 45) < 1) := by
  refine ⟨Z2D4.plaqMap4D_not_surjective (L := ![1, 1, 1, 0]) (by decide) (by decide) (by decide),
    fun U => Z2D4.cube3Bianchi4D_identity U (by decide : (0 : Fin 4) < 1)
      (by decide : (1 : Fin 4) < 2) (fun _ => 0) (by decide) (by decide) (by decide),
    Z2D4.wilsonRectExpectation4D_singlePlaq_sanity, by positivity, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left
    (tanh_le_self_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ 45)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 44)
  linarith [show (2 : ℝ) ^ 44 * (1 / (2 : ℝ) ^ 45) = 1 / 2 by norm_num]

/-! ### 4. Explicitly Scoped Open Frontier: 4D Non-Abelian `SU(2)` Lattice Confinement -/

/-- Oriented links and elementary 2-plaquettes of a finite 4D lattice `Lx × Ly × Lz × Lt`. -/
inductive Link4D (Lx Ly Lz Lt : ℕ)
  | x : Fin Lx × Fin (Ly + 1) × Fin (Lz + 1) × Fin (Lt + 1) → Link4D Lx Ly Lz Lt
  | y : Fin (Lx + 1) × Fin Ly × Fin (Lz + 1) × Fin (Lt + 1) → Link4D Lx Ly Lz Lt
  | z : Fin (Lx + 1) × Fin (Ly + 1) × Fin Lz × Fin (Lt + 1) → Link4D Lx Ly Lz Lt
  | t : Fin (Lx + 1) × Fin (Ly + 1) × Fin (Lz + 1) × Fin Lt → Link4D Lx Ly Lz Lt
  deriving DecidableEq

inductive Plaq4D (Lx Ly Lz Lt : ℕ)
  | xy : Fin Lx × Fin Ly × Fin (Lz + 1) × Fin (Lt + 1) → Plaq4D Lx Ly Lz Lt
  | yz : Fin (Lx + 1) × Fin Ly × Fin Lz × Fin (Lt + 1) → Plaq4D Lx Ly Lz Lt
  | zx : Fin Lx × Fin (Ly + 1) × Fin Lz × Fin (Lt + 1) → Plaq4D Lx Ly Lz Lt
  | xt : Fin Lx × Fin (Ly + 1) × Fin (Lz + 1) × Fin Lt → Plaq4D Lx Ly Lz Lt
  | yt : Fin (Lx + 1) × Fin Ly × Fin (Lz + 1) × Fin Lt → Plaq4D Lx Ly Lz Lt
  | zt : Fin (Lx + 1) × Fin (Ly + 1) × Fin Lz × Fin Lt → Plaq4D Lx Ly Lz Lt
  deriving DecidableEq

instance instFintypeLink4D (Lx Ly Lz Lt : ℕ) : Fintype (Link4D Lx Ly Lz Lt) :=
  Fintype.ofEquiv _
    { toFun := fun | Sum.inl e => .x e | Sum.inr (Sum.inl e) => .y e
                   | Sum.inr (Sum.inr (Sum.inl e)) => .z e | Sum.inr (Sum.inr (Sum.inr e)) => .t e
      invFun := fun | .x e => Sum.inl e | .y e => Sum.inr (Sum.inl e)
                    | .z e => Sum.inr (Sum.inr (Sum.inl e)) | .t e => Sum.inr (Sum.inr (Sum.inr e))
      left_inv := fun e => by rcases e with e | e | e | e <;> rfl
      right_inv := fun e => by cases e <;> rfl }

instance instFintypePlaq4D (Lx Ly Lz Lt : ℕ) : Fintype (Plaq4D Lx Ly Lz Lt) :=
  Fintype.ofEquiv _
    { toFun := fun | Sum.inl p => .xy p | Sum.inr (Sum.inl p) => .yz p
                   | Sum.inr (Sum.inr (Sum.inl p)) => .zx p | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => .xt p
                   | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) => .yt p
                   | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))) => .zt p
      invFun := fun | .xy p => Sum.inl p | .yz p => Sum.inr (Sum.inl p)
                    | .zx p => Sum.inr (Sum.inr (Sum.inl p)) | .xt p => Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))
                    | .yt p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
                    | .zt p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))
      left_inv := fun p => by rcases p with p | p | p | p | p | p <;> rfl
      right_inv := fun p => by cases p <;> rfl }

/-- Oriented 4D non-Abelian `SU(2)` plaquette holonomies, Boltzmann weight, and `R × T` Wilson loop. -/
noncomputable def plaqSU2_4D {Lx Ly Lz Lt : ℕ} (U : Link4D Lx Ly Lz Lt → SU2Q) : Plaq4D Lx Ly Lz Lt → SU2Q
  | .xy (x, y, z, t) => U (.x (x, y.castSucc, z, t)) * U (.y (x.succ, y, z, t)) * (U (.x (x, y.succ, z, t)))⁻¹ * (U (.y (x.castSucc, y, z, t)))⁻¹
  | .yz (x, y, z, t) => U (.y (x, y, z.castSucc, t)) * U (.z (x, y.succ, z, t)) * (U (.y (x, y, z.succ, t)))⁻¹ * (U (.z (x, y.castSucc, z, t)))⁻¹
  | .zx (x, y, z, t) => U (.z (x.castSucc, y, z, t)) * U (.x (x, y, z.succ, t)) * (U (.z (x.succ, y, z, t)))⁻¹ * (U (.x (x, y, z.castSucc, t)))⁻¹
  | .xt (x, y, z, t) => U (.x (x, y, z, t.castSucc)) * U (.t (x.succ, y, z, t)) * (U (.x (x, y, z, t.succ)))⁻¹ * (U (.t (x.castSucc, y, z, t)))⁻¹
  | .yt (x, y, z, t) => U (.y (x, y, z, t.castSucc)) * U (.t (x, y.succ, z, t)) * (U (.y (x, y, z, t.succ)))⁻¹ * (U (.t (x, y.castSucc, z, t)))⁻¹
  | .zt (x, y, z, t) => U (.z (x, y, z, t.castSucc)) * U (.t (x, y, z.succ, t)) * (U (.z (x, y, z, t.succ)))⁻¹ * (U (.t (x, y, z.castSucc, t)))⁻¹

noncomputable def wilsonBoltzmannSU2_4D {Lx Ly Lz Lt : ℕ} (β : ℝ) (U : Link4D Lx Ly Lz Lt → SU2Q) : ℝ :=
  Real.exp ((β / 2) * ∑ p : Plaq4D Lx Ly Lz Lt, su2Trace (plaqSU2_4D U p))

noncomputable def wilsonRectSU2_4D {Lx Ly Lz Lt : ℕ} (R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly)
    (z₀ : Fin (Lz + 1)) (t₀ : Fin (Lt + 1)) (U : Link4D Lx Ly Lz Lt → SU2Q) : SU2Q :=
  ((List.finRange R).map fun x => U (.x (Fin.castLE hR x, 0, z₀, t₀))).prod *
  ((List.finRange T).map fun y => U (.y (⟨R, by omega⟩, Fin.castLE hT y, z₀, t₀))).prod *
  ((List.finRange R).reverse.map fun x => (U (.x (Fin.castLE hR x, ⟨T, by omega⟩, z₀, t₀)))⁻¹).prod *
  ((List.finRange T).reverse.map fun y => (U (.y (0, Fin.castLE hT y, z₀, t₀)))⁻¹).prod

local instance instMeasurableSpaceSU2Q : MeasurableSpace SU2Q :=
  MeasurableSpace.comap (fun g : SU2Q => (g.val.re, g.val.imI, g.val.imJ, g.val.imK)) inferInstance

/-- Finite-volume 4D `SU(2)` fundamental Wilson loop expectation under product Haar measure `μ^|E|`. -/
noncomputable def wilsonRectExpectationSU2_4D (μ : MeasureTheory.Measure SU2Q)
    [MeasureTheory.IsProbabilityMeasure μ] (Lx Ly Lz Lt R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly)
    (z₀ : Fin (Lz + 1)) (t₀ : Fin (Lt + 1)) (β : ℝ) : ℝ :=
  let ν := MeasureTheory.Measure.pi (fun _ : Link4D Lx Ly Lz Lt => μ)
  (∫ U, (su2Trace (wilsonRectSU2_4D R T hR hT z₀ t₀ U) / 2) * wilsonBoltzmannSU2_4D β U ∂ν) /
  (∫ U, wilsonBoltzmannSU2_4D β U ∂ν)

/-- **Explicitly Open Frontier:** Uniform-in-volume strong-coupling exponential area law and
thermodynamic limit for 4D non-Abelian `SU(2)` lattice gauge theory under the normalized
left-invariant Haar probability measure on `SU(2)`. Continuum scaling (`β → ∞`),
Osterwalder–Schrader reconstruction, and the 4D Yang–Mills mass gap lie strictly beyond this
lattice statement. -/
def Remaining4DNonAbelianOpenFrontier : Prop :=
  ∀ (μ : MeasureTheory.Measure SU2Q) [MeasureTheory.IsProbabilityMeasure μ],
    (∀ g : SU2Q, μ.map (fun h => g * h) = μ) →
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, 0 < β → β < β₀ →
        ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧
          (∀ (Lx Ly Lz Lt R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1)) (t₀ : Fin (Lt + 1)),
            1 ≤ R → 1 ≤ T →
              |wilsonRectExpectationSU2_4D μ Lx Ly Lz Lt R T hR hT z₀ t₀ β| ≤ C * Real.exp (-σ * (R * T : ℝ))) ∧
          (∀ (R T : ℕ), 1 ≤ R → 1 ≤ T →
            ∃ Wlim : ℝ, Filter.Tendsto (fun L : ℕ => wilsonRectExpectationSU2_4D μ (R + L) (T + L) L L R T
              (Nat.le_add_right R L) (Nat.le_add_right T L) 0 0 β) Filter.atTop (nhds Wlim))

/-- Non-degeneracy check on `wilsonRectSU2_4D`: trivial vacuum `U ≡ 1` gives holonomy `1` and trace `/ 2 = 1`. -/
theorem wilsonRectSU2_4D_trivial_one {Lx Ly Lz Lt : ℕ} (R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly)
    (z₀ : Fin (Lz + 1)) (t₀ : Fin (Lt + 1)) :
    wilsonRectSU2_4D R T hR hT z₀ t₀ (fun _ => 1) = 1 ∧
    su2Trace (wilsonRectSU2_4D R T hR hT z₀ t₀ (fun _ => 1)) / 2 = 1 := by
  have hOne : wilsonRectSU2_4D R T hR hT z₀ t₀ (fun _ => 1) = 1 := by simp [wilsonRectSU2_4D]
  exact ⟨hOne, by rw [hOne, su2Trace_one]; norm_num⟩

end EverythingIsALie.Statements
