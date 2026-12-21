/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.ContinuumOSBase
import EverythingIsALie.YangMills2D.Continuum.U1ThetaVacuum

/-!
# Character-Basis Continuum Transfer Semigroup, Mass Gap, Polyakov Correlators, and Torus Trace for 2D `SU(2)` and `U(1)` Yang–Mills

Constructs the continuous-time Euclidean transfer semigroup `T_t = e^{-t H}` on the character
basis and proves the exact continuum mass gap for 2D `SU(2)` and `U(1)` Yang–Mills theory on the
cylinder `S¹_L × ℝ` (see `YangMills2DCylinderOSReconstruction` for the full Osterwalder–Schrader
reconstruction directly from the two-time Euclidean cylinder Haar measure via null-space quotient,
completion, and unitary isomorphism to `YM2DHilbert`):

1. **Continuous-Time Euclidean Transfer Semigroup `transferOp g2 L t`:**
   intertwining with heat-kernel convolution on character polynomials, identity at `t = 0`,
   continuous-time semigroup law for all real `t₁, t₂ ≥ 0`, contraction `‖T_t‖ ≤ 1`,
   self-adjointness, reflection positivity, strong continuity (`C₀`-semigroup)
   as `t → 0⁺`, and unique vacuum for `t > 0`.
2. **Exact `SU(2)` Continuum Mass Gap (`ym2d_su2_continuum_mass_gap`):**
   in the unscaled heat-kernel convention `e^{-g² L C₂ t}` (`H = g² L C₂`), the sharp mass gap is
   `su2ContinuumMassGap g2 L = (3 / 4) g² L > 0` (equivalently `(3 / 8) g² L` in the standard
   Hamiltonian normalization `H = (g² L / 2) C₂`, cf. `su2_standard_vs_unscaled_gap_convention`),
   with `‖T_t ψ‖ ≤ exp(-Δ t) ‖ψ‖` on `vacuumOrth`, sharpness on `charKet 1`, and exponential
   clustering of connected correlators.
3. **Exact Polyakov-Loop Correlators, Casimir Scaling, and Torus Thermal Trace:**
   exact Polyakov-loop two-point function, exact Casimir scaling `σ_j / σ_1 = j(j + 2) / 3`,
   and exact continuum `T²` thermal trace `Tr(e^{-β H}) = heatKernelPartition 1 (g² L β)`.
4. **Companion 2D Continuum `U(1)` Mass Gap on `S¹_L × ℝ`:**
   exact `C₀` transfer semigroup on `lp (fun _ : ℤ => ℂ) 2` in the standard normalization
   `H = (g² L / 2) n²`, exact continuum mass gap `Δ_{U(1)} = (1 / 2) g² L` sharp on the 2-fold
   charge-conjugation-degenerate states `n = ±1`, exponential clustering, and exact thermal trace
   `Tr(e^{-β H_{U(1)}}) = u1ThetaZ (g² L β) 0`.
-/

namespace EverythingIsALie.YangMills2D.ContinuumOS
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped Matrix Real ENNReal BigOperators InnerProductSpace
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.YangMills2D.SU2
open EverythingIsALie.YangMills2D.U1ThetaVacuum
open MeasureTheory Filter _root_.Topology

noncomputable section

/-! ### 1. Exact Continuous-Time Euclidean Transfer Semigroup `transferOp g2 L t` -/

/-- Positive-time damped heat-kernel eigenvalue `exp(-max(0, g² L t) C₂(n/2))`. -/
def transferWeight (g2 L t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-max 0 (g2 * L * t) * su2Casimir n)

private lemma abs_transferWeight_le_one (g2 L t : ℝ) (n : ℕ) : |transferWeight g2 L t n| ≤ 1 := by
  rw [transferWeight, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_left (0 : ℝ) (g2 * L * t), su2Casimir_nonneg n])

/-- Exact continuous-time Euclidean transfer semigroup `T_t = e^{-t H}` for 2D continuum `SU(2)`
Yang–Mills on `S¹_L × ℝ`. For `g2 ≥ 0`, `L ≥ 0`, `t ≥ 0`, `(transferOp g2 L t ψ) n =
exp(-(g² L C₂(n/2)) t) • ψ n`. -/
def transferOp (g2 L t : ℝ) : YM2DHilbert →L[ℂ] YM2DHilbert :=
  diagOp (transferWeight g2 L t) (abs_transferWeight_le_one g2 L t)

lemma transferOp_apply {g2 L t : ℝ} (hg2 : 0 ≤ g2) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (ψ : YM2DHilbert) (n : ℕ) :
    (transferOp g2 L t ψ) n = Real.exp (-(g2 * L * su2Casimir n) * t) • ψ n := by
  rw [transferOp, diagOp_apply, transferWeight, max_eq_right (by positivity : 0 ≤ g2 * L * t)]
  congr 2; ring

/-- Exact intertwining between heat-kernel convolution on `CompactSU 2` and `transferOp` on
`YM2DHilbert` for every character polynomial `charPoly c`. -/
theorem classFnToHilbert_heatKernel_conv_charPoly {g2 L t : ℝ} (hg2 : 0 < g2) (hL : 0 < L)
    (ht : 0 < t) (c : ℕ →₀ ℂ) :
    classFnToHilbert (fun U => ∫ V, (heatKernel (g2 * L * t) (U * V⁻¹) : ℂ) * charPoly c V ∂su2HaarMeasure) =
      transferOp g2 L t (classFnToHilbert (charPoly c)) := by
  let c' : ℕ →₀ ℂ := Finsupp.onFinset c.support
    (fun n => Real.exp (-(g2 * L * su2Casimir n) * t) • c n) fun n hn =>
    Finsupp.mem_support_iff.mpr fun h0 => hn (by simp [h0])
  have hc'_apply : ∀ n : ℕ, c' n = Real.exp (-(g2 * L * su2Casimir n) * t) • c n := fun _ => rfl
  have hconv_eq : (fun U => ∫ V, (heatKernel (g2 * L * t) (U * V⁻¹) : ℂ) * charPoly c V ∂su2HaarMeasure) =
      charPoly c' := by
    funext U
    have hrew : (fun V => (heatKernel (g2 * L * t) (U * V⁻¹) : ℂ) * charPoly c V) =
        fun V => ∑ n ∈ c.support,
          c n * ((heatKernel (g2 * L * t) (U * V⁻¹) * su2CharOnGroup n V : ℝ) : ℂ) :=
      funext fun V => by
        simp only [charPoly, Finsupp.sum, Finset.mul_sum, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, integral_finsetSum (f := fun n V =>
        c n * ((heatKernel (g2 * L * t) (U * V⁻¹) * su2CharOnGroup n V : ℝ) : ℂ)) c.support fun n _ =>
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (((continuous_heatKernel (by positivity : 0 < g2 * L * t)).comp
          (continuous_const.mul continuous_inv)).mul (continuous_su2CharOnGroup n)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    have hterm : ∀ n : ℕ,
        ∫ V, c n * ((heatKernel (g2 * L * t) (U * V⁻¹) * su2CharOnGroup n V : ℝ) : ℂ) ∂su2HaarMeasure =
          c' n * (su2CharOnGroup n U : ℂ) := fun n => by
      rw [integral_const_mul,
        integral_ofReal_su2 (fun V => heatKernel (g2 * L * t) (U * V⁻¹) * su2CharOnGroup n V)
          (((continuous_heatKernel (by positivity : 0 < g2 * L * t)).comp
            (continuous_const.mul continuous_inv)).mul (continuous_su2CharOnGroup n)),
        heatKernel_conv_su2CharOnGroup hg2 hL ht, hc'_apply, Complex.real_smul, Complex.ofReal_mul]
      ring
    simp_rw [hterm]
    unfold charPoly Finsupp.sum
    exact (Finset.sum_subset Finsupp.support_onFinset_subset fun n _ hn => by
      have h0 : c' n = 0 := Finsupp.notMem_support_iff.mp hn
      simp [h0]).symm
  rw [hconv_eq]
  refine lp.ext <| funext fun m => ?_
  rw [classFnToHilbert_charPoly_apply, transferOp_apply hg2.le hL.le ht.le,
    classFnToHilbert_charPoly_apply, hc'_apply]

/-- **OS Axiom 1 (Identity at `t = 0`):** `transferOp g2 L 0 = 1`. -/
theorem transferOp_zero (g2 L : ℝ) : transferOp g2 L 0 = 1 := by
  ext ψ n; simp [transferOp, diagOp_apply, transferWeight]

/-- **OS Axiom 2 (Continuous-Time Semigroup Law):**
`transferOp g2 L (t₁ + t₂) = (transferOp g2 L t₁).comp (transferOp g2 L t₂)` for all real
`g2 ≥ 0`, `L ≥ 0`, `t₁ ≥ 0`, `t₂ ≥ 0`. -/
theorem transferOp_add {g2 L t₁ t₂ : ℝ} (hg2 : 0 ≤ g2) (hL : 0 ≤ L) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    transferOp g2 L (t₁ + t₂) = (transferOp g2 L t₁).comp (transferOp g2 L t₂) := by
  ext ψ n
  simp only [ContinuousLinearMap.comp_apply, transferOp_apply hg2 hL (add_nonneg ht₁ ht₂),
    transferOp_apply hg2 hL ht₁, transferOp_apply hg2 hL ht₂, smul_smul, ← Real.exp_add]
  congr 2; ring

/-- **OS Axiom 3 (Contraction):** `‖transferOp g2 L t‖ ≤ 1` for all `g2, L, t`. -/
theorem transferOp_norm_le_one (g2 L t : ℝ) : ‖transferOp g2 L t‖ ≤ 1 :=
  diagOp_norm_le_one _ _

/-- **OS Axiom 4 (Self-Adjointness):** `⟪T_t φ, ψ⟫ = ⟪φ, T_t ψ⟫`. -/
theorem transferOp_selfAdjoint (g2 L t : ℝ) (φ ψ : YM2DHilbert) :
    ⟪transferOp g2 L t φ, ψ⟫_ℂ = ⟪φ, transferOp g2 L t ψ⟫_ℂ :=
  diagOp_selfAdjoint _ _ φ ψ

/-- **OS Axiom 5 (Continuum OS Reflection Positivity):**
`0 ≤ (⟪ψ, T_t ψ⟫).re` and `(⟪ψ, T_t ψ⟫).im = 0` for all `ψ : YM2DHilbert` and all `g2, L, t`. -/
theorem transferOp_reflection_positive (g2 L t : ℝ) (ψ : YM2DHilbert) :
    0 ≤ (⟪ψ, transferOp g2 L t ψ⟫_ℂ).re ∧ (⟪ψ, transferOp g2 L t ψ⟫_ℂ).im = 0 :=
  diagOp_pos _ _ (fun _ => (Real.exp_pos _).le) ψ

/-- **OS Axiom 6 (Strong Continuity / `C₀`-Semigroup):**
`transferOp g2 L t ψ → ψ` as `t → 0⁺` for every `ψ : YM2DHilbert`. -/
theorem transferOp_tendsto_zero (g2 L : ℝ) (ψ : YM2DHilbert) :
    Tendsto (fun t : ℝ => transferOp g2 L t ψ) (nhdsWithin 0 (Set.Ici 0)) (nhds ψ) :=
  diagExpOp_tendsto_zero su2Casimir su2Casimir_nonneg (g2 * L)
    (transferWeight g2 L) (abs_transferWeight_le_one g2 L)
    (fun t n => by simp [transferWeight, mul_assoc]) ψ

lemma su2Casimir_zero : su2Casimir 0 = 0 := by simp [su2Casimir]

lemma su2Casimir_one : su2Casimir 1 = 3 / 4 := by norm_num [su2Casimir]

lemma su2Casimir_ge_three_fourths {n : ℕ} (hn : 1 ≤ n) : (3 / 4 : ℝ) ≤ su2Casimir n := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold su2Casimir; nlinarith

/-- **OS Axiom 7a (Vacuum Invariance):** `transferOp g2 L t vacuumState = vacuumState`. -/
theorem transferOp_vacuumState (g2 L t : ℝ) :
    transferOp g2 L t vacuumState = vacuumState := by
  refine lp.ext <| funext fun n => ?_
  rw [transferOp, diagOp_apply]
  by_cases hn : n = 0
  · subst hn; simp [transferWeight, su2Casimir_zero]
  · simp [vacuumState, charKet, lp.single_apply, hn]

/-- **OS Axiom 7b (Unique Vacuum):** for `g2 > 0`, `L > 0`, `t > 0`,
`transferOp g2 L t ψ = ψ ↔ ψ ∈ ℂ ∙ vacuumState`. -/
theorem transferOp_unique_vacuum {g2 L t : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (ht : 0 < t)
    (ψ : YM2DHilbert) :
    transferOp g2 L t ψ = ψ ↔ ψ ∈ ℂ ∙ vacuumState := by
  constructor
  · intro hfix
    rw [Submodule.mem_span_singleton]
    refine ⟨ψ 0, lp.ext <| funext fun n => ?_⟩
    by_cases hn : n = 0
    · subst hn; simp [vacuumState, charKet, lp.single_apply]
    · have hne : Real.exp (-(g2 * L * su2Casimir n) * t) ≠ 1 := by
        have hlt : -(g2 * L * su2Casimir n) * t < 0 := by
          have hc : (3 / 4 : ℝ) ≤ su2Casimir n := su2Casimir_ge_three_fourths (by omega)
          have hgLt : 0 < g2 * L * t := by positivity
          have heq : -(g2 * L * su2Casimir n) * t = -(g2 * L * t) * su2Casimir n := by ring
          rw [heq]; nlinarith
        exact (Real.exp_lt_one_iff.mpr hlt).ne
      have hcoord := congr_arg (fun v : YM2DHilbert => v n) hfix
      rw [transferOp_apply hg2.le hL.le ht.le, Complex.real_smul] at hcoord
      have hsub : ((Real.exp (-(g2 * L * su2Casimir n) * t) - 1 : ℝ) : ℂ) * ψ n = 0 := by
        rw [Complex.ofReal_sub, Complex.ofReal_one]; linear_combination hcoord
      have hzero : ψ n = 0 :=
        (mul_eq_zero.mp hsub).resolve_left (by exact_mod_cast sub_ne_zero.mpr hne)
      simp [vacuumState, charKet, lp.single_apply, hn, hzero]
  · intro hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    rw [map_smul, transferOp_vacuumState]

/-! ### 2. Exact `SU(2)` Continuum Mass Gap Theorem -/

/-- Exact continuum mass gap `Δ_{SU(2)} = (3 / 4) g² L = g² L C₂(1/2)` of 2D `SU(2)` Yang–Mills
on the cylinder `S¹_L × ℝ`. -/
def su2ContinuumMassGap (g2 L : ℝ) : ℝ := (3 / 4 : ℝ) * g2 * L

lemma su2ContinuumMassGap_eq (g2 L : ℝ) :
    su2ContinuumMassGap g2 L = g2 * L * su2Casimir 1 := by
  rw [su2ContinuumMassGap, su2Casimir_one]; ring

theorem su2ContinuumMassGap_pos {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) :
    0 < su2ContinuumMassGap g2 L := by
  unfold su2ContinuumMassGap; positivity

/-- Vacuum-subtracted orthogonal projection `φ_⊥ = φ - ⟪Ω, φ⟫ Ω ∈ vacuumOrth`. -/
def vacuumSubtracted (φ : YM2DHilbert) : YM2DHilbert :=
  φ - ⟪vacuumState, φ⟫_ℂ • vacuumState

lemma vacuumSubtracted_mem_vacuumOrth (φ : YM2DHilbert) :
    vacuumSubtracted φ ∈ vacuumOrth := by
  rw [mem_vacuumOrth_iff]
  change φ 0 - ⟪vacuumState, φ⟫_ℂ * vacuumState 0 = 0
  rw [vacuumState, inner_charKet_left]
  simp [charKet, lp.single_apply]

private lemma abs_transferWeight_le_gap {g2 L t : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (ht : 0 ≤ t)
    {n : ℕ} (hn : n ≠ 0) :
    |transferWeight g2 L t n| ≤ Real.exp (-su2ContinuumMassGap g2 L * t) := by
  rw [transferWeight, abs_of_pos (Real.exp_pos _), max_eq_right (by positivity : 0 ≤ g2 * L * t)]
  refine Real.exp_le_exp.mpr ?_
  have hc : (3 / 4 : ℝ) ≤ su2Casimir n := su2Casimir_ge_three_fourths (by omega)
  have hgLt : 0 ≤ g2 * L * t := by positivity
  unfold su2ContinuumMassGap
  have heq : -(3 / 4 * g2 * L) * t = -(g2 * L * t) * (3 / 4) := by ring
  rw [heq]; nlinarith

/-- **Exact Spectral Gap Bound on `vacuumOrth`:**
for every `g2 > 0`, `L > 0`, `t ≥ 0`, and `ψ ∈ vacuumOrth`,
`‖transferOp g2 L t ψ‖ ≤ exp(-su2ContinuumMassGap g2 L * t) * ‖ψ‖`. -/
theorem transferOp_norm_le_on_vacuumOrth {g2 L t : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (ht : 0 ≤ t)
    {ψ : YM2DHilbert} (hψ : ψ ∈ vacuumOrth) :
    ‖transferOp g2 L t ψ‖ ≤ Real.exp (-su2ContinuumMassGap g2 L * t) * ‖ψ‖ :=
  diagOp_gap_bound _ _ (Real.exp_pos _).le (fun _ hn => abs_transferWeight_le_gap hg2 hL ht hn)
    ((mem_vacuumOrth_iff ψ).mp hψ)

/-- **Exact Sharpness on the Fundamental String State `|χ₁⟩`:**
`transferOp g2 L t (charKet 1) = exp(-su2ContinuumMassGap g2 L * t) • charKet 1` and
`‖transferOp g2 L t (charKet 1)‖ = exp(-su2ContinuumMassGap g2 L * t)`. -/
theorem transferOp_charKet_one {g2 L t : ℝ} (hg2 : 0 ≤ g2) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    transferOp g2 L t (charKet 1) = Real.exp (-su2ContinuumMassGap g2 L * t) • charKet 1 := by
  refine lp.ext <| funext fun n => ?_
  rw [transferOp_apply hg2 hL ht]
  by_cases hn : n = 1
  · subst hn; rw [su2ContinuumMassGap_eq]; rfl
  · simp [charKet, lp.single_apply, hn]

theorem transferOp_norm_charKet_one {g2 L t : ℝ} (hg2 : 0 ≤ g2) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    ‖transferOp g2 L t (charKet 1)‖ = Real.exp (-su2ContinuumMassGap g2 L * t) := by
  rw [transferOp_charKet_one hg2 hL ht, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), norm_charKet, mul_one]

/-- **Exponential Clustering of Connected Correlators in 2D Continuum `SU(2)` Yang–Mills:**
for all `φ, ψ : YM2DHilbert` and `t ≥ 0`,
`‖⟪φ, T_t ψ⟫ - ⟪φ, Ω⟫ ⟪Ω, ψ⟫‖ ≤ exp(-Δ_{SU(2)} t) ‖φ_⊥‖ ‖ψ_⊥‖`. -/
theorem connected_correlator_clustering_su2 {g2 L t : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (ht : 0 ≤ t)
    (φ ψ : YM2DHilbert) :
    ‖⟪φ, transferOp g2 L t ψ⟫_ℂ - ⟪φ, vacuumState⟫_ℂ * ⟪vacuumState, ψ⟫_ℂ‖ ≤
      Real.exp (-su2ContinuumMassGap g2 L * t) * ‖vacuumSubtracted φ‖ * ‖vacuumSubtracted ψ‖ :=
  diagOp_connected_correlator_bound (transferWeight g2 L t) (abs_transferWeight_le_one g2 L t)
    (by simp [transferWeight, su2Casimir_zero]) (Real.exp_pos _).le
    (fun _ hn => abs_transferWeight_le_gap hg2 hL ht hn) φ ψ

/-- **Exact Continuum Mass Gap Theorem for 2D `SU(2)` Yang–Mills on `S¹_L × ℝ`:**
establishes strict positivity `Δ = (3/4) g² L > 0`, exact spectral gap contraction on `vacuumOrth`,
exact sharpness on `charKet 1 ∈ vacuumOrth`, and exponential clustering of all connected
correlators. -/
theorem ym2d_su2_continuum_mass_gap {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) :
    0 < su2ContinuumMassGap g2 L ∧
    (∀ t : ℝ, 0 ≤ t → ∀ ψ ∈ vacuumOrth,
      ‖transferOp g2 L t ψ‖ ≤ Real.exp (-su2ContinuumMassGap g2 L * t) * ‖ψ‖) ∧
    (charKet 1 ∈ vacuumOrth ∧ ‖charKet 1‖ = 1 ∧
      ∀ t : ℝ, 0 ≤ t → ‖transferOp g2 L t (charKet 1)‖ = Real.exp (-su2ContinuumMassGap g2 L * t)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ φ ψ : YM2DHilbert,
      ‖⟪φ, transferOp g2 L t ψ⟫_ℂ - ⟪φ, vacuumState⟫_ℂ * ⟪vacuumState, ψ⟫_ℂ‖ ≤
        Real.exp (-su2ContinuumMassGap g2 L * t) * ‖vacuumSubtracted φ‖ * ‖vacuumSubtracted ψ‖) :=
  ⟨su2ContinuumMassGap_pos hg2 hL,
    fun _ ht _ hψ => transferOp_norm_le_on_vacuumOrth hg2 hL ht hψ,
    ⟨charKet_mem_vacuumOrth (le_refl 1), norm_charKet 1, fun _ ht => transferOp_norm_charKet_one hg2.le hL.le ht⟩,
    fun _ ht φ ψ => connected_correlator_clustering_su2 hg2 hL ht φ ψ⟩

/-! ### 3. Exact Polyakov-Loop Correlators, Casimir Scaling, and `T²` Thermal Trace -/

/-- Exact continuum Polyakov-loop two-point function on `S¹_L × ℝ`:
`⟪|χ_j⟩, T_t |χ_j⟩⟫ = exp(-g² L C₂(j/2) t)`. -/
theorem polyakov_correlator_su2 {g2 L t : ℝ} (hg2 : 0 ≤ g2) (hL : 0 ≤ L) (ht : 0 ≤ t) (j : ℕ) :
    ⟪charKet j, transferOp g2 L t (charKet j)⟫_ℂ =
      (Real.exp (-g2 * L * su2Casimir j * t) : ℂ) := by
  rw [inner_charKet_left, transferOp_apply hg2 hL ht]
  simp only [charKet, lp.single_apply, Pi.single_apply, ite_true, Complex.real_smul, mul_one]
  congr 2; ring

/-- Exact continuum spin-`j/2` string tension `σ_j = g² C₂(j/2)`. -/
def su2ContinuumStringTension (g2 : ℝ) (j : ℕ) : ℝ := g2 * su2Casimir j

/-- **Exact Casimir Scaling of Continuum String Tensions:**
`σ_j / σ_1 = j (j + 2) / 3` for all `j : ℕ` and `g2 > 0`. -/
theorem su2ContinuumStringTension_casimir_scaling {g2 : ℝ} (hg2 : 0 < g2) (j : ℕ) :
    su2ContinuumStringTension g2 j / su2ContinuumStringTension g2 1 =
      (j : ℝ) * ((j : ℝ) + 2) / 3 := by
  unfold su2ContinuumStringTension su2Casimir
  have hg2ne : g2 ≠ 0 := hg2.ne'
  field_simp [hg2ne]; ring

/-- **Exact Continuum Thermal Trace Formula on `T²`:**
`Tr(e^{-β H}) = ∑' n, Re ⟪|χ_n⟩, T_β |χ_n⟩⟫ = heatKernelPartition 1 (g² L β)` for all `g2, L, β > 0`. -/
theorem su2_thermal_trace_eq_heatKernelPartition {g2 L β : ℝ}
    (hg2 : 0 < g2) (hL : 0 < L) (hβ : 0 < β) :
    (∑' n : ℕ, (⟪charKet n, transferOp g2 L β (charKet n)⟫_ℂ).re) =
      heatKernelPartition 1 (g2 * L * β) := by
  have hsum := hasSum_heatKernelPartition 1 (by positivity : 0 < g2 * L * β)
  rw [← hsum.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [polyakov_correlator_su2 hg2.le hL.le hβ.le n, Complex.ofReal_re]
  have h0 : (2 - 2 * ((1 : ℕ) : ℤ)) = 0 := by norm_num
  rw [h0, zpow_zero, one_mul]
  congr 1; ring

/-! ### 4. Companion 2D Continuum `U(1)` Mass Gap on `S¹_L × ℝ` -/

/-- Continuum physical Hilbert space `L²(U(1), dθ/(2π)) ≅ ℓ²(ℤ, ℂ)` of 2D `U(1)` Yang–Mills. -/
abbrev U1YM2DHilbert := lp (fun _ : ℤ => ℂ) 2

/-- Orthonormal charge-`n` electric-flux basis vector `|n⟩ ∈ U1YM2DHilbert`. -/
def u1CharKet (n : ℤ) : U1YM2DHilbert := lp.single 2 n (1 : ℂ)

/-- Unique `θ = 0` vacuum state `|0⟩ ∈ U1YM2DHilbert`. -/
def u1VacuumState : U1YM2DHilbert := u1CharKet 0

/-- Orthogonal complement `(ℂ ∙ |0⟩)ᗮ` of the `U(1)` vacuum ray. -/
def u1VacuumOrth : Submodule ℂ U1YM2DHilbert := (ℂ ∙ u1VacuumState)ᗮ

/-- `U(1)` quadratic Casimir `C₂^{U(1)}(n) = n² / 2`. -/
def u1Casimir (n : ℤ) : ℝ := (n : ℝ) ^ 2 / 2

lemma u1Casimir_nonneg (n : ℤ) : 0 ≤ u1Casimir n := by unfold u1Casimir; positivity

lemma u1Casimir_ge_half {n : ℤ} (hn : n ≠ 0) : (1 / 2 : ℝ) ≤ u1Casimir n := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
  unfold u1Casimir; linarith

/-- Damped `U(1)` heat-kernel eigenvalue `exp(-max(0, g² L t) n² / 2)`. -/
def u1TransferWeight (g2 L t : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-max 0 (g2 * L * t) * u1Casimir n)

private lemma abs_u1TransferWeight_le_one (g2 L t : ℝ) (n : ℤ) : |u1TransferWeight g2 L t n| ≤ 1 := by
  rw [u1TransferWeight, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_left (0 : ℝ) (g2 * L * t), u1Casimir_nonneg n])

/-- Exact continuous-time Euclidean transfer semigroup `T_t^{U(1)} = e^{-t H_{U(1)}}` on `S¹_L × ℝ`. -/
def u1TransferOp (g2 L t : ℝ) : U1YM2DHilbert →L[ℂ] U1YM2DHilbert :=
  diagOp (u1TransferWeight g2 L t) (abs_u1TransferWeight_le_one g2 L t)

lemma u1TransferOp_apply {g2 L t : ℝ} (hg2 : 0 ≤ g2) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (ψ : U1YM2DHilbert) (n : ℤ) :
    (u1TransferOp g2 L t ψ) n = Real.exp (-(g2 * L * u1Casimir n) * t) • ψ n := by
  rw [u1TransferOp, diagOp_apply, u1TransferWeight, max_eq_right (by positivity : 0 ≤ g2 * L * t)]
  congr 2; ring

theorem u1TransferOp_zero (g2 L : ℝ) : u1TransferOp g2 L 0 = 1 := by
  ext ψ n; simp [u1TransferOp, diagOp_apply, u1TransferWeight]

theorem u1TransferOp_add {g2 L t₁ t₂ : ℝ} (hg2 : 0 ≤ g2) (hL : 0 ≤ L) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    u1TransferOp g2 L (t₁ + t₂) = (u1TransferOp g2 L t₁).comp (u1TransferOp g2 L t₂) := by
  ext ψ n
  simp only [ContinuousLinearMap.comp_apply, u1TransferOp_apply hg2 hL (add_nonneg ht₁ ht₂),
    u1TransferOp_apply hg2 hL ht₁, u1TransferOp_apply hg2 hL ht₂, smul_smul, ← Real.exp_add]
  congr 2; ring

theorem u1TransferOp_norm_le_one (g2 L t : ℝ) : ‖u1TransferOp g2 L t‖ ≤ 1 :=
  diagOp_norm_le_one _ _

theorem u1TransferOp_selfAdjoint (g2 L t : ℝ) (φ ψ : U1YM2DHilbert) :
    ⟪u1TransferOp g2 L t φ, ψ⟫_ℂ = ⟪φ, u1TransferOp g2 L t ψ⟫_ℂ :=
  diagOp_selfAdjoint _ _ φ ψ

theorem u1TransferOp_reflection_positive (g2 L t : ℝ) (ψ : U1YM2DHilbert) :
    0 ≤ (⟪ψ, u1TransferOp g2 L t ψ⟫_ℂ).re ∧ (⟪ψ, u1TransferOp g2 L t ψ⟫_ℂ).im = 0 :=
  diagOp_pos _ _ (fun _ => (Real.exp_pos _).le) ψ

theorem u1TransferOp_tendsto_zero (g2 L : ℝ) (ψ : U1YM2DHilbert) :
    Tendsto (fun t : ℝ => u1TransferOp g2 L t ψ) (nhdsWithin 0 (Set.Ici 0)) (nhds ψ) :=
  diagExpOp_tendsto_zero u1Casimir u1Casimir_nonneg (g2 * L)
    (u1TransferWeight g2 L) (abs_u1TransferWeight_le_one g2 L)
    (fun t n => by simp [u1TransferWeight, mul_assoc]) ψ

theorem u1TransferOp_vacuumState (g2 L t : ℝ) :
    u1TransferOp g2 L t u1VacuumState = u1VacuumState := by
  refine lp.ext <| funext fun n => ?_
  rw [u1TransferOp, diagOp_apply]
  by_cases hn : n = 0
  · subst hn; simp [u1TransferWeight, u1Casimir]
  · simp [u1VacuumState, u1CharKet, lp.single_apply, hn]

theorem u1TransferOp_unique_vacuum {g2 L t : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (ht : 0 < t)
    (ψ : U1YM2DHilbert) :
    u1TransferOp g2 L t ψ = ψ ↔ ψ ∈ ℂ ∙ u1VacuumState := by
  constructor
  · intro hfix
    rw [Submodule.mem_span_singleton]
    refine ⟨ψ 0, lp.ext <| funext fun n => ?_⟩
    by_cases hn : n = 0
    · subst hn; simp [u1VacuumState, u1CharKet, lp.single_apply]
    · have hne : Real.exp (-(g2 * L * u1Casimir n) * t) ≠ 1 := by
        have hlt : -(g2 * L * u1Casimir n) * t < 0 := by
          have hc : (1 / 2 : ℝ) ≤ u1Casimir n := u1Casimir_ge_half hn
          have hgLt : 0 < g2 * L * t := by positivity
          have heq : -(g2 * L * u1Casimir n) * t = -(g2 * L * t) * u1Casimir n := by ring
          rw [heq]; nlinarith
        exact (Real.exp_lt_one_iff.mpr hlt).ne
      have hcoord := congr_arg (fun v : U1YM2DHilbert => v n) hfix
      rw [u1TransferOp_apply hg2.le hL.le ht.le, Complex.real_smul] at hcoord
      have hsub : ((Real.exp (-(g2 * L * u1Casimir n) * t) - 1 : ℝ) : ℂ) * ψ n = 0 := by
        rw [Complex.ofReal_sub, Complex.ofReal_one]; linear_combination hcoord
      have hzero : ψ n = 0 :=
        (mul_eq_zero.mp hsub).resolve_left (by exact_mod_cast sub_ne_zero.mpr hne)
      simp [u1VacuumState, u1CharKet, lp.single_apply, hn, hzero]
  · intro hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    rw [map_smul, u1TransferOp_vacuumState]

/-- Exact continuum mass gap `Δ_{U(1)} = (1 / 2) g² L` of 2D `U(1)` Yang–Mills on `S¹_L × ℝ`. -/
def u1ContinuumMassGap (g2 L : ℝ) : ℝ := (1 / 2 : ℝ) * g2 * L

/-- Vacuum-subtracted orthogonal projection in `U1YM2DHilbert`. -/
def u1VacuumSubtracted (φ : U1YM2DHilbert) : U1YM2DHilbert :=
  φ - ⟪u1VacuumState, φ⟫_ℂ • u1VacuumState

@[simp] lemma inner_u1CharKet_left (n : ℤ) (ψ : U1YM2DHilbert) :
    ⟪u1CharKet n, ψ⟫_ℂ = ψ n := by
  simp [u1CharKet, lp.inner_single_left]

lemma mem_u1VacuumOrth_iff (ψ : U1YM2DHilbert) : ψ ∈ u1VacuumOrth ↔ ψ 0 = 0 := by
  rw [u1VacuumOrth, Submodule.mem_orthogonal_singleton_iff_inner_right, u1VacuumState, inner_u1CharKet_left]

lemma u1CharKet_mem_u1VacuumOrth {n : ℤ} (hn : n ≠ 0) : u1CharKet n ∈ u1VacuumOrth := by
  rw [mem_u1VacuumOrth_iff]; simp [u1CharKet, lp.single_apply, hn.symm]

lemma norm_u1CharKet (n : ℤ) : ‖u1CharKet n‖ = 1 := by simp [u1CharKet, lp.norm_single]

lemma u1TransferOp_norm_pm_one {g2 L t : ℝ} (hg2 : 0 ≤ g2) (hL : 0 ≤ L) (ht : 0 ≤ t)
    {n : ℤ} (hn : n = 1 ∨ n = -1) :
    ‖u1TransferOp g2 L t (u1CharKet n)‖ = Real.exp (-u1ContinuumMassGap g2 L * t) := by
  have hcas : u1Casimir n = 1 / 2 := by rcases hn with rfl | rfl <;> norm_num [u1Casimir]
  have heq : u1TransferOp g2 L t (u1CharKet n) = Real.exp (-u1ContinuumMassGap g2 L * t) • u1CharKet n := by
    refine lp.ext <| funext fun k => ?_
    rw [u1TransferOp_apply hg2 hL ht]
    by_cases hk : k = n
    · subst hk; unfold u1ContinuumMassGap; rw [hcas]; congr 2; ring
    · simp [u1CharKet, lp.single_apply, hk]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_u1CharKet, mul_one]

/-- **Exact Continuum Mass Gap Theorem for 2D `U(1)` Yang–Mills on `S¹_L × ℝ`:**
establishes strict positivity `Δ_{U(1)} = (1 / 2) g² L > 0`, exact spectral gap bound on
`u1VacuumOrth`, exact sharpness on both charge-conjugate states `n = ±1` (2-fold degeneracy with
`⟪|1⟩, |-1⟩⟫ = 0`), and exponential clustering of connected correlators. -/
theorem ym2d_u1_continuum_mass_gap {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) :
    0 < u1ContinuumMassGap g2 L ∧
    (∀ t : ℝ, 0 ≤ t → ∀ ψ ∈ u1VacuumOrth,
      ‖u1TransferOp g2 L t ψ‖ ≤ Real.exp (-u1ContinuumMassGap g2 L * t) * ‖ψ‖) ∧
    (u1CharKet 1 ∈ u1VacuumOrth ∧ u1CharKet (-1) ∈ u1VacuumOrth ∧
      ⟪u1CharKet 1, u1CharKet (-1)⟫_ℂ = 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖u1TransferOp g2 L t (u1CharKet 1)‖ = Real.exp (-u1ContinuumMassGap g2 L * t) ∧
        ‖u1TransferOp g2 L t (u1CharKet (-1))‖ = Real.exp (-u1ContinuumMassGap g2 L * t)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ φ ψ : U1YM2DHilbert,
      ‖⟪φ, u1TransferOp g2 L t ψ⟫_ℂ - ⟪φ, u1VacuumState⟫_ℂ * ⟪u1VacuumState, ψ⟫_ℂ‖ ≤
        Real.exp (-u1ContinuumMassGap g2 L * t) * ‖u1VacuumSubtracted φ‖ * ‖u1VacuumSubtracted ψ‖) := by
  have hgap : ∀ t : ℝ, 0 ≤ t → ∀ n : ℤ, n ≠ 0 →
      |u1TransferWeight g2 L t n| ≤ Real.exp (-u1ContinuumMassGap g2 L * t) := fun t ht n hn => by
    rw [u1TransferWeight, abs_of_pos (Real.exp_pos _), max_eq_right (by positivity : 0 ≤ g2 * L * t)]
    refine Real.exp_le_exp.mpr ?_
    have hc : (1 / 2 : ℝ) ≤ u1Casimir n := u1Casimir_ge_half hn
    have hgLt : 0 ≤ g2 * L * t := by positivity
    unfold u1ContinuumMassGap
    have heq : -(1 / 2 * g2 * L) * t = -(g2 * L * t) * (1 / 2) := by ring
    rw [heq]; nlinarith
  refine ⟨by unfold u1ContinuumMassGap; positivity,
    fun t ht ψ hψ => diagOp_gap_bound _ _ (Real.exp_pos _).le (hgap t ht) ((mem_u1VacuumOrth_iff ψ).mp hψ),
    ⟨u1CharKet_mem_u1VacuumOrth one_ne_zero, u1CharKet_mem_u1VacuumOrth (by omega),
      by rw [inner_u1CharKet_left]; simp [u1CharKet, lp.single_apply],
      fun t ht => ⟨u1TransferOp_norm_pm_one hg2.le hL.le ht (Or.inl rfl),
        u1TransferOp_norm_pm_one hg2.le hL.le ht (Or.inr rfl)⟩⟩,
    fun t ht φ ψ => diagOp_connected_correlator_bound _ _
      (by simp [u1TransferWeight, u1Casimir]) (Real.exp_pos _).le (hgap t ht) φ ψ⟩

/-- **Exact 2D Continuum `U(1)` Thermal Trace Formula on `T²`:**
`Tr(e^{-β H_{U(1)}}) = ∑' n : ℤ, Re ⟪|n⟩, T_β^{U(1)} |n⟩⟫ = u1ThetaZ (g² L β) 0`. -/
theorem u1_thermal_trace_eq_u1ThetaZ {g2 L β : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (hβ : 0 < β) :
    (∑' n : ℤ, (⟪u1CharKet n, u1TransferOp g2 L β (u1CharKet n)⟫_ℂ).re) =
      u1ThetaZ (g2 * L * β) 0 := by
  unfold u1ThetaZ
  refine tsum_congr fun n => ?_
  rw [inner_u1CharKet_left, u1TransferOp_apply hg2.le hL.le hβ.le]
  simp only [u1CharKet, lp.single_apply, Pi.single_apply, ite_true, Complex.real_smul, mul_one,
    Complex.ofReal_re, zero_div, add_zero, u1Casimir]
  congr 1; ring

end

end EverythingIsALie.YangMills2D.ContinuumOS
