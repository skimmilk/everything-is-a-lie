/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D.MultiFlavorFlatPartition

/-!
# Multi-Flavor `QED₂` Massless `θ`-Independence, Single-Bilinear Vanishing & `'t Hooft` Condensate

Combines the oscillating-mode measure (`MultiFlavorOscillatingMeasure.lean`) and the continuum
`Q = +1` Landau zero mode / flat-holonomy cancellation (`LandauQ1ZeroMode.lean`) to prove the
headline finite-volume and infinite-volume single-point theorems for `N_f ≥ 1` massless Dirac
flavors on `T²(L₁, L₂)`:

*Input structure for zero-mode selection:* the per-flavor chiral zero-mode count `|Q|` (giving
`N_f |Q|` total chiral zero modes in flux sector `Q`) and the Grassmann saturation rule
(`k = N_f |Q|`, setting unsaturated flux sectors to `0`) are built into the sector definitions
`multiFlavorMasslessSectorWeight`, `saturatesChiralZeroModes`, `multiFlavorSingleBilinearWeight`,
`thooftPlusWeight`, and `thooftMinusWeight`. Given those sector definitions, Lean proves the
resulting arithmetic selection rules, `θ`-independence, `N_f = 1` vs `N_f ≥ 2` dichotomy, and
exact finite- and infinite-volume evaluations below:

1. **Massless `θ`-Independence (`multiFlavorMasslessPartition`,
   `multiFlavorMasslessPartition_theta_independent`):**
   under the zero-mode sector definition `multiFlavorMasslessSectorWeight` (which sets every
   `Q ≠ 0` weight to `0` at `m_f = 0`), `Z_{N_f}(m_f = 0)` collapses strictly to `Q = 0`, equals
   `∫_{[0,1]²} (detFlat ν α)^{N_f} d²α > 0`, and is independent of `θ`, spin structure `ν`, and
   modular `S`-exchange `L₁ ↔ L₂`.
2. **Sharp `N_f = 1` vs `N_f ≥ 2` Single-Flavor Chiral Condensate Dichotomy
   (`saturatesChiralZeroModes_one_iff`, `multiFlavorSingleChiralCondPlus_dichotomy`):**
   given the Grassmann saturation condition `saturatesChiralZeroModes Nf k Q` (`Q > 0` and
   `k = N_f |Q|`), proves that `k = 1` is solvable iff `N_f = 1` and `Q = 1`; hence a single
   flavor bilinear `ψ̄_{L,a} ψ_{R,a}(x)` vanishes identically on EVERY finite torus `T²(L₁, L₂)`
   (and in infinite volume) for every `N_f ≥ 2`, while matching the nonzero `qed2ChiralCondPlus`
   at `N_f = 1`.
3. **Exact Finite-Volume & Infinite-Volume `2 N_f`-Fermion `'t Hooft` Condensate
   (`thooftCondDensity`, `thooftCondDensity_eq_sachs_wipf`,
   `thooftCondDensity_eq_chiralCondDensity_pow`, `tendsto_thooftCondDensity_atTop`,
   `tendsto_multiFlavorThooftCond_atTop`):**
   evaluates `⟨∏_{a=1}^{N_f} (ψ̄_{L,a} ψ_{R,a})(x)⟩_θ = e^{iθ} C_{N_f}(L₁, L₂, e)` from all three
   Hodge sectors (with `Q = ±1` saturating all `N_f` zero modes), proves
   `C_{N_f}(L₁, L₂, e) = (chiralCondDensity L₁ L₂ (e √N_f))^{N_f}` at every finite volume, and
   proves (`m_f = 0` first, then `s → ∞`):
   `⟨𝒪_±(x)⟩_θ(s L₁, s L₂) → e^{±iθ} (m_γ(N_f) e^γ / (4π))^{N_f}`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D

open scoped Real BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate

noncomputable section

/-! ### 1. Massless `θ`-Independence & Exact Vanishing of Single-Flavor Bilinear for `N_f ≥ 2` -/

/-- Massless per-flux-sector weight for `N_f ≥ 1` identical massless Dirac flavors on
`T²(L₁, L₂)`. The chiral zero-mode suppression at `m_f = 0` (each `Q ≠ 0` sector carries
`N_f |Q|` unsaturated zero modes) is built directly into this definition by setting every `Q ≠ 0`
sector weight to `0` and retaining `multiFlavorFlatPartitionRect` at `Q = 0`. -/
def multiFlavorMasslessSectorWeight (L₁ L₂ : ℝ) (Nf : ℕ) (Q : ℤ) : ℝ :=
  if Q = 0 then multiFlavorFlatPartitionRect L₁ L₂ Nf else 0

/-- Exact massless `N_f`-flavor gauge-integrated torus partition function `Z_{N_f}(L₁, L₂, θ)`. -/
def multiFlavorMasslessPartition (L₁ L₂ θ : ℝ) (Nf : ℕ) : ℂ :=
  ∑' Q : ℤ, Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) *
    (multiFlavorMasslessSectorWeight L₁ L₂ Nf Q : ℂ)

/-- **Exact Massless `θ`-Independence of `Z_{N_f}` for EVERY `N_f ≥ 1`:**
on every rectangular torus `T²(L₁, L₂)`, `Z_{N_f}(L₁, L₂, θ)` collapses strictly to `Q = 0`,
equals `∫_{[0,1]²} (detFlat ν α)^{N_f} d²α > 0`, is strictly independent of both `θ` and the spin
structure `ν`, and is invariant under modular `S`-exchange `L₁ ↔ L₂`. -/
theorem multiFlavorMasslessPartition_theta_independent {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (Nf : ℕ) (ν : ℝ × ℝ) (θ : ℝ) :
    (∀ Q : ℤ, Q ≠ 0 → multiFlavorMasslessSectorWeight L₁ L₂ Nf Q = 0) ∧
    multiFlavorMasslessPartition L₁ L₂ θ Nf = (multiFlavorFlatPartitionRect L₁ L₂ Nf : ℂ) ∧
    multiFlavorMasslessPartition L₁ L₂ θ Nf =
      ((∫ α in unitSquare, (detFlat L₁ L₂ ν α) ^ Nf : ℝ) : ℂ) ∧
    multiFlavorMasslessPartition L₁ L₂ θ Nf = multiFlavorMasslessPartition L₁ L₂ 0 Nf ∧
    0 < (multiFlavorMasslessPartition L₁ L₂ θ Nf).re ∧
    multiFlavorMasslessPartition L₁ L₂ θ Nf = multiFlavorMasslessPartition L₂ L₁ θ Nf := by
  have hQ0 : ∀ Q : ℤ, Q ≠ 0 → multiFlavorMasslessSectorWeight L₁ L₂ Nf Q = 0 := fun Q hQ =>
    if_neg hQ
  have hZ : ∀ θ' : ℝ, multiFlavorMasslessPartition L₁ L₂ θ' Nf =
      (multiFlavorFlatPartitionRect L₁ L₂ Nf : ℂ) := fun θ' => by
    unfold multiFlavorMasslessPartition
    rw [tsum_eq_single (0 : ℤ) (fun Q hQ => by rw [hQ0 Q hQ, Complex.ofReal_zero, mul_zero])]
    simp [multiFlavorMasslessSectorWeight]
  have hZ_swap : multiFlavorMasslessPartition L₂ L₁ θ Nf =
      (multiFlavorFlatPartitionRect L₂ L₁ Nf : ℂ) := by
    unfold multiFlavorMasslessPartition
    rw [tsum_eq_single (0 : ℤ) (fun Q hQ => by simp [multiFlavorMasslessSectorWeight, hQ])]
    simp [multiFlavorMasslessSectorWeight]
  refine ⟨hQ0, hZ θ, ?_, ?_, ?_, ?_⟩
  · rw [hZ θ, multiFlavorFlatPartitionRect_eq_setIntegral hL₁ hL₂ Nf ν]
  · rw [hZ θ, hZ 0]
  · rw [hZ θ, Complex.ofReal_re]; exact multiFlavorFlatPartitionRect_pos hL₁ hL₂ Nf
  · rw [hZ θ, hZ_swap, multiFlavorFlatPartitionRect_modular_S hL₁ hL₂ Nf]

/-- Built-in Grassmann zero-mode saturation rule for inserting `k` local chiral bilinears
`ψ̄_{L,a} ψ_{R,a}` in flux sector `Q` of the `N_f`-flavor theory: encodes the index-theoretic
zero-mode count `N_f |Q|` and requires `Q > 0` with exact saturation `k = N_f |Q|`. -/
def saturatesChiralZeroModes (Nf k : ℕ) (Q : ℤ) : Prop :=
  0 < Q ∧ k = Nf * Q.natAbs

instance (Nf k : ℕ) (Q : ℤ) : Decidable (saturatesChiralZeroModes Nf k Q) := by
  unfold saturatesChiralZeroModes; infer_instance

/-- **Single-Bilinear Zero-Mode Obstruction for `N_f ≥ 2`:**
given the encoded saturation condition `saturatesChiralZeroModes Nf k Q` (`k = N_f |Q|`), a single
chiral bilinear (`k = 1`) saturates flux sector `Q` if and only if `N_f = 1` and `Q = 1`. In
particular, for EVERY `N_f ≥ 2`, NO flux sector `Q ∈ ℤ` satisfies `saturatesChiralZeroModes Nf 1 Q`. -/
theorem saturatesChiralZeroModes_one_iff (Nf : ℕ) (Q : ℤ) :
    saturatesChiralZeroModes Nf 1 Q ↔ Nf = 1 ∧ Q = 1 := by
  unfold saturatesChiralZeroModes
  constructor
  · rintro ⟨hQ, hmul⟩
    have h1 : Nf = 1 ∧ Q.natAbs = 1 := mul_eq_one.mp hmul.symm
    exact ⟨h1.1, by omega⟩
  · rintro ⟨rfl, rfl⟩; decide

/-- Flux-sector weight for a single-flavor chiral bilinear `ψ̄_{L,a} ψ_{R,a}(x)` in the
`N_f`-flavor massless theory on `T²(L₁, L₂)`. The Grassmann saturation rule is built into this
definition: unsaturated sectors (`¬ saturatesChiralZeroModes Nf 1 Q`) are set to `0`. -/
def multiFlavorSingleBilinearWeight (L₁ L₂ e : ℝ) (Nf : ℕ) (Q : ℤ) : ℝ :=
  if saturatesChiralZeroModes Nf 1 Q then chiralPlusDensityWeight L₁ L₂ e Q else 0

/-- Massless `θ`-vacuum single-flavor chiral condensate `⟨ψ̄_{L,a} ψ_{R,a}(x)⟩_{T², θ}` in the
`N_f`-flavor theory on `T²(L₁, L₂)`. -/
def multiFlavorSingleChiralCondPlus (L₁ L₂ e θ : ℝ) (Nf : ℕ) : ℂ :=
  (∑' Q : ℤ, Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) *
      (multiFlavorSingleBilinearWeight L₁ L₂ e Nf Q : ℂ)) /
    multiFlavorMasslessPartition L₁ L₂ θ Nf

/-- **Sharp `N_f = 1` vs `N_f ≥ 2` Single-Flavor Chiral Condensate Dichotomy:**
given the encoded Grassmann zero-mode saturation rule (`multiFlavorSingleBilinearWeight`):
- At `N_f = 1`: reproduces the exact nonzero `qed2ChiralCondPlus L₁ L₂ e θ` on every `T²(L₁, L₂)`.
- At every `N_f ≥ 2`: vanishes identically (`= 0`) on EVERY finite torus `T²(L₁, L₂)` (and hence
  also in the `s → ∞` infinite-volume limit), because `1 = N_f |Q|` has no solution in `Q > 0`
  when `N_f ≥ 2`. -/
theorem multiFlavorSingleChiralCondPlus_dichotomy {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e θ : ℝ) :
    (multiFlavorSingleChiralCondPlus L₁ L₂ e θ 1 = qed2ChiralCondPlus L₁ L₂ e θ ∧
      multiFlavorSingleChiralCondPlus L₁ L₂ e θ 1 ≠ 0) ∧
    (∀ Nf : ℕ, 2 ≤ Nf →
      multiFlavorSingleChiralCondPlus L₁ L₂ e θ Nf = 0 ∧
      Tendsto (fun s : ℝ => multiFlavorSingleChiralCondPlus (s * L₁) (s * L₂) e θ Nf)
        atTop (nhds 0)) := by
  constructor
  · have h1 : multiFlavorSingleChiralCondPlus L₁ L₂ e θ 1 = qed2ChiralCondPlus L₁ L₂ e θ := by
      unfold multiFlavorSingleChiralCondPlus qed2ChiralCondPlus
      have hZ1 : multiFlavorMasslessPartition L₁ L₂ θ 1 = qed2LeadingSectorPartition L₁ L₂ e θ 0 := by
        rw [(multiFlavorMasslessPartition_theta_independent hL₁ hL₂ 1 (0, 0) θ).2.1,
          multiFlavorFlatPartitionRect_one hL₁ hL₂,
          (massless_qed2_partition_theta_independent hL₁ hL₂ (0, 0) θ).2.1]
      rw [hZ1]
      congr 1; refine tsum_congr fun Q => ?_
      unfold multiFlavorSingleBilinearWeight
      by_cases hQ : Q = 1
      · subst hQ; rw [if_pos (by decide : saturatesChiralZeroModes 1 1 1)]
      · rw [if_neg (fun h => hQ ((saturatesChiralZeroModes_one_iff 1 Q).mp h).2)]
        simp [chiralPlusDensityWeight, hQ]
    refine ⟨h1, ?_⟩
    rw [h1, (massless_qed2_chiral_condensate_theta hL₁ hL₂ e θ (fun _ _ => 0) (fun _ _ => 0) (0, 0) (0, 0)).2.2.1]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.ofReal_ne_zero.mpr (chiralCondDensity_pos hL₁ hL₂ e).ne')
  · intro Nf hNf
    have hzero : ∀ (A B : ℝ), multiFlavorSingleChiralCondPlus A B e θ Nf = 0 := fun A B => by
      unfold multiFlavorSingleChiralCondPlus
      have hterm : ∀ Q : ℤ, multiFlavorSingleBilinearWeight A B e Nf Q = 0 := fun Q => by
        unfold multiFlavorSingleBilinearWeight
        rw [if_neg]
        intro hsat
        have := ((saturatesChiralZeroModes_one_iff Nf Q).mp hsat).1
        omega
      simp_rw [hterm, Complex.ofReal_zero, mul_zero, tsum_zero, zero_div]
    exact ⟨hzero L₁ L₂, by simp_rw [hzero]; exact tendsto_const_nhds⟩

/-! ### 2. Exact Finite-Volume & Infinite-Volume `2 N_f`-Fermion `'t Hooft` Condensate -/

/-- Exact finite-volume `2 N_f`-fermion `'t Hooft` condensate density `C_{N_f}(L₁, L₂, e)` on
`T²(L₁, L₂)` derived directly from all three Hodge sectors (`Q = 1` Maxwell action, `N_f`-flavor
primed Landau determinant, flat-holonomy zero-mode integral, and continuum `L²` oscillating-mode
average, divided by `Z_{0, N_f}`). -/
def thooftCondDensity (L₁ L₂ e : ℝ) (Nf : ℕ) : ℝ :=
  Real.exp (-fluxMaxwellActionRect L₁ L₂ e 1) *
    (primedDetZeta (L₁ * L₂) 1) ^ Nf *
    (∫ α in unitSquare, (‖landauQ1HolModeRect L₁ L₂ α (0, 0)‖ ^ 2) ^ Nf) *
    multiFlavorOscZeroModeAvg L₁ L₂ e Nf /
    multiFlavorFlatPartitionRect L₁ L₂ Nf

/-- Exact finite-volume `'t Hooft` condensate density is strictly translation-invariant in `x ∈ ℝ²`. -/
theorem thooftCondDensity_eq_at_point {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (Nf : ℕ) (x : ℝ × ℝ) :
    thooftCondDensity L₁ L₂ e Nf =
      Real.exp (-fluxMaxwellActionRect L₁ L₂ e 1) *
        (primedDetZeta (L₁ * L₂) 1) ^ Nf *
        (∫ α in unitSquare, (‖landauQ1HolModeRect L₁ L₂ α x‖ ^ 2) ^ Nf) *
        multiFlavorOscZeroModeAvg L₁ L₂ e Nf /
        multiFlavorFlatPartitionRect L₁ L₂ Nf := by
  unfold thooftCondDensity
  rw [integral_landauQ1HolModeRect_pow_eq hL₁ hL₂ Nf (0, 0),
    integral_landauQ1HolModeRect_pow_eq hL₁ hL₂ Nf x]

/-- **Exact Finite-Volume Sachs–Wipf Formula for the `N_f`-Flavor `'t Hooft` Condensate:**
at EVERY finite volume `T²(L₁, L₂)` and EVERY `N_f : ℕ`, the `N_f`-flavor flat-holonomy integral
`Z_{0, N_f}` cancels identically, yielding
`thooftCondDensity L₁ L₂ e Nf = exp(-2π²/(e² A)) · (η(i L₂/L₁)² / L₁)^{N_f} · exp(2 N_f² e² K_{N_f})`. -/
theorem thooftCondDensity_eq_sachs_wipf {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (Nf : ℕ) :
    thooftCondDensity L₁ L₂ e Nf =
      Real.exp (-2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) *
        (dedekindEtaRect (L₂ / L₁) ^ 2 / L₁) ^ Nf *
        Real.exp (2 * (Nf : ℝ) ^ 2 * e ^ 2 * multiFlavorOscPointVar L₁ L₂ e Nf) := by
  unfold thooftCondDensity
  rw [integral_landauQ1HolModeRect_pow_eq hL₁ hL₂ Nf (0, 0),
    multiFlavorOscZeroModeAvg_eq_exp hL₁ hL₂ e Nf, primedDetZeta_one]
  have hZ_ne : multiFlavorFlatPartitionRect L₁ L₂ Nf ≠ 0 :=
    (multiFlavorFlatPartitionRect_pos hL₁ hL₂ Nf).ne'
  have hact : -fluxMaxwellActionRect L₁ L₂ e 1 = -2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂)) := by
    unfold fluxMaxwellActionRect; simp; ring
  have hbase : Real.sqrt (L₁ * L₂ / 2) * (L₁ * L₂ * flatPartitionRect L₁ L₂)⁻¹ =
      dedekindEtaRect (L₂ / L₁) ^ 2 / L₁ := by
    unfold flatPartitionRect
    have hsqrt : Real.sqrt (L₁ * L₂ / 2) * Real.sqrt (2 * (L₂ / L₁)) = L₂ := by
      rw [← Real.sqrt_mul (by positivity)]
      have hprod : L₁ * L₂ / 2 * (2 * (L₂ / L₁)) = L₂ ^ 2 := by field_simp [hL₁.ne']
      rw [hprod, Real.sqrt_sq hL₂.le]
    have hη_pos : 0 < dedekindEtaRect (L₂ / L₁) := dedekindEtaRect_pos (div_pos hL₂ hL₁)
    have hden_ne : Real.sqrt (2 * (L₂ / L₁)) * dedekindEtaRect (L₂ / L₁) ^ 2 ≠ 0 := by positivity
    calc Real.sqrt (L₁ * L₂ / 2) *
          (L₁ * L₂ * (1 / (Real.sqrt (2 * (L₂ / L₁)) * dedekindEtaRect (L₂ / L₁) ^ 2)))⁻¹
        = (Real.sqrt (L₁ * L₂ / 2) * Real.sqrt (2 * (L₂ / L₁))) / (L₁ * L₂) *
          dedekindEtaRect (L₂ / L₁) ^ 2 := by field_simp [hL₁.ne', hL₂.ne', hden_ne]
      _ = L₂ / (L₁ * L₂) * dedekindEtaRect (L₂ / L₁) ^ 2 := by rw [hsqrt]
      _ = dedekindEtaRect (L₂ / L₁) ^ 2 / L₁ := by field_simp [hL₁.ne', hL₂.ne']
  rw [hact]
  calc Real.exp (-2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) * Real.sqrt (L₁ * L₂ / 2) ^ Nf *
        ((L₁ * L₂ * flatPartitionRect L₁ L₂)⁻¹ ^ Nf * multiFlavorFlatPartitionRect L₁ L₂ Nf) *
        Real.exp (2 * (Nf : ℝ) ^ 2 * e ^ 2 * multiFlavorOscPointVar L₁ L₂ e Nf) /
        multiFlavorFlatPartitionRect L₁ L₂ Nf
      = Real.exp (-2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) *
        (Real.sqrt (L₁ * L₂ / 2) * (L₁ * L₂ * flatPartitionRect L₁ L₂)⁻¹) ^ Nf *
        Real.exp (2 * (Nf : ℝ) ^ 2 * e ^ 2 * multiFlavorOscPointVar L₁ L₂ e Nf) := by
          rw [mul_pow]; field_simp [hZ_ne]
    _ = _ := by rw [hbase]

/-- **Exact Finite-Volume Power Reduction to Single-Flavor `chiralCondDensity` at `e_eff = e √N_f`:**
for EVERY `L₁, L₂ > 0`, `e : ℝ`, and `Nf ≥ 1`,
`thooftCondDensity L₁ L₂ e Nf = (chiralCondDensity L₁ L₂ (e * √N_f)) ^ Nf`. -/
theorem thooftCondDensity_eq_chiralCondDensity_pow {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) {Nf : ℕ} (hNf : 1 ≤ Nf) :
    thooftCondDensity L₁ L₂ e Nf =
      (chiralCondDensity L₁ L₂ (multiFlavorEffCoupling e Nf)) ^ Nf := by
  rw [thooftCondDensity_eq_sachs_wipf hL₁ hL₂ e Nf,
    chiralCondDensity_eq_sachs_wipf hL₁ hL₂ (multiFlavorEffCoupling e Nf)]
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have hN_ne : (Nf : ℝ) ≠ 0 := by exact_mod_cast (show Nf ≠ 0 by omega)
  have hact : (Nf : ℝ) * (-2 * Real.pi ^ 2 / (multiFlavorEffCoupling e Nf ^ 2 * (L₁ * L₂))) =
      -2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂)) := by
    rw [multiFlavorEffCoupling_sq]
    by_cases he : e = 0
    · simp [he]
    · field_simp [hN_ne, he, hL₁.ne', hL₂.ne']
  have hosc : (Nf : ℝ) * (2 * multiFlavorEffCoupling e Nf ^ 2 * oscPointVar L₁ L₂ (multiFlavorEffCoupling e Nf)) =
      2 * (Nf : ℝ) ^ 2 * e ^ 2 * multiFlavorOscPointVar L₁ L₂ e Nf := by
    rw [multiFlavorEffCoupling_sq]; unfold multiFlavorOscPointVar; ring
  rw [hact, hosc]

theorem thooftCondDensity_pos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) {Nf : ℕ} (hNf : 1 ≤ Nf) : 0 < thooftCondDensity L₁ L₂ e Nf := by
  rw [thooftCondDensity_eq_chiralCondDensity_pow hL₁ hL₂ e hNf]
  exact pow_pos (chiralCondDensity_pos hL₁ hL₂ _) Nf

theorem thooftCondDensity_one {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (e : ℝ) :
    thooftCondDensity L₁ L₂ e 1 = chiralCondDensity L₁ L₂ e := by
  rw [thooftCondDensity_eq_chiralCondDensity_pow hL₁ hL₂ e le_rfl, pow_one]
  unfold multiFlavorEffCoupling; simp

/-- Sector-`Q` weight for the `2 N_f`-fermion `'t Hooft` operator `𝒪_+(x) = ∏_{a=1}^{N_f} (ψ̄_{L,a} ψ_{R,a})(x)`
(supported strictly at `Q = +1`, saturating all `N_f` chiral zero modes). -/
def thooftPlusWeight (L₁ L₂ e : ℝ) (Nf : ℕ) (Q : ℤ) : ℝ :=
  if Q = 1 then
    Real.exp (-fluxMaxwellActionRect L₁ L₂ e 1) *
      (primedDetZeta (L₁ * L₂) 1) ^ Nf *
      (∫ α in unitSquare, (‖landauQ1HolModeRect L₁ L₂ α (0, 0)‖ ^ 2) ^ Nf) *
      multiFlavorOscZeroModeAvg L₁ L₂ e Nf
  else 0

/-- Sector-`Q` weight for the conjugate `2 N_f`-fermion `'t Hooft` operator
`𝒪_-(x) = ∏_{a=1}^{N_f} (ψ̄_{R,a} ψ_{L,a})(x)` (supported strictly at `Q = -1`). -/
def thooftMinusWeight (L₁ L₂ e : ℝ) (Nf : ℕ) (Q : ℤ) : ℝ :=
  if Q = -1 then
    Real.exp (-fluxMaxwellActionRect L₁ L₂ e (-1)) *
      (primedDetZeta (L₁ * L₂) (-1)) ^ Nf *
      (∫ α in unitSquare, (‖landauQ1HolModeRect L₁ L₂ α (0, 0)‖ ^ 2) ^ Nf) *
      multiFlavorOscZeroModeAvg L₁ L₂ e Nf
  else 0

/-- Massless `θ`-vacuum `2 N_f`-fermion `'t Hooft` condensate `⟨𝒪_+(x)⟩_{T², θ}` on `T²(L₁, L₂)`. -/
def multiFlavorThooftCondPlus (L₁ L₂ e θ : ℝ) (Nf : ℕ) : ℂ :=
  (∑' Q : ℤ, Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) * (thooftPlusWeight L₁ L₂ e Nf Q : ℂ)) /
    multiFlavorMasslessPartition L₁ L₂ θ Nf

/-- Massless `θ`-vacuum conjugate `2 N_f`-fermion `'t Hooft` condensate `⟨𝒪_-(x)⟩_{T², θ}` on `T²(L₁, L₂)`. -/
def multiFlavorThooftCondMinus (L₁ L₂ e θ : ℝ) (Nf : ℕ) : ℂ :=
  (∑' Q : ℤ, Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) * (thooftMinusWeight L₁ L₂ e Nf Q : ℂ)) /
    multiFlavorMasslessPartition L₁ L₂ θ Nf

/-- Exact finite-volume `θ`-phase factorization of `⟨𝒪_±(x)⟩_{T², θ}` on `T²(L₁, L₂)`. -/
theorem multiFlavorThooftCond_eq_phase_mul {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e θ : ℝ) (Nf : ℕ) :
    multiFlavorThooftCondPlus L₁ L₂ e θ Nf =
      Complex.exp (Complex.I * (θ : ℂ)) * (thooftCondDensity L₁ L₂ e Nf : ℂ) ∧
    multiFlavorThooftCondMinus L₁ L₂ e θ Nf =
      Complex.exp (-(Complex.I * (θ : ℂ))) * (thooftCondDensity L₁ L₂ e Nf : ℂ) ∧
    multiFlavorThooftCondPlus L₁ L₂ e θ Nf + multiFlavorThooftCondMinus L₁ L₂ e θ Nf =
      ((2 * Real.cos θ * thooftCondDensity L₁ L₂ e Nf : ℝ) : ℂ) := by
  have hZ := (multiFlavorMasslessPartition_theta_independent hL₁ hL₂ Nf (0, 0) θ).2.1
  have hp : multiFlavorThooftCondPlus L₁ L₂ e θ Nf =
      Complex.exp (Complex.I * (θ : ℂ)) * (thooftCondDensity L₁ L₂ e Nf : ℂ) := by
    unfold multiFlavorThooftCondPlus thooftCondDensity
    rw [hZ, tsum_eq_single (1 : ℤ) (fun Q hQ => by simp [thooftPlusWeight, hQ])]
    simp only [thooftPlusWeight, ↓reduceIte, Int.cast_one, mul_one]
    push_cast; ring
  have hm : multiFlavorThooftCondMinus L₁ L₂ e θ Nf =
      Complex.exp (-(Complex.I * (θ : ℂ))) * (thooftCondDensity L₁ L₂ e Nf : ℂ) := by
    unfold multiFlavorThooftCondMinus thooftCondDensity
    rw [hZ, tsum_eq_single (-1 : ℤ) (fun Q hQ => by simp [thooftMinusWeight, hQ])]
    have hact : fluxMaxwellActionRect L₁ L₂ e (-1) = fluxMaxwellActionRect L₁ L₂ e 1 := by
      unfold fluxMaxwellActionRect; simp
    simp only [thooftMinusWeight, ↓reduceIte, Int.cast_neg, Int.cast_one, mul_neg_one,
      hact, primedDetZeta_neg]
    push_cast; ring
  refine ⟨hp, hm, ?_⟩
  rw [hp, hm, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_cos, Complex.cos]
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (Complex.I * (θ : ℂ)) := by ring_nf
  have h2 : Complex.exp (-(θ : ℂ) * Complex.I) = Complex.exp (-(Complex.I * (θ : ℂ))) := by ring_nf
  rw [h1, h2]; ring

/-- Exact infinite-volume `2 N_f`-fermion `'t Hooft` condensate amplitude:
`(m_γ(N_f) e^γ / (4π))^{N_f}`. -/
def infVolThooftCondensate (e : ℝ) (Nf : ℕ) : ℝ :=
  (multiFlavorSchwingerMass e Nf * Real.exp Real.eulerMascheroniConstant / (4 * Real.pi)) ^ Nf

theorem infVolThooftCondensate_pos {e : ℝ} (he : e ≠ 0) {Nf : ℕ} (hNf : 1 ≤ Nf) :
    0 < infVolThooftCondensate e Nf := by
  unfold infVolThooftCondensate
  have hm := multiFlavorSchwingerMass_pos he hNf
  positivity

/-- **Exact Infinite-Volume Limit of the `2 N_f`-Fermion `'t Hooft` Condensate (`m_f = 0` first,
then `s → ∞` on `T²(s L₁, s L₂)`):**
for EVERY aspect ratio `L₁, L₂ > 0`, coupling `e ≠ 0`, `Nf ≥ 1`, and vacuum angle `θ ∈ ℝ`:
- `thooftCondDensity (s L₁) (s L₂) e Nf → (m_γ(N_f) e^γ / (4π))^{N_f}` (independent of `L₂ / L₁`);
- `⟨𝒪_+(x)⟩_θ(s L₁, s L₂) → e^{+iθ} (m_γ(N_f) e^γ / (4π))^{N_f}`;
- `⟨𝒪_-(x)⟩_θ(s L₁, s L₂) → e^{-iθ} (m_γ(N_f) e^γ / (4π))^{N_f}`;
- `⟨𝒪_+(x) + 𝒪_-(x)⟩_θ(s L₁, s L₂) → 2 cos(θ) (m_γ(N_f) e^γ / (4π))^{N_f}`. -/
theorem tendsto_thooftCondDensity_atTop {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) {Nf : ℕ} (hNf : 1 ≤ Nf) :
    Tendsto (fun s : ℝ => thooftCondDensity (s * L₁) (s * L₂) e Nf)
      atTop (nhds (infVolThooftCondensate e Nf)) := by
  have he' : multiFlavorEffCoupling e Nf ≠ 0 := multiFlavorEffCoupling_ne_zero he hNf
  have hbase := (tendsto_chiralCondDensity_atTop hL₁ hL₂ he').pow Nf
  unfold infiniteVolumeChiralCondensate at hbase
  have hlim : (schwingerMass (multiFlavorEffCoupling e Nf) * Real.exp Real.eulerMascheroniConstant /
      (4 * Real.pi)) ^ Nf = infVolThooftCondensate e Nf := by
    unfold infVolThooftCondensate
    rw [multiFlavorSchwingerMass_eq_schwingerMass_eff]
  rw [hlim] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact (thooftCondDensity_eq_chiralCondDensity_pow (mul_pos hs hL₁) (mul_pos hs hL₂) e hNf).symm

theorem tendsto_multiFlavorThooftCond_atTop {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) {Nf : ℕ} (hNf : 1 ≤ Nf) (θ : ℝ) :
    Tendsto (fun s : ℝ => multiFlavorThooftCondPlus (s * L₁) (s * L₂) e θ Nf)
      atTop (nhds (Complex.exp (Complex.I * (θ : ℂ)) * (infVolThooftCondensate e Nf : ℂ))) ∧
    Tendsto (fun s : ℝ => multiFlavorThooftCondMinus (s * L₁) (s * L₂) e θ Nf)
      atTop (nhds (Complex.exp (-(Complex.I * (θ : ℂ))) * (infVolThooftCondensate e Nf : ℂ))) ∧
    Tendsto (fun s : ℝ => multiFlavorThooftCondPlus (s * L₁) (s * L₂) e θ Nf +
        multiFlavorThooftCondMinus (s * L₁) (s * L₂) e θ Nf)
      atTop (nhds (((2 * Real.cos θ * infVolThooftCondensate e Nf : ℝ) : ℂ))) := by
  have hlim := tendsto_thooftCondDensity_atTop hL₁ hL₂ he hNf
  have hlimC := Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
  refine ⟨?_, ?_, ?_⟩
  · refine (hlimC.const_mul (Complex.exp (Complex.I * (θ : ℂ)))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (multiFlavorThooftCond_eq_phase_mul (mul_pos hs hL₁) (mul_pos hs hL₂) e θ Nf).1.symm
  · refine (hlimC.const_mul (Complex.exp (-(Complex.I * (θ : ℂ))))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (multiFlavorThooftCond_eq_phase_mul (mul_pos hs hL₁) (mul_pos hs hL₂) e θ Nf).2.1.symm
  · refine (Complex.continuous_ofReal.continuousAt.tendsto.comp (hlim.const_mul (2 * Real.cos θ))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (multiFlavorThooftCond_eq_phase_mul (mul_pos hs hL₁) (mul_pos hs hL₂) e θ Nf).2.2.symm

end

end SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D
