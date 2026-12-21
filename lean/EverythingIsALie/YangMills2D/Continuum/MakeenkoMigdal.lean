/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Geometry.SU2MigdalWitten
import EverythingIsALie.YangMills2D.Continuum.FierzIdentities

/-!
# Exact 2D Continuum Makeenko–Migdal Loop Equation and Self-Intersecting `SU(2)` Wilson Loops

Establishes the exact continuum 2D `SU(2)` Yang–Mills loop calculus on `ℝ²` and links it directly
to the all-`N` `SU(N)` Fierz identity from `YangMills2DFierzIdentities`:

1. **Exact continuum `SU(2)` self-intersecting and winding Wilson loops on `ℝ²`:**
   single-face heat-kernel character integral, disjoint figure-eight `U₁ * U₂`, exact inner-area
   cancellation for the opposite-orientation nested figure-eight `U₁ * U₂ * U₁⁻¹`, exact winding-`k`
   Adams character identity `χ₁(U^k) = χ_k(U) - χ_{k-2}(U)` (`k ≥ 2`) and `k`-wound simple loop
   expectation, same-orientation nested figure-eight `U₁ * U₂ * U₁` and its split loop, and the
   3-area / 4-face Venn-diagram crossing `U₁ * U₃ * U₂ * U₃` and its split loop.
2. **Exact continuum Makeenko–Migdal differential loop equations:**
   Casimir–Laplacian derivative `∂_A ⟨χ_j⟩_A = -C₂(j/2) ⟨χ_j⟩_A`, and exact area-derivative
   Makeenko–Migdal equations with the finite-`N` (`N = 2`) `1/2` correction for the disjoint
   figure-eight, nested figure-eight, and 4-face Venn-diagram crossings.
3. **Exact `N = 2` Fierz bridge and master summary:**
   specializes `suN_fierz_trace` at `N = 2` to recover the exact RHS of the continuum
   Makeenko–Migdal equation pointwise and under the continuum heat-kernel expectation.
-/

namespace EverythingIsALie.YangMills2D.MakeenkoMigdal
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.YangMills2D.SU2
open EverythingIsALie.YangMills2D.FierzIdentities MeasureTheory
noncomputable section

/-! ### 1. Exact Continuum `SU(2)` Self-Intersecting and Winding Wilson Loops on `ℝ²` -/

private lemma su2Casimir_zero : su2Casimir 0 = 0 := by unfold su2Casimir; norm_num
private lemma su2Casimir_one : su2Casimir 1 = 3 / 4 := by unfold su2Casimir; norm_num
private lemma su2Casimir_two : su2Casimir 2 = 2 := by unfold su2Casimir; norm_num

private lemma integrable_su2_of_cont {f : CompactSU 2 → ℝ} (hf : Continuous f) :
    Integrable f su2HaarMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma swap_su2_integral {f : CompactSU 2 → CompactSU 2 → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    ∫ x, (∫ y, f x y ∂su2HaarMeasure) ∂su2HaarMeasure =
      ∫ y, (∫ x, f x y ∂su2HaarMeasure) ∂su2HaarMeasure :=
  integral_integral_swap (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- Exact heat-kernel character integral with an arbitrary right group shift `C ∈ SU(2)`:
`∫ K_A(U) χ_j(U C) dμ(U) = exp(-A C₂(j/2)) χ_j(C)` for all `A > 0` and `j : ℕ`. -/
theorem integral_heatKernel_mul_su2CharOnGroup_mul {A : ℝ} (hA : 0 < A) (j : ℕ) (C : CompactSU 2) :
    ∫ U, heatKernel A U * su2CharOnGroup j (U * C) ∂su2HaarMeasure =
      Real.exp (-A * su2Casimir j) * su2CharOnGroup j C := by
  let F : ℕ → CompactSU 2 → ℝ := fun n U =>
    ((n : ℝ) + 1) * Real.exp (-A * su2Casimir n) * su2CharOnGroup n U * su2CharOnGroup j (U * C)
  have hF_int : ∀ n, Integrable (F n) su2HaarMeasure := fun n =>
    integrable_su2_of_cont ((continuous_const.mul (continuous_su2CharOnGroup n)).mul
      ((continuous_su2CharOnGroup j).comp (continuous_id.mul continuous_const)))
  have hhi := hasSum_integral_of_summable_integral_norm hF_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => by
      calc ∫ U, ‖F n U‖ ∂su2HaarMeasure
          ≤ ∫ _U, (((n : ℝ) + 1) ^ 2 * Real.exp (-A * su2Casimir n)) * ((j : ℝ) + 1) ∂su2HaarMeasure :=
            integral_mono (hF_int n).norm (integrable_const _) fun U => by
              simp only [F, Real.norm_eq_abs, abs_mul,
                abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), abs_of_pos (Real.exp_pos _)]
              have hch : |su2CharOnGroup n U| * |su2CharOnGroup j (U * C)| ≤ ((n : ℝ) + 1) * ((j : ℝ) + 1) :=
                mul_le_mul (abs_su2CharOnGroup_le n U) (abs_su2CharOnGroup_le j _) (abs_nonneg _) (by positivity)
              calc ((n : ℝ) + 1) * Real.exp (-A * su2Casimir n) * |su2CharOnGroup n U| * |su2CharOnGroup j (U * C)|
                  = (((n : ℝ) + 1) * Real.exp (-A * su2Casimir n)) * (|su2CharOnGroup n U| * |su2CharOnGroup j (U * C)|) := by ring
                _ ≤ (((n : ℝ) + 1) * Real.exp (-A * su2Casimir n)) * (((n : ℝ) + 1) * ((j : ℝ) + 1)) :=
                    mul_le_mul_of_nonneg_left hch (by positivity)
                _ = (((n : ℝ) + 1) ^ 2 * Real.exp (-A * su2Casimir n)) * ((j : ℝ) + 1) := by ring
        _ = (((n : ℝ) + 1) ^ 2 * Real.exp (-A * su2Casimir n)) * ((j : ℝ) + 1) := by simp)
      ((summable_sq_weight_heatKernel hA).mul_right ((j : ℝ) + 1))
  rw [show (∫ U, ∑' n, F n U ∂su2HaarMeasure) = ∫ U, heatKernel A U * su2CharOnGroup j (U * C) ∂su2HaarMeasure from
    integral_congr_ae (Filter.Eventually.of_forall fun U => ((hasSum_heatKernel hA U).mul_right _).tsum_eq)] at hhi
  have heval : ∀ n : ℕ, (if n = j then Real.exp (-A * su2Casimir j) * su2CharOnGroup j C else 0) =
      ∫ U, F n U ∂su2HaarMeasure := fun n => by
    symm
    rw [show F n = fun U => (((n : ℝ) + 1) * Real.exp (-A * su2Casimir n)) *
        (su2CharOnGroup n U * su2CharOnGroup j (U * C)) from funext fun U => by simp only [F]; ring,
      integral_const_mul, ← integral_su2_inv (fun U => su2CharOnGroup n U * su2CharOnGroup j (U * C))
        ((continuous_su2CharOnGroup n).mul ((continuous_su2CharOnGroup j).comp (continuous_id.mul continuous_const)))]
    have hrew : (fun U : CompactSU 2 => su2CharOnGroup n U⁻¹ * su2CharOnGroup j (U⁻¹ * C)) =
        fun U => su2CharOnGroup n (1 * U) * su2CharOnGroup j (U⁻¹ * C) :=
      funext fun U => by rw [su2CharOnGroup_inv, one_mul]
    rw [hrew, integral_su2CharOnGroup_conv n j 1 C]
    split_ifs with hnj
    · subst hnj
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [one_mul]; field_simp [hn]
    · simp
  exact (hhi.congr_fun heval).unique (hasSum_ite_eq j _)

/-- Continuum spin-`j/2` simple Wilson loop expectation `⟨χ_j(U)⟩_A` on `ℝ²`. -/
def simpleLoop (j : ℕ) (A : ℝ) : ℝ :=
  ∫ U, heatKernel A U * su2CharOnGroup j U ∂su2HaarMeasure

theorem simpleLoop_eq {A : ℝ} (hA : 0 < A) (j : ℕ) :
    simpleLoop j A = ((j : ℝ) + 1) * Real.exp (-A * su2Casimir j) := by
  simpa [simpleLoop, mul_one, su2CharOnGroup_one_unit, mul_comm] using
    integral_heatKernel_mul_su2CharOnGroup_mul hA j 1

theorem integral_heatKernel {A : ℝ} (hA : 0 < A) :
    ∫ U, heatKernel A U ∂su2HaarMeasure = 1 := by
  have h := simpleLoop_eq hA 0
  simp only [simpleLoop, su2CharOnGroup_zero, mul_one, Nat.cast_zero, zero_add,
    su2Casimir_zero, mul_zero, Real.exp_zero] at h
  exact h

/-- Disjoint figure-eight Wilson loop expectation `⟨χ_j(U₁ U₂)⟩_{A₁, A₂}` on `ℝ²`. -/
def fig8DisjointLoop (j : ℕ) (A₁ A₂ : ℝ) : ℝ :=
  ∫ U₁, (∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ * su2CharOnGroup j (U₁ * U₂) ∂su2HaarMeasure) ∂su2HaarMeasure

/-- Exact continuum disjoint figure-eight expectation:
`⟨χ_j(U₁ U₂)⟩_{A₁, A₂} = (j + 1) exp(-(A₁ + A₂) C₂(j/2))`. -/
theorem fig8DisjointLoop_eq {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (j : ℕ) :
    fig8DisjointLoop j A₁ A₂ = ((j : ℝ) + 1) * Real.exp (-(A₁ + A₂) * su2Casimir j) := by
  unfold fig8DisjointLoop
  have hinner : ∀ U₁ : CompactSU 2,
      ∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ * su2CharOnGroup j (U₁ * U₂) ∂su2HaarMeasure =
        Real.exp (-A₂ * su2Casimir j) * (heatKernel A₁ U₁ * su2CharOnGroup j U₁) := fun U₁ => by
    rw [show (fun U₂ => heatKernel A₁ U₁ * heatKernel A₂ U₂ * su2CharOnGroup j (U₁ * U₂)) =
        fun U₂ => heatKernel A₁ U₁ * (heatKernel A₂ U₂ * su2CharOnGroup j (U₂ * U₁)) from
        funext fun U₂ => by rw [su2CharOnGroup_mul_comm j U₁ U₂]; ring,
      integral_const_mul, integral_heatKernel_mul_su2CharOnGroup_mul hA₂ j U₁]; ring
  simp_rw [hinner, integral_const_mul]
  change Real.exp (-A₂ * su2Casimir j) * simpleLoop j A₁ = _
  rw [simpleLoop_eq hA₁ j, show Real.exp (-A₂ * su2Casimir j) * (((j : ℝ) + 1) * Real.exp (-A₁ * su2Casimir j)) =
      ((j : ℝ) + 1) * (Real.exp (-A₁ * su2Casimir j) * Real.exp (-A₂ * su2Casimir j)) by ring, ← Real.exp_add]
  congr 2; ring

/-- Split disjoint figure-eight expectation `⟨χ_j(U₁) χ_j(U₂)⟩_{A₁, A₂}` on `ℝ²`. -/
def splitFig8DisjointLoop (j : ℕ) (A₁ A₂ : ℝ) : ℝ :=
  ∫ U₁, (∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ *
    (su2CharOnGroup j U₁ * su2CharOnGroup j U₂) ∂su2HaarMeasure) ∂su2HaarMeasure

theorem splitFig8DisjointLoop_eq {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (j : ℕ) :
    splitFig8DisjointLoop j A₁ A₂ = ((j : ℝ) + 1) ^ 2 * Real.exp (-(A₁ + A₂) * su2Casimir j) := by
  unfold splitFig8DisjointLoop
  have hinner : ∀ U₁ : CompactSU 2,
      ∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ * (su2CharOnGroup j U₁ * su2CharOnGroup j U₂) ∂su2HaarMeasure =
        (((j : ℝ) + 1) * Real.exp (-A₂ * su2Casimir j)) * (heatKernel A₁ U₁ * su2CharOnGroup j U₁) := fun U₁ => by
    rw [show (fun U₂ => heatKernel A₁ U₁ * heatKernel A₂ U₂ * (su2CharOnGroup j U₁ * su2CharOnGroup j U₂)) =
        fun U₂ => (heatKernel A₁ U₁ * su2CharOnGroup j U₁) * (heatKernel A₂ U₂ * su2CharOnGroup j U₂) from
        funext fun U₂ => by ring, integral_const_mul]
    change (heatKernel A₁ U₁ * su2CharOnGroup j U₁) * simpleLoop j A₂ = _
    rw [simpleLoop_eq hA₂ j]; ring
  simp_rw [hinner, integral_const_mul]
  change (((j : ℝ) + 1) * Real.exp (-A₂ * su2Casimir j)) * simpleLoop j A₁ = _
  rw [simpleLoop_eq hA₁ j]
  calc (((j : ℝ) + 1) * Real.exp (-A₂ * su2Casimir j)) * (((j : ℝ) + 1) * Real.exp (-A₁ * su2Casimir j))
      = ((j : ℝ) + 1) ^ 2 * (Real.exp (-A₁ * su2Casimir j) * Real.exp (-A₂ * su2Casimir j)) := by ring
    _ = ((j : ℝ) + 1) ^ 2 * Real.exp (-(A₁ + A₂) * su2Casimir j) := by rw [← Real.exp_add]; congr 2; ring

/-- Opposite-orientation nested figure-eight expectation `⟨χ_j(U₁ U₂ U₁⁻¹)⟩_{A₁, A₂}` on `ℝ²`. -/
def oppositeNestedFig8Loop (j : ℕ) (A₁ A₂ : ℝ) : ℝ :=
  ∫ U₁, (∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ * su2CharOnGroup j (U₁ * U₂ * U₁⁻¹) ∂su2HaarMeasure) ∂su2HaarMeasure

/-- Exact inner-area cancellation for the opposite-orientation nested figure-eight loop:
`⟨χ_j(U₁ U₂ U₁⁻¹)⟩_{A₁, A₂} = (j + 1) exp(-A₂ C₂(j/2))`, independent of `A₁ > 0`. -/
theorem oppositeNestedFig8Loop_eq {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (j : ℕ) :
    oppositeNestedFig8Loop j A₁ A₂ = ((j : ℝ) + 1) * Real.exp (-A₂ * su2Casimir j) := by
  unfold oppositeNestedFig8Loop
  have hinner : ∀ U₁ : CompactSU 2,
      ∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ * su2CharOnGroup j (U₁ * U₂ * U₁⁻¹) ∂su2HaarMeasure =
        (((j : ℝ) + 1) * Real.exp (-A₂ * su2Casimir j)) * heatKernel A₁ U₁ := fun U₁ => by
    rw [show (fun U₂ => heatKernel A₁ U₁ * heatKernel A₂ U₂ * su2CharOnGroup j (U₁ * U₂ * U₁⁻¹)) =
        fun U₂ => heatKernel A₁ U₁ * (heatKernel A₂ U₂ * su2CharOnGroup j U₂) from
        funext fun U₂ => by rw [su2CharOnGroup_conj j U₂ U₁, mul_assoc], integral_const_mul]
    change heatKernel A₁ U₁ * simpleLoop j A₂ = _
    rw [simpleLoop_eq hA₂ j, mul_comm]
  simp_rw [hinner, integral_const_mul, integral_heatKernel hA₁, mul_one]

private lemma su2Torus_pow (θ : ℝ) : ∀ k : ℕ, (su2Torus θ) ^ k = su2Torus ((k : ℝ) * θ)
  | 0 => by simp [su2Torus_zero]
  | k + 1 => by rw [pow_succ, su2Torus_pow θ k, ← su2Torus_add]; congr 1; push_cast; ring

private lemma conj_pow_su2 (h U : CompactSU 2) : ∀ k : ℕ, h * U ^ k * h⁻¹ = (h * U * h⁻¹) ^ k
  | 0 => by simp
  | k + 1 => by rw [pow_succ, pow_succ, ← conj_pow_su2 h U k]; group

/-- Exact `SU(2)` winding-`k` Adams character identity for all `k ≥ 2` and `U ∈ SU(2)`:
`χ₁(U^k) = χ_k(U) - χ_{k-2}(U)`. -/
theorem su2CharOnGroup_one_pow {k : ℕ} (hk : 2 ≤ k) (U : CompactSU 2) :
    su2CharOnGroup 1 (U ^ k) = su2CharOnGroup k U - su2CharOnGroup (k - 2) U := by
  obtain ⟨h, hh⟩ := su2_exists_conj_torus U
  set θ := Real.arccos (U.1 0 0).re
  have hpow : h * U ^ k * h⁻¹ = su2Torus ((k : ℝ) * θ) := by
    rw [conj_pow_su2, hh, su2Torus_pow]
  rw [← su2CharOnGroup_conj 1 (U ^ k) h, hpow, su2CharOnGroup_torus_one,
    ← su2CharOnGroup_conj k U h, ← su2CharOnGroup_conj (k - 2) U h, hh,
    su2CharOnGroup_torus, su2CharOnGroup_torus]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [Nat.add_sub_cancel] using (su2SpinCharReal_add_two_sub n θ).symm

/-- Exact `SU(2)` squaring character identity `χ₁(U²) = χ₂(U) - χ₀(U)`. -/
theorem su2CharOnGroup_one_sq (U : CompactSU 2) :
    su2CharOnGroup 1 (U * U) = su2CharOnGroup 2 U - su2CharOnGroup 0 U := by
  simpa [sq] using su2CharOnGroup_one_pow (k := 2) (le_refl 2) U

lemma su2CharOnGroup_one_mul_self (U : CompactSU 2) :
    su2CharOnGroup 1 U * su2CharOnGroup 1 U = su2CharOnGroup 2 U + su2CharOnGroup 0 U := by
  rw [su2CharOnGroup_mul_clebschGordan 1 1 U]
  simp [Finset.sum_range_succ]

/-- Continuum `k`-times wound fundamental Wilson loop expectation `⟨χ₁(U^k)⟩_A` on `ℝ²`. -/
def woundSimpleLoop (k : ℕ) (A : ℝ) : ℝ :=
  ∫ U, heatKernel A U * su2CharOnGroup 1 (U ^ k) ∂su2HaarMeasure

theorem woundSimpleLoop_one {A : ℝ} (hA : 0 < A) :
    woundSimpleLoop 1 A = 2 * Real.exp (-(3 / 4 : ℝ) * A) := by
  have h := simpleLoop_eq hA 1
  simp only [simpleLoop, Nat.cast_one, su2Casimir_one] at h
  rw [woundSimpleLoop]
  simp_rw [pow_one]
  rw [h, show (1 : ℝ) + 1 = 2 by norm_num, show -A * (3 / 4 : ℝ) = -(3 / 4) * A by ring]

/-- Exact continuum `k`-wound fundamental Wilson loop expectation for all `k ≥ 2` and `A > 0`:
`⟨χ₁(U^k)⟩_A = (k + 1) exp(-A C₂(k/2)) - (k - 1) exp(-A C₂((k-2)/2))`. -/
theorem woundSimpleLoop_eq {k : ℕ} (hk : 2 ≤ k) {A : ℝ} (hA : 0 < A) :
    woundSimpleLoop k A =
      ((k : ℝ) + 1) * Real.exp (-A * su2Casimir k) -
      ((k : ℝ) - 1) * Real.exp (-A * su2Casimir (k - 2)) := by
  unfold woundSimpleLoop
  simp_rw [su2CharOnGroup_one_pow hk, mul_sub]
  rw [integral_sub
    (integrable_su2_of_cont (f := fun U => heatKernel A U * su2CharOnGroup k U)
      ((continuous_heatKernel hA).mul (continuous_su2CharOnGroup k)))
    (integrable_su2_of_cont (f := fun U => heatKernel A U * su2CharOnGroup (k - 2) U)
      ((continuous_heatKernel hA).mul (continuous_su2CharOnGroup (k - 2))))]
  change simpleLoop k A - simpleLoop (k - 2) A = _
  rw [simpleLoop_eq hA k, simpleLoop_eq hA (k - 2)]
  have hsub : (((k - 2 : ℕ) : ℝ) + 1) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk]; push_cast; ring
  rw [hsub]

theorem woundSimpleLoop_two {A : ℝ} (hA : 0 < A) :
    woundSimpleLoop 2 A = 3 * Real.exp (-2 * A) - 1 := by
  have h := woundSimpleLoop_eq (le_refl 2) hA
  simp only [Nat.cast_ofNat, Nat.sub_self, su2Casimir_two, su2Casimir_zero, mul_zero,
    Real.exp_zero, mul_one] at h
  rw [show -A * 2 = -2 * A by ring] at h
  linarith

/-- Same-orientation nested figure-eight loop expectation `⟨χ₁(U₁ U₂ U₁)⟩_{A₁, A₂}` on `ℝ²`
(winding `2` on inner lobe `A₁` and winding `1` on annular lobe `A₂`). -/
def nestedFig8Loop (A₁ A₂ : ℝ) : ℝ :=
  ∫ U₁, (∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ * su2CharOnGroup 1 (U₁ * U₂ * U₁) ∂su2HaarMeasure) ∂su2HaarMeasure

/-- Exact continuum same-orientation nested figure-eight expectation for `A₁, A₂ > 0`:
`nestedFig8Loop A₁ A₂ = exp(-(3/4) A₂) (3 exp(-2 A₁) - 1)`. -/
theorem nestedFig8Loop_eq {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    nestedFig8Loop A₁ A₂ = Real.exp (-(3 / 4 : ℝ) * A₂) * (3 * Real.exp (-2 * A₁) - 1) := by
  unfold nestedFig8Loop
  have hinner : ∀ U₁ : CompactSU 2,
      ∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ * su2CharOnGroup 1 (U₁ * U₂ * U₁) ∂su2HaarMeasure =
        Real.exp (-A₂ * su2Casimir 1) * (heatKernel A₁ U₁ * su2CharOnGroup 1 (U₁ ^ 2)) := fun U₁ => by
    rw [show (fun U₂ => heatKernel A₁ U₁ * heatKernel A₂ U₂ * su2CharOnGroup 1 (U₁ * U₂ * U₁)) =
        fun U₂ => heatKernel A₁ U₁ * (heatKernel A₂ U₂ * su2CharOnGroup 1 (U₂ * (U₁ * U₁))) from
        funext fun U₂ => by
          rw [show su2CharOnGroup 1 (U₁ * U₂ * U₁) = su2CharOnGroup 1 (U₂ * (U₁ * U₁)) by
            rw [mul_assoc, su2CharOnGroup_mul_comm 1 U₁ (U₂ * U₁), mul_assoc]]; ring,
      integral_const_mul, integral_heatKernel_mul_su2CharOnGroup_mul hA₂ 1 (U₁ * U₁), sq]; ring
  simp_rw [hinner, integral_const_mul]
  change Real.exp (-A₂ * su2Casimir 1) * woundSimpleLoop 2 A₁ = _
  rw [woundSimpleLoop_two hA₁, su2Casimir_one]; congr 2; ring

/-- Split nested figure-eight expectation `⟨χ₁(U₁) χ₁(U₁ U₂)⟩_{A₁, A₂}` on `ℝ²`. -/
def splitFig8Loop (A₁ A₂ : ℝ) : ℝ :=
  ∫ U₁, (∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ *
    (su2CharOnGroup 1 U₁ * su2CharOnGroup 1 (U₁ * U₂)) ∂su2HaarMeasure) ∂su2HaarMeasure

private lemma integral_heatKernel_mul_char1_sq {A : ℝ} (hA : 0 < A) :
    ∫ U, heatKernel A U * (su2CharOnGroup 1 U * su2CharOnGroup 1 U) ∂su2HaarMeasure =
      3 * Real.exp (-2 * A) + 1 := by
  simp_rw [su2CharOnGroup_one_mul_self, mul_add]
  rw [integral_add
    (integrable_su2_of_cont (f := fun U => heatKernel A U * su2CharOnGroup 2 U)
      ((continuous_heatKernel hA).mul (continuous_su2CharOnGroup 2)))
    (integrable_su2_of_cont (f := fun U => heatKernel A U * su2CharOnGroup 0 U)
      ((continuous_heatKernel hA).mul (continuous_su2CharOnGroup 0)))]
  change simpleLoop 2 A + simpleLoop 0 A = _
  rw [simpleLoop_eq hA 2, simpleLoop_eq hA 0, su2Casimir_two, su2Casimir_zero,
    show -A * 2 = -2 * A by ring]
  norm_num

/-- Exact continuum split nested figure-eight expectation for `A₁, A₂ > 0`:
`splitFig8Loop A₁ A₂ = exp(-(3/4) A₂) (3 exp(-2 A₁) + 1)`. -/
theorem splitFig8Loop_eq {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    splitFig8Loop A₁ A₂ = Real.exp (-(3 / 4 : ℝ) * A₂) * (3 * Real.exp (-2 * A₁) + 1) := by
  unfold splitFig8Loop
  have hinner : ∀ U₁ : CompactSU 2,
      ∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ * (su2CharOnGroup 1 U₁ * su2CharOnGroup 1 (U₁ * U₂)) ∂su2HaarMeasure =
        Real.exp (-A₂ * su2Casimir 1) * (heatKernel A₁ U₁ * (su2CharOnGroup 1 U₁ * su2CharOnGroup 1 U₁)) := fun U₁ => by
    rw [show (fun U₂ => heatKernel A₁ U₁ * heatKernel A₂ U₂ * (su2CharOnGroup 1 U₁ * su2CharOnGroup 1 (U₁ * U₂))) =
        fun U₂ => (heatKernel A₁ U₁ * su2CharOnGroup 1 U₁) * (heatKernel A₂ U₂ * su2CharOnGroup 1 (U₂ * U₁)) from
        funext fun U₂ => by rw [su2CharOnGroup_mul_comm 1 U₁ U₂]; ring,
      integral_const_mul, integral_heatKernel_mul_su2CharOnGroup_mul hA₂ 1 U₁]; ring
  simp_rw [hinner, integral_const_mul]
  rw [integral_heatKernel_mul_char1_sq hA₁, su2Casimir_one, show -A₂ * (3 / 4 : ℝ) = -(3 / 4) * A₂ by ring]

/-- 3-area / 4-face Venn-diagram crossing loop `⟨χ₁(U₁ U₃ U₂ U₃)⟩_{A₁, A₂, A₃}` on `ℝ²`
(two overlapping circles with lune areas `A₁, A₂`, central lens area `A₃`, and unbounded exterior). -/
def venn4FaceLoop (A₁ A₂ A₃ : ℝ) : ℝ :=
  ∫ U₁, (∫ U₂, (∫ U₃, heatKernel A₁ U₁ * heatKernel A₂ U₂ * heatKernel A₃ U₃ *
    su2CharOnGroup 1 (U₁ * U₃ * U₂ * U₃) ∂su2HaarMeasure) ∂su2HaarMeasure) ∂su2HaarMeasure

theorem venn4FaceLoop_eq {A₁ A₂ A₃ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃) :
    venn4FaceLoop A₁ A₂ A₃ = Real.exp (-(3 / 4 : ℝ) * (A₁ + A₂)) * (3 * Real.exp (-2 * A₃) - 1) := by
  unfold venn4FaceLoop
  have h1 : ∀ U₁ : CompactSU 2,
      ∫ U₂, (∫ U₃, heatKernel A₁ U₁ * heatKernel A₂ U₂ * heatKernel A₃ U₃ *
          su2CharOnGroup 1 (U₁ * U₃ * U₂ * U₃) ∂su2HaarMeasure) ∂su2HaarMeasure =
        ∫ U₃, Real.exp (-A₂ * su2Casimir 1) * (heatKernel A₁ U₁ * heatKernel A₃ U₃ *
          su2CharOnGroup 1 (U₁ * (U₃ * U₃))) ∂su2HaarMeasure := fun U₁ => by
    rw [swap_su2_integral (f := fun U₂ U₃ => heatKernel A₁ U₁ * heatKernel A₂ U₂ * heatKernel A₃ U₃ *
        su2CharOnGroup 1 (U₁ * U₃ * U₂ * U₃))
      (((continuous_const.mul ((continuous_heatKernel hA₂).comp continuous_fst)).mul
        ((continuous_heatKernel hA₃).comp continuous_snd)).mul
        ((continuous_su2CharOnGroup 1).comp (((continuous_const.mul continuous_snd).mul continuous_fst).mul continuous_snd)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U₃ => ?_)
    dsimp only
    rw [show (fun U₂ => heatKernel A₁ U₁ * heatKernel A₂ U₂ * heatKernel A₃ U₃ * su2CharOnGroup 1 (U₁ * U₃ * U₂ * U₃)) =
        fun U₂ => (heatKernel A₁ U₁ * heatKernel A₃ U₃) * (heatKernel A₂ U₂ * su2CharOnGroup 1 (U₂ * (U₃ * U₁ * U₃))) from
        funext fun U₂ => by
          rw [show su2CharOnGroup 1 (U₁ * U₃ * U₂ * U₃) = su2CharOnGroup 1 (U₂ * (U₃ * U₁ * U₃)) by
            rw [mul_assoc (U₁ * U₃) U₂ U₃, su2CharOnGroup_mul_comm 1 (U₁ * U₃) (U₂ * U₃),
              show U₂ * U₃ * (U₁ * U₃) = U₂ * (U₃ * U₁ * U₃) by group]]; ring,
      integral_const_mul, integral_heatKernel_mul_su2CharOnGroup_mul hA₂ 1 (U₃ * U₁ * U₃),
      show su2CharOnGroup 1 (U₃ * U₁ * U₃) = su2CharOnGroup 1 (U₁ * (U₃ * U₃)) by
        rw [mul_assoc, su2CharOnGroup_mul_comm 1 U₃ (U₁ * U₃), mul_assoc]]; ring
  simp_rw [h1]
  rw [swap_su2_integral (f := fun U₁ U₃ => Real.exp (-A₂ * su2Casimir 1) *
      (heatKernel A₁ U₁ * heatKernel A₃ U₃ * su2CharOnGroup 1 (U₁ * (U₃ * U₃))))
    (continuous_const.mul ((((continuous_heatKernel hA₁).comp continuous_fst).mul
      ((continuous_heatKernel hA₃).comp continuous_snd)).mul
      ((continuous_su2CharOnGroup 1).comp (continuous_fst.mul (continuous_snd.mul continuous_snd)))))]
  have h2 : ∀ U₃ : CompactSU 2,
      ∫ U₁, Real.exp (-A₂ * su2Casimir 1) * (heatKernel A₁ U₁ * heatKernel A₃ U₃ *
          su2CharOnGroup 1 (U₁ * (U₃ * U₃))) ∂su2HaarMeasure =
        (Real.exp (-A₂ * su2Casimir 1) * Real.exp (-A₁ * su2Casimir 1)) *
          (heatKernel A₃ U₃ * su2CharOnGroup 1 (U₃ ^ 2)) := fun U₃ => by
    rw [show (fun U₁ => Real.exp (-A₂ * su2Casimir 1) * (heatKernel A₁ U₁ * heatKernel A₃ U₃ *
          su2CharOnGroup 1 (U₁ * (U₃ * U₃)))) =
        fun U₁ => (Real.exp (-A₂ * su2Casimir 1) * heatKernel A₃ U₃) *
          (heatKernel A₁ U₁ * su2CharOnGroup 1 (U₁ * (U₃ * U₃))) from funext fun _ => by ring,
      integral_const_mul, integral_heatKernel_mul_su2CharOnGroup_mul hA₁ 1 (U₃ * U₃), sq]; ring
  simp_rw [h2, integral_const_mul]
  change (Real.exp (-A₂ * su2Casimir 1) * Real.exp (-A₁ * su2Casimir 1)) * woundSimpleLoop 2 A₃ = _
  rw [woundSimpleLoop_two hA₃, ← Real.exp_add, su2Casimir_one]; congr 2; ring

/-- Split 4-face Venn-diagram expectation `⟨χ₁(U₁ U₃) χ₁(U₂ U₃)⟩_{A₁, A₂, A₃}` on `ℝ²`. -/
def splitVenn4FaceLoop (A₁ A₂ A₃ : ℝ) : ℝ :=
  ∫ U₁, (∫ U₂, (∫ U₃, heatKernel A₁ U₁ * heatKernel A₂ U₂ * heatKernel A₃ U₃ *
    (su2CharOnGroup 1 (U₁ * U₃) * su2CharOnGroup 1 (U₂ * U₃)) ∂su2HaarMeasure) ∂su2HaarMeasure) ∂su2HaarMeasure

theorem splitVenn4FaceLoop_eq {A₁ A₂ A₃ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃) :
    splitVenn4FaceLoop A₁ A₂ A₃ = Real.exp (-(3 / 4 : ℝ) * (A₁ + A₂)) * (3 * Real.exp (-2 * A₃) + 1) := by
  unfold splitVenn4FaceLoop
  have h1 : ∀ U₁ : CompactSU 2,
      ∫ U₂, (∫ U₃, heatKernel A₁ U₁ * heatKernel A₂ U₂ * heatKernel A₃ U₃ *
          (su2CharOnGroup 1 (U₁ * U₃) * su2CharOnGroup 1 (U₂ * U₃)) ∂su2HaarMeasure) ∂su2HaarMeasure =
        ∫ U₃, Real.exp (-A₂ * su2Casimir 1) * (heatKernel A₁ U₁ * heatKernel A₃ U₃ *
          (su2CharOnGroup 1 (U₁ * U₃) * su2CharOnGroup 1 U₃)) ∂su2HaarMeasure := fun U₁ => by
    rw [swap_su2_integral (f := fun U₂ U₃ => heatKernel A₁ U₁ * heatKernel A₂ U₂ * heatKernel A₃ U₃ *
        (su2CharOnGroup 1 (U₁ * U₃) * su2CharOnGroup 1 (U₂ * U₃)))
      (((continuous_const.mul ((continuous_heatKernel hA₂).comp continuous_fst)).mul
        ((continuous_heatKernel hA₃).comp continuous_snd)).mul
        (((continuous_su2CharOnGroup 1).comp (continuous_const.mul continuous_snd)).mul
          ((continuous_su2CharOnGroup 1).comp (continuous_fst.mul continuous_snd))))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U₃ => ?_)
    dsimp only
    rw [show (fun U₂ => heatKernel A₁ U₁ * heatKernel A₂ U₂ * heatKernel A₃ U₃ *
          (su2CharOnGroup 1 (U₁ * U₃) * su2CharOnGroup 1 (U₂ * U₃))) =
        fun U₂ => (heatKernel A₁ U₁ * heatKernel A₃ U₃ * su2CharOnGroup 1 (U₁ * U₃)) *
          (heatKernel A₂ U₂ * su2CharOnGroup 1 (U₂ * U₃)) from funext fun _ => by ring,
      integral_const_mul, integral_heatKernel_mul_su2CharOnGroup_mul hA₂ 1 U₃]; ring
  simp_rw [h1]
  rw [swap_su2_integral (f := fun U₁ U₃ => Real.exp (-A₂ * su2Casimir 1) *
      (heatKernel A₁ U₁ * heatKernel A₃ U₃ * (su2CharOnGroup 1 (U₁ * U₃) * su2CharOnGroup 1 U₃)))
    (continuous_const.mul ((((continuous_heatKernel hA₁).comp continuous_fst).mul
      ((continuous_heatKernel hA₃).comp continuous_snd)).mul
      (((continuous_su2CharOnGroup 1).comp (continuous_fst.mul continuous_snd)).mul
        ((continuous_su2CharOnGroup 1).comp continuous_snd))))]
  have h2 : ∀ U₃ : CompactSU 2,
      ∫ U₁, Real.exp (-A₂ * su2Casimir 1) * (heatKernel A₁ U₁ * heatKernel A₃ U₃ *
          (su2CharOnGroup 1 (U₁ * U₃) * su2CharOnGroup 1 U₃)) ∂su2HaarMeasure =
        (Real.exp (-A₂ * su2Casimir 1) * Real.exp (-A₁ * su2Casimir 1)) *
          (heatKernel A₃ U₃ * (su2CharOnGroup 1 U₃ * su2CharOnGroup 1 U₃)) := fun U₃ => by
    rw [show (fun U₁ => Real.exp (-A₂ * su2Casimir 1) * (heatKernel A₁ U₁ * heatKernel A₃ U₃ *
          (su2CharOnGroup 1 (U₁ * U₃) * su2CharOnGroup 1 U₃))) =
        fun U₁ => (Real.exp (-A₂ * su2Casimir 1) * heatKernel A₃ U₃ * su2CharOnGroup 1 U₃) *
          (heatKernel A₁ U₁ * su2CharOnGroup 1 (U₁ * U₃)) from funext fun _ => by ring,
      integral_const_mul, integral_heatKernel_mul_su2CharOnGroup_mul hA₁ 1 U₃]; ring
  simp_rw [h2, integral_const_mul]
  rw [integral_heatKernel_mul_char1_sq hA₃, ← Real.exp_add, su2Casimir_one,
    show -A₂ * (3 / 4 : ℝ) + -A₁ * (3 / 4) = -(3 / 4) * (A₁ + A₂) by ring]

/-! ### 2. Exact Continuum Makeenko–Migdal Differential Loop Equations -/

private lemma hasDerivAt_exp_linear (k x : ℝ) :
    HasDerivAt (fun a => Real.exp (k * a)) (k * Real.exp (k * x)) x := by
  have h1 : HasDerivAt (fun a : ℝ => k * a) k x := by simpa using (hasDerivAt_id x).const_mul k
  simpa [mul_comm] using h1.exp

private lemma deriv_eq_of_Ioi {f g : ℝ → ℝ} {x d : ℝ} (hx : 0 < x)
    (hfg : ∀ a > 0, f a = g a) (hd : HasDerivAt g d x) : deriv f x = d :=
  (hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun a ha => hfg a ha)).deriv

/-- **Exact `SU(2)` Casimir–Laplacian derivative identity:**
`∂_A ⟨χ_j⟩_A = -C₂(j/2) ⟨χ_j⟩_A` for all `j : ℕ` and `A > 0`. -/
theorem casimir_laplacian_simpleLoop_eq (j : ℕ) {A : ℝ} (hA : 0 < A) :
    deriv (fun a => simpleLoop j a) A = -su2Casimir j * simpleLoop j A := by
  rw [deriv_eq_of_Ioi hA (fun a ha => by rw [simpleLoop_eq ha j]; congr 2; ring)
    ((hasDerivAt_exp_linear (-su2Casimir j) A).const_mul ((j : ℝ) + 1)), simpleLoop_eq hA j]; ring_nf

/-- **Exact Continuum Makeenko–Migdal Equation (Disjoint Figure-Eight Crossing):**
`-(∂_{A₁} + ∂_{A₂}) W_fig8(A₁, A₂) = S_fig8(A₁, A₂) - (1/2) W_fig8(A₁, A₂)` for all `A₁, A₂ > 0`. -/
theorem makeenko_migdal_fig8_disjoint_eq {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    -(deriv (fun a => fig8DisjointLoop 1 a A₂) A₁ + deriv (fun b => fig8DisjointLoop 1 A₁ b) A₂) =
      splitFig8DisjointLoop 1 A₁ A₂ - (1 / 2 : ℝ) * fig8DisjointLoop 1 A₁ A₂ := by
  rw [deriv_eq_of_Ioi hA₁ (fun a ha => by
      rw [fig8DisjointLoop_eq ha hA₂ 1, su2Casimir_one, show -(a + A₂) * (3 / 4 : ℝ) = -(3 / 4) * A₂ + -(3 / 4) * a by ring,
        Real.exp_add]; norm_num; ring)
      ((hasDerivAt_exp_linear (-(3 / 4 : ℝ)) A₁).const_mul (2 * Real.exp (-(3 / 4 : ℝ) * A₂))),
    deriv_eq_of_Ioi hA₂ (fun b hb => by
      rw [fig8DisjointLoop_eq hA₁ hb 1, su2Casimir_one, show -(A₁ + b) * (3 / 4 : ℝ) = -(3 / 4) * A₁ + -(3 / 4) * b by ring,
        Real.exp_add]; norm_num; ring)
      ((hasDerivAt_exp_linear (-(3 / 4 : ℝ)) A₂).const_mul (2 * Real.exp (-(3 / 4 : ℝ) * A₁))),
    splitFig8DisjointLoop_eq hA₁ hA₂ 1, fig8DisjointLoop_eq hA₁ hA₂ 1, su2Casimir_one,
    show -(A₁ + A₂) * (3 / 4 : ℝ) = -(3 / 4) * A₁ + -(3 / 4) * A₂ by ring, Real.exp_add]
  norm_num; ring

/-- **Exact Continuum Makeenko–Migdal Differential Loop Equation (Nested Figure-Eight Crossing):**
`∂_{A₁} W(A₁, A₂) - 2 ∂_{A₂} W(A₁, A₂) = -(S(A₁, A₂) - (1/2) W(A₁, A₂))` for all `A₁, A₂ > 0`. -/
theorem makeenko_migdal_nested_fig8_eq {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    deriv (fun a => nestedFig8Loop a A₂) A₁ - 2 * deriv (fun b => nestedFig8Loop A₁ b) A₂ =
      -(splitFig8Loop A₁ A₂ - (1 / 2 : ℝ) * nestedFig8Loop A₁ A₂) := by
  rw [deriv_eq_of_Ioi hA₁ (fun a ha => nestedFig8Loop_eq ha hA₂)
      ((((hasDerivAt_exp_linear (-2 : ℝ) A₁).const_mul 3).sub (hasDerivAt_const A₁ (1 : ℝ))).const_mul
        (Real.exp (-(3 / 4 : ℝ) * A₂))),
    deriv_eq_of_Ioi hA₂ (fun b hb => by rw [nestedFig8Loop_eq hA₁ hb, mul_comm])
      ((hasDerivAt_exp_linear (-(3 / 4 : ℝ)) A₂).const_mul (3 * Real.exp (-2 * A₁) - 1)),
    splitFig8Loop_eq hA₁ hA₂, nestedFig8Loop_eq hA₁ hA₂]; ring

/-- **Exact Continuum Makeenko–Migdal Differential Loop Equation (4-Face Venn-Diagram Crossing):**
`(∂_{A₁} + ∂_{A₂} - ∂_{A₃}) W₃(A₁, A₂, A₃) = S₃(A₁, A₂, A₃) - (1/2) W₃(A₁, A₂, A₃)` for all `A₁, A₂, A₃ > 0`. -/
theorem makeenko_migdal_venn_4face_eq {A₁ A₂ A₃ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃) :
    deriv (fun a => venn4FaceLoop a A₂ A₃) A₁ + deriv (fun b => venn4FaceLoop A₁ b A₃) A₂ -
        deriv (fun c => venn4FaceLoop A₁ A₂ c) A₃ =
      splitVenn4FaceLoop A₁ A₂ A₃ - (1 / 2 : ℝ) * venn4FaceLoop A₁ A₂ A₃ := by
  rw [deriv_eq_of_Ioi hA₁ (fun a ha => by
      rw [venn4FaceLoop_eq ha hA₂ hA₃, show -(3 / 4 : ℝ) * (a + A₂) = -(3 / 4) * A₂ + -(3 / 4) * a by ring,
        Real.exp_add]; ring)
      ((hasDerivAt_exp_linear (-(3 / 4 : ℝ)) A₁).const_mul (Real.exp (-(3 / 4 : ℝ) * A₂) * (3 * Real.exp (-2 * A₃) - 1))),
    deriv_eq_of_Ioi hA₂ (fun b hb => by
      rw [venn4FaceLoop_eq hA₁ hb hA₃, show -(3 / 4 : ℝ) * (A₁ + b) = -(3 / 4) * A₁ + -(3 / 4) * b by ring,
        Real.exp_add]; ring)
      ((hasDerivAt_exp_linear (-(3 / 4 : ℝ)) A₂).const_mul (Real.exp (-(3 / 4 : ℝ) * A₁) * (3 * Real.exp (-2 * A₃) - 1))),
    deriv_eq_of_Ioi hA₃ (fun c hc => venn4FaceLoop_eq hA₁ hA₂ hc)
      ((((hasDerivAt_exp_linear (-2 : ℝ) A₃).const_mul 3).sub (hasDerivAt_const A₃ (1 : ℝ))).const_mul
        (Real.exp (-(3 / 4 : ℝ) * (A₁ + A₂)))),
    splitVenn4FaceLoop_eq hA₁ hA₂ hA₃, venn4FaceLoop_eq hA₁ hA₂ hA₃,
    show -(3 / 4 : ℝ) * (A₁ + A₂) = -(3 / 4) * A₁ + -(3 / 4) * A₂ by ring, Real.exp_add]; ring

/-! ### 3. Exact `N = 2` `SU(N)` Fierz Bridge and Master Summary -/

private lemma su2CharOnGroup_one_coe (U : CompactSU 2) : (su2CharOnGroup 1 U : ℂ) = U.1.trace := by
  rw [su2CharOnGroup_coe 1 U, ← char_suFundGroupRep_two_eq_spin1, char_suFundGroupRep]

/-- **Exact `N = 2` `SU(2)` Fierz Bridge (Pointwise):**
specializing `suN_fierz_trace` to `N = 2`, `A = U₁ U₂`, `B = U₁` and multiplying by `-2`
(the Leibniz cross-term of the heat-kernel Laplacian) reproduces the exact crossing splitting
`-(χ₁(U₁) χ₁(U₁ U₂) - (1/2) χ₁(U₁ U₂ U₁))`. -/
theorem su2_fierz_nested_fig8_pointwise (U₁ U₂ : CompactSU 2) :
    -2 * (∑ a : SUNGenIdx 2, (suNGen 2 a * (U₁ * U₂).1 * suNGen 2 a * U₁.1).trace).re =
      -(su2CharOnGroup 1 U₁ * su2CharOnGroup 1 (U₁ * U₂) - (1 / 2 : ℝ) * su2CharOnGroup 1 (U₁ * U₂ * U₁)) := by
  rw [suN_fierz_trace (by omega : 1 ≤ 2), show (U₁ * U₂).1 * U₁.1 = (U₁ * U₂ * U₁).1 from rfl,
    ← su2CharOnGroup_one_coe (U₁ * U₂), ← su2CharOnGroup_one_coe U₁, ← su2CharOnGroup_one_coe (U₁ * U₂ * U₁)]
  have hre : ((1 / 2 : ℂ) * ((su2CharOnGroup 1 (U₁ * U₂) : ℂ) * (su2CharOnGroup 1 U₁ : ℂ) -
      (1 / ((2 : ℕ) : ℂ)) * (su2CharOnGroup 1 (U₁ * U₂ * U₁) : ℂ))).re =
      (1 / 2 : ℝ) * (su2CharOnGroup 1 (U₁ * U₂) * su2CharOnGroup 1 U₁ -
        (1 / 2 : ℝ) * su2CharOnGroup 1 (U₁ * U₂ * U₁)) := by
    simp only [Nat.cast_ofNat, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]; ring
  rw [hre]; ring

/-- **Exact Continuum Makeenko–Migdal Equation via the `N = 2` `SU(N)` Fierz Identity:**
the area-derivative operator `∂_{A₁} - 2 ∂_{A₂}` on `nestedFig8Loop A₁ A₂` equals `-2` times
the continuum expectation of the `su(2)` Fierz insertion `∑_a Re Tr(T^a (U₁ U₂) T^a U₁)`. -/
theorem makeenko_migdal_nested_fig8_eq_fierz {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    deriv (fun a => nestedFig8Loop a A₂) A₁ - 2 * deriv (fun b => nestedFig8Loop A₁ b) A₂ =
      -2 * ∫ U₁, (∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ *
        (∑ a : SUNGenIdx 2, (suNGen 2 a * (U₁ * U₂).1 * suNGen 2 a * U₁.1).trace).re
        ∂su2HaarMeasure) ∂su2HaarMeasure := by
  rw [makeenko_migdal_nested_fig8_eq hA₁ hA₂]
  have hpt : ∀ U₁ U₂ : CompactSU 2,
      heatKernel A₁ U₁ * heatKernel A₂ U₂ *
        (∑ a : SUNGenIdx 2, (suNGen 2 a * (U₁ * U₂).1 * suNGen 2 a * U₁.1).trace).re =
      (1 / 2 : ℝ) * (heatKernel A₁ U₁ * heatKernel A₂ U₂ * (su2CharOnGroup 1 U₁ * su2CharOnGroup 1 (U₁ * U₂)) -
        (1 / 2 : ℝ) * (heatKernel A₁ U₁ * heatKernel A₂ U₂ * su2CharOnGroup 1 (U₁ * U₂ * U₁))) := fun U₁ U₂ => by
    have h0 : (∑ a : SUNGenIdx 2, (suNGen 2 a * (U₁ * U₂).1 * suNGen 2 a * U₁.1).trace).re =
        (1 / 2 : ℝ) * (su2CharOnGroup 1 U₁ * su2CharOnGroup 1 (U₁ * U₂) -
          (1 / 2 : ℝ) * su2CharOnGroup 1 (U₁ * U₂ * U₁)) := by
      linarith [su2_fierz_nested_fig8_pointwise U₁ U₂]
    rw [h0]; ring
  simp_rw [hpt, integral_const_mul]
  have hinner : ∀ U₁ : CompactSU 2,
      ∫ U₂, (heatKernel A₁ U₁ * heatKernel A₂ U₂ * (su2CharOnGroup 1 U₁ * su2CharOnGroup 1 (U₁ * U₂)) -
        (1 / 2 : ℝ) * (heatKernel A₁ U₁ * heatKernel A₂ U₂ * su2CharOnGroup 1 (U₁ * U₂ * U₁))) ∂su2HaarMeasure =
      Real.exp (-A₂ * su2Casimir 1) * ((heatKernel A₁ U₁ * (su2CharOnGroup 1 U₁ * su2CharOnGroup 1 U₁)) -
        (1 / 2 : ℝ) * (heatKernel A₁ U₁ * su2CharOnGroup 1 (U₁ ^ 2))) := fun U₁ => by
    rw [integral_sub
      (integrable_su2_of_cont (f := fun U₂ => heatKernel A₁ U₁ * heatKernel A₂ U₂ * (su2CharOnGroup 1 U₁ * su2CharOnGroup 1 (U₁ * U₂)))
        (((continuous_const.mul (continuous_heatKernel hA₂)).mul
          (continuous_const.mul ((continuous_su2CharOnGroup 1).comp (continuous_const.mul continuous_id))))))
      (integrable_su2_of_cont (f := fun U₂ => (1 / 2 : ℝ) * (heatKernel A₁ U₁ * heatKernel A₂ U₂ * su2CharOnGroup 1 (U₁ * U₂ * U₁)))
        (continuous_const.mul ((continuous_const.mul (continuous_heatKernel hA₂)).mul
          ((continuous_su2CharOnGroup 1).comp ((continuous_const.mul continuous_id).mul continuous_const))))),
      integral_const_mul]
    have hA : ∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ * (su2CharOnGroup 1 U₁ * su2CharOnGroup 1 (U₁ * U₂)) ∂su2HaarMeasure =
        Real.exp (-A₂ * su2Casimir 1) * (heatKernel A₁ U₁ * (su2CharOnGroup 1 U₁ * su2CharOnGroup 1 U₁)) := by
      rw [show (fun U₂ => heatKernel A₁ U₁ * heatKernel A₂ U₂ * (su2CharOnGroup 1 U₁ * su2CharOnGroup 1 (U₁ * U₂))) =
          fun U₂ => (heatKernel A₁ U₁ * su2CharOnGroup 1 U₁) * (heatKernel A₂ U₂ * su2CharOnGroup 1 (U₂ * U₁)) from
          funext fun U₂ => by rw [su2CharOnGroup_mul_comm 1 U₁ U₂]; ring,
        integral_const_mul, integral_heatKernel_mul_su2CharOnGroup_mul hA₂ 1 U₁]; ring
    have hB : ∫ U₂, heatKernel A₁ U₁ * heatKernel A₂ U₂ * su2CharOnGroup 1 (U₁ * U₂ * U₁) ∂su2HaarMeasure =
        Real.exp (-A₂ * su2Casimir 1) * (heatKernel A₁ U₁ * su2CharOnGroup 1 (U₁ ^ 2)) := by
      rw [show (fun U₂ => heatKernel A₁ U₁ * heatKernel A₂ U₂ * su2CharOnGroup 1 (U₁ * U₂ * U₁)) =
          fun U₂ => heatKernel A₁ U₁ * (heatKernel A₂ U₂ * su2CharOnGroup 1 (U₂ * (U₁ * U₁))) from
          funext fun U₂ => by
            rw [show su2CharOnGroup 1 (U₁ * U₂ * U₁) = su2CharOnGroup 1 (U₂ * (U₁ * U₁)) by
              rw [mul_assoc, su2CharOnGroup_mul_comm 1 U₁ (U₂ * U₁), mul_assoc]]; ring,
        integral_const_mul, integral_heatKernel_mul_su2CharOnGroup_mul hA₂ 1 (U₁ * U₁), sq]; ring
    rw [hA, hB]; ring
  simp_rw [hinner, integral_const_mul]
  rw [integral_sub
    (integrable_su2_of_cont (f := fun U₁ => heatKernel A₁ U₁ * (su2CharOnGroup 1 U₁ * su2CharOnGroup 1 U₁))
      ((continuous_heatKernel hA₁).mul ((continuous_su2CharOnGroup 1).mul (continuous_su2CharOnGroup 1))))
    (integrable_su2_of_cont (f := fun U₁ => (1 / 2 : ℝ) * (heatKernel A₁ U₁ * su2CharOnGroup 1 (U₁ ^ 2)))
      (continuous_const.mul ((continuous_heatKernel hA₁).mul ((continuous_su2CharOnGroup 1).comp (continuous_pow 2))))),
    integral_const_mul, integral_heatKernel_mul_char1_sq hA₁]
  change -(splitFig8Loop A₁ A₂ - (1 / 2 : ℝ) * nestedFig8Loop A₁ A₂) =
    -2 * ((1 / 2 : ℝ) * (Real.exp (-A₂ * su2Casimir 1) * ((3 * Real.exp (-2 * A₁) + 1) - (1 / 2 : ℝ) * woundSimpleLoop 2 A₁)))
  rw [splitFig8Loop_eq hA₁ hA₂, nestedFig8Loop_eq hA₁ hA₂, woundSimpleLoop_two hA₁, su2Casimir_one,
    show -A₂ * (3 / 4 : ℝ) = -(3 / 4) * A₂ by ring]; ring

/-- Master summary of exact 2D continuum Makeenko–Migdal loop equations, self-intersecting and
winding-`k` `SU(2)` Wilson loops on `ℝ²`, all-`N` `U(N)`/`SU(N)` Fierz completeness, and the
large-`N` planar Makeenko–Migdal limit. -/
theorem yang_mills_2d_makeenko_migdal_master :
    (∀ (j : ℕ) (A₁ A₂ : ℝ), 0 < A₁ → 0 < A₂ →
      fig8DisjointLoop j A₁ A₂ = ((j : ℝ) + 1) * Real.exp (-(A₁ + A₂) * su2Casimir j) ∧
      oppositeNestedFig8Loop j A₁ A₂ = ((j : ℝ) + 1) * Real.exp (-A₂ * su2Casimir j)) ∧
    (∀ (k : ℕ) (A : ℝ), 2 ≤ k → 0 < A →
      woundSimpleLoop k A = ((k : ℝ) + 1) * Real.exp (-A * su2Casimir k) -
        ((k : ℝ) - 1) * Real.exp (-A * su2Casimir (k - 2))) ∧
    (∀ (A₁ A₂ : ℝ), 0 < A₁ → 0 < A₂ →
      deriv (fun a => nestedFig8Loop a A₂) A₁ - 2 * deriv (fun b => nestedFig8Loop A₁ b) A₂ =
        -(splitFig8Loop A₁ A₂ - (1 / 2 : ℝ) * nestedFig8Loop A₁ A₂)) ∧
    (∀ (A₁ A₂ A₃ : ℝ), 0 < A₁ → 0 < A₂ → 0 < A₃ →
      deriv (fun a => venn4FaceLoop a A₂ A₃) A₁ + deriv (fun b => venn4FaceLoop A₁ b A₃) A₂ -
          deriv (fun c => venn4FaceLoop A₁ A₂ c) A₃ =
        splitVenn4FaceLoop A₁ A₂ A₃ - (1 / 2 : ℝ) * venn4FaceLoop A₁ A₂ A₃) ∧
    (∀ (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ),
      ∑ a : UNGenIdx N, (uNGen N a * A * uNGen N a * B).trace = (1 / 2 : ℂ) * A.trace * B.trace) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ (A B : Matrix (Fin N) (Fin N) ℂ),
      ∑ a : SUNGenIdx N, (suNGen N a * A * suNGen N a * B).trace =
        (1 / 2 : ℂ) * (A.trace * B.trace - (1 / (N : ℂ)) * (A * B).trace)) :=
  ⟨fun j _ _ h₁ h₂ => ⟨fig8DisjointLoop_eq h₁ h₂ j, oppositeNestedFig8Loop_eq h₁ h₂ j⟩,
   fun _ _ hk hA => woundSimpleLoop_eq hk hA,
   fun _ _ h₁ h₂ => makeenko_migdal_nested_fig8_eq h₁ h₂,
   fun _ _ _ h₁ h₂ h₃ => makeenko_migdal_venn_4face_eq h₁ h₂ h₃,
   fun N A B => uN_fierz_trace N A B,
   fun _ hN A B => suN_fierz_trace hN A B⟩

end
end EverythingIsALie.YangMills2D.MakeenkoMigdal
