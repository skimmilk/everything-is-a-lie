/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.SU2GenusBase
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ZetaValues

/-!
# Exact 2D `SU(2)` Yang–Mills on Genus-`g` Surfaces `Σ_g`: Migdal–Witten Formula, All-`β` Confinement, and Zero-Area Partition Function `ζ(2g - 2)`

Establishes the exact non-perturbative solution of 2D `SU(2)` Yang–Mills theory across all genera
`g : ℕ` and all positive couplings `β > 0`:

1. **Exact Migdal–Witten Wilson partition function on `Σ_g`:**
   `Z_wilson(g, P, β) = ∑_{n=0}^∞ (n + 1)^{2 - 2g} (wilsonCoeff n β)^P` for every `g : ℕ`, `P ≥ 1`,
   `β ∈ ℝ`, with strict positivity for `β > 0` and exact `S²` (`P = 2`) and `T²` (`P = 1`) checks.
2. **Exact non-perturbative all-`β` confinement area law on `S²` and `ℝ²`:**
   exact finite-sphere Clebsch–Gordan expansion of the spin-`j/2` Wilson loop expectation, exact
   infinite-plane limit `⟨χ_j⟩_{S²(A₁, A₂)} → (j + 1) a_j(β)^{A₁}` as `A₂ → ∞` for EVERY `β > 0`,
   and positive string tension `σ_j(β) = -log a_j(β) > 0` for every `j ≥ 1` and `β > 0`.
3. **Exact 2D heat-kernel Yang–Mills, subdivision invariance, and Witten's `ζ(2g - 2)` theorem:**
   exact convolution semigroup law `K_{t₁} * K_{t₂} = K_{t₁ + t₂}`, triangulation/subdivision
   invariance of `Z_HK(g, A)` on `Σ_g`, zero-area limit `Z_HK(g, A) → ∑ (n + 1)^{-(2g - 2)}`
   for all `g ≥ 2`, and exact evaluations `π²/6` (`g = 2`) and `π⁴/90` (`g = 3`).
-/

namespace EverythingIsALie.YangMills2D.SU2
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion MeasureTheory
noncomputable section

/-! ### 1. Exact 2D `SU(2)` Wilson Partition Function on Arbitrary Genus-`g` Surfaces `Σ_g` -/

/-- Dimension-normalized unnormalized Wilson character coefficient `c_n(β) / (n + 1) = (2/β) I_{n+1}(β)`. -/
def wilsonCoeff (n : ℕ) (β : ℝ) : ℝ := plaqCharCoeff n β / ((n : ℝ) + 1)

theorem wilsonCoeff_eq_besselI (n : ℕ) {β : ℝ} (hβ : β ≠ 0) :
    wilsonCoeff n β = (2 / β) * besselI (n + 1) β := by
  rw [wilsonCoeff, plaqCharCoeff_eq_besselI_of_ne_zero n hβ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hβ, hn]

lemma wilsonCoeff_zero (β : ℝ) : wilsonCoeff 0 β = plaqCharCoeff 0 β := by simp [wilsonCoeff]

lemma wilsonCoeff_div_zero (n : ℕ) (β : ℝ) : wilsonCoeff n β / wilsonCoeff 0 β = charRatio n β := by
  rw [wilsonCoeff, wilsonCoeff_zero, charRatio, div_div]

lemma wilsonCoeff_pos (n : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < wilsonCoeff n β :=
  div_pos (plaqCharCoeff_pos n hβ) (by positivity)

lemma summable_sq_weight_abs_wilsonCoeff (β : ℝ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * |wilsonCoeff n β|) := by
  refine ((summable_sq_weight_abs_charRatio β).mul_right (plaqCharCoeff 0 β)).congr fun n => ?_
  have hc0 : 0 < plaqCharCoeff 0 β := plaqCharCoeff_zero_pos β
  rw [← wilsonCoeff_div_zero n β, wilsonCoeff_zero, abs_div, abs_of_pos hc0]
  have hc0ne : plaqCharCoeff 0 β ≠ 0 := hc0.ne'
  field_simp [hc0ne]

lemma hasSum_linkWeight_wilsonCoeff (β : ℝ) (U : CompactSU 2) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * wilsonCoeff n β * su2CharOnGroup n U) (linkWeight β U) :=
  (hasSum_linkWeight_char β U).congr_fun fun n => by
    rw [wilsonCoeff, mul_div_cancel₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0)]

/-- Exact `P`-plaquette 2D `SU(2)` Wilson lattice Yang–Mills partition function on a closed
orientable surface `Σ_g` of genus `g`: `Z_wilson(g, P, β) = iterHandleIntegral g (linkWeight β)^{*P}`. -/
def wilsonPartition (g P : ℕ) (β : ℝ) : ℝ :=
  iterHandleIntegral g (su2ConvPow (linkWeight β) P)

/-- **Exact Migdal–Witten Wilson Partition Function Theorem:**
for every genus `g : ℕ`, every plaquette count `P ≥ 1`, and every coupling `β : ℝ`,
`Z_wilson(g, P, β) = ∑_{n=0}^∞ (n + 1)^{2 - 2g} (wilsonCoeff n β)^P`. -/
theorem hasSum_wilsonPartition (g : ℕ) {P : ℕ} (hP : 1 ≤ P) (β : ℝ) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * (wilsonCoeff n β) ^ P)
      (wilsonPartition g P β) := by
  have hconv := su2ConvPow_hasSum_char (continuous_linkWeight β)
    (summable_sq_weight_abs_wilsonCoeff β) (hasSum_linkWeight_wilsonCoeff β) hP
  exact hasSum_iterHandleIntegral_char g (continuous_su2ConvPow (continuous_linkWeight β) P) hconv.1 hconv.2

/-- Strict positivity `0 < Z_wilson(g, P, β)` for every genus `g : ℕ`, `P ≥ 1`, and `β > 0`. -/
theorem wilsonPartition_pos (g : ℕ) {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) :
    0 < wilsonPartition g P β := by
  have hsum := hasSum_wilsonPartition g hP β
  rw [← hsum.tsum_eq]
  have h0 : 0 < ((0 : ℕ) + 1 : ℝ) ^ (2 - 2 * (g : ℤ)) * (wilsonCoeff 0 β) ^ P := by
    have hpow : (0 : ℝ) < (wilsonCoeff 0 β) ^ P := pow_pos (wilsonCoeff_pos 0 hβ) P
    simpa using hpow
  exact lt_of_lt_of_le h0 (hsum.summable.le_tsum 0 fun n _ =>
    mul_nonneg (zpow_nonneg (by positivity) _) (pow_nonneg (wilsonCoeff_pos n hβ).le P))

/-- Concrete `S²` (`g = 0`, `P = 2`) normalization check:
`Z_wilson(0, 2, β) = ∫ w_β(U) w_β(U⁻¹) dμ(U)`. -/
theorem wilsonPartition_S2_two (β : ℝ) :
    wilsonPartition 0 2 β = ∫ U, linkWeight β U * linkWeight β U⁻¹ ∂su2HaarMeasure := by
  simp only [wilsonPartition, iterHandleIntegral, su2ConvPow, su2Conv, one_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [mul_comm])

theorem hasSum_wilsonPartition_S2_two (β : ℝ) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * (wilsonCoeff n β) ^ 2) (wilsonPartition 0 2 β) := by
  simpa using hasSum_wilsonPartition 0 (by omega : 1 ≤ 2) β

/-- Concrete `T²` (`g = 1`, `P = 1`) normalization check:
`Z_wilson(1, 1, β) = ∫ A, ∫ B, w_β(A B A⁻¹ B⁻¹) dμ(B) dμ(A)`. -/
theorem wilsonPartition_T2_one (β : ℝ) :
    wilsonPartition 1 1 β =
      ∫ A, (∫ B, linkWeight β (A * B * A⁻¹ * B⁻¹) ∂su2HaarMeasure) ∂su2HaarMeasure := by
  simp [wilsonPartition, iterHandleIntegral, su2ConvPow]

theorem hasSum_wilsonPartition_T2_one (β : ℝ) :
    HasSum (fun n : ℕ => wilsonCoeff n β) (wilsonPartition 1 1 β) := by
  simpa using hasSum_wilsonPartition 1 (le_refl 1) β

/-! ### 2. Exact Non-Perturbative All-`β` Confinement Area Law on `S²` and `ℝ²` -/

/-- `SU(2)` Clebsch–Gordan fusion multiplicity indicator `N_{j, m}^n ∈ {0, 1}`. -/
def cgMult (j m n : ℕ) : ℝ := if su2ClebschGordanAllowed j m n then 1 else 0

/-- Unnormalized spin-`j/2` Wilson loop integral on `S²` with interior area `A₁` and exterior area `A₂`. -/
def wilsonLoopS2Num (j A₁ A₂ : ℕ) (β : ℝ) : ℝ :=
  ∫ U, su2CharOnGroup j U * su2ConvPow (linkWeight β) A₁ U * su2ConvPow (linkWeight β) A₂ U⁻¹ ∂su2HaarMeasure

/-- Exact spin-`j/2` Wilson loop expectation on `S²` with interior area `A₁` and exterior area `A₂`. -/
def wilsonLoopS2 (j A₁ A₂ : ℕ) (β : ℝ) : ℝ :=
  wilsonLoopS2Num j A₁ A₂ β / wilsonPartition 0 (A₁ + A₂) β

/-- **Exact finite-sphere Clebsch–Gordan double-sum expansion:**
`∫ χ_j(U) w^{*A₁}(U) w^{*A₂}(U⁻¹) dμ(U) = ∑_{m, n} N_{j, m}^n (m + 1)(n + 1) c_m^{A₁} c_n^{A₂}`. -/
theorem hasSum_wilsonLoopS2Num (j : ℕ) {A₁ A₂ : ℕ} (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (β : ℝ) :
    HasSum (fun p : ℕ × ℕ =>
        cgMult j p.1 p.2 * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) *
          (wilsonCoeff p.1 β) ^ A₁ * (wilsonCoeff p.2 β) ^ A₂)
      (wilsonLoopS2Num j A₁ A₂ β) := by
  have hc₁ := su2ConvPow_hasSum_char (continuous_linkWeight β)
    (summable_sq_weight_abs_wilsonCoeff β) (hasSum_linkWeight_wilsonCoeff β) hA₁
  have hc₂ := su2ConvPow_hasSum_char (continuous_linkWeight β)
    (summable_sq_weight_abs_wilsonCoeff β) (hasSum_linkWeight_wilsonCoeff β) hA₂
  let F : ℕ × ℕ → CompactSU 2 → ℝ := fun p U =>
    (((p.1 : ℝ) + 1) * (wilsonCoeff p.1 β) ^ A₁) * (((p.2 : ℝ) + 1) * (wilsonCoeff p.2 β) ^ A₂) *
      (su2CharOnGroup j U * su2CharOnGroup p.1 U * su2CharOnGroup p.2 U)
  have hF_int : ∀ p : ℕ × ℕ, Integrable (F p) su2HaarMeasure := fun p =>
    (continuous_const.mul (((continuous_su2CharOnGroup j).mul (continuous_su2CharOnGroup p.1)).mul
      (continuous_su2CharOnGroup p.2))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdom : Summable (fun p : ℕ × ℕ => ((j : ℝ) + 1) * ((((p.1 : ℝ) + 1) ^ 2 * |(wilsonCoeff p.1 β) ^ A₁|) *
      (((p.2 : ℝ) + 1) ^ 2 * |(wilsonCoeff p.2 β) ^ A₂|))) :=
    (hc₁.1.mul_of_nonneg hc₂.1 (fun _ => by positivity) (fun _ => by positivity)).mul_left ((j : ℝ) + 1)
  have hhi := hasSum_integral_of_summable_integral_norm hF_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun p => by
      calc ∫ U, ‖F p U‖ ∂su2HaarMeasure
          ≤ ∫ _U, ((j : ℝ) + 1) * ((((p.1 : ℝ) + 1) ^ 2 * |(wilsonCoeff p.1 β) ^ A₁|) *
              (((p.2 : ℝ) + 1) ^ 2 * |(wilsonCoeff p.2 β) ^ A₂|)) ∂su2HaarMeasure :=
            integral_mono (hF_int p).norm (integrable_const _) fun U => by
              simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (p.1 : ℝ) + 1),
                abs_of_pos (by positivity : (0 : ℝ) < (p.2 : ℝ) + 1)]
              have hch : |su2CharOnGroup j U| * |su2CharOnGroup p.1 U| * |su2CharOnGroup p.2 U| ≤
                  ((j : ℝ) + 1) * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) :=
                mul_le_mul (mul_le_mul (abs_su2CharOnGroup_le j U) (abs_su2CharOnGroup_le p.1 U)
                  (abs_nonneg _) (by positivity)) (abs_su2CharOnGroup_le p.2 U) (abs_nonneg _) (by positivity)
              exact (mul_le_mul_of_nonneg_left hch (by positivity)).trans_eq (by ring)
        _ = ((j : ℝ) + 1) * ((((p.1 : ℝ) + 1) ^ 2 * |(wilsonCoeff p.1 β) ^ A₁|) *
            (((p.2 : ℝ) + 1) ^ 2 * |(wilsonCoeff p.2 β) ^ A₂|)) := by simp) hdom
  have hpt : ∀ U : CompactSU 2, (∑' p : ℕ × ℕ, F p U) =
      su2CharOnGroup j U * su2ConvPow (linkWeight β) A₁ U * su2ConvPow (linkWeight β) A₂ U⁻¹ := fun U => by
    have h2 : HasSum (fun n : ℕ => ((n : ℝ) + 1) * (wilsonCoeff n β) ^ A₂ * su2CharOnGroup n U)
        (su2ConvPow (linkWeight β) A₂ U⁻¹) := (hc₂.2 U⁻¹).congr_fun fun n => by rw [su2CharOnGroup_inv]
    have hmul_sum : Summable (fun p : ℕ × ℕ =>
        (((p.1 : ℝ) + 1) * (wilsonCoeff p.1 β) ^ A₁ * su2CharOnGroup p.1 U) *
        (((p.2 : ℝ) + 1) * (wilsonCoeff p.2 β) ^ A₂ * su2CharOnGroup p.2 U)) :=
      Summable.of_norm_bounded (hc₁.1.mul_of_nonneg hc₂.1 (fun _ => by positivity) (fun _ => by positivity)) fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (p.1 : ℝ) + 1), abs_of_pos (by positivity : (0 : ℝ) < (p.2 : ℝ) + 1)]
        have h1b : ((p.1 : ℝ) + 1) * |(wilsonCoeff p.1 β) ^ A₁| * |su2CharOnGroup p.1 U| ≤
            ((p.1 : ℝ) + 1) ^ 2 * |(wilsonCoeff p.1 β) ^ A₁| :=
          (mul_le_mul_of_nonneg_left (abs_su2CharOnGroup_le p.1 U) (by positivity)).trans_eq (by ring)
        have h2b : ((p.2 : ℝ) + 1) * |(wilsonCoeff p.2 β) ^ A₂| * |su2CharOnGroup p.2 U| ≤
            ((p.2 : ℝ) + 1) ^ 2 * |(wilsonCoeff p.2 β) ^ A₂| :=
          (mul_le_mul_of_nonneg_left (abs_su2CharOnGroup_le p.2 U) (by positivity)).trans_eq (by ring)
        exact mul_le_mul h1b h2b (by positivity) (by positivity)
    have hprod := ((hc₁.2 U).mul h2 hmul_sum).mul_left (su2CharOnGroup j U)
    rw [← mul_assoc] at hprod
    exact (hprod.congr_fun fun p => by simp only [F]; ring).tsum_eq
  rw [show (∫ U, ∑' p : ℕ × ℕ, F p U ∂su2HaarMeasure) = wilsonLoopS2Num j A₁ A₂ β from
    integral_congr_ae (Filter.Eventually.of_forall hpt)] at hhi
  refine hhi.congr_fun fun p => by simp only [F, integral_const_mul, integral_su2CharOnGroup_triple, cgMult]; ring

private lemma hasSum_wilsonLoopS2Num_single (j : ℕ) {A₁ A₂ : ℕ} (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (β : ℝ) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * (wilsonCoeff n β) ^ A₂ *
        (∑ k ∈ Finset.range (min j n + 1), (((j + n - 2 * k : ℕ) : ℝ) + 1) *
          (wilsonCoeff (j + n - 2 * k) β) ^ A₁))
      (wilsonLoopS2Num j A₁ A₂ β) := by
  have hc₁ := su2ConvPow_hasSum_char (continuous_linkWeight β)
    (summable_sq_weight_abs_wilsonCoeff β) (hasSum_linkWeight_wilsonCoeff β) hA₁
  have hc₂ := su2ConvPow_hasSum_char (continuous_linkWeight β)
    (summable_sq_weight_abs_wilsonCoeff β) (hasSum_linkWeight_wilsonCoeff β) hA₂
  have hf₁_cont : Continuous (su2ConvPow (linkWeight β) A₁) := continuous_su2ConvPow (continuous_linkWeight β) A₁
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hf₁_cont.continuousOn
  have hM₁nn : 0 ≤ M₁ := le_trans (norm_nonneg _) (hM₁ 1 (Set.mem_univ _))
  let G : ℕ → CompactSU 2 → ℝ := fun n U =>
    su2CharOnGroup j U * su2ConvPow (linkWeight β) A₁ U * (((n : ℝ) + 1) * (wilsonCoeff n β) ^ A₂ * su2CharOnGroup n U)
  have hG_int : ∀ n, Integrable (G n) su2HaarMeasure := fun n =>
    (((continuous_su2CharOnGroup j).mul hf₁_cont).mul (continuous_const.mul (continuous_su2CharOnGroup n))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hhi := hasSum_integral_of_summable_integral_norm hG_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => by
      calc ∫ U, ‖G n U‖ ∂su2HaarMeasure
          ≤ ∫ _U, (((j : ℝ) + 1) * M₁) * (((n : ℝ) + 1) ^ 2 * |(wilsonCoeff n β) ^ A₂|) ∂su2HaarMeasure :=
            integral_mono (hG_int n).norm (integrable_const _) fun U => by
              simp only [G, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
              have h12 : |su2CharOnGroup j U| * |su2ConvPow (linkWeight β) A₁ U| ≤ ((j : ℝ) + 1) * M₁ :=
                mul_le_mul (abs_su2CharOnGroup_le j U) (by simpa [Real.norm_eq_abs] using hM₁ U (Set.mem_univ _))
                  (abs_nonneg _) (by positivity)
              have h3 : ((n : ℝ) + 1) * |(wilsonCoeff n β) ^ A₂| * |su2CharOnGroup n U| ≤
                  ((n : ℝ) + 1) ^ 2 * |(wilsonCoeff n β) ^ A₂| :=
                (mul_le_mul_of_nonneg_left (abs_su2CharOnGroup_le n U) (by positivity)).trans_eq (by ring)
              exact mul_le_mul h12 h3 (by positivity) (by positivity)
        _ = (((j : ℝ) + 1) * M₁) * (((n : ℝ) + 1) ^ 2 * |(wilsonCoeff n β) ^ A₂|) := by simp) (hc₂.1.mul_left _)
  rw [show (∫ U, ∑' n, G n U ∂su2HaarMeasure) = wilsonLoopS2Num j A₁ A₂ β from
    integral_congr_ae (Filter.Eventually.of_forall fun U =>
      (((hc₂.2 U⁻¹).congr_fun fun n => by rw [su2CharOnGroup_inv]).mul_left _).tsum_eq)] at hhi
  have hint_char : ∀ r : ℕ, ∫ U, su2CharOnGroup r U * su2ConvPow (linkWeight β) A₁ U ∂su2HaarMeasure =
      ((r : ℝ) + 1) * (wilsonCoeff r β) ^ A₁ := fun r => by
    let H : ℕ → CompactSU 2 → ℝ := fun m U => su2CharOnGroup r U * (((m : ℝ) + 1) * (wilsonCoeff m β) ^ A₁ * su2CharOnGroup m U)
    have hH_int : ∀ m, Integrable (H m) su2HaarMeasure := fun m =>
      ((continuous_su2CharOnGroup r).mul (continuous_const.mul (continuous_su2CharOnGroup m))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hhi2 := hasSum_integral_of_summable_integral_norm hH_int <|
      Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun m => by
        calc ∫ U, ‖H m U‖ ∂su2HaarMeasure
            ≤ ∫ _U, ((r : ℝ) + 1) * (((m : ℝ) + 1) ^ 2 * |(wilsonCoeff m β) ^ A₁|) ∂su2HaarMeasure :=
              integral_mono (hH_int m).norm (integrable_const _) fun U => by
                simp only [H, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
                have hb : ((m : ℝ) + 1) * |(wilsonCoeff m β) ^ A₁| * |su2CharOnGroup m U| ≤
                    ((m : ℝ) + 1) ^ 2 * |(wilsonCoeff m β) ^ A₁| :=
                  (mul_le_mul_of_nonneg_left (abs_su2CharOnGroup_le m U) (by positivity)).trans_eq (by ring)
                exact mul_le_mul (abs_su2CharOnGroup_le r U) hb (by positivity) (by positivity)
          _ = ((r : ℝ) + 1) * (((m : ℝ) + 1) ^ 2 * |(wilsonCoeff m β) ^ A₁|) := by simp) (hc₁.1.mul_left _)
    rw [show (∫ U, ∑' m, H m U ∂su2HaarMeasure) = ∫ U, su2CharOnGroup r U * su2ConvPow (linkWeight β) A₁ U ∂su2HaarMeasure from
      integral_congr_ae (Filter.Eventually.of_forall fun U => ((hc₁.2 U).mul_left _).tsum_eq)] at hhi2
    have heval : ∀ m : ℕ, (if m = r then ((r : ℝ) + 1) * (wilsonCoeff r β) ^ A₁ else 0) = ∫ U, H m U ∂su2HaarMeasure := fun m => by
      symm
      rw [show H m = fun U => (((m : ℝ) + 1) * (wilsonCoeff m β) ^ A₁) * (su2CharOnGroup r U * su2CharOnGroup m U) from
        funext fun U => by simp only [H]; ring, integral_const_mul, integral_su2CharOnGroup_mul]
      by_cases hmr : m = r
      · subst hmr; simp
      · simp [hmr, Ne.symm hmr]
    exact (hhi2.congr_fun heval).unique (hasSum_ite_eq r _)
  refine hhi.congr_fun fun n => ?_
  rw [show G n = fun U => (((n : ℝ) + 1) * (wilsonCoeff n β) ^ A₂) *
      ((su2CharOnGroup j U * su2CharOnGroup n U) * su2ConvPow (linkWeight β) A₁ U) from
      funext fun U => by simp only [G]; ring, integral_const_mul]
  congr 1; simp_rw [su2CharOnGroup_mul_clebschGordan j n, Finset.sum_mul]
  rw [integral_finsetSum (f := fun k U => su2CharOnGroup (j + n - 2 * k) U * su2ConvPow (linkWeight β) A₁ U) _
    fun k _ => ((continuous_su2CharOnGroup _).mul hf₁_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  exact Finset.sum_congr rfl fun k _ => (hint_char (j + n - 2 * k)).symm

lemma charRatio_le_one (n : ℕ) {β : ℝ} (hβ : 0 < β) : charRatio n β ≤ 1 := by
  rw [charRatio_eq_linkEigenvalue]; cases n with
  | zero => simp [linkEigenvalue_zero]
  | succ m => have h := linkEigenvalue_le_max_one_two (n := m + 1) (by omega) hβ; exact h.2.1.trans h.2.2.le

/-- **Exact Infinite-Plane Limit (`A₂ → ∞`) and Non-Perturbative All-`β` Confinement Area Law:**
for EVERY spin `j : ℕ`, EVERY interior area `A₁ ≥ 1`, and EVERY coupling `β > 0`,
`wilsonLoopS2 j A₁ A₂ β → (j + 1) * (charRatio j β) ^ A₁` as `A₂ → ∞`. -/
theorem tendsto_wilsonLoopS2_plane (j : ℕ) {A₁ : ℕ} (hA₁ : 1 ≤ A₁) {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun A₂ : ℕ => wilsonLoopS2 j A₁ A₂ β) Filter.atTop
      (nhds (((j : ℝ) + 1) * (charRatio j β) ^ A₁)) := by
  set c0 : ℝ := wilsonCoeff 0 β
  have hc0 : 0 < c0 := wilsonCoeff_pos 0 hβ
  set r : ℝ := max (charRatio 1 β) (charRatio 2 β)
  have hr_nn : 0 ≤ r := le_trans (charRatio_pos 1 hβ).le (le_max_left _ _)
  have hr_lt : r < 1 := by
    have hb := linkEigenvalue_le_max_one_two (n := 1) (le_refl 1) hβ
    simpa [r, charRatio_eq_linkEigenvalue] using hb.2.2
  have ha_le_r : ∀ n : ℕ, charRatio (n + 1) β ≤ r := fun n => by
    have hb := linkEigenvalue_le_max_one_two (n := n + 1) (by omega) hβ
    simpa [r, charRatio_eq_linkEigenvalue] using hb.2.1
  have hsum_sq : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * charRatio (n + 1) β) :=
    (summable_sq_weight_charRatio hβ).comp_injective Nat.succ_injective
  let tailDen : ℕ → ℝ := fun A₂ =>
    ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (charRatio (n + 1) β) ^ (A₁ + A₂)
  let tailNum : ℕ → ℝ := fun A₂ =>
    ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) * (charRatio (n + 1) β) ^ A₂ *
      (∑ k ∈ Finset.range (min j (n + 1) + 1), (((j + (n + 1) - 2 * k : ℕ) : ℝ) + 1) *
        (charRatio (j + (n + 1) - 2 * k) β) ^ A₁)
  have hden_eq : ∀ A₂ : ℕ, 1 ≤ A₂ → wilsonPartition 0 (A₁ + A₂) β / c0 ^ (A₁ + A₂) = 1 + tailDen A₂ := fun A₂ hA₂ => by
    have hZ' : HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * (charRatio n β) ^ (A₁ + A₂))
        (wilsonPartition 0 (A₁ + A₂) β / c0 ^ (A₁ + A₂)) :=
      ((hasSum_wilsonPartition 0 (by omega : 1 ≤ A₁ + A₂) β).div_const (c0 ^ (A₁ + A₂))).congr_fun fun n => by
        rw [show (2 - 2 * ((0 : ℕ) : ℤ)) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast, mul_div_assoc, ← div_pow, wilsonCoeff_div_zero]
    have hshift := (hasSum_nat_add_iff' 1).mpr hZ'
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, charRatio_zero, mul_one] at hshift
    linarith [hshift.tsum_eq]
  have hnum_eq : ∀ A₂ : ℕ, 1 ≤ A₂ →
      wilsonLoopS2Num j A₁ A₂ β / c0 ^ (A₁ + A₂) = ((j : ℝ) + 1) * (charRatio j β) ^ A₁ + tailNum A₂ := fun A₂ hA₂ => by
    have hN' : HasSum (fun n : ℕ => ((n : ℝ) + 1) * (charRatio n β) ^ A₂ *
        (∑ k ∈ Finset.range (min j n + 1), (((j + n - 2 * k : ℕ) : ℝ) + 1) * (charRatio (j + n - 2 * k) β) ^ A₁))
        (wilsonLoopS2Num j A₁ A₂ β / c0 ^ (A₁ + A₂)) :=
      ((hasSum_wilsonLoopS2Num_single j hA₁ hA₂ β).div_const (c0 ^ (A₁ + A₂))).congr_fun fun n => by
        rw [pow_add c0 A₁ A₂, show (((n : ℝ) + 1) * (wilsonCoeff n β) ^ A₂ *
            ∑ k ∈ Finset.range (min j n + 1), (((j + n - 2 * k : ℕ) : ℝ) + 1) * (wilsonCoeff (j + n - 2 * k) β) ^ A₁) /
            (c0 ^ A₁ * c0 ^ A₂) = ((n : ℝ) + 1) * ((wilsonCoeff n β) ^ A₂ / c0 ^ A₂) *
            ((∑ k ∈ Finset.range (min j n + 1), (((j + n - 2 * k : ℕ) : ℝ) + 1) * (wilsonCoeff (j + n - 2 * k) β) ^ A₁) / c0 ^ A₁) by ring,
          ← div_pow, wilsonCoeff_div_zero, Finset.sum_div]
        congr 1; exact Finset.sum_congr rfl fun k _ => by rw [mul_div_assoc, ← div_pow, wilsonCoeff_div_zero]
    have hshift := (hasSum_nat_add_iff' 1).mpr hN'
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, charRatio_zero, one_pow, mul_one,
      Nat.min_zero, Nat.add_zero, mul_zero, Nat.sub_zero, one_mul] at hshift
    linarith [hshift.tsum_eq]
  have htailDen_lim : Filter.Tendsto tailDen Filter.atTop (nhds 0) := by
    let D : ℝ := ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * charRatio (n + 1) β
    refine squeeze_zero (fun A₂ => tsum_nonneg fun n => mul_nonneg (sq_nonneg _) (pow_nonneg (charRatio_pos _ hβ).le _))
      (fun A₂ => ?_) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const D)
    have hterm : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (charRatio (n + 1) β) ^ (A₁ + A₂) ≤
        r ^ A₂ * ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * charRatio (n + 1) β) := fun n => by
      have ha_pos := charRatio_pos (n + 1) hβ
      have hpowA1 : (charRatio (n + 1) β) ^ A₁ ≤ charRatio (n + 1) β := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hA₁
        rw [pow_succ']; exact mul_le_of_le_one_right ha_pos.le (pow_le_one₀ ha_pos.le (charRatio_le_one _ hβ))
      rw [pow_add]
      calc (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * ((charRatio (n + 1) β) ^ A₁ * (charRatio (n + 1) β) ^ A₂)
          ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (charRatio (n + 1) β * r ^ A₂) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hpowA1 (pow_le_pow_left₀ ha_pos.le (ha_le_r n) A₂)
              (pow_nonneg ha_pos.le _) ha_pos.le) (sq_nonneg _)
        _ = r ^ A₂ * ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * charRatio (n + 1) β) := by ring
    exact ((Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (pow_nonneg (charRatio_pos _ hβ).le _))
      hterm (hsum_sq.mul_left _)).tsum_le_tsum hterm (hsum_sq.mul_left _)).trans_eq tsum_mul_left
  have htailNum_lim : Filter.Tendsto tailNum Filter.atTop (nhds 0) := by
    let C : ℝ := ((j : ℝ) + 1) * ((j : ℝ) + 2) * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * charRatio (n + 1) β
    have hdom_lim : Filter.Tendsto (fun A₂ : ℕ => r ^ (A₂ - 1) * C) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).comp
        (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun a ha => by omega⟩)).mul_const C
    refine squeeze_zero' (Filter.Eventually.of_forall fun A₂ => tsum_nonneg fun n =>
        mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (charRatio_pos _ hβ).le _))
          (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (pow_nonneg (charRatio_pos _ hβ).le _)))
      (Filter.eventually_atTop.mpr ⟨1, fun A₂ hA₂ => ?_⟩) hdom_lim
    have hterm : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) * (charRatio (n + 1) β) ^ A₂ *
        (∑ k ∈ Finset.range (min j (n + 1) + 1), (((j + (n + 1) - 2 * k : ℕ) : ℝ) + 1) *
          (charRatio (j + (n + 1) - 2 * k) β) ^ A₁) ≤
        (r ^ (A₂ - 1) * (((j : ℝ) + 1) * ((j : ℝ) + 2))) * ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * charRatio (n + 1) β) := fun n => by
      have ha_pos := charRatio_pos (n + 1) hβ
      have hpowA2 : (charRatio (n + 1) β) ^ A₂ ≤ r ^ (A₂ - 1) * charRatio (n + 1) β := by
        have hEq : A₂ = (A₂ - 1) + 1 := by omega
        conv_lhs => rw [hEq, pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha_pos.le (ha_le_r n) (A₂ - 1)) ha_pos.le
      have hfin : (∑ k ∈ Finset.range (min j (n + 1) + 1), (((j + (n + 1) - 2 * k : ℕ) : ℝ) + 1) *
          (charRatio (j + (n + 1) - 2 * k) β) ^ A₁) ≤ ((j : ℝ) + 1) * (((j : ℝ) + 2) * (((n + 1 : ℕ) : ℝ) + 1)) := by
        have hcard : ((Finset.range (min j (n + 1) + 1)).card : ℝ) ≤ (j : ℝ) + 1 := by
          rw [Finset.card_range]; exact_mod_cast Nat.succ_le_succ (Nat.min_le_left j (n + 1))
        calc ∑ k ∈ Finset.range (min j (n + 1) + 1), (((j + (n + 1) - 2 * k : ℕ) : ℝ) + 1) *
              (charRatio (j + (n + 1) - 2 * k) β) ^ A₁
            ≤ ∑ _k ∈ Finset.range (min j (n + 1) + 1), (((j : ℝ) + 2) * (((n + 1 : ℕ) : ℝ) + 1)) :=
              Finset.sum_le_sum fun k _ => by
                have hleR : ((j + (n + 1) - 2 * k : ℕ) : ℝ) ≤ (j : ℝ) + ((n + 1 : ℕ) : ℝ) := by
                  exact_mod_cast Nat.sub_le (j + (n + 1)) (2 * k)
                exact (mul_le_of_le_one_right (by positivity)
                  (pow_le_one₀ (charRatio_pos _ hβ).le (charRatio_le_one _ hβ))).trans
                  (by nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) n])
          _ = ((Finset.range (min j (n + 1) + 1)).card : ℝ) * (((j : ℝ) + 2) * (((n + 1 : ℕ) : ℝ) + 1)) := by simp
          _ ≤ ((j : ℝ) + 1) * (((j : ℝ) + 2) * (((n + 1 : ℕ) : ℝ) + 1)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      calc (((n + 1 : ℕ) : ℝ) + 1) * (charRatio (n + 1) β) ^ A₂ *
            (∑ k ∈ Finset.range (min j (n + 1) + 1), (((j + (n + 1) - 2 * k : ℕ) : ℝ) + 1) *
              (charRatio (j + (n + 1) - 2 * k) β) ^ A₁)
          ≤ (((n + 1 : ℕ) : ℝ) + 1) * (r ^ (A₂ - 1) * charRatio (n + 1) β) *
            (((j : ℝ) + 1) * (((j : ℝ) + 2) * (((n + 1 : ℕ) : ℝ) + 1))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpowA2 (by positivity)) hfin
                (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (pow_nonneg (charRatio_pos _ hβ).le _)) (by positivity)
        _ = (r ^ (A₂ - 1) * (((j : ℝ) + 1) * ((j : ℝ) + 2))) * ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * charRatio (n + 1) β) := by ring
    calc tailNum A₂
        ≤ ∑' n : ℕ, (r ^ (A₂ - 1) * (((j : ℝ) + 1) * ((j : ℝ) + 2))) * ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * charRatio (n + 1) β) :=
          (Summable.of_nonneg_of_le (fun _ => mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (charRatio_pos _ hβ).le _))
            (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (pow_nonneg (charRatio_pos _ hβ).le _)))
            hterm (hsum_sq.mul_left _)).tsum_le_tsum hterm (hsum_sq.mul_left _)
      _ = r ^ (A₂ - 1) * C := by rw [tsum_mul_left]; simp only [C]; ring
  have hev : (fun A₂ : ℕ => wilsonLoopS2 j A₁ A₂ β) =ᶠ[Filter.atTop]
      fun A₂ : ℕ => (((j : ℝ) + 1) * (charRatio j β) ^ A₁ + tailNum A₂) / (1 + tailDen A₂) :=
    Filter.eventually_atTop.mpr ⟨1, fun A₂ hA₂ => by
      dsimp only [wilsonLoopS2]; rw [← hnum_eq A₂ hA₂, ← hden_eq A₂ hA₂, div_div_div_cancel_right₀ (pow_pos hc0 _).ne']⟩
  have hquot : Filter.Tendsto (fun A₂ : ℕ => (((j : ℝ) + 1) * (charRatio j β) ^ A₁ + tailNum A₂) / (1 + tailDen A₂))
      Filter.atTop (nhds ((((j : ℝ) + 1) * (charRatio j β) ^ A₁ + 0) / (1 + 0))) :=
    (tendsto_const_nhds.add htailNum_lim).div (tendsto_const_nhds.add htailDen_lim) (by norm_num)
  simpa using hquot.congr' hev.symm

/-- Exact spin-`j/2` string tension `σ_j(β) = -log(I_{j+1}(β) / I_1(β))` in 2D `SU(2)` Yang–Mills. -/
def su2StringTension (j : ℕ) (β : ℝ) : ℝ := -Real.log (charRatio j β)

/-- Exact infinite-plane (`ℝ²`) spin-`j/2` Wilson loop expectation enclosing area `A₁`. -/
def wilsonLoopPlane (j A₁ : ℕ) (β : ℝ) : ℝ := ((j : ℝ) + 1) * (charRatio j β) ^ A₁

/-- Strictly positive string tension `σ_j(β) > 0` for EVERY nontrivial representation `j ≥ 1`
and EVERY coupling `β > 0` (all-`β` non-perturbative confinement in 2D `SU(2)` Yang–Mills). -/
theorem su2StringTension_pos {j : ℕ} (hj : 1 ≤ j) {β : ℝ} (hβ : 0 < β) :
    0 < su2StringTension j β := by
  have hb := linkEigenvalue_le_max_one_two hj hβ
  have hlt : charRatio j β < 1 := by rw [charRatio_eq_linkEigenvalue]; exact lt_of_le_of_lt hb.2.1 hb.2.2
  rw [su2StringTension, neg_pos]; exact Real.log_neg (charRatio_pos j hβ) hlt

/-- Exact exponential confinement area law `⟨χ_j⟩_{ℝ²}(A₁) = (j + 1) exp(-σ_j(β) A₁)` for all `β > 0`. -/
theorem wilsonLoopPlane_eq_area_law (j A₁ : ℕ) {β : ℝ} (hβ : 0 < β) :
    wilsonLoopPlane j A₁ β = ((j : ℝ) + 1) * Real.exp (-su2StringTension j β * (A₁ : ℝ)) := by
  rw [wilsonLoopPlane, su2StringTension, neg_neg, mul_comm (Real.log (charRatio j β)),
    Real.exp_nat_mul, Real.exp_log (charRatio_pos j hβ)]

/-! ### 3. Exact 2D Heat-Kernel Yang–Mills, Subdivision Invariance, and Witten's `ζ(2g - 2)` Theorem -/

/-- Quadratic Casimir eigenvalue `C₂(n/2) = (n/2)(n/2 + 1) = n(n + 2)/4` of spin-`n/2` `SU(2)`. -/
def su2Casimir (n : ℕ) : ℝ := ((n : ℝ) * ((n : ℝ) + 2)) / 4

lemma su2Casimir_nonneg (n : ℕ) : 0 ≤ su2Casimir n := by unfold su2Casimir; positivity

/-- 2D `SU(2)` heat-kernel plaquette weight `K_t(U) = ∑_{n=0}^∞ (n + 1) exp(-t C₂(n/2)) χ_n(U)`. -/
def heatKernel (t : ℝ) (U : CompactSU 2) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * su2CharOnGroup n U

lemma summable_sq_weight_heatKernel {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * Real.exp (-t * su2Casimir n)) := by
  rw [← summable_nat_add_iff 1]
  have hdom : Summable (fun n : ℕ => (64 / t ^ 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).mul_left (64 / t ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hdom
  set m : ℕ := n + 1
  have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_pos n
  set x : ℝ := t * su2Casimir m
  have hx : 0 < x := by simp only [x, su2Casimir]; positivity
  have hsum_exp := Real.sum_le_exp_of_nonneg hx.le 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum_exp
  have hexp_le : Real.exp (-x) ≤ 2 / x ^ 2 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity)]; linarith
  have hcas : ((m : ℝ) + 1) ^ 2 * (2 / x ^ 2) ≤ (64 / t ^ 2) * (1 / (m : ℝ) ^ 2) := by
    have hmul : ((m : ℝ) + 1) ^ 2 ≤ 2 * (m : ℝ) * ((m : ℝ) + 2) := by nlinarith
    have hden : 0 < t ^ 2 * ((m : ℝ) * ((m : ℝ) + 2)) ^ 2 := by positivity
    have hx_eq : 2 / x ^ 2 = 32 / (t ^ 2 * ((m : ℝ) * ((m : ℝ) + 2)) ^ 2) := by
      have hx2 : x ^ 2 = (t ^ 2 * ((m : ℝ) * ((m : ℝ) + 2)) ^ 2) / 16 := by simp only [x, su2Casimir]; ring
      rw [hx2, div_div_eq_mul_div]; norm_num
    rw [hx_eq, show ((m : ℝ) + 1) ^ 2 * (32 / (t ^ 2 * ((m : ℝ) * ((m : ℝ) + 2)) ^ 2)) =
        (32 * ((m : ℝ) + 1) ^ 2) / (t ^ 2 * ((m : ℝ) * ((m : ℝ) + 2)) ^ 2) by ring,
      show (64 / t ^ 2) * (1 / (m : ℝ) ^ 2) = 64 / (t ^ 2 * (m : ℝ) ^ 2) by ring,
      div_le_div_iff₀ hden (by positivity)]
    nlinarith [sq_pos_of_pos ht, sq_nonneg (m : ℝ), sq_nonneg ((m : ℝ) + 2)]
  exact (mul_le_mul_of_nonneg_left (by simpa [x, neg_mul] using hexp_le) (sq_nonneg _)).trans hcas

theorem hasSum_heatKernel {t : ℝ} (ht : 0 < t) (U : CompactSU 2) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * su2CharOnGroup n U) (heatKernel t U) := by
  refine (Summable.of_norm_bounded (summable_sq_weight_heatKernel ht) fun n => ?_).hasSum
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (abs_su2CharOnGroup_le n U) (by positivity)).trans_eq (by ring)

theorem continuous_heatKernel {t : ℝ} (ht : 0 < t) : Continuous (heatKernel t) :=
  continuous_tsum (fun n => continuous_const.mul (continuous_su2CharOnGroup n)) (summable_sq_weight_heatKernel ht) fun n U => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (abs_su2CharOnGroup_le n U) (by positivity)).trans_eq (by ring)

/-- **Exact Subdivision / Migdal–Witten RG Semigroup Law:**
`∫ V, K_{t₁}(U V⁻¹) K_{t₂}(V) dμ(V) = K_{t₁ + t₂}(U)` for all `t₁, t₂ > 0` and `U ∈ SU(2)`. -/
theorem su2Conv_heatKernel {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (U : CompactSU 2) :
    ∫ V, heatKernel t₁ (U * V⁻¹) * heatKernel t₂ V ∂su2HaarMeasure = heatKernel (t₁ + t₂) U := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * |Real.exp (-t₁ * su2Casimir n)|) :=
    (summable_sq_weight_heatKernel ht₁).congr fun n => by rw [abs_of_pos (Real.exp_pos _)]
  have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * |Real.exp (-t₂ * su2Casimir n)|) :=
    (summable_sq_weight_heatKernel ht₂).congr fun n => by rw [abs_of_pos (Real.exp_pos _)]
  have hconv := (su2Conv_hasSum_char (continuous_heatKernel ht₁) h1 h2 (hasSum_heatKernel ht₁) (hasSum_heatKernel ht₂)).2 U
  exact (hconv.congr_fun fun n => by
    rw [← Real.exp_add, show -t₁ * su2Casimir n + -t₂ * su2Casimir n = -(t₁ + t₂) * su2Casimir n by ring]).unique
    (hasSum_heatKernel (add_pos ht₁ ht₂) U)

/-- Iterated convolution of any finite list of positive-area heat-kernel plaquettes depends ONLY
on the total area `t₀ + ts.sum`. -/
theorem su2ConvList_heatKernel :
    ∀ {ts : List ℝ} {t₀ : ℝ}, 0 < t₀ → (∀ t ∈ ts, 0 < t) →
      ∀ U : CompactSU 2, su2ConvList (heatKernel t₀) (ts.map heatKernel) U = heatKernel (t₀ + ts.sum) U
  | [], _, _, _, _ => by simp [su2ConvList]
  | t₁ :: ts, t₀, ht₀, hts, U => by
    have ht₁ : 0 < t₁ := hts t₁ (List.mem_cons_self ..)
    have hconv : su2Conv (heatKernel t₀) (heatKernel t₁) = heatKernel (t₀ + t₁) := funext fun V => su2Conv_heatKernel ht₀ ht₁ V
    simp only [List.map_cons, su2ConvList_cons, hconv, List.sum_cons, ← add_assoc]
    exact su2ConvList_heatKernel (add_pos ht₀ ht₁) (fun t ht => hts t (List.mem_cons_of_mem _ ht)) U

/-- Exact 2D `SU(2)` heat-kernel Yang–Mills partition function on a closed orientable genus-`g` surface `Σ_g`. -/
def heatKernelPartition (g : ℕ) (A : ℝ) : ℝ := iterHandleIntegral g (heatKernel A)

/-- **Exact Heat-Kernel Migdal–Witten Partition Function on `Σ_g`:**
`Z_HK(g, A) = ∑_{n=0}^∞ (n + 1)^{2 - 2g} exp(-A n(n + 2) / 4)` for all `g : ℕ` and `A > 0`. -/
theorem hasSum_heatKernelPartition (g : ℕ) {A : ℝ} (hA : 0 < A) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * su2Casimir n))
      (heatKernelPartition g A) :=
  hasSum_iterHandleIntegral_char g (continuous_heatKernel hA)
    ((summable_sq_weight_heatKernel hA).congr fun n => by rw [abs_of_pos (Real.exp_pos _)]) (hasSum_heatKernel hA)

/-- **Exact Subdivision (Triangulation) Invariance on `Σ_g`:**
gluing any finite subdivision of `Σ_g` into plaquettes of positive areas `t₀, t₁, …, t_k` gives
`heatKernelPartition g (t₀ + ∑ t_i)`, depending solely on the total area `A`. -/
theorem heatKernelPartition_subdivision_invariant (g : ℕ) {t₀ : ℝ} {ts : List ℝ}
    (ht₀ : 0 < t₀) (hts : ∀ t ∈ ts, 0 < t) :
    iterHandleIntegral g (su2ConvList (heatKernel t₀) (ts.map heatKernel)) =
      heatKernelPartition g (t₀ + ts.sum) := by
  rw [show su2ConvList (heatKernel t₀) (ts.map heatKernel) = heatKernel (t₀ + ts.sum) from
    funext fun U => su2ConvList_heatKernel ht₀ hts U, heatKernelPartition]

/-- Zero-area heat-kernel partition function `ζ(2g - 2) = ∑_{n=0}^∞ (n + 1)^{-(2g - 2)}`
(proportional to Witten's moduli-space volume up to `(2π²)^{1 - g}`). -/
def wittenModuliVolume (g : ℕ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (2 * g - 2)

/-- **Zero-Area Heat-Kernel Partition Function Limit (`g ≥ 2`):**
for every genus `g ≥ 2`, `lim_{A → 0⁺} Z_HK(g, A) = ∑_{n=0}^∞ 1 / (n + 1)^{2g - 2} = ζ(2g - 2)`,
proportional to Witten's symplectic volume of the `SU(2)` moduli space. -/
theorem tendsto_heatKernelPartition_zero_area {g : ℕ} (hg : 2 ≤ g) :
    Filter.Tendsto (fun A : ℝ => heatKernelPartition g A)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenModuliVolume g)) := by
  have hsum_bound : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (2 * g - 2)) :=
    ((Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * g - 2)).comp_injective Nat.succ_injective).congr
      fun n => by simp [Nat.cast_add, Nat.cast_one]
  have hzpow : ∀ n : ℕ, ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) = 1 / ((n : ℝ) + 1) ^ (2 * g - 2) := fun n => by
    rw [show (2 - 2 * (g : ℤ)) = -((2 * g - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  let f : ℝ → ℕ → ℝ := fun A n => ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * su2Casimir n)
  have hlim : Filter.Tendsto (fun A : ℝ => ∑' n : ℕ, f A n) (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenModuliVolume g)) := by
    refine tendsto_tsum_of_dominated_convergence hsum_bound (fun n => ?_) ?_
    · have hcont : Continuous (fun A : ℝ => f A n) := by simp only [f]; fun_prop
      have h0 : f 0 n = 1 / ((n : ℝ) + 1) ^ (2 * g - 2) := by simp [f, hzpow n]
      rw [← h0]; exact hcont.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with A hA n
      simp only [f, hzpow n, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ (2 * g - 2)), abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) < A from hA, su2Casimir_nonneg n]))
  exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with A hA; exact (hasSum_heatKernelPartition g hA).tsum_eq)

private lemma tsum_one_div_succ_pow_eq (k : ℕ) (hk : 1 ≤ k) :
    (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ k) = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ k := by
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ k = 0 := by rw [Nat.cast_zero, zero_pow (by omega), div_zero]
  by_cases hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ k)
  · have hshift := (hasSum_nat_add_iff' 1).mpr hs.hasSum
    simp only [Finset.sum_range_one, h0, sub_zero, Nat.cast_add, Nat.cast_one] at hshift
    exact hshift.tsum_eq.trans hs.hasSum.tsum_eq.symm
  · have hs' : ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ k) := fun h =>
      hs ((summable_nat_add_iff 1).mp (h.congr fun n => by simp [Nat.cast_add, Nat.cast_one]))
    rw [tsum_eq_zero_of_not_summable hs', tsum_eq_zero_of_not_summable hs]

/-- Exact Witten moduli-space volume at genus `g = 2`: `ζ(2) = π² / 6`. -/
theorem wittenModuliVolume_two : wittenModuliVolume 2 = Real.pi ^ 2 / 6 := by
  rw [wittenModuliVolume, show 2 * 2 - 2 = 2 by norm_num, tsum_one_div_succ_pow_eq 2 (by omega), hasSum_zeta_two.tsum_eq]

/-- Exact Witten moduli-space volume at genus `g = 3`: `ζ(4) = π⁴ / 90`. -/
theorem wittenModuliVolume_three : wittenModuliVolume 3 = Real.pi ^ 4 / 90 := by
  rw [wittenModuliVolume, show 2 * 3 - 2 = 4 by norm_num, tsum_one_div_succ_pow_eq 4 (by omega), hasSum_zeta_four.tsum_eq]

theorem tendsto_heatKernelPartition_genus_two :
    Filter.Tendsto (fun A : ℝ => heatKernelPartition 2 A) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 6)) :=
  wittenModuliVolume_two ▸ tendsto_heatKernelPartition_zero_area (le_refl 2)

theorem tendsto_heatKernelPartition_genus_three :
    Filter.Tendsto (fun A : ℝ => heatKernelPartition 3 A) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 4 / 90)) :=
  wittenModuliVolume_three ▸ tendsto_heatKernelPartition_zero_area (by omega)

/-! ### 4. Master Summary Theorem -/

/-- Master summary of exact 2D `SU(2)` Yang–Mills theory on arbitrary genus-`g` surfaces `Σ_g`:
handle-gluing, Migdal–Witten Wilson partition function, exact all-`β` confinement area law on
`S²` and `ℝ²`, heat-kernel subdivision invariance, and Witten's zero-area moduli-space volume
`ζ(2g - 2)` with explicit genus-2 (`π²/6`) and genus-3 (`π⁴/90`) evaluations. -/
theorem yang_mills_2d_su2_migdal_witten_master :
    (∀ (g n : ℕ) (C : CompactSU 2),
      iterHandleIntegral g (fun W => su2CharOnGroup n (W * C)) = (1 / ((n : ℝ) + 1) ^ (2 * g)) * su2CharOnGroup n C) ∧
    (∀ (g P : ℕ) (β : ℝ), 1 ≤ P → 0 < β →
      HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * (wilsonCoeff n β) ^ P) (wilsonPartition g P β) ∧
      0 < wilsonPartition g P β) ∧
    (∀ (j A₁ : ℕ) (β : ℝ), 1 ≤ A₁ → 0 < β →
      Filter.Tendsto (fun A₂ : ℕ => wilsonLoopS2 j A₁ A₂ β) Filter.atTop (nhds (wilsonLoopPlane j A₁ β)) ∧
      wilsonLoopPlane j A₁ β = ((j : ℝ) + 1) * Real.exp (-su2StringTension j β * (A₁ : ℝ))) ∧
    (∀ (j : ℕ) (β : ℝ), 1 ≤ j → 0 < β → 0 < su2StringTension j β) ∧
    (∀ (t₁ t₂ : ℝ) (U : CompactSU 2), 0 < t₁ → 0 < t₂ →
      ∫ V, heatKernel t₁ (U * V⁻¹) * heatKernel t₂ V ∂su2HaarMeasure = heatKernel (t₁ + t₂) U) ∧
    (∀ (g : ℕ) (A : ℝ), 0 < A →
      HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * su2Casimir n)) (heatKernelPartition g A)) ∧
    (∀ (g : ℕ), 2 ≤ g →
      Filter.Tendsto (fun A : ℝ => heatKernelPartition g A) (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenModuliVolume g))) ∧
    (Filter.Tendsto (fun A : ℝ => heatKernelPartition 2 A) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 6)) ∧
      Filter.Tendsto (fun A : ℝ => heatKernelPartition 3 A) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 4 / 90))) :=
  ⟨iterHandleIntegral_su2CharOnGroup_mul,
    fun g _ β hP hβ => ⟨hasSum_wilsonPartition g hP β, wilsonPartition_pos g hP hβ⟩,
    fun j _ _ hA₁ hβ => ⟨tendsto_wilsonLoopS2_plane j hA₁ hβ, wilsonLoopPlane_eq_area_law j _ hβ⟩,
    fun _ _ hj hβ => su2StringTension_pos hj hβ,
    fun _ _ U ht₁ ht₂ => su2Conv_heatKernel ht₁ ht₂ U,
    fun g _ hA => hasSum_heatKernelPartition g hA,
    fun _ hg => tendsto_heatKernelPartition_zero_area hg,
    ⟨tendsto_heatKernelPartition_genus_two, tendsto_heatKernelPartition_genus_three⟩⟩

end
end EverythingIsALie.YangMills2D.SU2
