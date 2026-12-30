/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.Continuum.SUNWilsonHaarBase
import SymmetryPhysics.YangMills2D.Continuum.SUNLowGenusLimit

/-!
# Exact All-`N` (`N ≥ 2`), All-Genus (`g ≥ 0`) 2D `SU(N)` Wilson Haar-Integral Character Expansion and Continuum Limit

Combines `SUNWilsonHaarBase` and `SUNLowGenusLimit` to derive the normalized Migdal–Witten
character series directly from the genuine `P`-plaquette, genus-`g` `SU(N)` Wilson-action Haar
integral partition function and establish its exact continuum limit across all `N ≥ 2` and all
genera `g : ℕ`:

1. **Pointwise `P`-Plaquette Character Expansion (`hasSum_suNConvPow_linkWeight`):**
   for every `N ≥ 2`, `P ≥ N²`, `β > 0`, and `U ∈ CompactSU N`,
   `(w_β^{*P})(U) = ∑_λ d_λ (Z_plaq(N, β) c_λ(N, β))^P χ_λ(U)`.
2. **Exact Peter–Weyl Character Expansion of the `SU(N)` Haar Integral:**
   for every `N ≥ 2`, every genus `g : ℕ`, `P ≥ N²`, and `β > 0`, proves unconditional `HasSum`
   convergence and the exact identity
   `suNWilsonHaarPartitionNorm N hN g P β = suNWilsonPartitionNorm N hN g P β`.
3. **Genuine Haar-Integral Wilson-Lattice-to-Continuum Limit (All `N ≥ 2`, All `g ≥ 0`):**
   `Tendsto (fun P => suNWilsonHaarPartitionNorm N hN g P (N * P / A)) atTop (nhds (suNMigdalWittenZ N g A))`
   for every `N ≥ 2`, every genus `g : ℕ` (including `S²`, `T²`, `Σ_g`), and every `A > 0`.
4. **Sanity Checks and Master Theorem:**
   exact `N = 2` match with `SU2.wilsonPartition` (for all `g, P, β`), concrete `N = 2, 3`
   (`S²`, `T²`, `Σ₂`) non-vacuity benchmarks, and `yang_mills_2d_suN_wilson_haar_master`.
-/

namespace SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie

open scoped BigOperators Matrix Real ENNReal
open MeasureTheory Filter Topology
open SymmetryPhysics.Lie SymmetryPhysics.LatticeGauge.SUND4 SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.YangMills2D.CompactGroup SymmetryPhysics.YangMills2D.SU2

noncomputable section

/-! ### 1. Pointwise `P`-Plaquette Expansion & Exact Character Expansion of the Haar Integral -/

/-- **Pointwise Peter–Weyl Character Expansion of the `P`-Plaquette `SU(N)` Wilson Weight (`P ≥ N²`, `β > 0`):**
for every `N ≥ 2`, `P ≥ N²`, `β > 0`, and `U ∈ CompactSU N`,
`(w_β^{*P})(U) = ∑_λ d_λ (Z_plaq(N, β) c_λ(N, β))^P χ_λ(U)`. -/
theorem hasSum_suNConvPow_linkWeight {N P : ℕ} (hN : 2 ≤ N) (hP : N ^ 2 ≤ P) {β : ℝ} (hβ : 0 < β)
    (U : CompactSU N) :
    HasSum (fun lam : SUNDomPart N =>
        (suNWeylDimReal N lam.val : ℂ) *
          ((linkPartition N β * suNPlaqCharRatioReal N hN lam β : ℝ) : ℂ) ^ P *
          (suNYM2DSystem N hN).char lam U)
      (suNConvPow N (linkWeight N β) P U : ℂ) := by
  have hP1 : 1 ≤ P := le_trans (by nlinarith) hP
  have hsum_abs : Summable (fun lam : SUNDomPart N =>
      (suNWeylDimReal N lam.val) ^ 2 * |suNPlaqCharRatioReal N hN lam β| ^ P) := by
    refine (summable_suNWilsonPartitionNorm_all_genus (g := 0) hN hP hβ).abs.congr fun lam => ?_
    rw [show (2 - 2 * ((0 : ℕ) : ℤ)) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast,
      abs_mul, abs_of_pos (sq_pos_of_pos (suNWeylDimReal_pos lam.antitone)), abs_pow]
  have hc_sum : Summable fun lam : SUNDomPart N =>
      ‖∫ W : CompactSU N, (suNConvPow N (linkWeight N β) P W : ℂ) *
          star ((suNYM2DSystem N hN).char lam W) ∂(suNHaarMeasure N)‖ *
        ((suNYM2DSystem N hN).dim lam : ℝ) := by
    refine (hsum_abs.mul_left ((linkPartition N β) ^ P)).congr fun lam => ?_
    rw [integral_suNConvPow_linkWeight_star_char hN lam β hP1,
      suNYM2DSystem_dim_cast hN lam, norm_mul, norm_pow,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (suNWeylDimReal_pos lam.antitone).le,
      Real.norm_eq_abs, abs_mul, abs_of_pos (linkPartition_pos N β), mul_pow]
    ring
  have hp := suN_peterWeyl_hasSum_of_summable hN
    (f := fun W : CompactSU N => (suNConvPow N (linkWeight N β) P W : ℂ))
    (Complex.continuous_ofReal.comp (continuous_suNConvPow (continuous_linkWeight N β) P))
    (fun V X => congrArg Complex.ofReal (suNConvPow_conj (linkWeight_conj N β) P V X))
    hc_sum U
  exact hp.congr_fun fun lam => by rw [integral_suNConvPow_linkWeight_star_char hN lam β hP1]

/-- **Exact Peter–Weyl Character Expansion of `suNWilsonHaarPartition` (`N ≥ 2`, `g : ℕ`, `P ≥ N²`, `β > 0`):**
`suNWilsonHaarPartition N hN g P β = ∑_λ d_λ^{2 - 2g} (Z_plaq(N, β) c_λ(N, β))^P`. -/
theorem hasSum_suNWilsonHaarPartition {N : ℕ} (hN : 2 ≤ N) (g : ℕ) {P : ℕ} (hP : N ^ 2 ≤ P)
    {β : ℝ} (hβ : 0 < β) :
    HasSum (fun lam : SUNDomPart N =>
        (suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) *
          (linkPartition N β * suNPlaqCharRatioReal N hN lam β) ^ P)
      (suNWilsonHaarPartition N hN g P β) := by
  let S := suNYM2DSystem N hN
  let μg : Measure ((Fin g → CompactSU N) × (Fin g → CompactSU N)) :=
    (Measure.pi fun _ : Fin g => suNHaarMeasure N).prod (Measure.pi fun _ : Fin g => suNHaarMeasure N)
  let F : SUNDomPart N → CompactSU N → ℂ := fun lam U =>
    (suNWeylDimReal N lam.val : ℂ) *
      ((linkPartition N β * suNPlaqCharRatioReal N hN lam β : ℝ) : ℂ) ^ P * S.char lam U
  have hF_cont : ∀ lam : SUNDomPart N, Continuous (F lam) := fun lam =>
    continuous_const.mul (S.char_cont lam)
  have hG_int : ∀ lam : SUNDomPart N,
      Integrable (fun p : (Fin g → CompactSU N) × (Fin g → CompactSU N) => F lam (handleWordG g p.1 p.2)) μg :=
    fun lam => ((hF_cont lam).comp (continuous_handleWordG g)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdom : Summable (fun lam : SUNDomPart N =>
      (linkPartition N β) ^ P * ((suNWeylDimReal N lam.val) ^ 2 * |suNPlaqCharRatioReal N hN lam β| ^ P)) := by
    refine ((summable_suNWilsonPartitionNorm_all_genus (g := 0) hN hP hβ).abs.congr fun lam => ?_).mul_left _
    rw [show (2 - 2 * ((0 : ℕ) : ℤ)) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast,
      abs_mul, abs_of_pos (sq_pos_of_pos (suNWeylDimReal_pos lam.antitone)), abs_pow]
  have hhi := hasSum_integral_of_summable_integral_norm hG_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun lam => by
      have hd_pos : 0 < suNWeylDimReal N lam.val := suNWeylDimReal_pos lam.antitone
      have hZ_pos : 0 < linkPartition N β := linkPartition_pos N β
      calc ∫ p, ‖F lam (handleWordG g p.1 p.2)‖ ∂μg
          ≤ ∫ _p, (linkPartition N β) ^ P * ((suNWeylDimReal N lam.val) ^ 2 *
              |suNPlaqCharRatioReal N hN lam β| ^ P) ∂μg :=
            integral_mono (hG_int lam).norm (integrable_const _) fun p => by
              simp only [F, norm_mul, norm_pow, Complex.norm_real,
                Real.norm_of_nonneg hd_pos.le, Real.norm_eq_abs,
                abs_of_pos hZ_pos, mul_pow]
              have hch : ‖S.char lam (handleWordG g p.1 p.2)‖ ≤ suNWeylDimReal N lam.val := by
                rw [← suNYM2DSystem_dim_cast hN lam]; exact S.char_norm_le lam _
              exact (mul_le_mul_of_nonneg_left hch (by positivity)).trans_eq (by ring)
        _ = (linkPartition N β) ^ P * ((suNWeylDimReal N lam.val) ^ 2 *
              |suNPlaqCharRatioReal N hN lam β| ^ P) := by simp [μg]) hdom
  have hcont_pow : Continuous (fun W : CompactSU N => (suNConvPow N (linkWeight N β) P W : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_suNConvPow (continuous_linkWeight N β) P)
  rw [show (∫ p, ∑' lam : SUNDomPart N, F lam (handleWordG g p.1 p.2) ∂μg) =
      (suNWilsonHaarPartition N hN g P β : ℂ) from by
    rw [suNWilsonHaarPartition, suNIterHandleIntegral_coe_complex,
      iterHandleIntegralG_eq_pi_integral (suNHaarMeasure N) g hcont_pow]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p =>
      (hasSum_suNConvPow_linkWeight hN hP hβ _).tsum_eq)] at hhi
  have hC : HasSum (fun lam : SUNDomPart N =>
      (((suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) *
        (linkPartition N β * suNPlaqCharRatioReal N hN lam β) ^ P : ℝ) : ℂ))
      (suNWilsonHaarPartition N hN g P β : ℂ) := by
    refine hhi.congr_fun fun lam => ?_
    rw [← iterHandleIntegralG_eq_pi_integral (suNHaarMeasure N) g (hF_cont lam)]
    have hscale : iterHandleIntegralG (suNHaarMeasure N) g (F lam) =
        ((suNWeylDimReal N lam.val : ℂ) *
          ((linkPartition N β * suNPlaqCharRatioReal N hN lam β : ℝ) : ℂ) ^ P) *
          iterHandleIntegralG S.μ g (S.char lam) := by
      have := S.μ_prob
      rw [iterHandleIntegralG_eq_pi_integral (suNHaarMeasure N) g (hF_cont lam),
        iterHandleIntegralG_eq_pi_integral S.μ g (S.char_cont lam), ← integral_const_mul]
      rfl
    rw [hscale, S.iterHandleIntegralG_char g lam]
    have hd_eq : (S.dim lam : ℂ) = (suNWeylDimReal N lam.val : ℂ) := by
      rw [← Complex.ofReal_natCast, suNYM2DSystem_dim_cast hN lam]
    have hd_ne : (suNWeylDimReal N lam.val : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (suNWeylDimReal_pos lam.antitone).ne'
    rw [hd_eq, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_pow,
      zpow_sub₀ hd_ne, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
      show ((2 : ℕ) : ℤ) * (g : ℤ) = ((2 * g : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    field_simp [hd_ne]
  have hR := hC.map Complex.reCLM Complex.continuous_re
  rw [Complex.reCLM_apply, Complex.ofReal_re] at hR
  exact hR.congr_fun fun lam => (Complex.ofReal_re _).symm

/-- **Exact Peter–Weyl Character Expansion of `suNWilsonHaarPartitionNorm` (`N ≥ 2`, `g : ℕ`, `P ≥ N²`, `β > 0`):**
`suNWilsonHaarPartitionNorm N hN g P β = ∑_λ d_λ^{2 - 2g} c_λ(N, β)^P`. -/
theorem hasSum_suNWilsonHaarPartitionNorm {N : ℕ} (hN : 2 ≤ N) (g : ℕ) {P : ℕ} (hP : N ^ 2 ≤ P)
    {β : ℝ} (hβ : 0 < β) :
    HasSum (fun lam : SUNDomPart N =>
        (suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) *
          (suNPlaqCharRatioReal N hN lam β) ^ P)
      (suNWilsonHaarPartitionNorm N hN g P β) := by
  have hZ_ne : (linkPartition N β) ^ P ≠ 0 := (pow_pos (linkPartition_pos N β) P).ne'
  refine ((hasSum_suNWilsonHaarPartition hN g hP hβ).div_const ((linkPartition N β) ^ P)).congr_fun fun lam => ?_
  rw [mul_pow, mul_div_assoc]; field_simp [hZ_ne]

/-- **Exact Identity Between the Genuine `SU(N)` Haar-Integral Wilson Partition Function and the
Normalized Migdal–Witten Character Series (`N ≥ 2`, every genus `g : ℕ`, `P ≥ N²`, `β > 0`):**
`suNWilsonHaarPartitionNorm N hN g P β = suNWilsonPartitionNorm N hN g P β`. -/
theorem suNWilsonHaarPartitionNorm_eq_suNWilsonPartitionNorm {N : ℕ} (hN : 2 ≤ N) (g : ℕ)
    {P : ℕ} (hP : N ^ 2 ≤ P) {β : ℝ} (hβ : 0 < β) :
    suNWilsonHaarPartitionNorm N hN g P β = suNWilsonPartitionNorm N hN g P β :=
  (hasSum_suNWilsonHaarPartitionNorm hN g hP hβ).tsum_eq.symm

/-! ### 2. Genuine Haar-Integral Wilson-Lattice-to-Continuum Limit (All `N ≥ 2`, All `g ≥ 0`) -/

/-- **Genuine Haar-Integral Wilson-Lattice-to-Continuum Limit for All `N ≥ 2` and All Genera `g ≥ 0`:**
for every `N ≥ 2`, every genus `g : ℕ` (including `S²`, `T²`, `Σ_g`), and every continuum area `A > 0`,
`suNWilsonHaarPartitionNorm N hN g P (N * P / A) → suNMigdalWittenZ N g A` as `P → ∞`. -/
theorem tendsto_suNWilsonHaarPartitionNorm_all_genus {N : ℕ} (hN : 2 ≤ N) (g : ℕ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun P : ℕ => suNWilsonHaarPartitionNorm N hN g P ((N : ℝ) * (P : ℝ) / A))
      atTop (nhds (suNMigdalWittenZ N g A)) := by
  refine (tendsto_suNWilsonPartitionNorm_all_genus hN g hA).congr' ?_
  filter_upwards [eventually_ge_atTop (N ^ 2)] with P hP
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  have hβ : 0 < (N : ℝ) * (P : ℝ) / A := by positivity
  exact (suNWilsonHaarPartitionNorm_eq_suNWilsonPartitionNorm hN g hP hβ).symm

/-- Genuine Haar-integral Wilson continuum limit on the sphere `S²` (`g = 0`, all `N ≥ 2`, `A > 0`). -/
theorem tendsto_suNWilsonHaarPartitionNorm_sphere {N : ℕ} (hN : 2 ≤ N) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun P : ℕ => suNWilsonHaarPartitionNorm N hN 0 P ((N : ℝ) * (P : ℝ) / A))
      atTop (nhds (suNMigdalWittenZ N 0 A)) :=
  tendsto_suNWilsonHaarPartitionNorm_all_genus hN 0 hA

/-- Genuine Haar-integral Wilson continuum limit on the torus `T²` (`g = 1`, all `N ≥ 2`, `A > 0`). -/
theorem tendsto_suNWilsonHaarPartitionNorm_torus {N : ℕ} (hN : 2 ≤ N) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun P : ℕ => suNWilsonHaarPartitionNorm N hN 1 P ((N : ℝ) * (P : ℝ) / A))
      atTop (nhds (suNMigdalWittenZ N 1 A)) :=
  tendsto_suNWilsonHaarPartitionNorm_all_genus hN 1 hA

/-! ### 3. Concrete `N = 2` (`SU(2)`) Match, `N = 3` Benchmarks, and Master Theorem -/

lemma suNHaarMeasure_two_eq_su2HaarMeasure : suNHaarMeasure 2 = su2HaarMeasure :=
  su2HaarMeasure_unique (suNHaarMeasure 2)

lemma linkWeight_two_eq_su2 (β : ℝ) (U : CompactSU 2) :
    linkWeight 2 β U = LatticeGauge.SU2Temporal.linkWeight β U := by
  simp [linkWeight, LatticeGauge.SU2Temporal.linkWeight, suNReTr]

lemma linkPartition_two_eq_wilsonCoeff_zero (β : ℝ) :
    linkPartition 2 β = wilsonCoeff 0 β := by
  rw [linkPartition, suNHaarMeasure_two_eq_su2HaarMeasure, wilsonCoeff_zero,
    LatticeGauge.LatticeSU2CharacterExpansion.plaqCharCoeff]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [linkWeight_two_eq_su2, LatticeGauge.LatticeSU2CharacterExpansion.su2CharOnGroup_zero, mul_one]

lemma suNConv_two_eq_su2Conv (f₁ f₂ : CompactSU 2 → ℝ) :
    suNConv 2 f₁ f₂ = su2Conv f₁ f₂ := by
  funext U; simp [suNConv, su2Conv, suNHaarMeasure_two_eq_su2HaarMeasure]

lemma suNConvPow_two_eq_su2ConvPow (f : CompactSU 2 → ℝ) :
    ∀ P : ℕ, suNConvPow 2 f P = su2ConvPow f P
  | 0 => rfl
  | 1 => rfl
  | P + 2 => by simp only [suNConvPow, su2ConvPow, suNConv_two_eq_su2Conv, suNConvPow_two_eq_su2ConvPow f (P + 1)]

lemma suNIterHandleIntegral_two_eq_iterHandleIntegral :
    ∀ (g : ℕ) (f : CompactSU 2 → ℝ), suNIterHandleIntegral 2 g f = iterHandleIntegral g f
  | 0, _ => rfl
  | g + 1, f => by
    simp only [suNIterHandleIntegral, iterHandleIntegral, suNHaarMeasure_two_eq_su2HaarMeasure]
    exact integral_congr_ae (Filter.Eventually.of_forall fun A =>
      integral_congr_ae (Filter.Eventually.of_forall fun B =>
        suNIterHandleIntegral_two_eq_iterHandleIntegral g _))

/-- Exact `N = 2` match: the all-`N` Wilson Haar integral partition function recovers `SU2.wilsonPartition`
identically for all `g, P : ℕ` and `β : ℝ`. -/
theorem suNWilsonHaarPartition_two_eq_su2 (g P : ℕ) (β : ℝ) :
    suNWilsonHaarPartition 2 (by decide) g P β = wilsonPartition g P β := by
  rw [suNWilsonHaarPartition, wilsonPartition, suNIterHandleIntegral_two_eq_iterHandleIntegral,
    suNConvPow_two_eq_su2ConvPow, show linkWeight 2 β = LatticeGauge.SU2Temporal.linkWeight β from
      funext (linkWeight_two_eq_su2 β)]

/-- Exact `N = 2` match for the normalized Wilson Haar partition function. -/
theorem suNWilsonHaarPartitionNorm_two_eq_su2 (g P : ℕ) (β : ℝ) :
    suNWilsonHaarPartitionNorm 2 (by decide) g P β = wilsonPartition g P β / (wilsonCoeff 0 β) ^ P := by
  rw [suNWilsonHaarPartitionNorm, suNWilsonHaarPartition_two_eq_su2, linkPartition_two_eq_wilsonCoeff_zero]

/-- Concrete `N = 2` (`SU(2)`) and `N = 3` (`SU(3)`) non-vacuity benchmarks across `S²` (`g = 0`),
`T²` (`g = 1`), and `Σ₂` (`g = 2`). -/
theorem su2_su3_wilson_haar_benchmarks {A β : ℝ} (hA : 0 < A) (hβ : 0 < β) :
    (∀ g P : ℕ, suNWilsonHaarPartition 2 (by decide) g P β = wilsonPartition g P β) ∧
    (∀ g : ℕ, Tendsto (fun P : ℕ => suNWilsonHaarPartitionNorm 2 (by decide) g P (2 * (P : ℝ) / A))
      atTop (nhds (heatKernelPartition g A))) ∧
    (suNWilsonHaarPartitionNorm 3 (by decide) 0 9 β = suNWilsonPartitionNorm 3 (by decide) 0 9 β ∧
     0 < suNWilsonHaarPartitionNorm 3 (by decide) 0 9 β ∧
     Tendsto (fun P : ℕ => suNWilsonHaarPartitionNorm 3 (by decide) 0 P (3 * (P : ℝ) / A))
       atTop (nhds (suNMigdalWittenZ 3 0 A))) ∧
    (suNWilsonHaarPartitionNorm 3 (by decide) 1 9 β = suNWilsonPartitionNorm 3 (by decide) 1 9 β ∧
     0 < suNWilsonHaarPartitionNorm 3 (by decide) 1 9 β ∧
     Tendsto (fun P : ℕ => suNWilsonHaarPartitionNorm 3 (by decide) 1 P (3 * (P : ℝ) / A))
       atTop (nhds (suNMigdalWittenZ 3 1 A))) ∧
    (suNWilsonHaarPartitionNorm 3 (by decide) 2 9 β = suNWilsonPartitionNorm 3 (by decide) 2 9 β ∧
     0 < suNWilsonHaarPartitionNorm 3 (by decide) 2 9 β ∧
     Tendsto (fun P : ℕ => suNWilsonHaarPartitionNorm 3 (by decide) 2 P (3 * (P : ℝ) / A))
       atTop (nhds (suNMigdalWittenZ 3 2 A))) := by
  refine ⟨fun g P => suNWilsonHaarPartition_two_eq_su2 g P β, fun g => ?_,
    ⟨suNWilsonHaarPartitionNorm_eq_suNWilsonPartitionNorm (by decide) 0 (by decide) hβ,
     suNWilsonHaarPartitionNorm_pos (by decide) 0 (by decide) β,
     by simpa using tendsto_suNWilsonHaarPartitionNorm_all_genus (N := 3) (by decide) 0 hA⟩,
    ⟨suNWilsonHaarPartitionNorm_eq_suNWilsonPartitionNorm (by decide) 1 (by decide) hβ,
     suNWilsonHaarPartitionNorm_pos (by decide) 1 (by decide) β,
     by simpa using tendsto_suNWilsonHaarPartitionNorm_all_genus (N := 3) (by decide) 1 hA⟩,
    ⟨suNWilsonHaarPartitionNorm_eq_suNWilsonPartitionNorm (by decide) 2 (by decide) hβ,
     suNWilsonHaarPartitionNorm_pos (by decide) 2 (by decide) β,
     by simpa using tendsto_suNWilsonHaarPartitionNorm_all_genus (N := 3) (by decide) 2 hA⟩⟩
  have h2 := tendsto_suNWilsonHaarPartitionNorm_all_genus (N := 2) (by decide) g hA
  rw [suNMigdalWittenZ_two_eq_heatKernelPartition g hA] at h2
  simpa using h2

/-- **Master Theorem for All-`N` (`N ≥ 2`), All-Genus (`g ≥ 0`) 2D `SU(N)` Wilson Haar-Integral
Character-Series Derivation and Continuum Limit:**
bundles the `2g`-handle product Haar integral representation, explicit `S²` (`P = 2`) and `T²`
(`P = 1`) identities, unconditional positivity for `P ≥ 1`, exact Peter–Weyl character expansion
and equality `suNWilsonHaarPartitionNorm = suNWilsonPartitionNorm` for all `P ≥ N²`, `β > 0`, and
exact `P → ∞` convergence of the genuine Haar-integral Wilson partition function to
`suNMigdalWittenZ N g A` on `S²`, `T²`, and every higher-genus surface `Σ_g`. -/
theorem yang_mills_2d_suN_wilson_haar_master {N : ℕ} (hN : 2 ≤ N) :
    (∀ (g P : ℕ) (β : ℝ),
      suNWilsonHaarPartition N hN g P β =
        ∫ p : (Fin g → CompactSU N) × (Fin g → CompactSU N),
          suNConvPow N (linkWeight N β) P (handleWordG g p.1 p.2)
          ∂((Measure.pi fun _ : Fin g => suNHaarMeasure N).prod (Measure.pi fun _ : Fin g => suNHaarMeasure N))) ∧
    (∀ β : ℝ,
      suNWilsonHaarPartition N hN 0 2 β =
        ∫ U : CompactSU N, linkWeight N β U * linkWeight N β U⁻¹ ∂(suNHaarMeasure N) ∧
      suNWilsonHaarPartition N hN 1 1 β =
        ∫ A : CompactSU N,
          (∫ B : CompactSU N, linkWeight N β (A * B * A⁻¹ * B⁻¹) ∂(suNHaarMeasure N))
          ∂(suNHaarMeasure N)) ∧
    (∀ (g : ℕ) {P : ℕ}, 1 ≤ P → ∀ β : ℝ, 0 < suNWilsonHaarPartitionNorm N hN g P β) ∧
    (∀ (g : ℕ) {P : ℕ}, N ^ 2 ≤ P → ∀ {β : ℝ}, 0 < β →
      HasSum (fun lam : SUNDomPart N =>
          (suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) * (suNPlaqCharRatioReal N hN lam β) ^ P)
        (suNWilsonHaarPartitionNorm N hN g P β) ∧
      suNWilsonHaarPartitionNorm N hN g P β = suNWilsonPartitionNorm N hN g P β) ∧
    (∀ (g : ℕ) {A : ℝ}, 0 < A →
      Tendsto (fun P : ℕ => suNWilsonHaarPartitionNorm N hN g P ((N : ℝ) * (P : ℝ) / A))
        atTop (nhds (suNMigdalWittenZ N g A))) :=
  ⟨fun g P β => suNWilsonHaarPartition_eq_pi_integral hN g P β,
   fun β => ⟨suNWilsonHaarPartition_S2_two hN β, suNWilsonHaarPartition_T2_one hN β⟩,
   fun g {_} hP β => suNWilsonHaarPartitionNorm_pos hN g hP β,
   fun g {_} hP {_} hβ =>
     ⟨hasSum_suNWilsonHaarPartitionNorm hN g hP hβ,
      suNWilsonHaarPartitionNorm_eq_suNWilsonPartitionNorm hN g hP hβ⟩,
   fun g {_} hA => tendsto_suNWilsonHaarPartitionNorm_all_genus hN g hA⟩

end
end SymmetryPhysics.YangMills2D.SUN
