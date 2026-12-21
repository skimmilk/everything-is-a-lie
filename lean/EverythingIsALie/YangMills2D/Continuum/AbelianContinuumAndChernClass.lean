/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.U1ThetaVacuum
import EverythingIsALie.YangMills2D.Continuum.U1Wilson
import EverythingIsALie.YangMills2D.Continuum.CompactGroupHeatKernel
import EverythingIsALie.CompactLie.Classical.U2SO3HaarWeylIntegration

/-!
# 2D Continuum Abelian `U(1)` Yang–Mills, First Chern Class Sectors, and Topological Susceptibility

Formalizes continuum 2D Abelian `U(1)` Yang–Mills theory on arbitrary closed orientable surfaces
`Σ_g`, exact continuum `θ`-vacuum Wilson loops on `S²` and `ℝ²`, the first-Chern-class instanton
sector decomposition `c₁ ∈ ℤ`, and the exact topological susceptibility `χ_top(A) → 1 / (4π²)`:

1. `u1YM2DSystem : CompactYM2DSystem U1Group ℤ` on `U1Group := Circle` (`circleHaarMeasure`,
   `dim n = 1`, `casimir n = n² / 2`, `char n U = U^n`), exact genus independence
   `migdalWittenZ u1YM2DSystem g A = (u1ThetaZ A 0 : ℂ)`, semigroup and subdivision invariance on
   `Σ_g`, and all six Atiyah–Segal 2D TQFT circle-gluing laws.
2. Continuum `θ`-vacuum `S²` Wilson loop `u1ContWilsonS2`, Haar disk-gluing identification at
   `θ = 0`, charge-`0` normalization, `2π`-periodicity, CP symmetry, and infinite-plane limit
   `W_q(A₁, A₂; θ) → exp(-A₁ (q²/2 + q θ / (2π)))` for `θ ∈ (-π, π)`.
3. First-Chern-class BPS action `S_YM(c₁) = 2π² c₁² / A`, positive instanton weights
   `u1InstantonWeight A c₁ = √(2π / A) exp(-2π² c₁² / A)`, complex and cosine expansions of
   `u1ThetaZ A θ`, and the normalized Chern-number distribution `u1ChernProb A` summing to `1`.
4. Exact continuum topological susceptibility `u1TopSusceptibility A`, the exact spectral-instanton
   identity via termwise second differentiation of Poisson summation at `θ = 0`, strict bounds
   `0 < χ_top(A) < 1 / (4π²)`, and the exact thermodynamic limit `χ_top(A) → 1 / (4π²)`.
-/

namespace EverythingIsALie.YangMills2D.AbelianContinuum
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped Real BigOperators
open MeasureTheory Filter _root_.Topology EverythingIsALie.Lie
open EverythingIsALie.YangMills2D.U1ThetaVacuum EverythingIsALie.YangMills2D.U1Wilson
open EverythingIsALie.YangMills2D.CompactGroup

noncomputable section

/-! ### 1. Exact `CompactYM2DSystem` Instance for `U(1)` and All-Genus Invariance -/

/-- The compact Abelian gauge group `U(1)` realized as the unit circle in `ℂ`. -/
abbrev U1Group := Circle

private lemma continuous_u1Char (n : ℤ) : Continuous fun U : U1Group => (U : ℂ) ^ n :=
  (continuous_subtype_val.comp (continuous_zpow (G := Circle) n)).congr fun z => Circle.coe_zpow z n

/-- Exact `U(1)` Haar character integral `∫ U, U^k dμ(U) = δ_{k, 0}` on `U1Group`. -/
theorem integral_u1Haar_zpow (k : ℤ) :
    ∫ U : U1Group, (U : ℂ) ^ k ∂circleHaarMeasure = if k = 0 then (1 : ℂ) else 0 := by
  rw [integral_circleHaarMeasure (continuous_u1Char k),
    show (fun φ : ℝ => (Circle.exp φ : ℂ) ^ k) =
        fun φ : ℝ => Complex.exp (Complex.I * ((k - 0 : ℤ) : ℂ) * (φ : ℂ)) from
      funext fun φ => by rw [Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring]
  simpa using u1_character_orthogonality k 0

/-- Exact `CompactYM2DSystem` instance for continuum 2D Abelian `U(1)` Yang–Mills theory:
`dim n = 1`, quadratic Casimir `C₂(n) = n² / 2`, and unitary characters `χ_n(U) = U^n`. -/
def u1YM2DSystem : CompactYM2DSystem U1Group ℤ where
  μ := circleHaarMeasure
  μ_prob := inferInstance
  μ_left := inferInstance
  μ_right := inferInstance
  char n U := (U : ℂ) ^ n
  dim _ := 1
  casimir n := (n : ℝ) ^ 2 / 2
  dim_pos _ := le_rfl
  casimir_nonneg n := by positivity
  char_cont n := continuous_u1Char n
  char_conj n U V := by rw [show V * U * V⁻¹ = U by rw [mul_right_comm, mul_inv_cancel, one_mul]]
  char_one _ := by simp
  char_norm_le n U := by rw [norm_zpow, Circle.norm_coe, one_zpow]; simp
  char_inv n U := by rw [Circle.coe_inv_eq_conj, ← Complex.star_def, star_zpow₀]
  char_conj_avg n B C := by
    rw [show (fun A : U1Group => ((A * B * A⁻¹ * C : U1Group) : ℂ) ^ n) =
        fun _ : U1Group => (B : ℂ) ^ n * (C : ℂ) ^ n from funext fun A => by
      rw [show A * B * A⁻¹ * C = B * C by rw [mul_right_comm A B A⁻¹, mul_inv_cancel, one_mul],
        Circle.coe_mul, mul_zpow], integral_const, probReal_univ, one_smul]; simp
  char_conv l m U := by
    rw [show (fun V : U1Group => ((U * V⁻¹ : U1Group) : ℂ) ^ l * (V : ℂ) ^ m) =
        fun V : U1Group => (U : ℂ) ^ l * (V : ℂ) ^ (m - l) from funext fun V => by
      rw [Circle.coe_mul, Circle.coe_inv, mul_zpow, inv_zpow, ← zpow_neg, mul_assoc,
        ← zpow_add₀ (Circle.coe_ne_zero V), neg_add_eq_sub],
      integral_const_mul, integral_u1Haar_zpow (m - l)]
    by_cases hlm : l = m
    · subst hlm; simp
    · simp [hlm, sub_ne_zero.mpr (Ne.symm hlm)]
  heat_summable t ht := (summable_u1ThetaZ ht 0).congr fun n => by
    simp only [Nat.cast_one, one_pow, one_mul, zero_div, add_zero]; congr 1; ring

/-- Exact genus independence of 2D continuum `U(1)` Yang–Mills: for every genus `g : ℕ` and area
`A > 0`, `migdalWittenZ u1YM2DSystem g A = (u1ThetaZ A 0 : ℂ)`. -/
theorem migdalWittenZ_u1_eq_u1ThetaZ (g : ℕ) {A : ℝ} (hA : 0 < A) :
    migdalWittenZ u1YM2DSystem g A = (u1ThetaZ A 0 : ℂ) := by
  refine (hasSum_migdalWittenZ u1YM2DSystem g hA).unique
    ((Complex.ofRealCLM.hasSum (summable_u1ThetaZ hA 0).hasSum).congr_fun fun n => ?_)
  simp only [u1YM2DSystem, Nat.cast_one, one_zpow, one_mul, Complex.ofRealCLM_apply, zero_div, add_zero]
  congr 2; ring

/-- Exact genus-to-genus equality `Z_{Σ_{g₁}}(A) = Z_{Σ_{g₂}}(A)` for all `g₁, g₂ : ℕ`, `A > 0`. -/
theorem migdalWittenZ_u1_genus_independent (g₁ g₂ : ℕ) {A : ℝ} (hA : 0 < A) :
    migdalWittenZ u1YM2DSystem g₁ A = migdalWittenZ u1YM2DSystem g₂ A := by
  rw [migdalWittenZ_u1_eq_u1ThetaZ g₁ hA, migdalWittenZ_u1_eq_u1ThetaZ g₂ hA]

/-- Exact heat-kernel semigroup law for continuum 2D `U(1)` Yang–Mills. -/
theorem u1_heatKernel_semigroup {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (U : U1Group) :
    ∫ V : U1Group, heatKernelG u1YM2DSystem t₁ (U * V⁻¹) * heatKernelG u1YM2DSystem t₂ V
        ∂circleHaarMeasure = heatKernelG u1YM2DSystem (t₁ + t₂) U :=
  convG_heatKernelG u1YM2DSystem ht₁ ht₂ U

/-- Exact finite-subdivision invariance on any genus-`g` surface `Σ_g` for continuum 2D `U(1)`
Yang–Mills, evaluating directly to `(u1ThetaZ (t₀ + ts.sum) 0 : ℂ)`. -/
theorem u1_subdivision_invariant (g : ℕ) {t₀ : ℝ} {ts : List ℝ} (ht₀ : 0 < t₀)
    (hts : ∀ t ∈ ts, 0 < t) :
    iterHandleIntegralG circleHaarMeasure g
        (convListG circleHaarMeasure (heatKernelG u1YM2DSystem t₀)
          (ts.map (heatKernelG u1YM2DSystem))) = (u1ThetaZ (t₀ + ts.sum) 0 : ℂ) :=
  (migdalWittenZ_subdivision_invariant u1YM2DSystem g ht₀ hts).trans
    (migdalWittenZ_u1_eq_u1ThetaZ g (by linarith [List.sum_nonneg fun t ht => (hts t ht).le]))

/-- All six Atiyah–Segal 2D TQFT circle-gluing laws instantiated for continuum `U(1)` Yang–Mills. -/
theorem u1_atiyah_segal_tqft_gluing {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (U V : U1Group) :
    (∫ W : U1Group, cylAmp u1YM2DSystem A₁ U W * cylAmp u1YM2DSystem A₂ W V ∂circleHaarMeasure = cylAmp u1YM2DSystem (A₁ + A₂) U V) ∧
    (∫ W : U1Group, cylAmp u1YM2DSystem A₁ U W * diskAmp u1YM2DSystem A₂ W ∂circleHaarMeasure = diskAmp u1YM2DSystem (A₁ + A₂) U) ∧
    (∫ W : U1Group, diskAmp u1YM2DSystem A₁ W * diskAmp u1YM2DSystem A₂ W⁻¹ ∂circleHaarMeasure = (u1ThetaZ (A₁ + A₂) 0 : ℂ)) ∧
    (∫ W : U1Group, cylAmp u1YM2DSystem A₁ W W ∂circleHaarMeasure = (u1ThetaZ A₁ 0 : ℂ)) ∧
    (∫ W : U1Group, pantsAmp u1YM2DSystem A₁ U V⁻¹ W * diskAmp u1YM2DSystem A₂ W⁻¹ ∂circleHaarMeasure = cylAmp u1YM2DSystem (A₁ + A₂) U V) ∧
    (∫ W₁ : U1Group, (∫ W₂ : U1Group, (∫ W₃ : U1Group, pantsAmp u1YM2DSystem A₁ W₁ W₂ W₃ * pantsAmp u1YM2DSystem A₂ W₁⁻¹ W₂⁻¹ W₃⁻¹ ∂circleHaarMeasure) ∂circleHaarMeasure) ∂circleHaarMeasure = (u1ThetaZ (A₁ + A₂) 0 : ℂ)) :=
  ⟨cylAmp_glue_cylAmp u1YM2DSystem hA₁ hA₂ U V, cylAmp_glue_diskAmp u1YM2DSystem hA₁ hA₂ U,
    (diskAmp_glue_diskAmp u1YM2DSystem hA₁ hA₂).trans (migdalWittenZ_u1_eq_u1ThetaZ 0 (add_pos hA₁ hA₂)),
    (cylAmp_trace_torus u1YM2DSystem hA₁).trans (migdalWittenZ_u1_eq_u1ThetaZ 1 hA₁),
    pantsAmp_glue_diskAmp u1YM2DSystem hA₁ hA₂ U V,
    (pantsAmp_glue_pantsAmp_genus2 u1YM2DSystem hA₁ hA₂).trans (migdalWittenZ_u1_eq_u1ThetaZ 2 (add_pos hA₁ hA₂))⟩

/-! ### 2. Exact Continuum `θ`-Vacuum Wilson Loop on `S²` and Infinite-Plane Limit -/

/-- Exact continuum `S²` Wilson-loop numerator for charge `q`, areas `A₁, A₂`, and angle `θ`. -/
def u1ContWilsonS2Num (q : ℤ) (A₁ A₂ θ : ℝ) : ℝ :=
  ∑' n : ℤ,
    Real.exp (-(A₁ / 2) * (((n + q : ℤ) : ℝ) + θ / (2 * Real.pi)) ^ 2 -
      (A₂ / 2) * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2)

/-- Exact continuum `S²` Wilson-loop expectation `⟨W_q(A₁)⟩_{S², θ}`. -/
def u1ContWilsonS2 (q : ℤ) (A₁ A₂ θ : ℝ) : ℝ :=
  u1ContWilsonS2Num q A₁ A₂ θ / u1ThetaZ (A₁ + A₂) θ

lemma summable_u1ContWilsonS2Num (q : ℤ) {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 < A₂) (θ : ℝ) :
    Summable fun n : ℤ =>
      Real.exp (-(A₁ / 2) * (((n + q : ℤ) : ℝ) + θ / (2 * Real.pi)) ^ 2 -
        (A₂ / 2) * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun n => Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (((n + q : ℤ) : ℝ) + θ / (2 * Real.pi))]))
    (summable_u1ThetaZ hA₂ θ)

/-- Identification with `u1ThetaWilsonLoop` from `YangMills2DU1ThetaVacuum`. -/
theorem u1ContWilsonS2_eq_u1ThetaWilsonLoop (q : ℤ) (A₁ A₂ θ : ℝ) :
    u1ContWilsonS2 q A₁ A₂ θ = u1ThetaWilsonLoop q A₁ A₂ θ := by
  unfold u1ContWilsonS2 u1ContWilsonS2Num u1ThetaWilsonLoop
  congr 1; exact tsum_congr fun n => by rw [sub_eq_add_neg, Real.exp_add, Int.cast_add]; congr 2; ring

/-- At `θ = 0`, `u1ContWilsonS2Num` equals the exact Haar circle-gluing integral of the charge-`q`
character against the two continuum `U(1)` disk amplitudes on `S²`. -/
theorem u1ContWilsonS2Num_zero_eq_diskAmp_integral (q : ℤ) {A₁ A₂ : ℝ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    ∫ U : U1Group, (U : ℂ) ^ q * diskAmp u1YM2DSystem A₁ U * diskAmp u1YM2DSystem A₂ U⁻¹
        ∂circleHaarMeasure = (u1ContWilsonS2Num q A₁ A₂ 0 : ℂ) := by
  have ha : Summable fun m : ℤ =>
      ‖(Real.exp (-A₁ * (((m - q : ℤ) : ℝ) ^ 2 / 2)) : ℂ)‖ * (u1YM2DSystem.dim m : ℝ) :=
    (summable_u1ThetaZ hA₁ (-(q : ℝ) * (2 * Real.pi))).congr fun m => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      simp only [u1YM2DSystem, Nat.cast_one, mul_one, Int.cast_sub]; congr 1; field_simp [Real.pi_ne_zero]; ring
  have hb : Summable fun m : ℤ =>
      ‖(Real.exp (-A₂ * ((m : ℝ) ^ 2 / 2)) : ℂ)‖ * (u1YM2DSystem.dim m : ℝ) :=
    (summable_u1ThetaZ hA₂ 0).congr fun m => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      simp only [u1YM2DSystem, Nat.cast_one, mul_one, zero_div, add_zero]; congr 1; ring
  have hf : ∀ U : U1Group, HasSum
      (fun m : ℤ => (Real.exp (-A₁ * (((m - q : ℤ) : ℝ) ^ 2 / 2)) : ℂ) * u1YM2DSystem.char m U)
      ((U : ℂ) ^ q * diskAmp u1YM2DSystem A₁ U) := fun U =>
    ((Equiv.subRight q).hasSum_iff.mpr ((hasSum_heatKernelG u1YM2DSystem hA₁ U).mul_left ((U : ℂ) ^ q))).congr_fun fun m => by
      simp only [Function.comp_def, Equiv.subRight_apply, u1YM2DSystem, Nat.cast_one, one_mul]
      rw [mul_left_comm, ← zpow_add₀ (Circle.coe_ne_zero U), add_sub_cancel]
  have hg : ∀ U : U1Group, HasSum
      (fun m : ℤ => (Real.exp (-A₂ * ((m : ℝ) ^ 2 / 2)) : ℂ) * star (u1YM2DSystem.char m U))
      (diskAmp u1YM2DSystem A₂ U⁻¹) := fun U =>
    (hasSum_heatKernelG u1YM2DSystem hA₂ U⁻¹).congr_fun fun m => by
      simp only [u1YM2DSystem, Nat.cast_one, one_mul, Circle.coe_inv_eq_conj, ← Complex.star_def, star_zpow₀]
  have hneg := (Equiv.neg ℤ).hasSum_iff.mpr
    (Complex.ofRealCLM.hasSum (summable_u1ContWilsonS2Num q hA₁.le hA₂ 0).hasSum)
  refine (hasSum_integral_char_star_glue u1YM2DSystem ha hb hf hg).unique (hneg.congr_fun fun m => ?_)
  simp only [Function.comp_def, Equiv.neg_apply, Complex.ofRealCLM_apply, zero_div, add_zero]
  rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; push_cast; ring

/-- Exact charge-`0` normalization `W_0(A₁, A₂; θ) = 1` whenever `0 < A₁ + A₂`. -/
theorem u1ContWilsonS2_zero {A₁ A₂ : ℝ} (hA : 0 < A₁ + A₂) (θ : ℝ) :
    u1ContWilsonS2 0 A₁ A₂ θ = 1 := by
  unfold u1ContWilsonS2 u1ContWilsonS2Num
  rw [show (∑' n : ℤ, Real.exp (-(A₁ / 2) * (((n + 0 : ℤ) : ℝ) + θ / (2 * Real.pi)) ^ 2 -
        (A₂ / 2) * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2)) = u1ThetaZ (A₁ + A₂) θ from by
      unfold u1ThetaZ; exact tsum_congr fun n => by simp only [add_zero]; congr 1; ring,
    div_self (u1ThetaZ_pos hA θ).ne']

/-- Exact `2π`-periodicity of the continuum `S²` Wilson loop in `θ`. -/
theorem u1ContWilsonS2_periodic (q : ℤ) (A₁ A₂ θ : ℝ) :
    u1ContWilsonS2 q A₁ A₂ (θ + 2 * Real.pi) = u1ContWilsonS2 q A₁ A₂ θ := by
  unfold u1ContWilsonS2 u1ContWilsonS2Num; rw [u1ThetaZ_periodic]; congr 1
  conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  simp only [Equiv.coe_addRight]
  rw [show (((n + q : ℤ) : ℝ) + (θ + 2 * Real.pi) / (2 * Real.pi)) =
        (((n + 1 + q : ℤ) : ℝ) + θ / (2 * Real.pi)) by push_cast; field_simp [h2pi]; ring,
      show ((n : ℝ) + (θ + 2 * Real.pi) / (2 * Real.pi)) =
        (((n + 1 : ℤ) : ℝ) + θ / (2 * Real.pi)) by push_cast; field_simp [h2pi]; ring]

/-- Exact CP / charge-conjugation symmetry `W_{-q}(A₁, A₂; -θ) = W_q(A₁, A₂; θ)`. -/
theorem u1ContWilsonS2_cp (q : ℤ) (A₁ A₂ θ : ℝ) :
    u1ContWilsonS2 (-q) A₁ A₂ (-θ) = u1ContWilsonS2 q A₁ A₂ θ := by
  unfold u1ContWilsonS2 u1ContWilsonS2Num; rw [u1ThetaZ_neg]; congr 1
  conv_rhs => rw [← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun n => by simp only [Equiv.neg_apply]; congr 1; push_cast; ring

/-- Strict positivity of the continuum `S²` Wilson loop for `A₁ ≥ 0`, `A₂ > 0`. -/
theorem u1ContWilsonS2_pos (q : ℤ) {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 < A₂) (θ : ℝ) :
    0 < u1ContWilsonS2 q A₁ A₂ θ :=
  div_pos (lt_of_lt_of_le (Real.exp_pos _) <|
    (summable_u1ContWilsonS2Num q hA₁ hA₂ θ).le_tsum 0 fun _ _ => (Real.exp_pos _).le)
    (u1ThetaZ_pos (by linarith) θ)

/-- **Exact Infinite-Plane Limit (`ℝ²`) of the Continuum `S²` `θ`-Vacuum Wilson Loop:**
for every `θ ∈ (-π, π)`, `q : ℤ`, and `A₁ > 0`,
`u1ContWilsonS2 q A₁ A₂ θ → exp(-A₁ * (q² / 2 + q θ / (2π)))` as `A₂ → ∞`. -/
theorem tendsto_u1ContWilsonS2_plane (q : ℤ) {A₁ : ℝ} (hA₁ : 0 < A₁)
    {θ : ℝ} (hlo : -Real.pi < θ) (hhi : θ < Real.pi) :
    Tendsto (fun A₂ : ℝ => u1ContWilsonS2 q A₁ A₂ θ) atTop
      (nhds (Real.exp (-A₁ * ((q : ℝ) ^ 2 / 2 + (q : ℝ) * θ / (2 * Real.pi))))) := by
  rw [show (fun A₂ : ℝ => u1ContWilsonS2 q A₁ A₂ θ) = fun A₂ => u1ThetaWilsonLoop q A₁ A₂ θ from
        funext fun A₂ => u1ContWilsonS2_eq_u1ThetaWilsonLoop q A₁ A₂ θ,
      show -A₁ * ((q : ℝ) ^ 2 / 2 + (q : ℝ) * θ / (2 * Real.pi)) =
        -u1ThetaStringTension q θ * A₁ by unfold u1ThetaStringTension; ring]
  exact tendsto_u1ThetaWilsonLoop_area_law q hA₁ hlo hhi

/-! ### 3. First Chern Class / Instanton Sector Decomposition (`c₁ ∈ ℤ`) -/

/-- Constant-curvature BPS Yang–Mills action `S_YM(c₁) = (1/2) ∫ F² = 2π² c₁² / A` in sector `c₁ ∈ ℤ`. -/
def u1ChernAction (A : ℝ) (c₁ : ℤ) : ℝ := 2 * Real.pi ^ 2 * (c₁ : ℝ) ^ 2 / A

/-- Exact positive instanton weight `Z_{c₁}(A) = √(2π / A) exp(-2π² c₁² / A)` of sector `c₁ ∈ ℤ`. -/
def u1InstantonWeight (A : ℝ) (c₁ : ℤ) : ℝ :=
  Real.sqrt (2 * Real.pi / A) * Real.exp (-u1ChernAction A c₁)

theorem u1InstantonWeight_pos {A : ℝ} (hA : 0 < A) (c₁ : ℤ) : 0 < u1InstantonWeight A c₁ :=
  mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)

theorem u1InstantonWeight_neg (A : ℝ) (c₁ : ℤ) :
    u1InstantonWeight A (-c₁) = u1InstantonWeight A c₁ := by
  unfold u1InstantonWeight u1ChernAction; push_cast; ring_nf

lemma summable_int_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2) :=
  (summable_u1ThetaZ (by linarith : 0 < 2 * c) 0).congr fun _ => by
    simp only [zero_div, add_zero]; congr 1; ring

lemma summable_int_sq_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => (n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((summable_int_exp_neg_sq (by linarith : 0 < c / 2)).mul_left (2 / c))
  have hexp : (c / 2) * (n : ℝ) ^ 2 ≤ Real.exp ((c / 2) * (n : ℝ) ^ 2) := by
    linarith [Real.add_one_le_exp ((c / 2) * (n : ℝ) ^ 2)]
  have hmul : (n : ℝ) ^ 2 ≤ (2 / c) * Real.exp ((c / 2) * (n : ℝ) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 2 / c)
    rwa [show (2 / c) * ((c / 2) * (n : ℝ) ^ 2) = (n : ℝ) ^ 2 by field_simp [hc.ne']] at h1
  calc (n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ) ^ 2)
      ≤ ((2 / c) * Real.exp ((c / 2) * (n : ℝ) ^ 2)) * Real.exp (-c * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    _ = (2 / c) * Real.exp (-(c / 2) * (n : ℝ) ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma summable_int_abs_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => |(n : ℝ)| * Real.exp (-c * (n : ℝ) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => by
      have hle : |(n : ℝ)| ≤ 1 + (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ), sq_nonneg (|(n : ℝ)| - 1)]
      linarith [mul_le_mul_of_nonneg_right hle (Real.exp_pos (-c * (n : ℝ) ^ 2)).le])
    ((summable_int_exp_neg_sq hc).add (summable_int_sq_mul_exp_neg_sq hc))

lemma summable_u1InstantonWeight {A : ℝ} (hA : 0 < A) : Summable (u1InstantonWeight A) :=
  ((summable_int_exp_neg_sq (by positivity : 0 < 2 * Real.pi ^ 2 / A)).mul_left
    (Real.sqrt (2 * Real.pi / A))).congr fun _ => by unfold u1InstantonWeight u1ChernAction; congr 2; ring

lemma summable_sq_mul_u1InstantonWeight {A : ℝ} (hA : 0 < A) :
    Summable fun m : ℤ => (m : ℝ) ^ 2 * u1InstantonWeight A m :=
  ((summable_int_sq_mul_exp_neg_sq (by positivity : 0 < 2 * Real.pi ^ 2 / A)).mul_left
    (Real.sqrt (2 * Real.pi / A))).congr fun _ => by
    unfold u1InstantonWeight u1ChernAction; rw [mul_left_comm]; congr 3; ring

lemma summable_abs_mul_u1InstantonWeight {A : ℝ} (hA : 0 < A) :
    Summable fun m : ℤ => |(m : ℝ)| * u1InstantonWeight A m :=
  ((summable_int_abs_mul_exp_neg_sq (by positivity : 0 < 2 * Real.pi ^ 2 / A)).mul_left
    (Real.sqrt (2 * Real.pi / A))).congr fun _ => by
    unfold u1InstantonWeight u1ChernAction; rw [mul_left_comm]; congr 3; ring

/-- **Exact First-Chern-Number Instanton Expansion of `Z_θ(A)`:**
`Z_θ(A) = ∑_{c₁ ∈ ℤ} Z_{c₁}(A) e^{i c₁ θ}` for every `A > 0` and `θ : ℝ`. -/
theorem hasSum_u1ThetaZ_instanton {A : ℝ} (hA : 0 < A) (θ : ℝ) :
    HasSum
      (fun c₁ : ℤ => (u1InstantonWeight A c₁ : ℂ) * Complex.exp (Complex.I * (c₁ : ℂ) * (θ : ℂ)))
      (u1ThetaZ A θ : ℂ) := by
  have hsum : Summable fun c₁ : ℤ =>
      (u1InstantonWeight A c₁ : ℂ) * Complex.exp (Complex.I * (c₁ : ℂ) * (θ : ℂ)) :=
    Summable.of_norm_bounded (summable_u1InstantonWeight hA) fun c₁ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (u1InstantonWeight_pos hA c₁).le,
        show Complex.I * (c₁ : ℂ) * (θ : ℂ) = (((c₁ : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hEq : (u1ThetaZ A θ : ℂ) =
      ∑' c₁ : ℤ, (u1InstantonWeight A c₁ : ℂ) * Complex.exp (Complex.I * (c₁ : ℂ) * (θ : ℂ)) := by
    rw [u1ThetaZ_instanton_expansion hA θ, ← tsum_mul_left]
    refine tsum_congr fun c₁ => ?_
    unfold u1InstantonWeight u1ChernAction
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc (Real.sqrt (2 * Real.pi / A) : ℂ),
      ← Complex.exp_add]
    congr 2; push_cast; ring
  exact hEq ▸ hsum.hasSum

/-- Real-valued cosine instanton expansion `Z_θ(A) = ∑_{c₁ ∈ ℤ} Z_{c₁}(A) cos(c₁ θ)`. -/
theorem hasSum_u1ThetaZ_instanton_cos {A : ℝ} (hA : 0 < A) (θ : ℝ) :
    HasSum (fun c₁ : ℤ => u1InstantonWeight A c₁ * Real.cos ((c₁ : ℝ) * θ)) (u1ThetaZ A θ) := by
  have hre := Complex.reCLM.hasSum (hasSum_u1ThetaZ_instanton hA θ)
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  exact hre.congr_fun fun c₁ => by
    rw [Complex.re_ofReal_mul,
      show Complex.I * (c₁ : ℂ) * (θ : ℂ) = (((c₁ : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]

/-- Exact instanton sum rule `∑_{c₁ ∈ ℤ} Z_{c₁}(A) = Z₀(A)` at `θ = 0`. -/
theorem hasSum_u1InstantonWeight {A : ℝ} (hA : 0 < A) : HasSum (u1InstantonWeight A) (u1ThetaZ A 0) := by
  simpa using hasSum_u1ThetaZ_instanton_cos hA 0

/-- Normalized first-Chern-number probability distribution `p_{c₁}(A) = Z_{c₁}(A) / Z₀(A)`. -/
def u1ChernProb (A : ℝ) (c₁ : ℤ) : ℝ := u1InstantonWeight A c₁ / u1ThetaZ A 0

theorem u1ChernProb_pos {A : ℝ} (hA : 0 < A) (c₁ : ℤ) : 0 < u1ChernProb A c₁ :=
  div_pos (u1InstantonWeight_pos hA c₁) (u1ThetaZ_pos hA 0)

/-- The first-Chern-number weights form an exact normalized probability distribution on `ℤ`. -/
theorem hasSum_u1ChernProb {A : ℝ} (hA : 0 < A) : HasSum (u1ChernProb A) 1 := by
  have hdiv := (hasSum_u1InstantonWeight hA).div_const (u1ThetaZ A 0)
  rwa [div_self (u1ThetaZ_pos hA 0).ne'] at hdiv

/-! ### 4. Exact Continuum Topological Susceptibility `χ_top(A)` and Limit `1 / (4π²)` -/

/-- Exact continuum 2D `U(1)` topological susceptibility (instanton variance per unit area at
`θ = 0`): `χ_top(A) = (1 / A) (∑_{m ∈ ℤ} m² Z_m(A)) / Z₀(A)`. -/
def u1TopSusceptibility (A : ℝ) : ℝ :=
  (1 / A) * ((∑' m : ℤ, (m : ℝ) ^ 2 * u1InstantonWeight A m) / u1ThetaZ A 0)

private lemma hasDerivAt_u1ThetaZ_instanton_second {A : ℝ} (hA : 0 < A) :
    HasDerivAt (deriv (u1ThetaZ A)) (-(∑' m : ℤ, (m : ℝ) ^ 2 * u1InstantonWeight A m)) 0 := by
  let g : ℤ → ℝ → ℝ := fun m θ => u1InstantonWeight A m * Real.cos ((m : ℝ) * θ)
  let g' : ℤ → ℝ → ℝ := fun m θ => -(m : ℝ) * u1InstantonWeight A m * Real.sin ((m : ℝ) * θ)
  let g'' : ℤ → ℝ → ℝ := fun m θ => -(m : ℝ) ^ 2 * u1InstantonWeight A m * Real.cos ((m : ℝ) * θ)
  have hEq : u1ThetaZ A = fun θ => ∑' m : ℤ, g m θ :=
    funext fun θ => (hasSum_u1ThetaZ_instanton_cos hA θ).tsum_eq.symm
  have hd1 : ∀ θ : ℝ, HasDerivAt (u1ThetaZ A) (∑' m : ℤ, g' m θ) θ := fun θ => by
    rw [hEq]
    refine hasDerivAt_tsum (u := fun m : ℤ => |(m : ℝ)| * u1InstantonWeight A m) (g := g) (g' := g')
      (summable_abs_mul_u1InstantonWeight hA) (fun m y => ?_) (fun m y => ?_) (y₀ := (0 : ℝ))
      (by simpa [g] using summable_u1InstantonWeight hA) θ
    · have h := (by simpa using (hasDerivAt_id y).const_mul (m : ℝ) :
        HasDerivAt (fun x : ℝ => (m : ℝ) * x) (m : ℝ) y).cos.const_mul (u1InstantonWeight A m)
      exact h.congr_deriv (by dsimp only [g']; ring)
    · dsimp only [g']; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (u1InstantonWeight_pos hA m)]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (u1InstantonWeight_pos hA m).le) (Real.abs_sin_le_one _)
  have hd2 : HasDerivAt (fun θ => ∑' m : ℤ, g' m θ) (∑' m : ℤ, g'' m 0) 0 := by
    refine hasDerivAt_tsum (u := fun m : ℤ => (m : ℝ) ^ 2 * u1InstantonWeight A m) (g := g') (g' := g'')
      (summable_sq_mul_u1InstantonWeight hA) (fun m y => ?_) (fun m y => ?_) (y₀ := (0 : ℝ)) (by simp [g']) 0
    · have h := (by simpa using (hasDerivAt_id y).const_mul (m : ℝ) :
        HasDerivAt (fun x : ℝ => (m : ℝ) * x) (m : ℝ) y).sin.const_mul (-(m : ℝ) * u1InstantonWeight A m)
      exact h.congr_deriv (by dsimp only [g'']; ring)
    · dsimp only [g'']; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (u1InstantonWeight_pos hA m)]
      exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (u1InstantonWeight_pos hA m).le) (Real.abs_cos_le_one _)
  rw [show deriv (u1ThetaZ A) = fun θ => ∑' m : ℤ, g' m θ from funext fun θ => (hd1 θ).deriv]
  exact (by simp only [g'', mul_zero, Real.cos_zero, mul_one, neg_mul, tsum_neg] :
    (∑' m : ℤ, g'' m 0) = -(∑' m : ℤ, (m : ℝ) ^ 2 * u1InstantonWeight A m)) ▸ hd2

private lemma hasDerivAt_u1ThetaZ_spectral_second {A : ℝ} (hA : 0 < A) :
    HasDerivAt (deriv (u1ThetaZ A))
      ((A ^ 2 / (4 * Real.pi ^ 2)) * (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-(A / 2) * (n : ℝ) ^ 2)) -
        (A / (4 * Real.pi ^ 2)) * u1ThetaZ A 0) 0 := by
  let f : ℤ → ℝ → ℝ := fun n θ => Real.exp (-(A / 2) * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2)
  let f' : ℤ → ℝ → ℝ := fun n θ => -(A / (2 * Real.pi)) * ((n : ℝ) + θ / (2 * Real.pi)) * f n θ
  let f'' : ℤ → ℝ → ℝ := fun n θ =>
    ((A / (2 * Real.pi)) ^ 2 * ((n : ℝ) + θ / (2 * Real.pi)) ^ 2 - A / (4 * Real.pi ^ 2)) * f n θ
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  have habs_half : ∀ {θ : ℝ}, θ ∈ Set.Ioo (-Real.pi) Real.pi → |θ / (2 * Real.pi)| ≤ 1 / 2 := fun hθ => by
    rw [abs_div, abs_of_pos h2pi, div_le_iff₀ h2pi, abs_le]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hf_le : ∀ n : ℤ, ∀ {θ : ℝ}, θ ∈ Set.Ioo (-Real.pi) Real.pi →
      f n θ ≤ Real.exp (A / 8) * Real.exp (-(A / 4) * (n : ℝ) ^ 2) := fun n {θ} hθ => by
    have hsq : (θ / (2 * Real.pi)) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; nlinarith [habs_half hθ, abs_nonneg (θ / (2 * Real.pi))]
    dsimp only [f]; rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ((n : ℝ) + 2 * (θ / (2 * Real.pi)))])
  have hderiv_f : ∀ (n : ℤ) (y : ℝ), HasDerivAt (f n) (f' n y) y := fun n y => by
    have hlin : HasDerivAt (fun x : ℝ => (n : ℝ) + x / (2 * Real.pi)) (1 / (2 * Real.pi)) y := by
      simpa using ((hasDerivAt_id y).div_const (2 * Real.pi)).const_add (n : ℝ)
    have hsq : HasDerivAt (fun x : ℝ => ((n : ℝ) + x / (2 * Real.pi)) ^ 2)
        (2 * ((n : ℝ) + y / (2 * Real.pi)) * (1 / (2 * Real.pi))) y := by simpa using hlin.fun_pow 2
    exact (show f n y * (-(A / 2) * (2 * ((n : ℝ) + y / (2 * Real.pi)) * (1 / (2 * Real.pi)))) =
      f' n y by dsimp only [f, f']; ring) ▸ (hsq.const_mul (-(A / 2))).exp
  let u₁ : ℤ → ℝ := fun n =>
    (A / (2 * Real.pi)) * Real.exp (A / 8) * ((|(n : ℝ)| + 1) * Real.exp (-(A / 4) * (n : ℝ) ^ 2))
  have hu₁ : Summable u₁ :=
    (((summable_int_abs_mul_exp_neg_sq (by positivity : 0 < A / 4)).add
      (summable_int_exp_neg_sq (by positivity : 0 < A / 4))).congr fun _ => by ring).mul_left _
  have hbound₁ : ∀ n : ℤ, ∀ y ∈ Set.Ioo (-Real.pi) Real.pi, ‖f' n y‖ ≤ u₁ n := fun n y hy => by
    dsimp only [f', u₁]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < A / (2 * Real.pi)), abs_of_pos (Real.exp_pos _)]
    have habs_u : |(n : ℝ) + y / (2 * Real.pi)| ≤ |(n : ℝ)| + 1 := by
      linarith [abs_add_le (n : ℝ) (y / (2 * Real.pi)), habs_half hy]
    linarith [mul_le_mul_of_nonneg_left
      (mul_le_mul habs_u (hf_le n hy) (Real.exp_pos _).le (by positivity))
      (by positivity : (0 : ℝ) ≤ A / (2 * Real.pi))]
  have hd1 : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, HasDerivAt (u1ThetaZ A) (∑' n : ℤ, f' n θ) θ :=
    fun θ hθ => hasDerivAt_tsum_of_isPreconnected (u := u₁) (g := f) (g' := f') hu₁
      isOpen_Ioo isPreconnected_Ioo (fun n y _ => hderiv_f n y) hbound₁ h0_mem (summable_u1ThetaZ hA 0) hθ
  let C₂ : ℝ := 3 * (A / (2 * Real.pi)) ^ 2 + A / (4 * Real.pi ^ 2)
  let u₂ : ℤ → ℝ := fun n =>
    C₂ * Real.exp (A / 8) * (((n : ℝ) ^ 2 + 1) * Real.exp (-(A / 4) * (n : ℝ) ^ 2))
  have hu₂ : Summable u₂ :=
    (((summable_int_sq_mul_exp_neg_sq (by positivity : 0 < A / 4)).add
      (summable_int_exp_neg_sq (by positivity : 0 < A / 4))).congr fun _ => by ring).mul_left _
  have hd2_sum : HasDerivAt (fun θ => ∑' n : ℤ, f' n θ) (∑' n : ℤ, f'' n 0) 0 := by
    refine hasDerivAt_tsum_of_isPreconnected (u := u₂) (g := f') (g' := f'') hu₂
      isOpen_Ioo isPreconnected_Ioo (fun n y _ => ?_) (fun n y hy => ?_) h0_mem
      (Summable.of_norm_bounded hu₁ fun n => hbound₁ n 0 h0_mem) h0_mem
    · have hleft : HasDerivAt (fun x : ℝ => -(A / (2 * Real.pi)) * ((n : ℝ) + x / (2 * Real.pi)))
          (-(A / (2 * Real.pi)) * (1 / (2 * Real.pi))) y :=
        (by simpa using ((hasDerivAt_id y).div_const (2 * Real.pi)).const_add (n : ℝ) :
          HasDerivAt (fun x : ℝ => (n : ℝ) + x / (2 * Real.pi)) (1 / (2 * Real.pi)) y).const_mul _
      exact (hleft.mul (hderiv_f n y)).congr_deriv (by dsimp only [f', f'']; ring)
    · dsimp only [f'', u₂]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have husq : ((n : ℝ) + y / (2 * Real.pi)) ^ 2 ≤ 2 * (n : ℝ) ^ 2 + 1 := by
        have hsq : (y / (2 * Real.pi)) ^ 2 ≤ 1 / 4 := by
          rw [← sq_abs]; nlinarith [habs_half hy, abs_nonneg (y / (2 * Real.pi))]
        nlinarith [sq_nonneg ((n : ℝ) - y / (2 * Real.pi))]
      have htri : |(A / (2 * Real.pi)) ^ 2 * ((n : ℝ) + y / (2 * Real.pi)) ^ 2 - A / (4 * Real.pi ^ 2)| ≤
          (A / (2 * Real.pi)) ^ 2 * ((n : ℝ) + y / (2 * Real.pi)) ^ 2 + A / (4 * Real.pi ^ 2) :=
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)])
      have hcoeff : |(A / (2 * Real.pi)) ^ 2 * ((n : ℝ) + y / (2 * Real.pi)) ^ 2 - A / (4 * Real.pi ^ 2)| ≤
          C₂ * ((n : ℝ) ^ 2 + 1) := by
        dsimp only [C₂]
        have h1 := mul_le_mul_of_nonneg_left husq (by positivity : (0 : ℝ) ≤ (A / (2 * Real.pi)) ^ 2)
        have h2 : 0 ≤ ((A / (2 * Real.pi)) ^ 2 + A / (4 * Real.pi ^ 2)) * (n : ℝ) ^ 2 := by positivity
        nlinarith [sq_nonneg (A / (2 * Real.pi))]
      linarith [mul_le_mul hcoeff (hf_le n hy) (Real.exp_pos _).le (by positivity)]
  have hd2_eq : HasDerivAt (deriv (u1ThetaZ A)) (∑' n : ℤ, f'' n 0) 0 :=
    hd2_sum.congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds h0_mem.1 h0_mem.2] with y hy; exact (hd1 y hy).deriv
  have hsum_f'' : (∑' n : ℤ, f'' n 0) =
      (A ^ 2 / (4 * Real.pi ^ 2)) * (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-(A / 2) * (n : ℝ) ^ 2)) -
        (A / (4 * Real.pi ^ 2)) * u1ThetaZ A 0 := by
    have h1 := (summable_int_sq_mul_exp_neg_sq (by positivity : 0 < A / 2)).mul_left (A ^ 2 / (4 * Real.pi ^ 2))
    have h2 := (summable_int_exp_neg_sq (by positivity : 0 < A / 2)).mul_left (A / (4 * Real.pi ^ 2))
    rw [show (fun n : ℤ => f'' n 0) = fun n : ℤ =>
          (A ^ 2 / (4 * Real.pi ^ 2)) * ((n : ℝ) ^ 2 * Real.exp (-(A / 2) * (n : ℝ) ^ 2)) -
            (A / (4 * Real.pi ^ 2)) * Real.exp (-(A / 2) * (n : ℝ) ^ 2) from funext fun n => by
          dsimp only [f'', f]; simp only [zero_div, add_zero]; ring,
      h1.tsum_sub h2, tsum_mul_left, tsum_mul_left]
    congr 2; unfold u1ThetaZ; exact tsum_congr fun _ => by simp
  exact hsum_f'' ▸ hd2_eq

/-- **Exact Spectral-Instanton Identity for the 2D `U(1)` Topological Susceptibility:**
for every `A > 0`,
`χ_top(A) = 1 / (4π²) - (A / (4π²)) (∑_{n ∈ ℤ} n² exp(-(A/2) n²)) / Z₀(A)`. -/
theorem u1TopSusceptibility_eq_spectral {A : ℝ} (hA : 0 < A) :
    u1TopSusceptibility A = 1 / (4 * Real.pi ^ 2) - (A / (4 * Real.pi ^ 2)) *
      ((∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-(A / 2) * (n : ℝ) ^ 2)) / u1ThetaZ A 0) := by
  have heq := (hasDerivAt_u1ThetaZ_instanton_second hA).unique (hasDerivAt_u1ThetaZ_spectral_second hA)
  have hZ0 : u1ThetaZ A 0 ≠ 0 := (u1ThetaZ_pos hA 0).ne'
  unfold u1TopSusceptibility
  rw [show (∑' m : ℤ, (m : ℝ) ^ 2 * u1InstantonWeight A m) = (A / (4 * Real.pi ^ 2)) * u1ThetaZ A 0 -
      (A ^ 2 / (4 * Real.pi ^ 2)) * (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-(A / 2) * (n : ℝ) ^ 2)) by linarith]
  field_simp [hA.ne', hZ0, Real.pi_ne_zero]

/-- Strict positivity `0 < χ_top(A)` for every area `A > 0`. -/
theorem u1TopSusceptibility_pos {A : ℝ} (hA : 0 < A) : 0 < u1TopSusceptibility A :=
  mul_pos (one_div_pos.mpr hA) (div_pos
    (lt_of_lt_of_le (by simpa using u1InstantonWeight_pos hA 1) <|
      (summable_sq_mul_u1InstantonWeight hA).le_tsum 1 fun m _ =>
        mul_nonneg (sq_nonneg _) (u1InstantonWeight_pos hA m).le)
    (u1ThetaZ_pos hA 0))

/-- Strict upper bound `χ_top(A) < 1 / (4π²)` for every finite area `A > 0`. -/
theorem u1TopSusceptibility_lt {A : ℝ} (hA : 0 < A) : u1TopSusceptibility A < 1 / (4 * Real.pi ^ 2) := by
  rw [u1TopSusceptibility_eq_spectral hA]
  have hS : 0 < ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-(A / 2) * (n : ℝ) ^ 2) :=
    lt_of_lt_of_le (by positivity : 0 < ((1 : ℤ) : ℝ) ^ 2 * Real.exp (-(A / 2) * ((1 : ℤ) : ℝ) ^ 2)) <|
      (summable_int_sq_mul_exp_neg_sq (by positivity : 0 < A / 2)).le_tsum 1 fun _ _ => by positivity
  linarith [mul_pos (by positivity : 0 < A / (4 * Real.pi ^ 2)) (div_pos hS (u1ThetaZ_pos hA 0))]

private lemma tendsto_u1ThetaZ_zero_atTop :
    Tendsto (fun A : ℝ => u1ThetaZ A 0) atTop (nhds (1 : ℝ)) := by
  rw [show (1 : ℝ) = ∑' n : ℤ, if n = 0 then (1 : ℝ) else 0 by rw [tsum_ite_eq]]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun n : ℤ => Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ 2))
    (summable_int_exp_neg_sq (by norm_num)) (fun n => ?_) ?_
  · by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ite_false, zero_div, add_zero]
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 / 2 := by have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn; positivity
      exact Real.tendsto_exp_atBot.comp <|
        (show (fun A : ℝ => -(A / 2) * (n : ℝ) ^ 2) = fun A => (-A) * ((n : ℝ) ^ 2 / 2) from
          funext fun _ => by ring) ▸ (tendsto_neg_atTop_atBot.comp tendsto_id).atBot_mul_const hn2
  · refine eventually_atTop.mpr ⟨1, fun A hA n => ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]; simp only [zero_div, add_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (n : ℝ)])

private lemma tendsto_area_mul_sq_exp_atTop :
    Tendsto (fun A : ℝ => A * ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-(A / 2) * (n : ℝ) ^ 2))
      atTop (nhds 0) := by
  let C : ℝ := ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-(1 : ℝ) * (n : ℝ) ^ 2)
  have hlim_hi : Tendsto (fun A : ℝ => (4 * C) * ((A / 4) * Real.exp (-(A / 4)))) atTop (nhds 0) := by
    simpa [Function.comp_def, pow_one, mul_zero] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))).const_mul (4 * C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi
    (eventually_atTop.mpr ⟨4, fun A hA => mul_nonneg (by linarith) (tsum_nonneg fun _ => by positivity)⟩)
    (eventually_atTop.mpr ⟨4, fun A hA => ?_⟩)
  have hterm : ∀ n : ℤ, (n : ℝ) ^ 2 * Real.exp (-(A / 2) * (n : ℝ) ^ 2) ≤
      Real.exp (-(A / 4)) * ((n : ℝ) ^ 2 * Real.exp (-(1 : ℝ) * (n : ℝ) ^ 2)) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp
    · have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hreal : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        nlinarith [sq_abs (n : ℝ)]
      rw [mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)
  have hsum_le : (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-(A / 2) * (n : ℝ) ^ 2)) ≤ Real.exp (-(A / 4)) * C :=
    ((summable_int_sq_mul_exp_neg_sq (by linarith : 0 < A / 2)).tsum_le_tsum hterm
      ((summable_int_sq_mul_exp_neg_sq zero_lt_one).mul_left _)).trans_eq tsum_mul_left
  linarith [mul_le_mul_of_nonneg_left hsum_le (by linarith : (0 : ℝ) ≤ A)]

/-- **Exact Infinite-Area Thermodynamic Limit of the 2D `U(1)` Topological Susceptibility:**
`χ_top(A) → 1 / (4π²)` as `A → ∞`. -/
theorem tendsto_u1TopSusceptibility :
    Tendsto u1TopSusceptibility atTop (nhds (1 / (4 * Real.pi ^ 2))) := by
  have hsub_lim : Tendsto
      (fun A : ℝ => 1 / (4 * Real.pi ^ 2) - (1 / (4 * Real.pi ^ 2)) *
        ((A * ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-(A / 2) * (n : ℝ) ^ 2)) / u1ThetaZ A 0))
      atTop (nhds (1 / (4 * Real.pi ^ 2))) := by
    simpa only [Pi.div_apply, zero_div, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := 1 / (4 * Real.pi ^ 2))).sub
        ((tendsto_area_mul_sq_exp_atTop.div tendsto_u1ThetaZ_zero_atTop one_ne_zero).const_mul
          (1 / (4 * Real.pi ^ 2)))
  refine hsub_lim.congr' (eventually_atTop.mpr ⟨1, fun A hA => ?_⟩)
  rw [u1TopSusceptibility_eq_spectral (lt_of_lt_of_le zero_lt_one hA)]; ring

/-- Master summary theorem for 2D continuum Abelian `U(1)` Yang–Mills on arbitrary genus-`g`
surfaces, continuum `θ`-vacuum Wilson loops on `S²` and `ℝ²`, first-Chern-class instanton sectors,
and exact topological susceptibility `χ_top(A) → 1 / (4π²)`. -/
theorem yang_mills_2d_abelian_continuum_master :
    (∀ (g : ℕ) (A : ℝ), 0 < A → migdalWittenZ u1YM2DSystem g A = (u1ThetaZ A 0 : ℂ)) ∧
    (∀ (q : ℤ) (A₁ A₂ θ : ℝ), 0 < A₁ + A₂ →
      u1ContWilsonS2 0 A₁ A₂ θ = 1 ∧
      u1ContWilsonS2 q A₁ A₂ (θ + 2 * Real.pi) = u1ContWilsonS2 q A₁ A₂ θ ∧
      u1ContWilsonS2 (-q) A₁ A₂ (-θ) = u1ContWilsonS2 q A₁ A₂ θ) ∧
    (∀ (q : ℤ) (A₁ θ : ℝ), 0 < A₁ → -Real.pi < θ → θ < Real.pi →
      Tendsto (fun A₂ : ℝ => u1ContWilsonS2 q A₁ A₂ θ) atTop
        (nhds (Real.exp (-A₁ * ((q : ℝ) ^ 2 / 2 + (q : ℝ) * θ / (2 * Real.pi)))))) ∧
    (∀ (A : ℝ), 0 < A →
      (∀ c₁ : ℤ, 0 < u1InstantonWeight A c₁) ∧
      (∀ θ : ℝ, HasSum
        (fun c₁ : ℤ => (u1InstantonWeight A c₁ : ℂ) * Complex.exp (Complex.I * (c₁ : ℂ) * (θ : ℂ)))
        (u1ThetaZ A θ : ℂ)) ∧
      HasSum (u1ChernProb A) 1) ∧
    (∀ (A : ℝ), 0 < A →
      u1TopSusceptibility A = 1 / (4 * Real.pi ^ 2) - (A / (4 * Real.pi ^ 2)) *
        ((∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-(A / 2) * (n : ℝ) ^ 2)) / u1ThetaZ A 0) ∧
      0 < u1TopSusceptibility A ∧ u1TopSusceptibility A < 1 / (4 * Real.pi ^ 2)) ∧
    Tendsto u1TopSusceptibility atTop (nhds (1 / (4 * Real.pi ^ 2))) :=
  ⟨fun g _ hA => migdalWittenZ_u1_eq_u1ThetaZ g hA,
    fun q _ _ θ hA => ⟨u1ContWilsonS2_zero hA θ, u1ContWilsonS2_periodic q _ _ θ,
      u1ContWilsonS2_cp q _ _ θ⟩,
    fun q _ _ hA₁ hlo hhi => tendsto_u1ContWilsonS2_plane q hA₁ hlo hhi,
    fun _ hA => ⟨u1InstantonWeight_pos hA, hasSum_u1ThetaZ_instanton hA, hasSum_u1ChernProb hA⟩,
    fun _ hA => ⟨u1TopSusceptibility_eq_spectral hA, u1TopSusceptibility_pos hA,
      u1TopSusceptibility_lt hA⟩,
    tendsto_u1TopSusceptibility⟩

end

end EverythingIsALie.YangMills2D.AbelianContinuum
