/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.YangMills2DCompactGroupHeatKernel
import EverythingIsALie.Bridge.YangMills2DWittenSymplecticVolume

/-!
# General Compact Lie Group Fusion Multiplicities, Separating Loops, and Handle Wilson Loops

Establishes the general compact topological group (`CompactYM2DSystem G Λ`) foundation for
continuum 2D Yang–Mills Wilson loops on arbitrary genus-`g` surfaces `Σ_g` and `S²`:

1. **General-`G` Fusion Multiplicities (`fusionCoeff`):**
   uniform L²-normalized bound `‖fusionCoeff S μ lam₁ lam₂‖ ≤ S.dim μ`, symmetry, conjugation,
   realness under inversion-invariant Haar measure, and trivial-representation delta evaluations.
2. **Separating Wilson Loop on `Σ_g = Σ_{g₁, 1} ∪_γ Σ_{g₂, 1}` (`sepWilsonLoop`):**
   exact double-sum Migdal–Witten formula `hasSum_sepWilsonLoopNum` and trivial-rep normalization.
3. **General-`G` Gapped Vacuum & Infinite-Exterior-Area Limit (`tendsto_sepWilsonLoop_S2_plane`):**
   `migdalWittenZ S g A → 1` as `A → ∞`, `sepWilsonLoop S g₁ g₂ A₁ A₂ μ → (S.dim μ)^{1 - 2 g₁} exp(-A₁ C₂(μ))`,
   and the exact `S² → ℝ²` confinement area law `(S.dim μ) exp(-A₁ C₂(μ))`.
4. **Non-Separating Handle (Polyakov) Wilson Loop on `Σ_g` (`g ≥ 1`):**
   exact spectral formula `hasSum_handleWilsonLoopNum` and trivial-representation normalization.
-/

namespace EverythingIsALie.Bridge.YangMills2DGeneralGenusWilsonLoops

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter Topology
open EverythingIsALie.Bridge.YangMills2DCompactGroup
open EverythingIsALie.Bridge.YangMills2DWittenSymplecticVolume

noncomputable section

section GeneralCompactGroup

variable {G Λ : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Countable Λ] [DecidableEq Λ]

/-! ### 1. General-`G` Fusion Multiplicities & Character-Product Bounds -/

/-- General-`G` fusion multiplicity `N_{μ, lam₁}^{lam₂} = ∫ U, χ_μ(U) χ_{lam₁}(U) star(χ_{lam₂}(U)) dμ(U)`. -/
def fusionCoeff (S : CompactYM2DSystem G Λ) (μ lam₁ lam₂ : Λ) : ℂ :=
  ∫ U : G, S.char μ U * S.char lam₁ U * star (S.char lam₂ U) ∂S.μ

private lemma integral_norm_char_sq (S : CompactYM2DSystem G Λ) (lam : Λ) :
    ∫ U : G, ‖S.char lam U‖ ^ 2 ∂S.μ = 1 := by
  have := S.μ_prob
  have hInt : Integrable (fun U : G => S.char lam U * star (S.char lam U)) S.μ :=
    ((S.char_cont lam).mul (continuous_star.comp (S.char_cont lam))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre : (fun U : G => ‖S.char lam U‖ ^ 2) =
      fun U => Complex.reCLM (S.char lam U * star (S.char lam U)) := funext fun U => by
    change ‖S.char lam U‖ ^ 2 = (S.char lam U * star (S.char lam U)).re
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre, Complex.reCLM.integral_comp_comm hInt, S.char_orthog_star_right lam lam, if_pos rfl]
  rfl

/-- **Uniform L²-Normalized Fusion-Multiplicity Bound:**
`‖fusionCoeff S μ lam₁ lam₂‖ ≤ S.dim μ` uniformly in `lam₁, lam₂ : Λ`. -/
theorem norm_fusionCoeff_le (S : CompactYM2DSystem G Λ) (μ lam₁ lam₂ : Λ) :
    ‖fusionCoeff S μ lam₁ lam₂‖ ≤ (S.dim μ : ℝ) := by
  have := S.μ_prob
  have hcont_f : Continuous fun U : G => S.char μ U * S.char lam₁ U * star (S.char lam₂ U) :=
    ((S.char_cont μ).mul (S.char_cont lam₁)).mul (continuous_star.comp (S.char_cont lam₂))
  have hInt_sq (l : Λ) : Integrable (fun U : G => ‖S.char l U‖ ^ 2) S.μ :=
    ((continuous_norm.comp (S.char_cont l)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbound_int : Integrable (fun U : G =>
      (S.dim μ : ℝ) * ((‖S.char lam₁ U‖ ^ 2 + ‖S.char lam₂ U‖ ^ 2) / 2)) S.μ :=
    (((hInt_sq lam₁).add (hInt_sq lam₂)).div_const 2).const_mul (S.dim μ : ℝ)
  calc ‖fusionCoeff S μ lam₁ lam₂‖
      ≤ ∫ U : G, ‖S.char μ U * S.char lam₁ U * star (S.char lam₂ U)‖ ∂S.μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ U : G, (S.dim μ : ℝ) * ((‖S.char lam₁ U‖ ^ 2 + ‖S.char lam₂ U‖ ^ 2) / 2) ∂S.μ := by
        refine integral_mono (hcont_f.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).norm hbound_int fun U => ?_
        rw [norm_mul, norm_mul, norm_star, mul_assoc]
        have hamgm : ‖S.char lam₁ U‖ * ‖S.char lam₂ U‖ ≤
            (‖S.char lam₁ U‖ ^ 2 + ‖S.char lam₂ U‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖S.char lam₁ U‖ - ‖S.char lam₂ U‖)]
        exact mul_le_mul (S.char_norm_le μ U) hamgm (by positivity) (Nat.cast_nonneg _)
    _ = (S.dim μ : ℝ) := by
        rw [integral_const_mul, integral_div, integral_add (hInt_sq lam₁) (hInt_sq lam₂),
          integral_norm_char_sq S lam₁, integral_norm_char_sq S lam₂]
        norm_num

theorem fusionCoeff_symm (S : CompactYM2DSystem G Λ) (μ lam₁ lam₂ : Λ) :
    fusionCoeff S μ lam₁ lam₂ = fusionCoeff S lam₁ μ lam₂ := by
  unfold fusionCoeff; congr 1; funext U; ring

theorem fusionCoeff_star (S : CompactYM2DSystem G Λ) (μ lam₁ lam₂ : Λ) :
    star (fusionCoeff S μ lam₁ lam₂) =
      ∫ U : G, star (S.char μ U) * star (S.char lam₁ U) * S.char lam₂ U ∂S.μ := by
  change (starRingEnd ℂ) (fusionCoeff S μ lam₁ lam₂) = _
  rw [fusionCoeff, ← integral_conj]
  congr 1; funext U
  simp

theorem fusionCoeff_star_eq_self (S : CompactYM2DSystem G Λ) [Measure.IsInvInvariant S.μ]
    (μ lam₁ lam₂ : Λ) :
    star (fusionCoeff S μ lam₁ lam₂) = fusionCoeff S μ lam₁ lam₂ := by
  rw [fusionCoeff_star]
  have hrew : (fun U : G => star (S.char μ U) * star (S.char lam₁ U) * S.char lam₂ U) =
      fun U => S.char μ U⁻¹ * S.char lam₁ U⁻¹ * star (S.char lam₂ U⁻¹) := funext fun U => by
    rw [S.char_inv, S.char_inv, S.char_inv, star_star]
  rw [hrew, integral_inv_eq_self (fun U => S.char μ U * S.char lam₁ U * star (S.char lam₂ U)) S.μ]
  rfl

theorem fusionCoeff_triv_mid (S : CompactYM2DSystem G Λ) {lam₀ : Λ}
    (hchar : ∀ U : G, S.char lam₀ U = 1) (μ lam₂ : Λ) :
    fusionCoeff S μ lam₀ lam₂ = if μ = lam₂ then 1 else 0 := by
  simp only [fusionCoeff, hchar, mul_one, S.char_orthog_star_right]

theorem fusionCoeff_triv_left (S : CompactYM2DSystem G Λ) {lam₀ : Λ}
    (hchar : ∀ U : G, S.char lam₀ U = 1) (lam₁ lam₂ : Λ) :
    fusionCoeff S lam₀ lam₁ lam₂ = if lam₁ = lam₂ then 1 else 0 := by
  simp only [fusionCoeff, hchar, one_mul, S.char_orthog_star_right]

/-! ### 2. Separating Wilson Loop on Arbitrary Genus-`g` Surface `Σ_g = Σ_{g₁, 1} ∪_γ Σ_{g₂, 1}` -/

/-- Unnormalized separating Wilson loop on `Σ_{g₁ + g₂} = Σ_{g₁, 1} ∪_γ Σ_{g₂, 1}` obtained by
Haar gluing along the separating curve `γ` carrying `star (S.char μ W)`. -/
def sepWilsonLoopNum (S : CompactYM2DSystem G Λ) (g₁ g₂ : ℕ) (A₁ A₂ : ℝ) (μ : Λ) : ℂ :=
  ∫ W : G, puncturedSurfaceAmp S g₁ A₁ ![W] * puncturedSurfaceAmp S g₂ A₂ ![W⁻¹] *
    star (S.char μ W) ∂S.μ

/-- Normalized separating Wilson loop expectation on `Σ_{g₁ + g₂}`. -/
def sepWilsonLoop (S : CompactYM2DSystem G Λ) (g₁ g₂ : ℕ) (A₁ A₂ : ℝ) (μ : Λ) : ℂ :=
  sepWilsonLoopNum S g₁ g₂ A₁ A₂ μ / migdalWittenZ S (g₁ + g₂) (A₁ + A₂)

lemma norm_puncturedSurfaceTerm_le (S : CompactYM2DSystem G Λ)
    (g : ℕ) (A : ℝ) {n : ℕ} (U : Fin n → G) (lam : Λ) :
    ‖puncturedSurfaceTerm S g A U lam‖ ≤ (S.dim lam : ℝ) ^ 2 * Real.exp (-A * S.casimir lam) := by
  have hd_pos : (0 : ℝ) < (S.dim lam : ℝ) := Nat.cast_pos.mpr (S.dim_pos lam)
  have hd_ge : (1 : ℝ) ≤ (S.dim lam : ℝ) := Nat.one_le_cast.mpr (S.dim_pos lam)
  have hprod : ‖∏ i : Fin n, S.char lam (U i)‖ ≤ (S.dim lam : ℝ) ^ n := by
    rw [norm_prod]
    exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
      S.char_norm_le lam (U i)).trans_eq (by simp)
  have hzpow_mul : (S.dim lam : ℝ) ^ (2 - 2 * (g : ℤ) - (n : ℤ)) * (S.dim lam : ℝ) ^ n ≤
      (S.dim lam : ℝ) ^ 2 := by
    rw [← zpow_natCast (S.dim lam : ℝ) n, ← zpow_add₀ hd_pos.ne',
      show 2 - 2 * (g : ℤ) - (n : ℤ) + (n : ℤ) = 2 - 2 * (g : ℤ) by ring]
    simpa using zpow_le_zpow_right₀ hd_ge (show (2 - 2 * (g : ℤ)) ≤ (2 : ℤ) by omega)
  simp only [puncturedSurfaceTerm, norm_mul, norm_zpow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc (S.dim lam : ℝ) ^ (2 - 2 * (g : ℤ) - (n : ℤ)) * Real.exp (-A * S.casimir lam) *
        ‖∏ i : Fin n, S.char lam (U i)‖
      ≤ ((S.dim lam : ℝ) ^ (2 - 2 * (g : ℤ) - (n : ℤ)) * (S.dim lam : ℝ) ^ n) *
          Real.exp (-A * S.casimir lam) :=
        (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring)
    _ ≤ (S.dim lam : ℝ) ^ 2 * Real.exp (-A * S.casimir lam) :=
        mul_le_mul_of_nonneg_right hzpow_mul (Real.exp_pos _).le

lemma migdalWittenZ_ne_zero_of_mem (S : CompactYM2DSystem G Λ)
    (g : ℕ) {A : ℝ} (hA : 0 < A) (lam₀ : Λ) :
    migdalWittenZ S g A ≠ 0 := by
  have hre := Complex.reCLM.hasSum (hasSum_migdalWittenZ S g hA)
  have hsum : HasSum (fun l : Λ => (S.dim l : ℝ) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * S.casimir l))
      (migdalWittenZ S g A).re := hre.congr_fun fun l => by
    simp only [Complex.reCLM_apply]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hpos : 0 < (migdalWittenZ S g A).re := by
    have hd : (0 : ℝ) < (S.dim lam₀ : ℝ) := Nat.cast_pos.mpr (S.dim_pos lam₀)
    have hle := hsum.summable.le_tsum lam₀ fun l _ => by
      have : (0 : ℝ) < (S.dim l : ℝ) := Nat.cast_pos.mpr (S.dim_pos l)
      positivity
    rw [hsum.tsum_eq] at hle
    exact lt_of_lt_of_le (by positivity) hle
  intro h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- **Exact General-`G` Migdal–Witten Separating Wilson Loop Formula:**
for all `g₁, g₂ : ℕ`, `A₁, A₂ > 0`, and `μ : Λ`,
`sepWilsonLoopNum S g₁ g₂ A₁ A₂ μ = ∑' (p₁, p₂), d_{p₁}^{1 - 2 g₁} d_{p₂}^{1 - 2 g₂} exp(-A₁ C₂(p₁) - A₂ C₂(p₂)) star(N_{μ, p₂}^{p₁})`. -/
theorem hasSum_sepWilsonLoopNum (S : CompactYM2DSystem G Λ) (g₁ g₂ : ℕ)
    {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (μ : Λ) :
    HasSum (fun p : Λ × Λ =>
        (S.dim p.1 : ℂ) ^ (1 - 2 * (g₁ : ℤ)) * (S.dim p.2 : ℂ) ^ (1 - 2 * (g₂ : ℤ)) *
          (Real.exp (-A₁ * S.casimir p.1 - A₂ * S.casimir p.2) : ℂ) *
          star (fusionCoeff S μ p.2 p.1))
      (sepWilsonLoopNum S g₁ g₂ A₁ A₂ μ) := by
  have := S.μ_prob
  let F : Λ × Λ → G → ℂ := fun p W =>
    puncturedSurfaceTerm S g₁ A₁ ![W] p.1 * puncturedSurfaceTerm S g₂ A₂ ![W⁻¹] p.2 *
      star (S.char μ W)
  have hF_int : ∀ p : Λ × Λ, Integrable (F p) S.μ := fun p => by
    have hcont : Continuous (F p) := by
      simp only [F, puncturedSurfaceTerm, Fin.prod_univ_one, Matrix.cons_val_zero]
      exact ((continuous_const.mul (S.char_cont p.1)).mul
        (continuous_const.mul ((S.char_cont p.2).comp continuous_inv))).mul
        (continuous_star.comp (S.char_cont μ))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdom : Summable (fun p : Λ × Λ =>
      ((S.dim p.1 : ℝ) ^ 2 * Real.exp (-A₁ * S.casimir p.1)) *
        ((S.dim p.2 : ℝ) ^ 2 * Real.exp (-A₂ * S.casimir p.2)) * (S.dim μ : ℝ)) :=
    ((S.heat_summable A₁ hA₁).mul_of_nonneg (S.heat_summable A₂ hA₂)
      (fun _ => by positivity) (fun _ => by positivity)).mul_right (S.dim μ : ℝ)
  have hhi := hasSum_integral_of_summable_integral_norm hF_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun p => by
      calc ∫ W : G, ‖F p W‖ ∂S.μ
          ≤ ∫ _W : G, ((S.dim p.1 : ℝ) ^ 2 * Real.exp (-A₁ * S.casimir p.1)) *
                ((S.dim p.2 : ℝ) ^ 2 * Real.exp (-A₂ * S.casimir p.2)) * (S.dim μ : ℝ) ∂S.μ :=
            integral_mono (hF_int p).norm (integrable_const _) fun W => by
              simp only [F, norm_mul, norm_star]
              exact mul_le_mul
                (mul_le_mul (norm_puncturedSurfaceTerm_le S g₁ A₁ ![W] p.1)
                  (norm_puncturedSurfaceTerm_le S g₂ A₂ ![W⁻¹] p.2) (norm_nonneg _) (by positivity))
                (S.char_norm_le μ W) (norm_nonneg _) (by positivity)
        _ = _ := by simp) hdom
  have hpt : ∀ W : G, (∑' p : Λ × Λ, F p W) =
      puncturedSurfaceAmp S g₁ A₁ ![W] * puncturedSurfaceAmp S g₂ A₂ ![W⁻¹] *
        star (S.char μ W) := fun W => by
    have hprod := tsum_mul_tsum_of_summable_norm
      (summable_norm_puncturedSurfaceTerm S g₁ hA₁ ![W])
      (summable_norm_puncturedSurfaceTerm S g₂ hA₂ ![W⁻¹])
    rw [show (∑' p : Λ × Λ, F p W) =
        (∑' p : Λ × Λ, puncturedSurfaceTerm S g₁ A₁ ![W] p.1 *
          puncturedSurfaceTerm S g₂ A₂ ![W⁻¹] p.2) * star (S.char μ W) from tsum_mul_right,
      ← hprod]
    rfl
  rw [show (∫ W : G, ∑' p : Λ × Λ, F p W ∂S.μ) = sepWilsonLoopNum S g₁ g₂ A₁ A₂ μ from
    integral_congr_ae (Filter.Eventually.of_forall hpt)] at hhi
  refine hhi.congr_fun fun p => ?_
  have hexp : (Real.exp (-A₁ * S.casimir p.1) : ℂ) * (Real.exp (-A₂ * S.casimir p.2) : ℂ) =
      (Real.exp (-A₁ * S.casimir p.1 - A₂ * S.casimir p.2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hF_rew : F p = fun W =>
      ((S.dim p.1 : ℂ) ^ (1 - 2 * (g₁ : ℤ)) * (S.dim p.2 : ℂ) ^ (1 - 2 * (g₂ : ℤ)) *
        (Real.exp (-A₁ * S.casimir p.1 - A₂ * S.casimir p.2) : ℂ)) *
        (star (S.char μ W) * star (S.char p.2 W) * S.char p.1 W) := funext fun W => by
    simp only [F, puncturedSurfaceTerm, Fin.prod_univ_one, Matrix.cons_val_zero, S.char_inv]
    rw [show 2 - 2 * (g₁ : ℤ) - ((1 : ℕ) : ℤ) = 1 - 2 * (g₁ : ℤ) by ring,
      show 2 - 2 * (g₂ : ℤ) - ((1 : ℕ) : ℤ) = 1 - 2 * (g₂ : ℤ) by ring, ← hexp]
    ring
  rw [hF_rew, integral_const_mul, ← fusionCoeff_star]

/-- Inversion-invariant form of `hasSum_sepWilsonLoopNum` with bare `fusionCoeff S μ p.2 p.1`. -/
theorem hasSum_sepWilsonLoopNum_of_invInvariant (S : CompactYM2DSystem G Λ) [Measure.IsInvInvariant S.μ]
    (g₁ g₂ : ℕ) {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (μ : Λ) :
    HasSum (fun p : Λ × Λ =>
        (S.dim p.1 : ℂ) ^ (1 - 2 * (g₁ : ℤ)) * (S.dim p.2 : ℂ) ^ (1 - 2 * (g₂ : ℤ)) *
          (Real.exp (-A₁ * S.casimir p.1 - A₂ * S.casimir p.2) : ℂ) *
          fusionCoeff S μ p.2 p.1)
      (sepWilsonLoopNum S g₁ g₂ A₁ A₂ μ) :=
  (hasSum_sepWilsonLoopNum S g₁ g₂ hA₁ hA₂ μ).congr_fun fun p => by
    rw [fusionCoeff_star_eq_self]

/-- Exact trivial-representation normalization `sepWilsonLoop S g₁ g₂ A₁ A₂ lam₀ = 1`. -/
theorem sepWilsonLoop_triv (S : CompactYM2DSystem G Λ) {lam₀ : Λ}
    (hchar : ∀ U : G, S.char lam₀ U = 1) (g₁ g₂ : ℕ) {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    sepWilsonLoop S g₁ g₂ A₁ A₂ lam₀ = 1 := by
  unfold sepWilsonLoop sepWilsonLoopNum
  simp only [hchar, star_one, mul_one, puncturedSurfaceAmp_glue_one S g₁ g₂ hA₁ hA₂]
  exact div_self (migdalWittenZ_ne_zero_of_mem S (g₁ + g₂) (add_pos hA₁ hA₂) lam₀)

/-! ### 3. General-`G` Gapped Vacuum, `S²` Wilson Loop, and Exact Infinite-Plane Limit -/

/-- Unique gapped vacuum hypothesis for a `CompactYM2DSystem`: a trivial representation `lam₀` with
`dim = 1`, `char = 1`, `casimir = 0`, and a uniform positive Casimir gap above it. -/
structure GappedVacuum (S : CompactYM2DSystem G Λ) (lam₀ : Λ) : Prop where
  dim_eq_one : S.dim lam₀ = 1
  char_eq_one : ∀ U : G, S.char lam₀ U = 1
  casimir_eq_zero : S.casimir lam₀ = 0
  exists_gap : ∃ Δ : ℝ, 0 < Δ ∧ ∀ lam : Λ, lam ≠ lam₀ → Δ ≤ S.casimir lam

lemma tendsto_exp_neg_mul_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun A : ℝ => (Real.exp (-A * c) : ℂ)) atTop (nhds 0) := by
  have hreal : Tendsto (fun A : ℝ => Real.exp (-A * c)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp <|
      (show (fun A : ℝ => -A * c) = fun A => (-A) * c from rfl) ▸
        (tendsto_neg_atTop_atBot.comp tendsto_id).atBot_mul_const hc
  simpa only [Function.comp_def, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp hreal

/-- For any gapped `CompactYM2DSystem`, `migdalWittenZ S g A → 1` as `A → ∞`. -/
theorem tendsto_migdalWittenZ_atTop (S : CompactYM2DSystem G Λ) {lam₀ : Λ}
    (hvac : GappedVacuum S lam₀) (g : ℕ) :
    Tendsto (fun A : ℝ => migdalWittenZ S g A) atTop (nhds 1) := by
  obtain ⟨Δ, hΔ, hgap⟩ := hvac.exists_gap
  have hsum_lim : Tendsto
      (fun A : ℝ => ∑' l : Λ,
        (S.dim l : ℂ) ^ (2 - 2 * (g : ℤ)) * (Real.exp (-A * S.casimir l) : ℂ))
      atTop (nhds (∑' l : Λ, if l = lam₀ then (1 : ℂ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (S.heat_summable 1 zero_lt_one) (fun l => ?_) ?_
    · by_cases hl : l = lam₀
      · subst hl; simp [hvac.dim_eq_one, hvac.casimir_eq_zero]
      · simp only [hl, ite_false]
        simpa only [mul_zero] using
          (tendsto_exp_neg_mul_pos (lt_of_lt_of_le hΔ (hgap l hl))).const_mul
            ((S.dim l : ℂ) ^ (2 - 2 * (g : ℤ)))
    · refine eventually_atTop.mpr ⟨1, fun A hA l => ?_⟩
      have hd_ge : (1 : ℝ) ≤ (S.dim l : ℝ) := Nat.one_le_cast.mpr (S.dim_pos l)
      rw [norm_mul, norm_zpow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hd_le : (S.dim l : ℝ) ^ (2 - 2 * (g : ℤ)) ≤ (S.dim l : ℝ) ^ 2 := by
        simpa using zpow_le_zpow_right₀ hd_ge (show (2 - 2 * (g : ℤ)) ≤ (2 : ℤ) by omega)
      have hexp : Real.exp (-A * S.casimir l) ≤ Real.exp (-1 * S.casimir l) :=
        Real.exp_le_exp.mpr (by nlinarith [S.casimir_nonneg l])
      exact mul_le_mul hd_le hexp (Real.exp_pos _).le (by positivity)
  rw [tsum_ite_eq] at hsum_lim
  refine hsum_lim.congr' (eventually_atTop.mpr ⟨1, fun A hA => ?_⟩)
  exact (hasSum_migdalWittenZ S g (lt_of_lt_of_le zero_lt_one hA)).tsum_eq

/-- **General-`G` Infinite-Exterior-Area Limit on `Σ_{g₁ + g₂}`:**
holding `A₁ > 0` fixed and sending the exterior area `A₂ → ∞`,
`sepWilsonLoop S g₁ g₂ A₁ A₂ μ → (S.dim μ)^{1 - 2 g₁} exp(-A₁ C₂(μ))`. -/
theorem tendsto_sepWilsonLoop_plane (S : CompactYM2DSystem G Λ) {lam₀ : Λ}
    (hvac : GappedVacuum S lam₀) (g₁ g₂ : ℕ) {A₁ : ℝ} (hA₁ : 0 < A₁) (μ : Λ) :
    Tendsto (fun A₂ : ℝ => sepWilsonLoop S g₁ g₂ A₁ A₂ μ) atTop
      (nhds ((S.dim μ : ℂ) ^ (1 - 2 * (g₁ : ℤ)) * (Real.exp (-A₁ * S.casimir μ) : ℂ))) := by
  obtain ⟨Δ, hΔ, hgap⟩ := hvac.exists_gap
  have hdom : Summable (fun p : Λ × Λ =>
      ((S.dim p.1 : ℝ) ^ 2 * Real.exp (-A₁ * S.casimir p.1)) *
        ((S.dim p.2 : ℝ) ^ 2 * Real.exp (-1 * S.casimir p.2)) * (S.dim μ : ℝ)) :=
    ((S.heat_summable A₁ hA₁).mul_of_nonneg (S.heat_summable 1 zero_lt_one)
      (fun _ => by positivity) (fun _ => by positivity)).mul_right (S.dim μ : ℝ)
  have hnum_sum : Tendsto
      (fun A₂ : ℝ => ∑' p : Λ × Λ,
        (S.dim p.1 : ℂ) ^ (1 - 2 * (g₁ : ℤ)) * (S.dim p.2 : ℂ) ^ (1 - 2 * (g₂ : ℤ)) *
          (Real.exp (-A₁ * S.casimir p.1 - A₂ * S.casimir p.2) : ℂ) *
          star (fusionCoeff S μ p.2 p.1))
      atTop
      (nhds (∑' p : Λ × Λ, if p = (μ, lam₀) then
        (S.dim μ : ℂ) ^ (1 - 2 * (g₁ : ℤ)) * (Real.exp (-A₁ * S.casimir μ) : ℂ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hdom (fun p => ?_) ?_
    · by_cases hp2 : p.2 = lam₀
      · rw [hp2, hvac.dim_eq_one, hvac.casimir_eq_zero, fusionCoeff_triv_mid S hvac.char_eq_one]
        by_cases hp1 : p.1 = μ
        · have hp : p = (μ, lam₀) := Prod.ext hp1 hp2
          simp [hp]
        · have hp : p ≠ (μ, lam₀) := fun h => hp1 (congrArg Prod.fst h)
          simp [hp, Ne.symm hp1]
      · have hp : p ≠ (μ, lam₀) := fun h => hp2 (congrArg Prod.snd h)
        simp only [hp, ite_false]
        have hrew : (fun A₂ : ℝ =>
            (S.dim p.1 : ℂ) ^ (1 - 2 * (g₁ : ℤ)) * (S.dim p.2 : ℂ) ^ (1 - 2 * (g₂ : ℤ)) *
              (Real.exp (-A₁ * S.casimir p.1 - A₂ * S.casimir p.2) : ℂ) *
              star (fusionCoeff S μ p.2 p.1)) = fun A₂ =>
            ((S.dim p.1 : ℂ) ^ (1 - 2 * (g₁ : ℤ)) * (S.dim p.2 : ℂ) ^ (1 - 2 * (g₂ : ℤ)) *
              (Real.exp (-A₁ * S.casimir p.1) : ℂ) * star (fusionCoeff S μ p.2 p.1)) *
              (Real.exp (-A₂ * S.casimir p.2) : ℂ) := funext fun A₂ => by
          have hexp : (Real.exp (-A₁ * S.casimir p.1 - A₂ * S.casimir p.2) : ℂ) =
              (Real.exp (-A₁ * S.casimir p.1) : ℂ) * (Real.exp (-A₂ * S.casimir p.2) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
          rw [hexp]; ring
        rw [hrew]
        simpa only [mul_zero] using
          (tendsto_exp_neg_mul_pos (lt_of_lt_of_le hΔ (hgap p.2 hp2))).const_mul _
    · refine eventually_atTop.mpr ⟨1, fun A₂ hA₂ p => ?_⟩
      have hd1_ge : (1 : ℝ) ≤ (S.dim p.1 : ℝ) := Nat.one_le_cast.mpr (S.dim_pos p.1)
      have hd2_ge : (1 : ℝ) ≤ (S.dim p.2 : ℝ) := Nat.one_le_cast.mpr (S.dim_pos p.2)
      have h1 : (S.dim p.1 : ℝ) ^ (1 - 2 * (g₁ : ℤ)) ≤ (S.dim p.1 : ℝ) ^ 2 := by
        simpa using zpow_le_zpow_right₀ hd1_ge (show (1 - 2 * (g₁ : ℤ)) ≤ (2 : ℤ) by omega)
      have h2 : (S.dim p.2 : ℝ) ^ (1 - 2 * (g₂ : ℤ)) ≤ (S.dim p.2 : ℝ) ^ 2 := by
        simpa using zpow_le_zpow_right₀ hd2_ge (show (1 - 2 * (g₂ : ℤ)) ≤ (2 : ℤ) by omega)
      have hexp : Real.exp (-A₁ * S.casimir p.1 - A₂ * S.casimir p.2) ≤
          Real.exp (-A₁ * S.casimir p.1) * Real.exp (-1 * S.casimir p.2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [S.casimir_nonneg p.2])
      rw [norm_mul, norm_mul, norm_mul, norm_zpow, norm_zpow, Complex.norm_natCast,
        Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_star]
      calc (S.dim p.1 : ℝ) ^ (1 - 2 * (g₁ : ℤ)) * (S.dim p.2 : ℝ) ^ (1 - 2 * (g₂ : ℤ)) *
            Real.exp (-A₁ * S.casimir p.1 - A₂ * S.casimir p.2) * ‖fusionCoeff S μ p.2 p.1‖
          ≤ ((S.dim p.1 : ℝ) ^ 2 * (S.dim p.2 : ℝ) ^ 2 *
              (Real.exp (-A₁ * S.casimir p.1) * Real.exp (-1 * S.casimir p.2))) * (S.dim μ : ℝ) :=
            mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) hexp
              (Real.exp_pos _).le (by positivity)) (norm_fusionCoeff_le S μ p.2 p.1)
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
  rw [tsum_ite_eq] at hnum_sum
  have hnum : Tendsto (fun A₂ : ℝ => sepWilsonLoopNum S g₁ g₂ A₁ A₂ μ) atTop
      (nhds ((S.dim μ : ℂ) ^ (1 - 2 * (g₁ : ℤ)) * (Real.exp (-A₁ * S.casimir μ) : ℂ))) :=
    hnum_sum.congr' (eventually_atTop.mpr ⟨1, fun A₂ hA₂ =>
      (hasSum_sepWilsonLoopNum S g₁ g₂ hA₁ (lt_of_lt_of_le zero_lt_one hA₂) μ).tsum_eq⟩)
  have hden : Tendsto (fun A₂ : ℝ => migdalWittenZ S (g₁ + g₂) (A₁ + A₂)) atTop (nhds 1) :=
    (tendsto_migdalWittenZ_atTop S hvac (g₁ + g₂)).comp (tendsto_atTop_add_const_left _ A₁ tendsto_id)
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  exact hdiv

/-- **General-`G` `S²` Infinite-Plane Confinement Area Law Limit:**
for every gapped `CompactYM2DSystem`, every representation `μ : Λ`, and every `A₁ > 0`,
`sepWilsonLoop S 0 0 A₁ A₂ μ → (S.dim μ) exp(-A₁ C₂(μ))` as `A₂ → ∞`. -/
theorem tendsto_sepWilsonLoop_S2_plane (S : CompactYM2DSystem G Λ) {lam₀ : Λ}
    (hvac : GappedVacuum S lam₀) {A₁ : ℝ} (hA₁ : 0 < A₁) (μ : Λ) :
    Tendsto (fun A₂ : ℝ => sepWilsonLoop S 0 0 A₁ A₂ μ) atTop
      (nhds ((S.dim μ : ℂ) * (Real.exp (-A₁ * S.casimir μ) : ℂ))) := by
  have h := tendsto_sepWilsonLoop_plane S hvac 0 0 hA₁ μ
  simpa only [Nat.cast_zero, mul_zero, sub_zero, zpow_one] using h

/-! ### 4. Non-Separating Handle (Polyakov) Wilson Loop on `Σ_g` (`g ≥ 1`) -/

/-- Unnormalized non-separating handle (Polyakov) Wilson loop on `Σ_g` (`g ≥ 1`), obtained by
cutting along a non-separating cycle `γ` to `Σ_{g - 1, 2}` with opposing holonomies `W, W⁻¹`. -/
def handleWilsonLoopNum (S : CompactYM2DSystem G Λ) (g : ℕ) (A : ℝ) (μ : Λ) : ℂ :=
  ∫ W : G, puncturedSurfaceAmp S (g - 1) A ![W, W⁻¹] * S.char μ W ∂S.μ

/-- Normalized non-separating handle (Polyakov) Wilson loop expectation on `Σ_g`. -/
def handleWilsonLoop (S : CompactYM2DSystem G Λ) (g : ℕ) (A : ℝ) (μ : Λ) : ℂ :=
  handleWilsonLoopNum S g A μ / migdalWittenZ S g A

/-- **Exact General-`G` Non-Separating Handle Wilson Loop Formula (`g ≥ 1`):**
`handleWilsonLoopNum S g A μ = ∑' lam, (S.dim lam)^{2 - 2g} exp(-A C₂(lam)) fusionCoeff S μ lam lam`. -/
theorem hasSum_handleWilsonLoopNum (S : CompactYM2DSystem G Λ) {g : ℕ} (hg : 1 ≤ g)
    {A : ℝ} (hA : 0 < A) (μ : Λ) :
    HasSum (fun lam : Λ =>
        (S.dim lam : ℂ) ^ (2 - 2 * (g : ℤ)) * (Real.exp (-A * S.casimir lam) : ℂ) *
          fusionCoeff S μ lam lam)
      (handleWilsonLoopNum S g A μ) := by
  have := S.μ_prob
  let F : Λ → G → ℂ := fun lam W =>
    puncturedSurfaceTerm S (g - 1) A ![W, W⁻¹] lam * S.char μ W
  have hF_int : ∀ lam : Λ, Integrable (F lam) S.μ := fun lam => by
    have hcont : Continuous (F lam) := by
      simp only [F, puncturedSurfaceTerm, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact (continuous_const.mul ((S.char_cont lam).mul ((S.char_cont lam).comp continuous_inv))).mul
        (S.char_cont μ)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hhi := hasSum_integral_of_summable_integral_norm hF_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun lam => by
      calc ∫ W : G, ‖F lam W‖ ∂S.μ
          ≤ ∫ _W : G, ((S.dim lam : ℝ) ^ 2 * Real.exp (-A * S.casimir lam)) * (S.dim μ : ℝ) ∂S.μ :=
            integral_mono (hF_int lam).norm (integrable_const _) fun W => by
              simp only [F, norm_mul]
              exact mul_le_mul (norm_puncturedSurfaceTerm_le S (g - 1) A ![W, W⁻¹] lam)
                (S.char_norm_le μ W) (norm_nonneg _) (by positivity)
        _ = _ := by simp) ((S.heat_summable A hA).mul_right (S.dim μ : ℝ))
  rw [show (∫ W : G, ∑' lam : Λ, F lam W ∂S.μ) = handleWilsonLoopNum S g A μ from
    integral_congr_ae (Filter.Eventually.of_forall fun W =>
      ((hasSum_puncturedSurfaceAmp S (g - 1) hA ![W, W⁻¹]).mul_right _).tsum_eq)] at hhi
  refine hhi.congr_fun fun lam => ?_
  have hexp : (2 - 2 * ((g - 1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) = 2 - 2 * (g : ℤ) := by omega
  have hF_rew : F lam = fun W =>
      ((S.dim lam : ℂ) ^ (2 - 2 * (g : ℤ)) * (Real.exp (-A * S.casimir lam) : ℂ)) *
        (S.char μ W * S.char lam W * star (S.char lam W)) := funext fun W => by
    simp only [F, puncturedSurfaceTerm, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, S.char_inv, hexp]
    ring
  rw [hF_rew, integral_const_mul]; rfl

/-- Exact trivial-representation normalization `handleWilsonLoop S g A lam₀ = 1` (`g ≥ 1`). -/
theorem handleWilsonLoop_triv (S : CompactYM2DSystem G Λ) {lam₀ : Λ}
    (hchar : ∀ U : G, S.char lam₀ U = 1) {g : ℕ} (hg : 1 ≤ g) {A : ℝ} (hA : 0 < A) :
    handleWilsonLoop S g A lam₀ = 1 := by
  have hnum : handleWilsonLoopNum S g A lam₀ = migdalWittenZ S g A :=
    ((hasSum_handleWilsonLoopNum S hg hA lam₀).congr_fun fun lam => by
      rw [fusionCoeff_triv_left S hchar lam lam, if_pos rfl, mul_one]).unique
      (hasSum_migdalWittenZ S g hA)
  rw [handleWilsonLoop, hnum, div_self (migdalWittenZ_ne_zero_of_mem S g hA lam₀)]

end GeneralCompactGroup

end
end EverythingIsALie.Bridge.YangMills2DGeneralGenusWilsonLoops
