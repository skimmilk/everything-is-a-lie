/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.GeneralGenusWilsonLoopsBase
import EverythingIsALie.YangMills2D.Geometry.SUNMigdalWittenInstance
import EverythingIsALie.YangMills2D.Continuum.AbelianContinuumAndChernClass

/-!
# General Compact Lie Group Polyakov Correlators on `T²`, `ℤ_N` Center Vanishing, and Concrete Instantiations

Builds on `YangMills2DGeneralGenusWilsonLoopsBase` to complete continuum 2D Yang–Mills Wilson
loops on arbitrary genus-`g` surfaces `Σ_g`, `S²`, and `T²` with unconditional instantiations on
`U(1)`, `SU(2)`, and all-`N` `SU(N)` (`N ≥ 2`):

1. **Two Parallel Polyakov Loops on `T²` (`torusPolyakovCorr`) & Zero-Temperature Limit:**
   exact spectral formula `hasSum_torusPolyakovCorrNum` with `fusionCoeff * star fusionCoeff` and
   exact zero-temperature limit `torusPolyakovCorr S A₁ A₂ μ → exp(-A₁ C₂(μ))` as `A₂ → ∞`.
2. **Exact `ℤ_N` 1-Form Center-Symmetry Action & Handle-Loop Vanishing on All-`N` `SU(N)` (`N ≥ 2`):**
   explicit center generator `suNCenterGen N hN = exp(2πi / N) • I_N ∈ CompactSU N`, exact
   character action `suN_char_center_mul`, `N`-ality fusion selection rule
   `suN_fusionCoeff_eq_zero_of_nAlity_ne`, and unconditional identical vanishing
   `handleWilsonLoop (suNYM2DSystem N hN) g A μ = 0` for every representation with `nAlity ≠ 0`
   (including `fundDomPart hN`), contrasted with nonzero zero-`N`-ality loops (trivial rep for all
   `SU(N)` and adjoint spin-1 rep for `SU(2)`).
3. **Unconditional Instantiations on All-`N` `SU(N)`, `SU(2)`, and `U(1)` & Master Theorem:**
   gapped vacuum witnesses, exact `S² → ℝ²` confinement area laws, `T²` zero-temperature Polyakov
   correlator limits, and `yang_mills_2d_general_genus_wilson_loops_master`.
-/

namespace EverythingIsALie.YangMills2D.GeneralGenusWilsonLoops
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open EverythingIsALie.Lie EverythingIsALie.YangMills2D.CompactGroup
open EverythingIsALie.YangMills2D.WittenSymplecticVolume
open EverythingIsALie.YangMills2D.SUN EverythingIsALie.YangMills2D.SU2
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.YangMills2D.AbelianContinuum

noncomputable section

/-! ### 1. Two Parallel Polyakov Loops on `T²` & Zero-Temperature Limit -/

section TorusPolyakov

variable {G Λ : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Countable Λ] [DecidableEq Λ]

/-- Unnormalized two-point correlator of two parallel non-separating Polyakov loops on `T²`
separated by cylinder areas `A₁, A₂ > 0`. -/
def torusPolyakovCorrNum (S : CompactYM2DSystem G Λ) (A₁ A₂ : ℝ) (μ : Λ) : ℂ :=
  ∫ U : G, (∫ V : G, cylAmp S A₁ U V * cylAmp S A₂ V U *
    star (S.char μ U) * S.char μ V ∂S.μ) ∂S.μ

/-- Normalized two-point correlator of two parallel Polyakov loops on `T²`. -/
def torusPolyakovCorr (S : CompactYM2DSystem G Λ) (A₁ A₂ : ℝ) (μ : Λ) : ℂ :=
  torusPolyakovCorrNum S A₁ A₂ μ / migdalWittenZ S 1 (A₁ + A₂)

private lemma norm_cylAmp_term_le (S : CompactYM2DSystem G Λ) (A : ℝ) (U V : G) (l : Λ) :
    ‖(Real.exp (-A * S.casimir l) : ℂ) * S.char l U * star (S.char l V)‖ ≤
      (S.dim l : ℝ) ^ 2 * Real.exp (-A * S.casimir l) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_star]
  have h12 : ‖S.char l U‖ * ‖S.char l V‖ ≤ (S.dim l : ℝ) ^ 2 :=
    (mul_le_mul (S.char_norm_le l U) (S.char_norm_le l V) (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq (sq _).symm
  linarith [mul_le_mul_of_nonneg_left h12 (Real.exp_pos (-A * S.casimir l)).le]

private lemma continuous_cylAmp_pair (S : CompactYM2DSystem G Λ) {A : ℝ} (hA : 0 < A) :
    Continuous fun q : G × G => cylAmp S A q.1 q.2 :=
  continuous_tsum (fun l => (continuous_const.mul ((S.char_cont l).comp continuous_fst)).mul
    (continuous_star.comp ((S.char_cont l).comp continuous_snd)))
    (S.heat_summable A hA) fun l q => norm_cylAmp_term_le S A q.1 q.2 l

/-- **Exact General-`G` `T²` Two-Polyakov-Loop Spectral Formula:**
`torusPolyakovCorrNum S A₁ A₂ μ = ∑' (p₁, p₂), exp(-A₁ C₂(p₁) - A₂ C₂(p₂)) |N_{μ, p₂}^{p₁}|²`. -/
theorem hasSum_torusPolyakovCorrNum (S : CompactYM2DSystem G Λ)
    {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (μ : Λ) :
    HasSum (fun p : Λ × Λ =>
        (Real.exp (-A₁ * S.casimir p.1 - A₂ * S.casimir p.2) : ℂ) *
          (fusionCoeff S μ p.2 p.1 * star (fusionCoeff S μ p.2 p.1)))
      (torusPolyakovCorrNum S A₁ A₂ μ) := by
  have := S.μ_prob
  let F : Λ × Λ → G × G → ℂ := fun p q =>
    ((Real.exp (-A₁ * S.casimir p.1) : ℂ) * S.char p.1 q.1 * star (S.char p.1 q.2)) *
      ((Real.exp (-A₂ * S.casimir p.2) : ℂ) * S.char p.2 q.2 * star (S.char p.2 q.1)) *
      star (S.char μ q.1) * S.char μ q.2
  have hF_int : ∀ p : Λ × Λ, Integrable (F p) (S.μ.prod S.μ) := fun p =>
    ((((continuous_const.mul ((S.char_cont p.1).comp continuous_fst)).mul
      (continuous_star.comp ((S.char_cont p.1).comp continuous_snd))).mul
      ((continuous_const.mul ((S.char_cont p.2).comp continuous_snd)).mul
        (continuous_star.comp ((S.char_cont p.2).comp continuous_fst)))).mul
      (continuous_star.comp ((S.char_cont μ).comp continuous_fst))).mul
      ((S.char_cont μ).comp continuous_snd) |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hdom : Summable (fun p : Λ × Λ =>
      ((S.dim p.1 : ℝ) ^ 2 * Real.exp (-A₁ * S.casimir p.1)) *
        ((S.dim p.2 : ℝ) ^ 2 * Real.exp (-A₂ * S.casimir p.2)) * ((S.dim μ : ℝ) ^ 2)) :=
    ((S.heat_summable A₁ hA₁).mul_of_nonneg (S.heat_summable A₂ hA₂)
      (fun _ => by positivity) (fun _ => by positivity)).mul_right ((S.dim μ : ℝ) ^ 2)
  have hhi := hasSum_integral_of_summable_integral_norm hF_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun p => by
      calc ∫ q : G × G, ‖F p q‖ ∂(S.μ.prod S.μ)
          ≤ ∫ _q : G × G, ((S.dim p.1 : ℝ) ^ 2 * Real.exp (-A₁ * S.casimir p.1)) *
                ((S.dim p.2 : ℝ) ^ 2 * Real.exp (-A₂ * S.casimir p.2)) *
                ((S.dim μ : ℝ) ^ 2) ∂(S.μ.prod S.μ) :=
            integral_mono (hF_int p).norm (integrable_const _) fun q => by
              have h1 := norm_cylAmp_term_le S A₁ q.1 q.2 p.1
              have h2 := norm_cylAmp_term_le S A₂ q.2 q.1 p.2
              have h3 : ‖star (S.char μ q.1)‖ * ‖S.char μ q.2‖ ≤ (S.dim μ : ℝ) ^ 2 := by
                rw [norm_star]
                exact (mul_le_mul (S.char_norm_le μ q.1) (S.char_norm_le μ q.2)
                  (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq (sq _).symm
              dsimp only [F]; rw [norm_mul, norm_mul, norm_mul, mul_assoc (_ * _)]
              exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3
                (by positivity) (by positivity)
        _ = _ := by simp) hdom
  have hcont_tot : Continuous fun q : G × G =>
      cylAmp S A₁ q.1 q.2 * cylAmp S A₂ q.2 q.1 * star (S.char μ q.1) * S.char μ q.2 :=
    (((continuous_cylAmp_pair S hA₁).mul
      ((continuous_cylAmp_pair S hA₂).comp continuous_swap)).mul
      (continuous_star.comp ((S.char_cont μ).comp continuous_fst))).mul
      ((S.char_cont μ).comp continuous_snd)
  have hpt : ∀ q : G × G, (∑' p : Λ × Λ, F p q) =
      cylAmp S A₁ q.1 q.2 * cylAmp S A₂ q.2 q.1 * star (S.char μ q.1) * S.char μ q.2 := fun q => by
    have hprod := tsum_mul_tsum_of_summable_norm
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_cylAmp_term_le S A₁ q.1 q.2) (S.heat_summable A₁ hA₁))
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_cylAmp_term_le S A₂ q.2 q.1) (S.heat_summable A₂ hA₂))
    rw [show (∑' p : Λ × Λ, F p q) =
        (∑' p : Λ × Λ, ((Real.exp (-A₁ * S.casimir p.1) : ℂ) * S.char p.1 q.1 * star (S.char p.1 q.2)) *
          ((Real.exp (-A₂ * S.casimir p.2) : ℂ) * S.char p.2 q.2 * star (S.char p.2 q.1))) *
          (star (S.char μ q.1) * S.char μ q.2) from by
        rw [← tsum_mul_right]; exact tsum_congr fun p => by simp only [F]; ring, ← hprod]
    change cylAmp S A₁ q.1 q.2 * cylAmp S A₂ q.2 q.1 * (star (S.char μ q.1) * S.char μ q.2) = _; ring
  rw [show (∫ q : G × G, ∑' p : Λ × Λ, F p q ∂(S.μ.prod S.μ)) = torusPolyakovCorrNum S A₁ A₂ μ from by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_prod _ (hcont_tot.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]; rfl] at hhi
  refine hhi.congr_fun fun p => ?_
  have hexp : (Real.exp (-A₁ * S.casimir p.1) : ℂ) * (Real.exp (-A₂ * S.casimir p.2) : ℂ) =
      (Real.exp (-A₁ * S.casimir p.1 - A₂ * S.casimir p.2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hfac : F p = fun q =>
      (Real.exp (-A₁ * S.casimir p.1 - A₂ * S.casimir p.2) : ℂ) *
        ((star (S.char μ q.1) * star (S.char p.2 q.1) * S.char p.1 q.1) *
          (S.char μ q.2 * S.char p.2 q.2 * star (S.char p.1 q.2))) := funext fun q => by
    simp only [F, ← hexp]; ring
  rw [hfac, integral_const_mul,
    MeasureTheory.integral_prod_mul
      (f := fun U : G => star (S.char μ U) * star (S.char p.2 U) * S.char p.1 U)
      (g := fun V : G => S.char μ V * S.char p.2 V * star (S.char p.1 V)),
    ← fusionCoeff_star, mul_comm (star _)]
  rfl

/-- **Exact General-`G` Zero-Temperature Polyakov-Loop Correlator Limit on `T²`:**
for every gapped `CompactYM2DSystem`, every `μ : Λ`, and every `A₁ > 0`,
`torusPolyakovCorr S A₁ A₂ μ → exp(-A₁ C₂(μ))` as `A₂ → ∞`. -/
theorem tendsto_torusPolyakovCorr_zero_temp (S : CompactYM2DSystem G Λ) {lam₀ : Λ}
    (hvac : GappedVacuum S lam₀) {A₁ : ℝ} (hA₁ : 0 < A₁) (μ : Λ) :
    Tendsto (fun A₂ : ℝ => torusPolyakovCorr S A₁ A₂ μ) atTop
      (nhds (Real.exp (-A₁ * S.casimir μ) : ℂ)) := by
  obtain ⟨Δ, hΔ, hgap⟩ := hvac.exists_gap
  have hdom : Summable (fun p : Λ × Λ =>
      ((S.dim p.1 : ℝ) ^ 2 * Real.exp (-A₁ * S.casimir p.1)) *
        ((S.dim p.2 : ℝ) ^ 2 * Real.exp (-1 * S.casimir p.2)) * ((S.dim μ : ℝ) ^ 2)) :=
    ((S.heat_summable A₁ hA₁).mul_of_nonneg (S.heat_summable 1 zero_lt_one)
      (fun _ => by positivity) (fun _ => by positivity)).mul_right ((S.dim μ : ℝ) ^ 2)
  have hnum_sum : Tendsto
      (fun A₂ : ℝ => ∑' p : Λ × Λ,
        (Real.exp (-A₁ * S.casimir p.1 - A₂ * S.casimir p.2) : ℂ) *
          (fusionCoeff S μ p.2 p.1 * star (fusionCoeff S μ p.2 p.1)))
      atTop
      (nhds (∑' p : Λ × Λ, if p = (μ, lam₀) then (Real.exp (-A₁ * S.casimir μ) : ℂ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hdom (fun p => ?_) ?_
    · by_cases hp2 : p.2 = lam₀
      · rw [hp2, hvac.casimir_eq_zero, fusionCoeff_triv_mid S hvac.char_eq_one]
        by_cases hp1 : p.1 = μ
        · simp [show p = (μ, lam₀) from Prod.ext hp1 hp2]
        · simp [show p ≠ (μ, lam₀) from fun h => hp1 (congrArg Prod.fst h), Ne.symm hp1]
      · simp only [show p ≠ (μ, lam₀) from fun h => hp2 (congrArg Prod.snd h), ite_false]
        rw [show (fun A₂ : ℝ => (Real.exp (-A₁ * S.casimir p.1 - A₂ * S.casimir p.2) : ℂ) *
              (fusionCoeff S μ p.2 p.1 * star (fusionCoeff S μ p.2 p.1))) = fun A₂ =>
            ((Real.exp (-A₁ * S.casimir p.1) : ℂ) *
              (fusionCoeff S μ p.2 p.1 * star (fusionCoeff S μ p.2 p.1))) *
              (Real.exp (-A₂ * S.casimir p.2) : ℂ) from funext fun A₂ => by
          rw [show (Real.exp (-A₁ * S.casimir p.1 - A₂ * S.casimir p.2) : ℂ) =
              (Real.exp (-A₁ * S.casimir p.1) : ℂ) * (Real.exp (-A₂ * S.casimir p.2) : ℂ) from by
            rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring]; ring]
        simpa only [mul_zero] using (tendsto_exp_neg_mul_pos (lt_of_lt_of_le hΔ (hgap p.2 hp2))).const_mul _
    · refine eventually_atTop.mpr ⟨1, fun A₂ hA₂ p => ?_⟩
      have hd1 : (1 : ℝ) ≤ (S.dim p.1 : ℝ) ^ 2 := by
        have h : (1 : ℝ) ≤ (S.dim p.1 : ℝ) := Nat.one_le_cast.mpr (S.dim_pos p.1); nlinarith
      have hd2 : (1 : ℝ) ≤ (S.dim p.2 : ℝ) ^ 2 := by
        have h : (1 : ℝ) ≤ (S.dim p.2 : ℝ) := Nat.one_le_cast.mpr (S.dim_pos p.2); nlinarith
      have hexp : Real.exp (-A₁ * S.casimir p.1 - A₂ * S.casimir p.2) ≤
          Real.exp (-A₁ * S.casimir p.1) * Real.exp (-1 * S.casimir p.2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [S.casimir_nonneg p.2])
      have hfus : ‖fusionCoeff S μ p.2 p.1‖ * ‖fusionCoeff S μ p.2 p.1‖ ≤ (S.dim μ : ℝ) ^ 2 :=
        (mul_le_mul (norm_fusionCoeff_le S μ p.2 p.1) (norm_fusionCoeff_le S μ p.2 p.1)
          (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq (sq _).symm
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_star]
      calc Real.exp (-A₁ * S.casimir p.1 - A₂ * S.casimir p.2) *
            (‖fusionCoeff S μ p.2 p.1‖ * ‖fusionCoeff S μ p.2 p.1‖)
          ≤ (Real.exp (-A₁ * S.casimir p.1) * Real.exp (-1 * S.casimir p.2)) * (S.dim μ : ℝ) ^ 2 :=
            mul_le_mul hexp hfus (by positivity) (by positivity)
        _ ≤ (((S.dim p.1 : ℝ) ^ 2 * Real.exp (-A₁ * S.casimir p.1)) *
              ((S.dim p.2 : ℝ) ^ 2 * Real.exp (-1 * S.casimir p.2))) * (S.dim μ : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (le_mul_of_one_le_left (Real.exp_pos _).le hd1)
                (le_mul_of_one_le_left (Real.exp_pos _).le hd2) (Real.exp_pos _).le (by positivity))
              (by positivity)
  rw [tsum_ite_eq] at hnum_sum
  have hnum : Tendsto (fun A₂ : ℝ => torusPolyakovCorrNum S A₁ A₂ μ) atTop
      (nhds (Real.exp (-A₁ * S.casimir μ) : ℂ)) :=
    hnum_sum.congr' (eventually_atTop.mpr ⟨1, fun A₂ hA₂ =>
      (hasSum_torusPolyakovCorrNum S hA₁ (lt_of_lt_of_le zero_lt_one hA₂) μ).tsum_eq⟩)
  have hden : Tendsto (fun A₂ : ℝ => migdalWittenZ S 1 (A₁ + A₂)) atTop (nhds 1) :=
    (tendsto_migdalWittenZ_atTop S hvac 1).comp (tendsto_atTop_add_const_left _ A₁ tendsto_id)
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  exact hdiv

end TorusPolyakov

/-! ### 2. Exact `ℤ_N` Center-Symmetry Action & Vanishing for All-`N` `SU(N)` (`N ≥ 2`) -/

/-- Primitive `N`-th root of unity `exp(2π i / N)`. -/
def suNCenterPhase (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

private lemma suNCenterPhase_pow_N {N : ℕ} (hN : 1 ≤ N) : suNCenterPhase N ^ N = 1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [suNCenterPhase, ← Complex.exp_nat_mul,
    show (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I by field_simp [hN0],
    Complex.exp_two_pi_mul_I]

private lemma norm_suNCenterPhase (N : ℕ) : ‖suNCenterPhase N‖ = 1 := by
  rw [suNCenterPhase,
    show 2 * (Real.pi : ℂ) * Complex.I / (N : ℂ) = (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Generator `z_N = exp(2π i / N) • I_N ∈ CompactSU N` of the center `ℤ_N ⊂ SU(N)`. -/
def suNCenterGen (N : ℕ) (hN : 2 ≤ N) : CompactSU N :=
  ⟨suNCenterPhase N • (1 : Matrix (Fin N) (Fin N) ℂ), by
    refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, Complex.star_def, Complex.conj_mul',
        norm_suNCenterPhase]; simp
    · change (suNCenterPhase N • (1 : Matrix (Fin N) (Fin N) ℂ)).det = 1
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, suNCenterPhase_pow_N (by omega)]⟩

private lemma extMat_smul (N k : ℕ) (c : ℂ) (U : Matrix (Fin N) (Fin N) ℂ) :
    extMat N k (c • U) = c ^ k • extMat N k U := by
  ext S T
  let M : Matrix (Fin k) (Fin k) ℂ :=
    fun a b => U (S.1.orderEmbOfFin S.2 a) (T.1.orderEmbOfFin T.2 b)
  change (c • M).det = c ^ k * M.det
  rw [Matrix.det_smul, Fintype.card_fin]

private lemma tensorGroupMat_smul {N : ℕ} (ks : List ℕ) (c : ℂ) (U : Matrix (Fin N) (Fin N) ℂ) :
    tensorGroupMat ks (c • U) = c ^ ks.sum • tensorGroupMat ks U := by
  ext α β
  simp only [tensorGroupMat, Matrix.smul_apply, smul_eq_mul, extMat_smul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hsum : (∑ r : Fin ks.length, ks.get r) = ks.sum := by
    rw [← List.sum_ofFn]; congr 1; exact List.ofFn_get ks
  rw [hsum]

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma suNFundFactors_sum {N : ℕ} (hN : 2 ≤ N) {lam : Fin N → ℕ}
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) :
    (suNFundFactors N lam).sum = ∑ i : Fin N, lam i := by
  unfold suNFundFactors
  rw [list_sum_flatMap]; simp_rw [List.sum_replicate, smul_eq_mul]; rw [← Fin.sum_univ_def]
  let f : ℕ → ℕ := fun k => if h : k < N then lam ⟨k, h⟩ else 0
  have htel : ∀ m : ℕ, m ≤ N - 1 →
      (∑ j ∈ Finset.range m, (f j - f (j + 1)) * (j + 1)) + m * f m =
        ∑ i ∈ Finset.range m, f i := fun m => by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hle : f (m + 1) ≤ f m := by
        simp only [f, show m + 1 < N by omega, show m < N by omega, ↓reduceDIte]
        exact hlam.1 (Fin.mk_le_mk.mpr (Nat.le_succ m))
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hih := ih (by omega)
      have hstep : (f m - f (m + 1)) * (m + 1) + (m + 1) * f (m + 1) = m * f m + f m := by
        zify [hle]; ring
      omega
  have hL : (∑ j : Fin (N - 1), (lam ⟨j.1, by omega⟩ - lam ⟨j.1 + 1, by omega⟩) * (j.1 + 1)) =
      ∑ j ∈ Finset.range (N - 1), (f j - f (j + 1)) * (j + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (f j - f (j + 1)) * (j + 1)) (N - 1)]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [f, show j.1 < N by omega, show j.1 + 1 < N by omega, ↓reduceDIte]
  have hR : (∑ i : Fin N, lam i) = ∑ i ∈ Finset.range (N - 1), f i := by
    rw [show (∑ i : Fin N, lam i) = ∑ i ∈ Finset.range N, f i from by
      rw [← Fin.sum_univ_eq_sum_range f N]
      exact Finset.sum_congr rfl fun i _ => by simp only [f, i.isLt, ↓reduceDIte],
      show N = (N - 1) + 1 by omega, Finset.sum_range_succ]
    simp [f, show N - 1 < N by omega, hlam.2]
  have hfin := htel (N - 1) le_rfl
  have hfL : f (N - 1) = 0 := by simp [f, show N - 1 < N by omega, hlam.2]
  rw [hfL, mul_zero, add_zero] at hfin
  rw [hL, hR, hfin]

/-- **Exact `ℤ_N` Center Action on All-`N` `SU(N)` Irreducible Characters:**
multiplying `U ∈ CompactSU N` by `z_N = exp(2π i / N) • I_N` scales `char lam U` by
`exp(2π i (nAlity N lam.val).val / N)`. -/
theorem suN_char_center_mul {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (U : CompactSU N) :
    (suNYM2DSystem N hN).char lam (suNCenterGen N hN * U) =
      Complex.exp (2 * Real.pi * Complex.I * ((nAlity N lam.val).val : ℂ) / (N : ℂ)) *
        (suNYM2DSystem N hN).char lam U := by
  have hmul_val : (suNCenterGen N hN * U).1 = suNCenterPhase N • U.1 := by
    change (suNCenterPhase N • (1 : Matrix (Fin N) (Fin N) ℂ)) * U.1 = _
    rw [Matrix.smul_mul, one_mul]
  have hrep : suNGroupIrrep N hN lam.val (lam.dom hN) (suNCenterGen N hN * U) =
      (suNCenterPhase N ^ (∑ i : Fin N, lam.val i)) •
        suNGroupIrrep N hN lam.val (lam.dom hN) U := by
    refine LinearMap.ext fun v => Subtype.ext <| WithLp.ofLp_injective 2 ?_
    change tensorGroupMat (suNFundFactors N lam.val) (suNCenterGen N hN * U).1 *ᵥ v.1.ofLp =
      suNCenterPhase N ^ (∑ i : Fin N, lam.val i) •
        (tensorGroupMat (suNFundFactors N lam.val) U.1 *ᵥ v.1.ofLp)
    rw [hmul_val, tensorGroupMat_smul, suNFundFactors_sum hN (lam.dom hN), Matrix.smul_mulVec]
  have hpow : suNCenterPhase N ^ (∑ i : Fin N, lam.val i) =
      Complex.exp (2 * Real.pi * Complex.I * ((nAlity N lam.val).val : ℂ) / (N : ℂ)) := by
    have : NeZero N := ⟨by omega⟩
    have hdiv : (∑ i : Fin N, lam.val i) =
        N * ((∑ i : Fin N, lam.val i) / N) + (nAlity N lam.val).val := by
      unfold nAlity; rw [ZMod.val_natCast]; exact (Nat.div_add_mod _ N).symm
    rw [hdiv, pow_add, pow_mul, suNCenterPhase_pow_N (by omega), one_pow, one_mul,
      suNCenterPhase, ← Complex.exp_nat_mul]
    congr 1; ring
  change LinearMap.trace ℂ _ (suNGroupIrrep N hN lam.val (lam.dom hN) (suNCenterGen N hN * U)) = _
  rw [hrep, map_smul, smul_eq_mul, hpow]; rfl

/-- **Exact `ℤ_N` `N`-ality Selection Rule for All-`N` `SU(N)` Fusion Multiplicities:**
if `nAlity μ + nAlity lam₁ ≠ nAlity lam₂` in `ZMod N`, then `fusionCoeff (suNYM2DSystem N hN) μ lam₁ lam₂ = 0`. -/
theorem suN_fusionCoeff_eq_zero_of_nAlity_ne {N : ℕ} (hN : 2 ≤ N) {μ lam₁ lam₂ : SUNDomPart N}
    (hne : nAlity N μ.val + nAlity N lam₁.val ≠ nAlity N lam₂.val) :
    fusionCoeff (suNYM2DSystem N hN) μ lam₁ lam₂ = 0 := by
  have : NeZero N := ⟨by omega⟩
  have := (suNYM2DSystem N hN).μ_left
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let r : ZMod N := nAlity N μ.val + nAlity N lam₁.val - nAlity N lam₂.val
  have hr : r ≠ 0 := sub_ne_zero.mpr hne
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) / (N : ℂ))
  have hshift : fusionCoeff (suNYM2DSystem N hN) μ lam₁ lam₂ =
      ζ * fusionCoeff (suNYM2DSystem N hN) μ lam₁ lam₂ := by
    unfold fusionCoeff
    conv_lhs => rw [← integral_mul_left_eq_self _ (suNCenterGen N hN)]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [suN_char_center_mul hN μ U, suN_char_center_mul hN lam₁ U, suN_char_center_mul hN lam₂ U,
      star_mul']
    have hstar : star (Complex.exp (2 * Real.pi * Complex.I * ((nAlity N lam₂.val).val : ℂ) / (N : ℂ))) =
        Complex.exp (-2 * Real.pi * Complex.I * ((nAlity N lam₂.val).val : ℂ) / (N : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]; ring
    rw [hstar]
    have hphase : Complex.exp (2 * Real.pi * Complex.I * ((nAlity N μ.val).val : ℂ) / (N : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((nAlity N lam₁.val).val : ℂ) / (N : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((nAlity N lam₂.val).val : ℂ) / (N : ℂ)) = ζ := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have hmod : (r.val : ℤ) ≡
          ((nAlity N μ.val).val : ℤ) + ((nAlity N lam₁.val).val : ℤ) - ((nAlity N lam₂.val).val : ℤ)
            [ZMOD (N : ℤ)] := by rw [← ZMod.intCast_eq_intCast_iff]; push_cast; simp [r]
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
      have hqC : ((nAlity N μ.val).val : ℂ) + ((nAlity N lam₁.val).val : ℂ) -
          ((nAlity N lam₂.val).val : ℂ) = (r.val : ℂ) + (N : ℂ) * (q : ℂ) := by
        have hq' : ((nAlity N μ.val).val : ℂ) + ((nAlity N lam₁.val).val : ℂ) -
            ((nAlity N lam₂.val).val : ℂ) - (r.val : ℂ) = (N : ℂ) * (q : ℂ) := by exact_mod_cast hq
        linear_combination hq'
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((nAlity N μ.val).val : ℂ) / (N : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * ((nAlity N lam₁.val).val : ℂ) / (N : ℂ) +
            -2 * (Real.pi : ℂ) * Complex.I * ((nAlity N lam₂.val).val : ℂ) / (N : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * (r.val : ℂ) / (N : ℂ) + (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) from by
          rw [show 2 * (Real.pi : ℂ) * Complex.I * ((nAlity N μ.val).val : ℂ) / (N : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * ((nAlity N lam₁.val).val : ℂ) / (N : ℂ) +
              -2 * (Real.pi : ℂ) * Complex.I * ((nAlity N lam₂.val).val : ℂ) / (N : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I * (((nAlity N μ.val).val : ℂ) +
                ((nAlity N lam₁.val).val : ℂ) - ((nAlity N lam₂.val).val : ℂ)) / (N : ℂ) from by ring, hqC]
          field_simp [hN0],
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [← hphase]; ring
  have hζ1 : ζ ≠ 1 := by
    intro h1; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have heq : ((r.val : ℂ) / (N : ℂ)) = (m : ℂ) := mul_right_cancel₀ h2pi <| by
      calc ((r.val : ℂ) / (N : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)
          = 2 * (Real.pi : ℂ) * Complex.I * (r.val : ℂ) / (N : ℂ) := by ring
        _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
    have hmulZ : (r.val : ℤ) = m * (N : ℤ) := by
      exact_mod_cast (by have := congrArg (· * (N : ℂ)) heq; rwa [div_mul_cancel₀ _ hN0] at this : (r.val : ℂ) = (m : ℂ) * (N : ℂ))
    have hr_pos : 0 < r.val := Nat.pos_of_ne_zero fun h => hr ((ZMod.val_eq_zero r).mp h)
    have hltZ : (0 : ℤ) < (r.val : ℤ) ∧ (r.val : ℤ) < (N : ℤ) := by have := ZMod.val_lt r; omega
    have hm_pos : 0 < m := by nlinarith
    nlinarith
  exact (mul_eq_zero.mp (by linear_combination hshift :
    (1 - ζ) * fusionCoeff (suNYM2DSystem N hN) μ lam₁ lam₂ = 0)).resolve_left (sub_ne_zero.mpr hζ1.symm)

/-- Diagonal `N`-ality vanishing: if `nAlity N μ.val ≠ 0`, then `fusionCoeff (suNYM2DSystem N hN) μ lam lam = 0`. -/
theorem suN_fusionCoeff_diag_eq_zero_of_nAlity_ne_zero {N : ℕ} (hN : 2 ≤ N)
    {μ : SUNDomPart N} (hμ : nAlity N μ.val ≠ 0) (lam : SUNDomPart N) :
    fusionCoeff (suNYM2DSystem N hN) μ lam lam = 0 :=
  suN_fusionCoeff_eq_zero_of_nAlity_ne hN (by simpa using hμ)

/-- **Exact `ℤ_N` 1-Form Center-Symmetry Vanishing Theorem for Handle (Polyakov) Wilson Loops:**
for every `N ≥ 2`, every genus `g ≥ 1`, every area `A > 0`, and every representation `μ` with
nonzero `N`-ality, `handleWilsonLoop (suNYM2DSystem N hN) g A μ = 0` identically. -/
theorem suN_handleWilsonLoop_eq_zero_of_nAlity_ne_zero {N : ℕ} (hN : 2 ≤ N) {g : ℕ} (hg : 1 ≤ g)
    {A : ℝ} (hA : 0 < A) {μ : SUNDomPart N} (hμ : nAlity N μ.val ≠ 0) :
    handleWilsonLoop (suNYM2DSystem N hN) g A μ = 0 := by
  have hnum : handleWilsonLoopNum (suNYM2DSystem N hN) g A μ = 0 :=
    ((hasSum_handleWilsonLoopNum (suNYM2DSystem N hN) hg hA μ).congr_fun fun lam => by
      rw [suN_fusionCoeff_diag_eq_zero_of_nAlity_ne_zero hN hμ lam, mul_zero]).unique hasSum_zero
  rw [handleWilsonLoop, hnum, zero_div]

/-- Exact vanishing of the fundamental quark Polyakov loop on every genus-`g` (`g ≥ 1`) surface
for all `N ≥ 2`. -/
theorem suN_handleWilsonLoop_fund_eq_zero {N : ℕ} (hN : 2 ≤ N) {g : ℕ} (hg : 1 ≤ g)
    {A : ℝ} (hA : 0 < A) :
    handleWilsonLoop (suNYM2DSystem N hN) g A (fundDomPart hN) = 0 := by
  have : Fact (1 < N) := ⟨by omega⟩
  refine suN_handleWilsonLoop_eq_zero_of_nAlity_ne_zero hN hg hA ?_
  change nAlity N (fundPart N) ≠ 0
  rw [nAlity_fund (by omega)]
  exact one_ne_zero

/-- Contrast for zero-`N`-ality adjoint spin-1 representation of `SU(2)`:
`fusionCoeff su2YM2DSystem 2 n n = if n = 0 then 0 else 1` and
`handleWilsonLoop su2YM2DSystem g A 2 ≠ 0` for every `g ≥ 1` and `A > 0`. -/
theorem su2_handleWilsonLoop_adj_ne_zero {g : ℕ} (hg : 1 ≤ g) {A : ℝ} (hA : 0 < A) :
    handleWilsonLoop su2YM2DSystem g A 2 ≠ 0 := by
  have hfus (n : ℕ) : fusionCoeff su2YM2DSystem 2 n n = if n = 0 then (0 : ℂ) else 1 := by
    unfold fusionCoeff
    have hcast : ∫ U : CompactSU 2, ((su2CharOnGroup 2 U * su2CharOnGroup n U * su2CharOnGroup n U : ℝ) : ℂ) ∂su2HaarMeasure =
        ((∫ U : CompactSU 2, su2CharOnGroup 2 U * su2CharOnGroup n U * su2CharOnGroup n U ∂su2HaarMeasure : ℝ) : ℂ) := integral_ofReal
    rw [show (fun U : CompactSU 2 => su2YM2DSystem.char 2 U * su2YM2DSystem.char n U * star (su2YM2DSystem.char n U)) =
          fun U => ((su2CharOnGroup 2 U * su2CharOnGroup n U * su2CharOnGroup n U : ℝ) : ℂ) from
        funext fun U => by simp [su2YM2DSystem], show su2YM2DSystem.μ = su2HaarMeasure from rfl, hcast,
      integral_su2CharOnGroup_triple 2 n n]
    by_cases hn : n = 0
    · subst hn; simp [show ¬ su2ClebschGordanAllowed 2 0 0 from fun ⟨h1, h2, _⟩ => by omega]
    · simp [hn, show su2ClebschGordanAllowed 2 n n from ⟨by omega, by omega, ⟨n + 1, by omega⟩⟩]
  have hsum_real : HasSum
      (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * su2Casimir n) * (if n = 0 then (0 : ℝ) else 1))
      (handleWilsonLoopNum su2YM2DSystem g A 2).re :=
    (Complex.reCLM.hasSum ((hasSum_handleWilsonLoopNum su2YM2DSystem hg hA 2).congr_fun fun n => by rw [hfus n])).congr_fun fun n => by
      simp only [Complex.reCLM_apply, su2YM2DSystem]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ite_false, mul_one]; rw [← Complex.ofReal_natCast, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hpos : 0 < (handleWilsonLoopNum su2YM2DSystem g A 2).re := by
    have hle := hsum_real.summable.le_tsum 1 fun n _ => by
      by_cases hn : n = 0 <;> [simp [hn]; (simp only [hn, ite_false, mul_one]; positivity)]
    rw [hsum_real.tsum_eq] at hle
    exact lt_of_lt_of_le (by simp only [one_ne_zero, ite_false, mul_one]; positivity) hle
  exact div_ne_zero (fun h0 => by rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos)
    (migdalWittenZ_ne_zero_of_mem su2YM2DSystem g hA 0)

/-! ### 3. Unconditional Instantiations on All-`N` `SU(N)`, `SU(2)`, and `U(1)` & Master Theorem -/

/-- Unique gapped vacuum witness for `suNYM2DSystem N hN` (`N ≥ 2`), with exact Casimir gap
`Δ = (N² - 1) / (2 N) > 0`. -/
theorem gappedVacuum_suN {N : ℕ} (hN : 2 ≤ N) : GappedVacuum (suNYM2DSystem N hN) 0 where
  dim_eq_one := Nat.cast_injective (R := ℝ) <|
    (suNYM2DSystem_dim_cast hN 0).trans (by simpa using suNWeylDimReal_zero N)
  char_eq_one U := by
    change LinearMap.trace ℂ _ (suNGroupIrrep N hN 0 ((0 : SUNDomPart N).dom hN) U) = 1
    rw [← suNSchurClassFn_eq_irrep_char hN 0 ((0 : SUNDomPart N).dom hN) U]
    exact suNSchurClassFn_zero hN U
  casimir_eq_zero := suNCasimir_zero N
  exists_gap := ⟨((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)), by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_pos (by nlinarith) (by positivity),
    fun lam hne => (suNCasimir_fund hN) ▸ suNCasimir_ge_fund_of_ne_zero hN hne⟩

/-- Unique gapped vacuum witness for `su2YM2DSystem` (`Δ = 3 / 4`). -/
theorem gappedVacuum_su2 : GappedVacuum su2YM2DSystem 0 where
  dim_eq_one := rfl
  char_eq_one U := by simp [su2YM2DSystem, su2CharOnGroup_zero]
  casimir_eq_zero := by simp [su2YM2DSystem, su2Casimir]
  exists_gap := ⟨3 / 4, by norm_num, fun n hn => by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    change (3 / 4 : ℝ) ≤ su2Casimir n
    unfold su2Casimir; nlinarith⟩

/-- Unique gapped vacuum witness for `u1YM2DSystem` (`Δ = 1 / 2`). -/
theorem gappedVacuum_u1 : GappedVacuum u1YM2DSystem 0 where
  dim_eq_one := rfl
  char_eq_one U := by simp [u1YM2DSystem]
  casimir_eq_zero := by simp [u1YM2DSystem]
  exists_gap := ⟨1 / 2, by norm_num, fun n hn => by
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    change (1 / 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2
    nlinarith [sq_abs (n : ℝ)]⟩

/-- **Exact All-`N` `SU(N)` `S² → ℝ²` Continuum Confinement Area Law Limit:**
for every `N ≥ 2`, `A₁ > 0`, and `μ : SUNDomPart N`,
`sepWilsonLoop (suNYM2DSystem N hN) 0 0 A₁ A₂ μ → suNWeylDimReal N μ.val * exp(-A₁ C₂(μ))`. -/
theorem tendsto_suN_wilsonLoop_S2_plane {N : ℕ} (hN : 2 ≤ N) {A₁ : ℝ} (hA₁ : 0 < A₁)
    (μ : SUNDomPart N) :
    Tendsto (fun A₂ : ℝ => sepWilsonLoop (suNYM2DSystem N hN) 0 0 A₁ A₂ μ) atTop
      (nhds ((suNWeylDimReal N μ.val : ℂ) * (Real.exp (-A₁ * suNCasimir N μ.val) : ℂ))) := by
  have h := tendsto_sepWilsonLoop_S2_plane (suNYM2DSystem N hN) (gappedVacuum_suN hN) hA₁ μ
  rwa [← Complex.ofReal_natCast, suNYM2DSystem_dim_cast hN μ] at h

/-- Exact all-`N` `SU(N)` `T²` zero-temperature Polyakov-loop correlator limit. -/
theorem tendsto_suN_torusPolyakovCorr_zero_temp {N : ℕ} (hN : 2 ≤ N) {A₁ : ℝ} (hA₁ : 0 < A₁)
    (μ : SUNDomPart N) :
    Tendsto (fun A₂ : ℝ => torusPolyakovCorr (suNYM2DSystem N hN) A₁ A₂ μ) atTop
      (nhds (Real.exp (-A₁ * suNCasimir N μ.val) : ℂ)) :=
  tendsto_torusPolyakovCorr_zero_temp (suNYM2DSystem N hN) (gappedVacuum_suN hN) hA₁ μ

/-- Exact `SU(2)` `S² → ℝ²` area law and `T²` zero-temperature Polyakov-loop limits. -/
theorem tendsto_su2_wilsonLoop_and_polyakov {A₁ : ℝ} (hA₁ : 0 < A₁) (n : ℕ) :
    Tendsto (fun A₂ : ℝ => sepWilsonLoop su2YM2DSystem 0 0 A₁ A₂ n) atTop
      (nhds (((n + 1 : ℕ) : ℂ) * (Real.exp (-A₁ * su2Casimir n) : ℂ))) ∧
    Tendsto (fun A₂ : ℝ => torusPolyakovCorr su2YM2DSystem A₁ A₂ n) atTop
      (nhds (Real.exp (-A₁ * su2Casimir n) : ℂ)) :=
  ⟨tendsto_sepWilsonLoop_S2_plane su2YM2DSystem gappedVacuum_su2 hA₁ n,
   tendsto_torusPolyakovCorr_zero_temp su2YM2DSystem gappedVacuum_su2 hA₁ n⟩

/-- Exact `U(1)` `S² → ℝ²` area law and `T²` zero-temperature Polyakov-loop limits. -/
theorem tendsto_u1_wilsonLoop_and_polyakov {A₁ : ℝ} (hA₁ : 0 < A₁) (q : ℤ) :
    Tendsto (fun A₂ : ℝ => sepWilsonLoop u1YM2DSystem 0 0 A₁ A₂ q) atTop
      (nhds (Real.exp (-A₁ * ((q : ℝ) ^ 2 / 2)) : ℂ)) ∧
    Tendsto (fun A₂ : ℝ => torusPolyakovCorr u1YM2DSystem A₁ A₂ q) atTop
      (nhds (Real.exp (-A₁ * ((q : ℝ) ^ 2 / 2)) : ℂ)) :=
  ⟨by simpa only [u1YM2DSystem, Nat.cast_one, one_mul] using
      tendsto_sepWilsonLoop_S2_plane u1YM2DSystem gappedVacuum_u1 hA₁ q,
   tendsto_torusPolyakovCorr_zero_temp u1YM2DSystem gappedVacuum_u1 hA₁ q⟩

/-- **Master Theorem for General Compact Lie Group Continuum Wilson Loops on `Σ_g`, `S²`, and `T²`:**
bundles the uniform fusion-multiplicity bound, exact separating and non-separating handle Wilson
loop formulas, exact `ℤ_N` 1-form center-symmetry vanishing for all nonzero-`N`-ality `SU(N)`
handle loops (contrasted with trivial and `SU(2)` adjoint loops), and exact `S² → ℝ²` and `T²`
zero-temperature limits unconditionally on all-`N` `SU(N)` (`N ≥ 2`), `SU(2)`, and `U(1)`. -/
theorem yang_mills_2d_general_genus_wilson_loops_master :
    (∀ {N : ℕ} (hN : 2 ≤ N) (μ lam₁ lam₂ : SUNDomPart N),
      ‖fusionCoeff (suNYM2DSystem N hN) μ lam₁ lam₂‖ ≤ ((suNYM2DSystem N hN).dim μ : ℝ)) ∧
    (∀ {N : ℕ} (hN : 2 ≤ N) (g₁ g₂ : ℕ) {A₁ A₂ : ℝ}, 0 < A₁ → 0 < A₂ →
      sepWilsonLoop (suNYM2DSystem N hN) g₁ g₂ A₁ A₂ 0 = 1) ∧
    (∀ {N : ℕ} (hN : 2 ≤ N) {A₁ : ℝ}, 0 < A₁ → ∀ μ : SUNDomPart N,
      Tendsto (fun A₂ : ℝ => sepWilsonLoop (suNYM2DSystem N hN) 0 0 A₁ A₂ μ) atTop
        (nhds ((suNWeylDimReal N μ.val : ℂ) * (Real.exp (-A₁ * suNCasimir N μ.val) : ℂ)))) ∧
    (∀ {N : ℕ} (hN : 2 ≤ N) {g : ℕ}, 1 ≤ g → ∀ {A : ℝ}, 0 < A →
      (∀ μ : SUNDomPart N, nAlity N μ.val ≠ 0 →
        handleWilsonLoop (suNYM2DSystem N hN) g A μ = 0) ∧
      handleWilsonLoop (suNYM2DSystem N hN) g A (fundDomPart hN) = 0 ∧
      handleWilsonLoop (suNYM2DSystem N hN) g A 0 = 1) ∧
    (∀ {g : ℕ}, 1 ≤ g → ∀ {A : ℝ}, 0 < A → handleWilsonLoop su2YM2DSystem g A 2 ≠ 0) ∧
    (∀ {N : ℕ} (hN : 2 ≤ N) {A₁ : ℝ}, 0 < A₁ → ∀ μ : SUNDomPart N,
      Tendsto (fun A₂ : ℝ => torusPolyakovCorr (suNYM2DSystem N hN) A₁ A₂ μ) atTop
        (nhds (Real.exp (-A₁ * suNCasimir N μ.val) : ℂ))) ∧
    (∀ {A₁ : ℝ}, 0 < A₁ →
      (∀ n : ℕ,
        Tendsto (fun A₂ : ℝ => sepWilsonLoop su2YM2DSystem 0 0 A₁ A₂ n) atTop
          (nhds (((n + 1 : ℕ) : ℂ) * (Real.exp (-A₁ * su2Casimir n) : ℂ))) ∧
        Tendsto (fun A₂ : ℝ => torusPolyakovCorr su2YM2DSystem A₁ A₂ n) atTop
          (nhds (Real.exp (-A₁ * su2Casimir n) : ℂ))) ∧
      (∀ q : ℤ,
        Tendsto (fun A₂ : ℝ => sepWilsonLoop u1YM2DSystem 0 0 A₁ A₂ q) atTop
          (nhds (Real.exp (-A₁ * ((q : ℝ) ^ 2 / 2)) : ℂ)) ∧
        Tendsto (fun A₂ : ℝ => torusPolyakovCorr u1YM2DSystem A₁ A₂ q) atTop
          (nhds (Real.exp (-A₁ * ((q : ℝ) ^ 2 / 2)) : ℂ)))) :=
  ⟨fun {_} hN μ lam₁ lam₂ => norm_fusionCoeff_le (suNYM2DSystem _ hN) μ lam₁ lam₂,
   fun {_} hN g₁ g₂ {_ _} hA₁ hA₂ => sepWilsonLoop_triv (suNYM2DSystem _ hN)
     (gappedVacuum_suN hN).char_eq_one g₁ g₂ hA₁ hA₂,
   fun {_} hN {_} hA₁ μ => tendsto_suN_wilsonLoop_S2_plane hN hA₁ μ,
   fun {_} hN {_} hg {_} hA =>
     ⟨fun _ hμ => suN_handleWilsonLoop_eq_zero_of_nAlity_ne_zero hN hg hA hμ,
      suN_handleWilsonLoop_fund_eq_zero hN hg hA,
      handleWilsonLoop_triv (suNYM2DSystem _ hN) (gappedVacuum_suN hN).char_eq_one hg hA⟩,
   fun {_} hg {_} hA => su2_handleWilsonLoop_adj_ne_zero hg hA,
   fun {_} hN {_} hA₁ μ => tendsto_suN_torusPolyakovCorr_zero_temp hN hA₁ μ,
   fun {_} hA₁ => ⟨fun n => tendsto_su2_wilsonLoop_and_polyakov hA₁ n,
     fun q => tendsto_u1_wilsonLoop_and_polyakov hA₁ q⟩⟩

end
end EverythingIsALie.YangMills2D.GeneralGenusWilsonLoops
