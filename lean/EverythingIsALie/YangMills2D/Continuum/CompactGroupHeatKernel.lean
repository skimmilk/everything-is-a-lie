/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.CompactGroupBase
import EverythingIsALie.YangMills2D.Geometry.SU2MigdalWitten

/-!
# General Compact Lie Group 2D Continuum Heat-Kernel Yang–Mills & Area-Dependent 2D TQFT

Builds on `YangMills2DCompactGroupBase` to establish the general compact topological group `(G, μ)`
continuum 2D Yang–Mills engine and area-dependent Atiyah–Segal 2D TQFT:

1. **General Compact-Group 2D Continuum Yang–Mills Engine (`CompactYM2DSystem G Λ`):**
   defines the continuum heat kernel `heatKernelG S t U`, proves continuity, conjugation invariance,
   exact convolution semigroup law `K_{t₁} * K_{t₂} = K_{t₁ + t₂}`, finite-subdivision invariance
   on `Σ_g`, and the general-`G` Migdal–Witten formula
   `migdalWittenZ S g A = ∑' l, (dim l)^{2 - 2g} exp(-A C₂(l))` for all `g : ℕ`, `A > 0`.
2. **Exact Area-Dependent 2D TQFT (Atiyah–Segal Gluing):**
   defines disk caps `diskAmp`, cylinder propagators `cylAmp`, and pair-of-pants amplitudes
   `pantsAmp`, and proves exact Haar circle-gluing laws for cylinder+cylinder, cylinder+disk,
   disk+disk = `S²`, cylinder trace = `T²`, pants+disk = cylinder, and pants+pants along three
   circles = `Σ₂`.
3. **Concrete Witness (`su2YM2DSystem`):**
   instantiates `CompactYM2DSystem (CompactSU 2) ℕ` from `su2HaarMeasure`, `su2CharOnGroup`, and
   `su2Casimir`, recovering `migdalWittenZ su2YM2DSystem g A = (heatKernelPartition g A : ℂ)`.
-/

namespace EverythingIsALie.YangMills2D.CompactGroup
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.CompactLie
open MeasureTheory EverythingIsALie.Lie EverythingIsALie.CompactLie.LieGeneralHaar
open EverythingIsALie.LatticeGauge.SU2Temporal EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.YangMills2D.SU2
noncomputable section

private lemma exp_mul_exp_add (A₁ A₂ c : ℝ) :
    (Real.exp (-A₁ * c) : ℂ) * (Real.exp (-A₂ * c) : ℂ) = (Real.exp (-(A₁ + A₂) * c) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring

/-! ### 1. General Compact-Group 2D Heat Kernel, Semigroup Law, and Migdal–Witten Formula -/

section System

variable {G Λ : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Countable Λ] [DecidableEq Λ]

private lemma CompactYM2DSystem.summable_dim_exp_mul_dim (S : CompactYM2DSystem G Λ) {t : ℝ} (ht : 0 < t) :
    Summable fun l : Λ => ‖(S.dim l : ℂ) * (Real.exp (-t * S.casimir l) : ℂ)‖ * (S.dim l : ℝ) :=
  (S.heat_summable t ht).congr fun l => by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; ring

private lemma CompactYM2DSystem.summable_exp_char_mul_dim (S : CompactYM2DSystem G Λ)
    {t : ℝ} (ht : 0 < t) (U : G) :
    Summable fun l : Λ => ‖(Real.exp (-t * S.casimir l) : ℂ) * S.char l U‖ * (S.dim l : ℝ) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun l => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-t * S.casimir l) * ‖S.char l U‖ * (S.dim l : ℝ)
        ≤ Real.exp (-t * S.casimir l) * (S.dim l : ℝ) * (S.dim l : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (S.char_norm_le l U) (Real.exp_pos _).le) (Nat.cast_nonneg _)
      _ = (S.dim l : ℝ) ^ 2 * Real.exp (-t * S.casimir l) := by ring) (S.heat_summable t ht)

private lemma CompactYM2DSystem.summable_pants_coeff_mul_dim (S : CompactYM2DSystem G Λ)
    {t : ℝ} (ht : 0 < t) (U V : G) :
    Summable fun l : Λ =>
      ‖(S.dim l : ℂ)⁻¹ * (Real.exp (-t * S.casimir l) : ℂ) * S.char l U * S.char l V‖ * (S.dim l : ℝ) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun l => by
    have hd_pos : (0 : ℝ) < (S.dim l : ℝ) := Nat.cast_pos.mpr (S.dim_pos l)
    rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h12 : ‖S.char l U‖ * ‖S.char l V‖ ≤ (S.dim l : ℝ) * (S.dim l : ℝ) :=
      mul_le_mul (S.char_norm_le l U) (S.char_norm_le l V) (norm_nonneg _) hd_pos.le
    calc (S.dim l : ℝ)⁻¹ * Real.exp (-t * S.casimir l) * ‖S.char l U‖ * ‖S.char l V‖ * (S.dim l : ℝ)
        = ((S.dim l : ℝ)⁻¹ * (S.dim l : ℝ)) * Real.exp (-t * S.casimir l) * (‖S.char l U‖ * ‖S.char l V‖) := by ring
      _ ≤ 1 * Real.exp (-t * S.casimir l) * ((S.dim l : ℝ) * (S.dim l : ℝ)) := by
          rw [inv_mul_cancel₀ hd_pos.ne']; exact mul_le_mul_of_nonneg_left h12 (by positivity)
      _ = (S.dim l : ℝ) ^ 2 * Real.exp (-t * S.casimir l) := by ring) (S.heat_summable t ht)

/-- Continuum 2D heat kernel `K_t(U) = ∑' l, (dim l) exp(-t C₂(l)) χ_l(U)` on `G`. -/
def heatKernelG (S : CompactYM2DSystem G Λ) (t : ℝ) (U : G) : ℂ :=
  ∑' l : Λ, (S.dim l : ℂ) * (Real.exp (-t * S.casimir l) : ℂ) * S.char l U

theorem hasSum_heatKernelG (S : CompactYM2DSystem G Λ) {t : ℝ} (ht : 0 < t) (U : G) :
    HasSum (fun l : Λ => (S.dim l : ℂ) * (Real.exp (-t * S.casimir l) : ℂ) * S.char l U)
      (heatKernelG S t U) := by
  refine (Summable.of_norm_bounded (S.heat_summable t ht) fun l => ?_).hasSum
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left (S.char_norm_le l U) (by positivity)).trans_eq (by ring)

theorem continuous_heatKernelG (S : CompactYM2DSystem G Λ) {t : ℝ} (ht : 0 < t) :
    Continuous (heatKernelG S t) :=
  continuous_tsum (fun l => continuous_const.mul (S.char_cont l)) (S.heat_summable t ht) fun l U => by
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (S.char_norm_le l U) (by positivity)).trans_eq (by ring)

theorem heatKernelG_conj (S : CompactYM2DSystem G Λ) (t : ℝ) (U V : G) :
    heatKernelG S t (V * U * V⁻¹) = heatKernelG S t U := by
  simp only [heatKernelG, S.char_conj]

theorem heatKernelG_inv (S : CompactYM2DSystem G Λ) (t : ℝ) (U : G) :
    heatKernelG S t U⁻¹ = star (heatKernelG S t U) := by
  rw [heatKernelG, heatKernelG, Complex.star_def, Complex.conj_tsum]
  congr 1; funext l
  rw [S.char_inv, Complex.star_def, map_mul, map_mul, Complex.conj_natCast, Complex.conj_ofReal]

/-- Haar group convolution `(f₁ * f₂)(U) = ∫ V, f₁(U V⁻¹) f₂(V) dμ(V)` on `G`. -/
def convG (μ : Measure G) (f₁ f₂ : G → ℂ) (U : G) : ℂ :=
  ∫ V : G, f₁ (U * V⁻¹) * f₂ V ∂μ

/-- Left-folded convolution of a nonempty list of plaquette weights on `G`. -/
def convListG (μ : Measure G) (f₀ : G → ℂ) (fs : List (G → ℂ)) : G → ℂ :=
  fs.foldl (convG μ) f₀

/-- **Exact general-`G` heat-kernel semigroup / convolution law:**
`∫ V, K_{t₁}(U V⁻¹) K_{t₂}(V) dμ(V) = K_{t₁ + t₂}(U)` for all `t₁, t₂ > 0`. -/
theorem convG_heatKernelG (S : CompactYM2DSystem G Λ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (U : G) :
    ∫ V : G, heatKernelG S t₁ (U * V⁻¹) * heatKernelG S t₂ V ∂S.μ = heatKernelG S (t₁ + t₂) U := by
  have := S.μ_prob
  have hf₁ : Continuous (heatKernelG S t₁) := continuous_heatKernelG S ht₁
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hf₁.continuousOn
  have hM₁nn : 0 ≤ M₁ := le_trans (norm_nonneg _) (hM₁ 1 (Set.mem_univ _))
  let F : Λ → G → ℂ := fun m V =>
    heatKernelG S t₁ (U * V⁻¹) * ((S.dim m : ℂ) * (Real.exp (-t₂ * S.casimir m) : ℂ) * S.char m V)
  have hF_int : ∀ m : Λ, Integrable (F m) S.μ := fun m =>
    ((hf₁.comp (continuous_const.mul continuous_inv)).mul
      (continuous_const.mul (S.char_cont m))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hhi := hasSum_integral_of_summable_integral_norm hF_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun m => by
      calc ∫ V : G, ‖F m V‖ ∂S.μ
          ≤ ∫ _V : G, M₁ * ((S.dim m : ℝ) ^ 2 * Real.exp (-t₂ * S.casimir m)) ∂S.μ :=
            integral_mono (hF_int m).norm (integrable_const _) fun V => by
              simp only [F, norm_mul, Complex.norm_natCast, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_pos _).le]
              have h2 : (S.dim m : ℝ) * Real.exp (-t₂ * S.casimir m) * ‖S.char m V‖ ≤
                  (S.dim m : ℝ) ^ 2 * Real.exp (-t₂ * S.casimir m) :=
                (mul_le_mul_of_nonneg_left (S.char_norm_le m V) (by positivity)).trans_eq (by ring)
              exact mul_le_mul (hM₁ (U * V⁻¹) (Set.mem_univ _)) h2 (by positivity) hM₁nn
        _ = M₁ * ((S.dim m : ℝ) ^ 2 * Real.exp (-t₂ * S.casimir m)) := by simp)
      ((S.heat_summable t₂ ht₂).mul_left M₁)
  rw [show (∫ V : G, ∑' m : Λ, F m V ∂S.μ) =
      ∫ V : G, heatKernelG S t₁ (U * V⁻¹) * heatKernelG S t₂ V ∂S.μ from
    integral_congr_ae (Filter.Eventually.of_forall fun V =>
      ((hasSum_heatKernelG S ht₂ V).mul_left _).tsum_eq)] at hhi
  have hinner : ∀ m : Λ,
      ∫ V : G, heatKernelG S t₁ (U * V⁻¹) * S.char m V ∂S.μ =
        (Real.exp (-t₁ * S.casimir m) : ℂ) * S.char m U := fun m => by
    let H : Λ → G → ℂ := fun l V =>
      ((S.dim l : ℂ) * (Real.exp (-t₁ * S.casimir l) : ℂ) * S.char l (U * V⁻¹)) * S.char m V
    have hH_int : ∀ l : Λ, Integrable (H l) S.μ := fun l =>
      ((continuous_const.mul ((S.char_cont l).comp (continuous_const.mul continuous_inv))).mul
        (S.char_cont m)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hhi2 := hasSum_integral_of_summable_integral_norm hH_int <|
      Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun l => by
        calc ∫ V : G, ‖H l V‖ ∂S.μ
            ≤ ∫ _V : G, ((S.dim l : ℝ) ^ 2 * Real.exp (-t₁ * S.casimir l)) * (S.dim m : ℝ) ∂S.μ :=
              integral_mono (hH_int l).norm (integrable_const _) fun V => by
                simp only [H, norm_mul, Complex.norm_natCast, Complex.norm_real,
                  Real.norm_of_nonneg (Real.exp_pos _).le]
                have h1 : (S.dim l : ℝ) * Real.exp (-t₁ * S.casimir l) * ‖S.char l (U * V⁻¹)‖ ≤
                    (S.dim l : ℝ) ^ 2 * Real.exp (-t₁ * S.casimir l) :=
                  (mul_le_mul_of_nonneg_left (S.char_norm_le l _) (by positivity)).trans_eq (by ring)
                exact mul_le_mul h1 (S.char_norm_le m V) (norm_nonneg _) (by positivity)
          _ = ((S.dim l : ℝ) ^ 2 * Real.exp (-t₁ * S.casimir l)) * (S.dim m : ℝ) := by simp)
        ((S.heat_summable t₁ ht₁).mul_right _)
    rw [show (∫ V : G, ∑' l : Λ, H l V ∂S.μ) = ∫ V : G, heatKernelG S t₁ (U * V⁻¹) * S.char m V ∂S.μ from
      integral_congr_ae (Filter.Eventually.of_forall fun V =>
        ((hasSum_heatKernelG S ht₁ (U * V⁻¹)).mul_right _).tsum_eq)] at hhi2
    have heval : ∀ l : Λ, (if l = m then (Real.exp (-t₁ * S.casimir m) : ℂ) * S.char m U else 0) =
        ∫ V : G, H l V ∂S.μ := fun l => by
      symm
      rw [show H l = fun V => ((S.dim l : ℂ) * (Real.exp (-t₁ * S.casimir l) : ℂ)) *
          (S.char l (U * V⁻¹) * S.char m V) from funext fun V => by simp only [H]; ring,
        integral_const_mul, S.char_conv l m U]
      split_ifs with hlm
      · subst hlm; have hd : (S.dim l : ℂ) ≠ 0 := S.dim_ne_zero l; field_simp [hd]
      · simp
    exact (hhi2.congr_fun heval).unique (hasSum_ite_eq m _)
  have hsum : HasSum (fun m : Λ => (S.dim m : ℂ) * (Real.exp (-(t₁ + t₂) * S.casimir m) : ℂ) * S.char m U)
      (∫ V : G, heatKernelG S t₁ (U * V⁻¹) * heatKernelG S t₂ V ∂S.μ) := by
    refine hhi.congr_fun fun m => ?_
    rw [show F m = fun V => ((S.dim m : ℂ) * (Real.exp (-t₂ * S.casimir m) : ℂ)) *
        (heatKernelG S t₁ (U * V⁻¹) * S.char m V) from funext fun V => by simp only [F]; ring,
      integral_const_mul, hinner m, ← exp_mul_exp_add t₁ t₂ (S.casimir m)]
    ring
  exact hsum.unique (hasSum_heatKernelG S (add_pos ht₁ ht₂) U)

/-- Finite list-subdivision convolution law for general-`G` continuum heat kernels. -/
theorem convListG_heatKernelG (S : CompactYM2DSystem G Λ) :
    ∀ {ts : List ℝ} {t₀ : ℝ}, 0 < t₀ → (∀ t ∈ ts, 0 < t) →
      ∀ U : G, convListG S.μ (heatKernelG S t₀) (ts.map (heatKernelG S)) U =
        heatKernelG S (t₀ + ts.sum) U
  | [], _, _, _, _ => by simp [convListG]
  | t₁ :: ts, t₀, ht₀, hts, U => by
    have ht₁ : 0 < t₁ := hts t₁ (List.mem_cons_self ..)
    have hconv : convG S.μ (heatKernelG S t₀) (heatKernelG S t₁) = heatKernelG S (t₀ + t₁) :=
      funext fun V => convG_heatKernelG S ht₀ ht₁ V
    simp only [List.map_cons, convListG, List.foldl_cons, hconv, List.sum_cons, ← add_assoc]
    exact convListG_heatKernelG S (add_pos ht₀ ht₁) (fun t ht => hts t (List.mem_cons_of_mem _ ht)) U

/-- Exact general-`G` 2D continuum Yang–Mills partition function on a closed orientable genus-`g`
surface `Σ_g` of area `A`. -/
def migdalWittenZ (S : CompactYM2DSystem G Λ) (g : ℕ) (A : ℝ) : ℂ :=
  iterHandleIntegralG S.μ g (heatKernelG S A)

/-- **General-`G` Migdal–Witten Formula on `Σ_g`:**
`migdalWittenZ S g A = ∑' l, (dim l)^{2 - 2g} exp(-A C₂(l))` for all `g : ℕ` and `A > 0`. -/
theorem hasSum_migdalWittenZ (S : CompactYM2DSystem G Λ) (g : ℕ) {A : ℝ} (hA : 0 < A) :
    HasSum (fun l : Λ => (S.dim l : ℂ) ^ (2 - 2 * (g : ℤ)) * (Real.exp (-A * S.casimir l) : ℂ))
      (migdalWittenZ S g A) := by
  have := S.μ_prob
  have hf : Continuous (heatKernelG S A) := continuous_heatKernelG S hA
  let μg : Measure ((Fin g → G) × (Fin g → G)) :=
    (Measure.pi fun _ : Fin g => S.μ).prod (Measure.pi fun _ : Fin g => S.μ)
  let F : Λ → G → ℂ := fun l U => (S.dim l : ℂ) * (Real.exp (-A * S.casimir l) : ℂ) * S.char l U
  have hF_cont : ∀ l : Λ, Continuous (F l) := fun l => continuous_const.mul (S.char_cont l)
  have hG_int : ∀ l : Λ, Integrable (fun p : (Fin g → G) × (Fin g → G) => F l (handleWordG g p.1 p.2)) μg :=
    fun l => ((hF_cont l).comp (continuous_handleWordG g)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hhi := hasSum_integral_of_summable_integral_norm hG_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun l => by
      calc ∫ p, ‖F l (handleWordG g p.1 p.2)‖ ∂μg
          ≤ ∫ _p, (S.dim l : ℝ) ^ 2 * Real.exp (-A * S.casimir l) ∂μg :=
            integral_mono (hG_int l).norm (integrable_const _) fun p => by
              simp only [F, norm_mul, Complex.norm_natCast, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_pos _).le]
              exact (mul_le_mul_of_nonneg_left (S.char_norm_le l _) (by positivity)).trans_eq (by ring)
        _ = (S.dim l : ℝ) ^ 2 * Real.exp (-A * S.casimir l) := by simp [μg])
      (S.heat_summable A hA)
  rw [show (∫ p, ∑' l : Λ, F l (handleWordG g p.1 p.2) ∂μg) =
      ∫ p, heatKernelG S A (handleWordG g p.1 p.2) ∂μg from
    integral_congr_ae (Filter.Eventually.of_forall fun p => (hasSum_heatKernelG S hA _).tsum_eq),
    ← iterHandleIntegralG_eq_pi_integral S.μ g hf] at hhi
  refine hhi.congr_fun fun l => ?_
  rw [← iterHandleIntegralG_eq_pi_integral S.μ g (hF_cont l)]
  have hscale : iterHandleIntegralG S.μ g (F l) =
      ((S.dim l : ℂ) * (Real.exp (-A * S.casimir l) : ℂ)) * iterHandleIntegralG S.μ g (S.char l) := by
    rw [iterHandleIntegralG_eq_pi_integral S.μ g (hF_cont l),
      iterHandleIntegralG_eq_pi_integral S.μ g (S.char_cont l), ← integral_const_mul]
  rw [hscale, S.iterHandleIntegralG_char g l]
  have hd : (S.dim l : ℂ) ≠ 0 := S.dim_ne_zero l
  rw [zpow_sub₀ hd, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
    show ((2 : ℕ) : ℤ) * (g : ℤ) = ((2 * g : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  field_simp [hd]

/-- **General-`G` exact subdivision / triangulation invariance on `Σ_g`:**
gluing any finite list of positive-area heat-kernel plaquettes yields `migdalWittenZ S g (t₀ + ts.sum)`. -/
theorem migdalWittenZ_subdivision_invariant (S : CompactYM2DSystem G Λ) (g : ℕ)
    {t₀ : ℝ} {ts : List ℝ} (ht₀ : 0 < t₀) (hts : ∀ t ∈ ts, 0 < t) :
    iterHandleIntegralG S.μ g (convListG S.μ (heatKernelG S t₀) (ts.map (heatKernelG S))) =
      migdalWittenZ S g (t₀ + ts.sum) := by
  rw [show convListG S.μ (heatKernelG S t₀) (ts.map (heatKernelG S)) = heatKernelG S (t₀ + ts.sum) from
    funext fun U => convListG_heatKernelG S ht₀ hts U, migdalWittenZ]

/-! ### 2. Exact Area-Dependent 2D TQFT (Atiyah–Segal Gluing) -/

/-- Disk cap amplitude `D_A(U) = K_A(U)` for a disk of area `A > 0` with boundary holonomy `U`. -/
def diskAmp (S : CompactYM2DSystem G Λ) (A : ℝ) (U : G) : ℂ :=
  heatKernelG S A U

/-- Cylinder propagator `C_A(U, V) = ∑' l, exp(-A C₂(l)) χ_l(U) star(χ_l(V))`. -/
def cylAmp (S : CompactYM2DSystem G Λ) (A : ℝ) (U V : G) : ℂ :=
  ∑' l : Λ, (Real.exp (-A * S.casimir l) : ℂ) * S.char l U * star (S.char l V)

/-- Pair-of-pants amplitude `P_A(U₁, U₂, U₃) = ∑' l, (dim l)⁻¹ exp(-A C₂(l)) χ_l(U₁) χ_l(U₂) χ_l(U₃)`. -/
def pantsAmp (S : CompactYM2DSystem G Λ) (A : ℝ) (U₁ U₂ U₃ : G) : ℂ :=
  ∑' l : Λ, (S.dim l : ℂ)⁻¹ * (Real.exp (-A * S.casimir l) : ℂ) * S.char l U₁ * S.char l U₂ * S.char l U₃

theorem hasSum_cylAmp (S : CompactYM2DSystem G Λ) {A : ℝ} (hA : 0 < A) (U V : G) :
    HasSum (fun l : Λ => (Real.exp (-A * S.casimir l) : ℂ) * S.char l U * star (S.char l V))
      (cylAmp S A U V) := by
  refine (Summable.of_norm_bounded (S.heat_summable A hA) fun l => ?_).hasSum
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_star]
  have h12 : ‖S.char l U‖ * ‖S.char l V‖ ≤ (S.dim l : ℝ) * (S.dim l : ℝ) :=
    mul_le_mul (S.char_norm_le l U) (S.char_norm_le l V) (norm_nonneg _) (Nat.cast_nonneg _)
  calc Real.exp (-A * S.casimir l) * ‖S.char l U‖ * ‖S.char l V‖
      = Real.exp (-A * S.casimir l) * (‖S.char l U‖ * ‖S.char l V‖) := by ring
    _ ≤ Real.exp (-A * S.casimir l) * ((S.dim l : ℝ) * (S.dim l : ℝ)) :=
        mul_le_mul_of_nonneg_left h12 (Real.exp_pos _).le
    _ = (S.dim l : ℝ) ^ 2 * Real.exp (-A * S.casimir l) := by ring

theorem hasSum_pantsAmp (S : CompactYM2DSystem G Λ) {A : ℝ} (hA : 0 < A) (U₁ U₂ U₃ : G) :
    HasSum (fun l : Λ => (S.dim l : ℂ)⁻¹ * (Real.exp (-A * S.casimir l) : ℂ) *
        S.char l U₁ * S.char l U₂ * S.char l U₃)
      (pantsAmp S A U₁ U₂ U₃) := by
  refine (Summable.of_norm_bounded (S.heat_summable A hA) fun l => ?_).hasSum
  have hd_pos : (0 : ℝ) < (S.dim l : ℝ) := Nat.cast_pos.mpr (S.dim_pos l)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h123 : ‖S.char l U₁‖ * ‖S.char l U₂‖ * ‖S.char l U₃‖ ≤ (S.dim l : ℝ) ^ 3 := by
    have h12 : ‖S.char l U₁‖ * ‖S.char l U₂‖ ≤ (S.dim l : ℝ) * (S.dim l : ℝ) :=
      mul_le_mul (S.char_norm_le l U₁) (S.char_norm_le l U₂) (norm_nonneg _) hd_pos.le
    exact (mul_le_mul h12 (S.char_norm_le l U₃) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  calc (S.dim l : ℝ)⁻¹ * Real.exp (-A * S.casimir l) * ‖S.char l U₁‖ * ‖S.char l U₂‖ * ‖S.char l U₃‖
      = ((S.dim l : ℝ)⁻¹ * Real.exp (-A * S.casimir l)) * (‖S.char l U₁‖ * ‖S.char l U₂‖ * ‖S.char l U₃‖) := by ring
    _ ≤ ((S.dim l : ℝ)⁻¹ * Real.exp (-A * S.casimir l)) * (S.dim l : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left h123 (by positivity)
    _ = (S.dim l : ℝ) ^ 2 * Real.exp (-A * S.casimir l) := by field_simp [hd_pos.ne']

/-- Bilinear circle-gluing lemma: integrating `f(W) = ∑' l, a_l χ_l(W)` against
`g(W) = ∑' m, b_m star(χ_m(W))` over `G` yields `∑' l, a_l b_l`. -/
theorem hasSum_integral_char_star_glue (S : CompactYM2DSystem G Λ)
    {a b : Λ → ℂ} {f g : G → ℂ}
    (ha : Summable fun l : Λ => ‖a l‖ * (S.dim l : ℝ))
    (hb : Summable fun l : Λ => ‖b l‖ * (S.dim l : ℝ))
    (hf : ∀ W : G, HasSum (fun l : Λ => a l * S.char l W) (f W))
    (hg : ∀ W : G, HasSum (fun l : Λ => b l * star (S.char l W)) (g W)) :
    HasSum (fun l : Λ => a l * b l) (∫ W : G, f W * g W ∂S.μ) := by
  have := S.μ_prob
  have hf_cont : Continuous f := by
    have heq : f = fun W => ∑' l : Λ, a l * S.char l W := funext fun W => (hf W).tsum_eq.symm
    rw [heq]
    exact continuous_tsum (fun l => continuous_const.mul (S.char_cont l)) ha fun l W => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (S.char_norm_le l W) (norm_nonneg _)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  have hMnn : 0 ≤ M := le_trans (norm_nonneg _) (hM 1 (Set.mem_univ _))
  let F : Λ → G → ℂ := fun m W => f W * (b m * star (S.char m W))
  have hF_int : ∀ m : Λ, Integrable (F m) S.μ := fun m =>
    (hf_cont.mul (continuous_const.mul (continuous_star.comp (S.char_cont m)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hhi := hasSum_integral_of_summable_integral_norm hF_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun m => by
      calc ∫ W : G, ‖F m W‖ ∂S.μ
          ≤ ∫ _W : G, M * (‖b m‖ * (S.dim m : ℝ)) ∂S.μ :=
            integral_mono (hF_int m).norm (integrable_const _) fun W => by
              simp only [F, norm_mul, norm_star]
              exact mul_le_mul (hM W (Set.mem_univ _))
                (mul_le_mul_of_nonneg_left (S.char_norm_le m W) (norm_nonneg _)) (by positivity) hMnn
        _ = M * (‖b m‖ * (S.dim m : ℝ)) := by simp) (hb.mul_left M)
  rw [show (∫ W : G, ∑' m : Λ, F m W ∂S.μ) = ∫ W : G, f W * g W ∂S.μ from
    integral_congr_ae (Filter.Eventually.of_forall fun W => ((hg W).mul_left _).tsum_eq)] at hhi
  refine hhi.congr_fun fun m => ?_
  have hinner : ∫ W : G, f W * star (S.char m W) ∂S.μ = a m := by
    let H : Λ → G → ℂ := fun l W => (a l * S.char l W) * star (S.char m W)
    have hH_int : ∀ l : Λ, Integrable (H l) S.μ := fun l =>
      ((continuous_const.mul (S.char_cont l)).mul
        (continuous_star.comp (S.char_cont m))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hhi2 := hasSum_integral_of_summable_integral_norm hH_int <|
      Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun l => by
        calc ∫ W : G, ‖H l W‖ ∂S.μ
            ≤ ∫ _W : G, (‖a l‖ * (S.dim l : ℝ)) * (S.dim m : ℝ) ∂S.μ :=
              integral_mono (hH_int l).norm (integrable_const _) fun W => by
                simp only [H, norm_mul, norm_star]
                exact mul_le_mul (mul_le_mul_of_nonneg_left (S.char_norm_le l W) (norm_nonneg _))
                  (S.char_norm_le m W) (norm_nonneg _) (by positivity)
          _ = (‖a l‖ * (S.dim l : ℝ)) * (S.dim m : ℝ) := by simp) (ha.mul_right _)
    rw [show (∫ W : G, ∑' l : Λ, H l W ∂S.μ) = ∫ W : G, f W * star (S.char m W) ∂S.μ from
      integral_congr_ae (Filter.Eventually.of_forall fun W => ((hf W).mul_right _).tsum_eq)] at hhi2
    have heval : ∀ l : Λ, (if l = m then a m else 0) = ∫ W : G, H l W ∂S.μ := fun l => by
      symm
      rw [show H l = fun W => a l * (S.char l W * star (S.char m W)) from funext fun W => by simp only [H]; ring,
        integral_const_mul, S.char_orthog_star_right l m]
      split_ifs with hlm <;> simp [hlm]
    exact (hhi2.congr_fun heval).unique (hasSum_ite_eq m _)
  rw [show F m = fun W => b m * (f W * star (S.char m W)) from funext fun W => by simp only [F]; ring,
    integral_const_mul, hinner, mul_comm]

/-- **Atiyah–Segal Gluing (Cylinder + Cylinder = Cylinder):**
`∫ W, cylAmp S A₁ U W * cylAmp S A₂ W V dμ(W) = cylAmp S (A₁ + A₂) U V`. -/
theorem cylAmp_glue_cylAmp (S : CompactYM2DSystem G Λ)
    {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (U V : G) :
    ∫ W : G, cylAmp S A₁ U W * cylAmp S A₂ W V ∂S.μ = cylAmp S (A₁ + A₂) U V := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun W => mul_comm (cylAmp S A₁ U W) _)]
  have ha : Summable fun l : Λ => ‖(Real.exp (-A₂ * S.casimir l) : ℂ) * star (S.char l V)‖ * (S.dim l : ℝ) :=
    (S.summable_exp_char_mul_dim hA₂ V).congr fun l => by rw [norm_mul, norm_mul, norm_star]
  have hglue := hasSum_integral_char_star_glue S ha (S.summable_exp_char_mul_dim hA₁ U)
    (fun W => (hasSum_cylAmp S hA₂ W V).congr_fun fun l => by ring)
    (fun W => (hasSum_cylAmp S hA₁ U W).congr_fun fun l => by ring)
  refine (hglue.congr_fun fun l => ?_).unique (hasSum_cylAmp S (add_pos hA₁ hA₂) U V)
  rw [← exp_mul_exp_add A₁ A₂ (S.casimir l)]; ring

/-- **Atiyah–Segal Gluing (Cylinder + Disk = Disk):**
`∫ W, cylAmp S A₁ U W * diskAmp S A₂ W dμ(W) = diskAmp S (A₁ + A₂) U`. -/
theorem cylAmp_glue_diskAmp (S : CompactYM2DSystem G Λ)
    {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (U : G) :
    ∫ W : G, cylAmp S A₁ U W * diskAmp S A₂ W ∂S.μ = diskAmp S (A₁ + A₂) U := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun W => mul_comm (cylAmp S A₁ U W) _)]
  have hglue := hasSum_integral_char_star_glue S
    (S.summable_dim_exp_mul_dim hA₂) (S.summable_exp_char_mul_dim hA₁ U)
    (fun W => hasSum_heatKernelG S hA₂ W) (fun W => hasSum_cylAmp S hA₁ U W)
  refine (hglue.congr_fun fun l => ?_).unique (hasSum_heatKernelG S (add_pos hA₁ hA₂) U)
  rw [← exp_mul_exp_add A₁ A₂ (S.casimir l)]; ring

/-- **Atiyah–Segal Gluing (Disk + Disk = `S²`):**
`∫ W, diskAmp S A₁ W * diskAmp S A₂ W⁻¹ dμ(W) = migdalWittenZ S 0 (A₁ + A₂)`. -/
theorem diskAmp_glue_diskAmp (S : CompactYM2DSystem G Λ)
    {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    ∫ W : G, diskAmp S A₁ W * diskAmp S A₂ W⁻¹ ∂S.μ = migdalWittenZ S 0 (A₁ + A₂) := by
  have hglue := hasSum_integral_char_star_glue S
    (S.summable_dim_exp_mul_dim hA₁) (S.summable_dim_exp_mul_dim hA₂)
    (fun W => hasSum_heatKernelG S hA₁ W)
    (fun W => (hasSum_heatKernelG S hA₂ W⁻¹).congr_fun fun l => by rw [S.char_inv])
  refine (hglue.congr_fun fun l => ?_).unique (hasSum_migdalWittenZ S 0 (add_pos hA₁ hA₂))
  have hz : (S.dim l : ℂ) ^ (2 - 2 * ((0 : ℕ) : ℤ)) = (S.dim l : ℂ) ^ 2 := by norm_num
  rw [hz, ← exp_mul_exp_add A₁ A₂ (S.casimir l)]; ring

/-- **Atiyah–Segal Gluing (Cylinder Trace = `T²`):**
`∫ W, cylAmp S A W W dμ(W) = migdalWittenZ S 1 A`. -/
theorem cylAmp_trace_torus (S : CompactYM2DSystem G Λ) {A : ℝ} (hA : 0 < A) :
    ∫ W : G, cylAmp S A W W ∂S.μ = migdalWittenZ S 1 A := by
  have := S.μ_prob
  let F : Λ → G → ℂ := fun l W => (Real.exp (-A * S.casimir l) : ℂ) * S.char l W * star (S.char l W)
  have hF_int : ∀ l : Λ, Integrable (F l) S.μ := fun l =>
    ((continuous_const.mul (S.char_cont l)).mul
      (continuous_star.comp (S.char_cont l))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hhi := hasSum_integral_of_summable_integral_norm hF_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun l => by
      calc ∫ W : G, ‖F l W‖ ∂S.μ
          ≤ ∫ _W : G, (S.dim l : ℝ) ^ 2 * Real.exp (-A * S.casimir l) ∂S.μ :=
            integral_mono (hF_int l).norm (integrable_const _) fun W => by
              simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_star]
              have hsq : ‖S.char l W‖ * ‖S.char l W‖ ≤ (S.dim l : ℝ) * (S.dim l : ℝ) :=
                mul_le_mul (S.char_norm_le l W) (S.char_norm_le l W) (norm_nonneg _) (Nat.cast_nonneg _)
              calc Real.exp (-A * S.casimir l) * ‖S.char l W‖ * ‖S.char l W‖
                  = Real.exp (-A * S.casimir l) * (‖S.char l W‖ * ‖S.char l W‖) := by ring
                _ ≤ Real.exp (-A * S.casimir l) * ((S.dim l : ℝ) * (S.dim l : ℝ)) :=
                    mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
                _ = (S.dim l : ℝ) ^ 2 * Real.exp (-A * S.casimir l) := by ring
        _ = (S.dim l : ℝ) ^ 2 * Real.exp (-A * S.casimir l) := by simp) (S.heat_summable A hA)
  rw [show (∫ W : G, ∑' l : Λ, F l W ∂S.μ) = ∫ W : G, cylAmp S A W W ∂S.μ from
    integral_congr_ae (Filter.Eventually.of_forall fun W => (hasSum_cylAmp S hA W W).tsum_eq)] at hhi
  refine (hhi.congr_fun fun l => ?_).unique (hasSum_migdalWittenZ S 1 hA)
  rw [show F l = fun W => (Real.exp (-A * S.casimir l) : ℂ) * (S.char l W * star (S.char l W)) from
      funext fun W => by simp only [F]; ring,
    integral_const_mul, S.char_orthog_star_right l l, if_pos rfl, mul_one]
  norm_num

/-- **Atiyah–Segal Gluing (Pants + Disk = Cylinder):**
`∫ W, pantsAmp S A₁ U V⁻¹ W * diskAmp S A₂ W⁻¹ dμ(W) = cylAmp S (A₁ + A₂) U V`. -/
theorem pantsAmp_glue_diskAmp (S : CompactYM2DSystem G Λ)
    {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (U V : G) :
    ∫ W : G, pantsAmp S A₁ U V⁻¹ W * diskAmp S A₂ W⁻¹ ∂S.μ = cylAmp S (A₁ + A₂) U V := by
  have hglue := hasSum_integral_char_star_glue S
    (S.summable_pants_coeff_mul_dim hA₁ U V⁻¹) (S.summable_dim_exp_mul_dim hA₂)
    (fun W => hasSum_pantsAmp S hA₁ U V⁻¹ W)
    (fun W => (hasSum_heatKernelG S hA₂ W⁻¹).congr_fun fun l => by rw [S.char_inv])
  refine (hglue.congr_fun fun l => ?_).unique (hasSum_cylAmp S (add_pos hA₁ hA₂) U V)
  have hd : (S.dim l : ℂ) ≠ 0 := S.dim_ne_zero l
  rw [S.char_inv l V, ← exp_mul_exp_add A₁ A₂ (S.casimir l)]
  field_simp [hd]

/-- **Atiyah–Segal Genus-2 Handlebody Gluing (Two Pairs of Pants along 3 Circles = `Σ₂`):**
`∫ W₁, ∫ W₂, ∫ W₃, pantsAmp S A₁ W₁ W₂ W₃ * pantsAmp S A₂ W₁⁻¹ W₂⁻¹ W₃⁻¹ = migdalWittenZ S 2 (A₁ + A₂)`. -/
theorem pantsAmp_glue_pantsAmp_genus2 (S : CompactYM2DSystem G Λ)
    {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    ∫ W₁ : G, (∫ W₂ : G, (∫ W₃ : G,
        pantsAmp S A₁ W₁ W₂ W₃ * pantsAmp S A₂ W₁⁻¹ W₂⁻¹ W₃⁻¹ ∂S.μ) ∂S.μ) ∂S.μ =
      migdalWittenZ S 2 (A₁ + A₂) := by
  have := S.μ_prob
  have hA12 : 0 < A₁ + A₂ := add_pos hA₁ hA₂
  let c (l : Λ) : ℂ := ((S.dim l : ℂ) ^ 2)⁻¹ * (Real.exp (-(A₁ + A₂) * S.casimir l) : ℂ)
  have hW3 : ∀ W₁ W₂ : G,
      HasSum (fun l : Λ => c l * (S.char l W₁ * star (S.char l W₁)) * (S.char l W₂ * star (S.char l W₂)))
        (∫ W₃ : G, pantsAmp S A₁ W₁ W₂ W₃ * pantsAmp S A₂ W₁⁻¹ W₂⁻¹ W₃⁻¹ ∂S.μ) := fun W₁ W₂ => by
    have hglue := hasSum_integral_char_star_glue S
      (S.summable_pants_coeff_mul_dim hA₁ W₁ W₂) (S.summable_pants_coeff_mul_dim hA₂ W₁⁻¹ W₂⁻¹)
      (fun W₃ => hasSum_pantsAmp S hA₁ W₁ W₂ W₃)
      (fun W₃ => (hasSum_pantsAmp S hA₂ W₁⁻¹ W₂⁻¹ W₃⁻¹).congr_fun fun l => by rw [S.char_inv l W₃])
    refine hglue.congr_fun fun l => ?_
    simp only [c, S.char_inv l W₁, S.char_inv l W₂, ← exp_mul_exp_add A₁ A₂ (S.casimir l)]
    rw [← inv_pow]; ring
  have hW2 : ∀ W₁ : G,
      HasSum (fun l : Λ => c l * (S.char l W₁ * star (S.char l W₁)))
        (∫ W₂ : G, (∫ W₃ : G, pantsAmp S A₁ W₁ W₂ W₃ * pantsAmp S A₂ W₁⁻¹ W₂⁻¹ W₃⁻¹ ∂S.μ) ∂S.μ) := fun W₁ => by
    let F₂ : Λ → G → ℂ := fun l W₂ => c l * (S.char l W₁ * star (S.char l W₁)) * (S.char l W₂ * star (S.char l W₂))
    have hF₂_int : ∀ l : Λ, Integrable (F₂ l) S.μ := fun l =>
      (continuous_const.mul ((S.char_cont l).mul (continuous_star.comp (S.char_cont l)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hhi2 := hasSum_integral_of_summable_integral_norm hF₂_int <|
      Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun l => by
        have hd_pos : (0 : ℝ) < (S.dim l : ℝ) := Nat.cast_pos.mpr (S.dim_pos l)
        calc ∫ W₂ : G, ‖F₂ l W₂‖ ∂S.μ
            ≤ ∫ _W₂ : G, (S.dim l : ℝ) ^ 2 * Real.exp (-(A₁ + A₂) * S.casimir l) ∂S.μ :=
              integral_mono (hF₂_int l).norm (integrable_const _) fun W₂ => by
                simp only [F₂, c, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
                  Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_star]
                have h1 : ‖S.char l W₁‖ * ‖S.char l W₁‖ ≤ (S.dim l : ℝ) ^ 2 :=
                  (mul_le_mul (S.char_norm_le l W₁) (S.char_norm_le l W₁) (norm_nonneg _) hd_pos.le).trans_eq (sq _).symm
                have h2 : ‖S.char l W₂‖ * ‖S.char l W₂‖ ≤ (S.dim l : ℝ) ^ 2 :=
                  (mul_le_mul (S.char_norm_le l W₂) (S.char_norm_le l W₂) (norm_nonneg _) hd_pos.le).trans_eq (sq _).symm
                calc ((S.dim l : ℝ) ^ 2)⁻¹ * Real.exp (-(A₁ + A₂) * S.casimir l) *
                      (‖S.char l W₁‖ * ‖S.char l W₁‖) * (‖S.char l W₂‖ * ‖S.char l W₂‖)
                    ≤ ((S.dim l : ℝ) ^ 2)⁻¹ * Real.exp (-(A₁ + A₂) * S.casimir l) *
                        (S.dim l : ℝ) ^ 2 * (S.dim l : ℝ) ^ 2 :=
                      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)
                  _ = (S.dim l : ℝ) ^ 2 * Real.exp (-(A₁ + A₂) * S.casimir l) := by field_simp [hd_pos.ne']
          _ = (S.dim l : ℝ) ^ 2 * Real.exp (-(A₁ + A₂) * S.casimir l) := by simp) (S.heat_summable (A₁ + A₂) hA12)
    rw [show (∫ W₂ : G, ∑' l : Λ, F₂ l W₂ ∂S.μ) =
        ∫ W₂ : G, (∫ W₃ : G, pantsAmp S A₁ W₁ W₂ W₃ * pantsAmp S A₂ W₁⁻¹ W₂⁻¹ W₃⁻¹ ∂S.μ) ∂S.μ from
      integral_congr_ae (Filter.Eventually.of_forall fun W₂ => (hW3 W₁ W₂).tsum_eq)] at hhi2
    refine hhi2.congr_fun fun l => ?_
    dsimp only [F₂]; rw [integral_const_mul, S.char_orthog_star_right l l, if_pos rfl, mul_one]
  let F₁ : Λ → G → ℂ := fun l W₁ => c l * (S.char l W₁ * star (S.char l W₁))
  have hF₁_int : ∀ l : Λ, Integrable (F₁ l) S.μ := fun l =>
    (continuous_const.mul ((S.char_cont l).mul (continuous_star.comp (S.char_cont l)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hhi1 := hasSum_integral_of_summable_integral_norm hF₁_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun l => by
      have hd_pos : (0 : ℝ) < (S.dim l : ℝ) := Nat.cast_pos.mpr (S.dim_pos l)
      have hd_ge : (1 : ℝ) ≤ (S.dim l : ℝ) := Nat.one_le_cast.mpr (S.dim_pos l)
      calc ∫ W₁ : G, ‖F₁ l W₁‖ ∂S.μ
          ≤ ∫ _W₁ : G, (S.dim l : ℝ) ^ 2 * Real.exp (-(A₁ + A₂) * S.casimir l) ∂S.μ :=
            integral_mono (hF₁_int l).norm (integrable_const _) fun W₁ => by
              simp only [F₁, c, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
                Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_star]
              have h1 : ‖S.char l W₁‖ * ‖S.char l W₁‖ ≤ (S.dim l : ℝ) ^ 2 :=
                (mul_le_mul (S.char_norm_le l W₁) (S.char_norm_le l W₁) (norm_nonneg _) hd_pos.le).trans_eq (sq _).symm
              calc ((S.dim l : ℝ) ^ 2)⁻¹ * Real.exp (-(A₁ + A₂) * S.casimir l) *
                    (‖S.char l W₁‖ * ‖S.char l W₁‖)
                  ≤ ((S.dim l : ℝ) ^ 2)⁻¹ * Real.exp (-(A₁ + A₂) * S.casimir l) * (S.dim l : ℝ) ^ 2 :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = Real.exp (-(A₁ + A₂) * S.casimir l) := by field_simp [hd_pos.ne']
                _ ≤ (S.dim l : ℝ) ^ 2 * Real.exp (-(A₁ + A₂) * S.casimir l) :=
                    le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith)
        _ = (S.dim l : ℝ) ^ 2 * Real.exp (-(A₁ + A₂) * S.casimir l) := by simp) (S.heat_summable (A₁ + A₂) hA12)
  rw [show (∫ W₁ : G, ∑' l : Λ, F₁ l W₁ ∂S.μ) =
      ∫ W₁ : G, (∫ W₂ : G, (∫ W₃ : G, pantsAmp S A₁ W₁ W₂ W₃ * pantsAmp S A₂ W₁⁻¹ W₂⁻¹ W₃⁻¹ ∂S.μ) ∂S.μ) ∂S.μ from
    integral_congr_ae (Filter.Eventually.of_forall fun W₁ => (hW2 W₁).tsum_eq)] at hhi1
  refine (hhi1.congr_fun fun l => ?_).unique (hasSum_migdalWittenZ S 2 hA12)
  dsimp only [F₁, c]; rw [integral_const_mul, S.char_orthog_star_right l l, if_pos rfl, mul_one]
  rw [show (2 - 2 * ((2 : ℕ) : ℤ)) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]

end System

/-! ### 3. Concrete Non-Vacuity Witness: `SU(2)` 2D Yang–Mills System -/

/-- Concrete `CompactYM2DSystem (CompactSU 2) ℕ` witness constructed from `su2HaarMeasure`,
`su2CharOnGroup`, and `su2Casimir`. -/
def su2YM2DSystem : CompactYM2DSystem (CompactSU 2) ℕ where
  μ := su2HaarMeasure
  μ_prob := inferInstance
  μ_left := inferInstance
  μ_right := inferInstance
  char n U := (su2CharOnGroup n U : ℂ)
  dim n := n + 1
  casimir n := su2Casimir n
  dim_pos n := Nat.succ_pos n
  casimir_nonneg n := su2Casimir_nonneg n
  char_cont n := Complex.continuous_ofReal.comp (continuous_su2CharOnGroup n)
  char_conj n U V := congrArg Complex.ofReal (su2CharOnGroup_conj n U V)
  char_one n := by simp [su2CharOnGroup_one_unit]
  char_norm_le n U := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    simpa [Nat.cast_add, Nat.cast_one] using abs_su2CharOnGroup_le n U
  char_inv n U := by simp [su2CharOnGroup_inv]
  char_conj_avg n B C := by
    have h : ∫ A : CompactSU 2, (su2CharOnGroup n (A * B * A⁻¹ * C) : ℂ) ∂su2HaarMeasure =
        ((∫ A : CompactSU 2, su2CharOnGroup n (A * B * A⁻¹ * C) ∂su2HaarMeasure : ℝ) : ℂ) := integral_ofReal
    rw [h, integral_su2CharOnGroup_conj_mul n B C]
    push_cast; ring
  char_conv m n U := by
    have hmul : (fun V : CompactSU 2 => (su2CharOnGroup m (U * V⁻¹) : ℂ) * (su2CharOnGroup n V : ℂ)) =
        fun V => ((su2CharOnGroup m (U * V⁻¹) * su2CharOnGroup n V : ℝ) : ℂ) := funext fun V => by push_cast; rfl
    have h : ∫ V : CompactSU 2, ((su2CharOnGroup m (U * V⁻¹) * su2CharOnGroup n V : ℝ) : ℂ) ∂su2HaarMeasure =
        ((∫ V : CompactSU 2, su2CharOnGroup m (U * V⁻¹) * su2CharOnGroup n V ∂su2HaarMeasure : ℝ) : ℂ) := integral_ofReal
    rw [hmul, h]
    change (su2Conv (su2CharOnGroup m) (su2CharOnGroup n) U : ℂ) = _
    rw [su2Conv_su2CharOnGroup m n U]
    split_ifs with hmn
    · subst hmn; push_cast; ring
    · simp
  heat_summable t ht := by simpa [Nat.cast_add, Nat.cast_one] using summable_sq_weight_heatKernel ht

/-- The general-`G` heat kernel instantiated at `su2YM2DSystem` equals the `SU(2)` heat kernel. -/
theorem heatKernelG_su2_eq {t : ℝ} (ht : 0 < t) (U : CompactSU 2) :
    heatKernelG su2YM2DSystem t U = (heatKernel t U : ℂ) := by
  have h1 := hasSum_heatKernelG su2YM2DSystem ht U
  have h2 := (hasSum_heatKernel ht U).map Complex.ofRealCLM Complex.continuous_ofReal
  exact h1.unique (h2.congr_fun fun n => by simp [su2YM2DSystem])

/-- The general-`G` Migdal–Witten partition function instantiated at `su2YM2DSystem` recovers
`(heatKernelPartition g A : ℂ)` for all `g : ℕ` and `A > 0`. -/
theorem migdalWittenZ_su2_eq_heatKernelPartition (g : ℕ) {A : ℝ} (hA : 0 < A) :
    migdalWittenZ su2YM2DSystem g A = (heatKernelPartition g A : ℂ) := by
  have h1 := hasSum_migdalWittenZ su2YM2DSystem g hA
  have h2 := (hasSum_heatKernelPartition g hA).map Complex.ofRealCLM Complex.continuous_ofReal
  refine h1.unique (h2.congr_fun fun n => ?_)
  simp [su2YM2DSystem, Complex.ofReal_zpow]

end
end EverythingIsALie.YangMills2D.CompactGroup
