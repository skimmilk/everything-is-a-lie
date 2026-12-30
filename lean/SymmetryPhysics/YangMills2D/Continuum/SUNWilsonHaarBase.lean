/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.Continuum.SUNHigherRepLimit

/-!
# Genuine `SU(N)` Wilson Haar Integral Partition Function, Peter–Weyl Completeness, and Plaquette Convolution

Establishes the group-integration and harmonic-analysis foundation for deriving the Migdal–Witten
character series directly from the `SU(N)` (`N ≥ 2`) Wilson-action lattice Haar integral:

1. **Genuine `P`-Plaquette, Genus-`g` `SU(N)` Wilson Haar Integral Partition Function:**
   defines Haar convolution `suNConv`, `P`-fold plaquette convolution `suNConvPow`, iterated
   `g`-handle Haar integration `suNIterHandleIntegral`, and the unnormalized/normalized Wilson
   partition functions `suNWilsonHaarPartition` and `suNWilsonHaarPartitionNorm` on `CompactSU N`,
   proving continuity, conjugation invariance, the product Haar integral formula over
   `SU(N)^g × SU(N)^g`, explicit `S²` (`P = 2`) and `T²` (`P = 1`) identities, and strict
   positivity for all `P ≥ 1` and `β : ℝ`.
2. **All-`N` Peter–Weyl Class-Function Completeness and Convolution Factorization:**
   combines `suN_class_function_uniform_approx_by_schur`, `suNSchurClassFn_eq_irrep_char`, and
   `suNYM2DSystem` Schur conjugacy averaging to prove:
   - `suN_classFn_eq_zero_of_orthogonal_chars` (`L²`/uniform completeness on continuous class
     functions),
   - `suN_peterWeyl_hasSum_of_summable` (pointwise Peter–Weyl reconstruction under `∑ ‖ĉ_λ‖ d_λ < ∞`),
   - `integral_convG_star_char` (exact character-Fourier factorization under Haar convolution),
   - `integral_suNConvPow_linkWeight_star_char` (exact Fourier-character coefficients of
     `(linkWeight N β)^{*P}` for every `P ≥ 1`).
-/

namespace SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie

open scoped BigOperators Matrix Real ENNReal
open MeasureTheory Filter Topology
open SymmetryPhysics.Lie SymmetryPhysics.LatticeGauge.SUND4 SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.YangMills2D.CompactGroup

noncomputable section

private lemma continuous_integral_compact_real {X Y : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {F : X × Y → ℝ} (hF : Continuous F) :
    Continuous (fun x : X => ∫ y : Y, F (x, y) ∂μ) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const _) ?_
  · intro x; exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro x; exact Filter.Eventually.of_forall fun y => hM (x, y) (Set.mem_univ _)
  · exact Filter.Eventually.of_forall fun y => hF.comp (continuous_id.prodMk continuous_const)

private lemma integral_ofReal_complex' {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ((∫ x, f x ∂μ : ℝ) : ℂ) = ∫ x, (f x : ℂ) ∂μ := integral_ofReal.symm

/-! ### 1. Genuine `P`-Plaquette, Genus-`g` `SU(N)` Wilson-Action Haar Integral Partition Function -/

/-- Haar group convolution `(f₁ * f₂)(U) = ∫_{SU(N)} f₁(U V⁻¹) f₂(V) dμ(V)` on `CompactSU N`. -/
def suNConv (N : ℕ) (f₁ f₂ : CompactSU N → ℝ) (U : CompactSU N) : ℝ :=
  ∫ V : CompactSU N, f₁ (U * V⁻¹) * f₂ V ∂(suNHaarMeasure N)

/-- `P`-fold iterated Haar convolution `f^{*P}` on `CompactSU N` (`P ≥ 1`). -/
def suNConvPow (N : ℕ) (f : CompactSU N → ℝ) : ℕ → CompactSU N → ℝ
  | 0 => fun _ => 0
  | 1 => f
  | P + 2 => suNConv N (suNConvPow N f (P + 1)) f

/-- Iterated `g`-handle Haar integral of `f : CompactSU N → ℝ` against the ordered `4g`-gon
commutator word `∏_{i=0}^{g-1} [A_i, B_i]`. -/
def suNIterHandleIntegral (N : ℕ) : (g : ℕ) → (CompactSU N → ℝ) → ℝ
  | 0, f => f 1
  | g + 1, f =>
      ∫ A : CompactSU N,
        (∫ B : CompactSU N,
          suNIterHandleIntegral N g (fun W => f (A * B * A⁻¹ * B⁻¹ * W)) ∂(suNHaarMeasure N))
        ∂(suNHaarMeasure N)

/-- Genuine `P`-plaquette, genus-`g` `SU(N)` Wilson-action Haar integral partition function:
`Z_Wilson^{Haar}(N, g, P, β) = ∫_{SU(N)^{2g}} (w_β^{*P})(∏_{i=0}^{g-1} [A_i, B_i]) dμ`,
where `w_β(U) = exp((β / N) Re Tr U)`. -/
def suNWilsonHaarPartition (N : ℕ) (_hN : 2 ≤ N) (g P : ℕ) (β : ℝ) : ℝ :=
  suNIterHandleIntegral N g (suNConvPow N (linkWeight N β) P)

/-- Normalized genuine `P`-plaquette, genus-`g` `SU(N)` Wilson-action Haar integral partition
function: `Z_Wilson^{Haar}(N, g, P, β) / Z_plaq(N, β)^P`. -/
def suNWilsonHaarPartitionNorm (N : ℕ) (hN : 2 ≤ N) (g P : ℕ) (β : ℝ) : ℝ :=
  suNWilsonHaarPartition N hN g P β / (linkPartition N β) ^ P

lemma suNConvPow_one (N : ℕ) (f : CompactSU N → ℝ) : suNConvPow N f 1 = f := rfl

lemma suNConvPow_succ (N : ℕ) (f : CompactSU N → ℝ) {P : ℕ} (hP : 1 ≤ P) :
    suNConvPow N f (P + 1) = suNConv N (suNConvPow N f P) f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hP; rfl

lemma continuous_suNConv {N : ℕ} {f₁ f₂ : CompactSU N → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) : Continuous (suNConv N f₁ f₂) :=
  continuous_integral_compact_real (F := fun p : CompactSU N × CompactSU N => f₁ (p.1 * p.2⁻¹) * f₂ p.2)
    ((hf₁.comp (continuous_fst.mul continuous_snd.inv)).mul (hf₂.comp continuous_snd))

lemma continuous_suNConvPow {N : ℕ} {f : CompactSU N → ℝ} (hf : Continuous f) :
    ∀ P : ℕ, Continuous (suNConvPow N f P)
  | 0 => continuous_const
  | 1 => hf
  | P + 2 => continuous_suNConv (continuous_suNConvPow hf (P + 1)) hf

lemma suNConv_conj {N : ℕ} {f₁ f₂ : CompactSU N → ℝ}
    (hf₁ : ∀ V U : CompactSU N, f₁ (V * U * V⁻¹) = f₁ U)
    (hf₂ : ∀ V U : CompactSU N, f₂ (V * U * V⁻¹) = f₂ U)
    (A U : CompactSU N) : suNConv N f₁ f₂ (A * U * A⁻¹) = suNConv N f₁ f₂ U := by
  unfold suNConv
  rw [← integral_mul_left_eq_self (μ := suNHaarMeasure N)
      (fun V => f₁ (A * U * A⁻¹ * V⁻¹) * f₂ V) A,
    ← integral_mul_right_eq_self (μ := suNHaarMeasure N)
      (fun V => f₁ (A * U * A⁻¹ * (A * V)⁻¹) * f₂ (A * V)) A⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  dsimp only
  rw [show A * U * A⁻¹ * (A * (V * A⁻¹))⁻¹ = A * (U * V⁻¹) * A⁻¹ by group,
    show A * (V * A⁻¹) = A * V * A⁻¹ by group, hf₁ A (U * V⁻¹), hf₂ A V]

lemma suNConvPow_conj {N : ℕ} {f : CompactSU N → ℝ}
    (hf : ∀ V U : CompactSU N, f (V * U * V⁻¹) = f U) :
    ∀ (P : ℕ) (A U : CompactSU N), suNConvPow N f P (A * U * A⁻¹) = suNConvPow N f P U
  | 0, _, _ => rfl
  | 1, A, U => hf A U
  | P + 2, A, U => suNConv_conj (suNConvPow_conj hf (P + 1)) hf A U

lemma suNConv_coe_complex (N : ℕ) (f₁ f₂ : CompactSU N → ℝ) (U : CompactSU N) :
    (suNConv N f₁ f₂ U : ℂ) =
      convG (suNHaarMeasure N) (fun W => (f₁ W : ℂ)) (fun W => (f₂ W : ℂ)) U := by
  unfold suNConv convG
  rw [integral_ofReal_complex']
  exact integral_congr_ae (Filter.Eventually.of_forall fun V => by simp)

lemma suNIterHandleIntegral_coe_complex (N : ℕ) :
    ∀ (g : ℕ) (f : CompactSU N → ℝ),
      (suNIterHandleIntegral N g f : ℂ) = iterHandleIntegralG (suNHaarMeasure N) g (fun W => (f W : ℂ))
  | 0, _ => rfl
  | g + 1, f => by
    simp only [suNIterHandleIntegral, iterHandleIntegralG]
    rw [integral_ofReal_complex']
    refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
    dsimp only
    rw [integral_ofReal_complex']
    exact integral_congr_ae (Filter.Eventually.of_forall fun B => suNIterHandleIntegral_coe_complex N g _)

/-- `suNIterHandleIntegral N g f` equals the product Haar integral of `f (handleWordG g A B)` over
`SU(N)^g × SU(N)^g` for every continuous `f : CompactSU N → ℝ`. -/
theorem suNIterHandleIntegral_eq_pi_integral (N g : ℕ) {f : CompactSU N → ℝ} (hf : Continuous f) :
    suNIterHandleIntegral N g f =
      ∫ p : (Fin g → CompactSU N) × (Fin g → CompactSU N), f (handleWordG g p.1 p.2)
        ∂((Measure.pi fun _ : Fin g => suNHaarMeasure N).prod (Measure.pi fun _ : Fin g => suNHaarMeasure N)) := by
  apply Complex.ofReal_injective
  have hfC : Continuous (fun W : CompactSU N => (f W : ℂ)) := Complex.continuous_ofReal.comp hf
  rw [suNIterHandleIntegral_coe_complex, iterHandleIntegralG_eq_pi_integral (suNHaarMeasure N) g hfC,
    integral_ofReal_complex']

/-- Explicit `2g`-handle product Haar integral representation of `suNWilsonHaarPartition`. -/
theorem suNWilsonHaarPartition_eq_pi_integral {N : ℕ} (hN : 2 ≤ N) (g P : ℕ) (β : ℝ) :
    suNWilsonHaarPartition N hN g P β =
      ∫ p : (Fin g → CompactSU N) × (Fin g → CompactSU N),
        suNConvPow N (linkWeight N β) P (handleWordG g p.1 p.2)
        ∂((Measure.pi fun _ : Fin g => suNHaarMeasure N).prod (Measure.pi fun _ : Fin g => suNHaarMeasure N)) :=
  suNIterHandleIntegral_eq_pi_integral N g (continuous_suNConvPow (continuous_linkWeight N β) P)

/-- Concrete `S²` (`g = 0`, `P = 2`) Haar-integral check:
`Z_Wilson^{Haar}(N, 0, 2, β) = ∫ w_β(U) w_β(U⁻¹) dμ(U)`. -/
theorem suNWilsonHaarPartition_S2_two {N : ℕ} (hN : 2 ≤ N) (β : ℝ) :
    suNWilsonHaarPartition N hN 0 2 β =
      ∫ U : CompactSU N, linkWeight N β U * linkWeight N β U⁻¹ ∂(suNHaarMeasure N) := by
  simp only [suNWilsonHaarPartition, suNIterHandleIntegral, suNConvPow, suNConv, one_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [mul_comm])

/-- Concrete `T²` (`g = 1`, `P = 1`) Haar-integral check:
`Z_Wilson^{Haar}(N, 1, 1, β) = ∫ A, ∫ B, w_β(A B A⁻¹ B⁻¹) dμ(B) dμ(A)`. -/
theorem suNWilsonHaarPartition_T2_one {N : ℕ} (hN : 2 ≤ N) (β : ℝ) :
    suNWilsonHaarPartition N hN 1 1 β =
      ∫ A : CompactSU N,
        (∫ B : CompactSU N, linkWeight N β (A * B * A⁻¹ * B⁻¹) ∂(suNHaarMeasure N))
        ∂(suNHaarMeasure N) := by
  simp [suNWilsonHaarPartition, suNIterHandleIntegral, suNConvPow]

private lemma suNConvPow_linkWeight_lower {N : ℕ} (β : ℝ) :
    ∀ {P : ℕ}, 1 ≤ P → ∀ U : CompactSU N,
      Real.exp (-(P : ℝ) * |β|) ≤ suNConvPow N (linkWeight N β) P U := by
  intro P hP
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hP
  clear hP
  induction k with
  | zero =>
    intro U; simpa [suNConvPow_one] using (linkWeight_abs_bounds N β U).1
  | succ k ih =>
    intro U
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, suNConvPow_succ N _ (by omega)]
    unfold suNConv
    have hint : Integrable (fun V : CompactSU N =>
        suNConvPow N (linkWeight N β) (k + 1) (U * V⁻¹) * linkWeight N β V)
        (suNHaarMeasure N) :=
      (((continuous_suNConvPow (continuous_linkWeight N β) (k + 1)).comp
        (continuous_const.mul continuous_inv)).mul (continuous_linkWeight N β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    calc Real.exp (-(((k + 1) + 1 : ℕ) : ℝ) * |β|)
        = ∫ _V : CompactSU N, Real.exp (-((k + 1 : ℕ) : ℝ) * |β|) * Real.exp (-|β|) ∂(suNHaarMeasure N) := by
            rw [integral_const, probReal_univ, one_smul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ ∫ V : CompactSU N,
            suNConvPow N (linkWeight N β) (k + 1) (U * V⁻¹) * linkWeight N β V
            ∂(suNHaarMeasure N) :=
          integral_mono (integrable_const _) hint fun V =>
            mul_le_mul (ih (U * V⁻¹)) (linkWeight_abs_bounds N β V).1 (Real.exp_pos _).le
              (le_trans (Real.exp_pos _).le (ih (U * V⁻¹)))

/-- Strict positivity of the genuine `SU(N)` Wilson Haar integral partition function for every
`N ≥ 2`, `g : ℕ`, `P ≥ 1`, and `β : ℝ`. -/
theorem suNWilsonHaarPartition_pos {N : ℕ} (hN : 2 ≤ N) (g : ℕ) {P : ℕ} (hP : 1 ≤ P) (β : ℝ) :
    0 < suNWilsonHaarPartition N hN g P β := by
  rw [suNWilsonHaarPartition_eq_pi_integral hN g P β]
  let μg := (Measure.pi fun _ : Fin g => suNHaarMeasure N).prod (Measure.pi fun _ : Fin g => suNHaarMeasure N)
  have hint : Integrable (fun p : (Fin g → CompactSU N) × (Fin g → CompactSU N) =>
      suNConvPow N (linkWeight N β) P (handleWordG g p.1 p.2)) μg :=
    ((continuous_suNConvPow (continuous_linkWeight N β) P).comp
      (continuous_handleWordG g)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : Real.exp (-(P : ℝ) * |β|) ≤
      ∫ p : (Fin g → CompactSU N) × (Fin g → CompactSU N),
        suNConvPow N (linkWeight N β) P (handleWordG g p.1 p.2) ∂μg := by
    calc Real.exp (-(P : ℝ) * |β|)
        = ∫ _p : (Fin g → CompactSU N) × (Fin g → CompactSU N), Real.exp (-(P : ℝ) * |β|) ∂μg := by
            simp [μg]
      _ ≤ _ := integral_mono (integrable_const _) hint fun p => suNConvPow_linkWeight_lower β hP _
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- Strict positivity of the normalized genuine `SU(N)` Wilson Haar partition function for every
`N ≥ 2`, `g : ℕ`, `P ≥ 1`, and `β : ℝ`. -/
theorem suNWilsonHaarPartitionNorm_pos {N : ℕ} (hN : 2 ≤ N) (g : ℕ) {P : ℕ} (hP : 1 ≤ P) (β : ℝ) :
    0 < suNWilsonHaarPartitionNorm N hN g P β :=
  div_pos (suNWilsonHaarPartition_pos hN g hP β) (pow_pos (linkPartition_pos N β) P)

/-! ### 2. All-`N` Peter–Weyl Completeness and Convolution Fourier Factorization -/

/-- **All-`N` (`N ≥ 2`) Peter–Weyl Class-Function Completeness on `CompactSU N`:**
every continuous conjugation-invariant function `h : CompactSU N → ℂ` orthogonal to all irreducible
`SU(N)` characters vanishes identically. -/
theorem suN_classFn_eq_zero_of_orthogonal_chars {N : ℕ} (hN : 2 ≤ N)
    {h : CompactSU N → ℂ} (hc : Continuous h)
    (hconj : ∀ V U : CompactSU N, h (V * U * V⁻¹) = h U)
    (horth : ∀ lam : SUNDomPart N,
      ∫ U : CompactSU N, h U * star ((suNYM2DSystem N hN).char lam U) ∂(suNHaarMeasure N) = 0) :
    ∀ U : CompactSU N, h U = 0 := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hMnn : 0 ≤ M := le_trans (norm_nonneg _) (hM 1 (Set.mem_univ _))
  have hsq_le : ∀ ε : ℝ, 0 < ε → ∫ U : CompactSU N, ‖h U‖ ^ 2 ∂(suNHaarMeasure N) ≤ M * ε := fun ε hε => by
    obtain ⟨S, c, happrox⟩ := suN_class_function_uniform_approx_by_schur hN h hc (fun g k => hconj k g) hε
    let p : CompactSU N → ℂ := fun U => ∑ lam ∈ S, c lam * suNSchurClassFn N hN lam.1 U
    have hp_cont : Continuous p :=
      continuous_finsetSum S fun lam _ => continuous_const.mul (continuous_suNSchurClassFn hN lam.1)
    have hp_orth : ∫ U : CompactSU N, h U * star (p U) ∂(suNHaarMeasure N) = 0 := by
      let term : {lam : Fin N → ℕ // Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0} → CompactSU N → ℂ :=
        fun lam U => star (c lam) * (h U * star (suNSchurClassFn N hN lam.1 U))
      have hrew : (fun U : CompactSU N => h U * star (p U)) = fun U => ∑ lam ∈ S, term lam U :=
        funext fun U => by
          simp only [p, term, star_sum, star_mul', Finset.mul_sum]
          exact Finset.sum_congr rfl fun lam _ => by ring
      have hterm_int : ∀ lam ∈ S, Integrable (term lam) (suNHaarMeasure N) := fun lam _ =>
        (continuous_const.mul (hc.mul (continuous_star.comp (continuous_suNSchurClassFn hN lam.1)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hrew, integral_finsetSum S hterm_int]
      refine Finset.sum_eq_zero fun lam _ => ?_
      dsimp only [term]; rw [integral_const_mul]
      let lam' : SUNDomPart N := ⟨lam.1, lam.2.1, fun _ => lam.2.2⟩
      have hch : ∀ U : CompactSU N, suNSchurClassFn N hN lam.1 U = (suNYM2DSystem N hN).char lam' U := fun U =>
        suNSchurClassFn_eq_irrep_char hN lam.1 lam.2 U
      simp_rw [hch]
      rw [horth lam', mul_zero]
    have hnorm_sq_eq : ((∫ U : CompactSU N, ‖h U‖ ^ 2 ∂(suNHaarMeasure N) : ℝ) : ℂ) =
        ∫ U : CompactSU N, h U * star (h U - p U) ∂(suNHaarMeasure N) := by
      rw [integral_ofReal_complex']
      have hint_hh : Integrable (fun U : CompactSU N => h U * star (h U)) (suNHaarMeasure N) :=
        (hc.mul (continuous_star.comp hc)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_hp : Integrable (fun U : CompactSU N => h U * star (p U)) (suNHaarMeasure N) :=
        (hc.mul (continuous_star.comp hp_cont)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsub : (fun U : CompactSU N => h U * star (h U - p U)) =
          fun U => h U * star (h U) - h U * star (p U) := funext fun U => by rw [star_sub, mul_sub]
      rw [hsub, integral_sub hint_hh hint_hp, hp_orth, sub_zero]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hnn : 0 ≤ ∫ U : CompactSU N, ‖h U‖ ^ 2 ∂(suNHaarMeasure N) := integral_nonneg fun _ => sq_nonneg _
    have hnorm_lhs : ‖((∫ U : CompactSU N, ‖h U‖ ^ 2 ∂(suNHaarMeasure N) : ℝ) : ℂ)‖ =
        ∫ U : CompactSU N, ‖h U‖ ^ 2 ∂(suNHaarMeasure N) := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [← hnorm_lhs, hnorm_sq_eq]
    calc ‖∫ U : CompactSU N, h U * star (h U - p U) ∂(suNHaarMeasure N)‖
        ≤ ∫ U : CompactSU N, ‖h U * star (h U - p U)‖ ∂(suNHaarMeasure N) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _U : CompactSU N, M * ε ∂(suNHaarMeasure N) :=
          integral_mono (((hc.mul (continuous_star.comp (hc.sub hp_cont))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).norm) (integrable_const _) fun U => by
            rw [norm_mul, norm_star]
            exact mul_le_mul (hM U (Set.mem_univ _)) (happrox U).le (norm_nonneg _) hMnn
      _ = M * ε := by simp
  have hsq_zero : ∫ U : CompactSU N, ‖h U‖ ^ 2 ∂(suNHaarMeasure N) = 0 := by
    apply le_antisymm
    · by_contra hlt; push Not at hlt
      have h1 := hsq_le ((∫ U : CompactSU N, ‖h U‖ ^ 2 ∂(suNHaarMeasure N)) / (2 * (M + 1))) (by positivity)
      have h2 : M * ((∫ U : CompactSU N, ‖h U‖ ^ 2 ∂(suNHaarMeasure N)) / (2 * (M + 1))) <
          ∫ U : CompactSU N, ‖h U‖ ^ 2 ∂(suNHaarMeasure N) := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (M + 1))]; nlinarith
      linarith
    · exact integral_nonneg fun U => sq_nonneg ‖h U‖
  have hae : (fun U : CompactSU N => ‖h U‖ ^ 2) =ᵐ[suNHaarMeasure N] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun U => sq_nonneg ‖h U‖)
      (((continuous_norm.comp hc).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).mp hsq_zero
  intro U
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (congrFun (Measure.eq_of_ae_eq hae ((continuous_norm.comp hc).pow 2) continuous_const) U))

/-- **Pointwise Peter–Weyl Character Reconstruction on `CompactSU N` (`N ≥ 2`):**
any continuous class function `f : CompactSU N → ℂ` whose character Fourier coefficients satisfy
`∑_lam ‖ĉ_lam‖ d_lam < ∞` equals its Peter–Weyl character series pointwise everywhere. -/
theorem suN_peterWeyl_hasSum_of_summable {N : ℕ} (hN : 2 ≤ N)
    {f : CompactSU N → ℂ} (hf : Continuous f)
    (hconj : ∀ V U : CompactSU N, f (V * U * V⁻¹) = f U)
    (hc : Summable fun lam : SUNDomPart N =>
      ‖∫ U : CompactSU N, f U * star ((suNYM2DSystem N hN).char lam U) ∂(suNHaarMeasure N)‖ *
        ((suNYM2DSystem N hN).dim lam : ℝ)) (U : CompactSU N) :
    HasSum (fun lam : SUNDomPart N =>
      (∫ W : CompactSU N, f W * star ((suNYM2DSystem N hN).char lam W) ∂(suNHaarMeasure N)) *
        (suNYM2DSystem N hN).char lam U) (f U) := by
  let S := suNYM2DSystem N hN
  let c : SUNDomPart N → ℂ := fun lam => ∫ W : CompactSU N, f W * star (S.char lam W) ∂(suNHaarMeasure N)
  let g : CompactSU N → ℂ := fun X => ∑' lam : SUNDomPart N, c lam * S.char lam X
  have hsum_g : ∀ X : CompactSU N, HasSum (fun lam : SUNDomPart N => c lam * S.char lam X) (g X) := fun X =>
    (Summable.of_norm_bounded hc fun lam => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (S.char_norm_le lam X) (norm_nonneg _)).hasSum
  have hg_cont : Continuous g :=
    continuous_tsum (fun lam => continuous_const.mul (S.char_cont lam)) hc fun lam X => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (S.char_norm_le lam X) (norm_nonneg _)
  have hg_conj : ∀ V X : CompactSU N, g (V * X * V⁻¹) = g X := fun V X => by
    simp only [g, S.char_conj]
  have hfg : ∀ X : CompactSU N, f X - g X = 0 :=
    suN_classFn_eq_zero_of_orthogonal_chars hN (hf.sub hg_cont)
      (fun V X => by rw [hconj V X, hg_conj V X]) fun nu => by
      have hint_f : Integrable (fun X => f X * star (S.char nu X)) (suNHaarMeasure N) :=
        (hf.mul (continuous_star.comp (S.char_cont nu))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_g : Integrable (fun X => g X * star (S.char nu X)) (suNHaarMeasure N) :=
        (hg_cont.mul (continuous_star.comp (S.char_cont nu))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [show (fun X => (f X - g X) * star (S.char nu X)) =
          fun X => f X * star (S.char nu X) - g X * star (S.char nu X) from funext fun _ => sub_mul _ _ _,
        integral_sub hint_f hint_g]
      have hb : Summable fun m : SUNDomPart N => ‖(if m = nu then (1 : ℂ) else 0)‖ * (S.dim m : ℝ) :=
        summable_of_ne_finset_zero (s := {nu}) fun m hm => by simp [Finset.mem_singleton.not.mp hm]
      have hglue := hasSum_integral_char_star_glue S hc hb hsum_g
        (fun X => (hasSum_ite_eq nu (star (S.char nu X))).congr_fun fun m => by by_cases hm : m = nu <;> simp [hm])
      have hg_coeff : ∫ X : CompactSU N, g X * star (S.char nu X) ∂(suNHaarMeasure N) = c nu :=
        (hglue.congr_fun fun l => by
          by_cases hl : l = nu
          · subst hl; simp only [ite_true, mul_one]; rfl
          · simp [hl]).unique (hasSum_ite_eq nu (c nu))
      rw [hg_coeff, sub_self]
  rw [sub_eq_zero.mp (hfg U)]
  exact hsum_g U

/-- **Exact Character-Fourier Factorization Under Haar Convolution on `CompactSU N` (`N ≥ 2`):**
for any continuous class function `f₁` and continuous `f₂`,
`∫ (f₁ * f₂)(U) star(χ_λ(U)) dμ(U) = (1 / d_λ) (∫ f₁ star χ_λ) (∫ f₂ star χ_λ)`. -/
theorem integral_convG_star_char {N : ℕ} (hN : 2 ≤ N)
    {f₁ f₂ : CompactSU N → ℂ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hconj₁ : ∀ V U : CompactSU N, f₁ (V * U * V⁻¹) = f₁ U) (lam : SUNDomPart N) :
    ∫ U : CompactSU N, convG (suNHaarMeasure N) f₁ f₂ U * star ((suNYM2DSystem N hN).char lam U) ∂(suNHaarMeasure N) =
      (1 / ((suNYM2DSystem N hN).dim lam : ℂ)) *
        (∫ W : CompactSU N, f₁ W * star ((suNYM2DSystem N hN).char lam W) ∂(suNHaarMeasure N)) *
        (∫ V : CompactSU N, f₂ V * star ((suNYM2DSystem N hN).char lam V) ∂(suNHaarMeasure N)) := by
  let S := suNYM2DSystem N hN
  have hswap1 :
      ∫ U : CompactSU N, (∫ V : CompactSU N, f₁ (U * V⁻¹) * f₂ V * star (S.char lam U) ∂(suNHaarMeasure N))
          ∂(suNHaarMeasure N) =
        ∫ V : CompactSU N, (∫ U : CompactSU N, f₁ (U * V⁻¹) * f₂ V * star (S.char lam U) ∂(suNHaarMeasure N))
          ∂(suNHaarMeasure N) :=
    integral_integral_swap
      ((((hf₁.comp (continuous_fst.mul continuous_snd.inv)).mul (hf₂.comp continuous_snd)).mul
        ((continuous_star.comp (S.char_cont lam)).comp continuous_fst)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
  have hinner : ∀ V : CompactSU N,
      ∫ U : CompactSU N, f₁ (U * V⁻¹) * star (S.char lam U) ∂(suNHaarMeasure N) =
        ((1 / (S.dim lam : ℂ)) * star (S.char lam V)) *
          ∫ W : CompactSU N, f₁ W * star (S.char lam W) ∂(suNHaarMeasure N) := fun V => by
    have hshift : ∫ U : CompactSU N, f₁ (U * V⁻¹) * star (S.char lam U) ∂(suNHaarMeasure N) =
        ∫ W : CompactSU N, f₁ W * star (S.char lam (W * V)) ∂(suNHaarMeasure N) := by
      rw [← integral_mul_right_eq_self (μ := suNHaarMeasure N)
        (fun U => f₁ (U * V⁻¹) * star (S.char lam U)) V]
      exact integral_congr_ae (Filter.Eventually.of_forall fun W => by simp [mul_assoc])
    have hconj_eq : ∀ A : CompactSU N,
        ∫ W : CompactSU N, f₁ W * star (S.char lam (W * V)) ∂(suNHaarMeasure N) =
          ∫ W : CompactSU N, f₁ W * star (S.char lam (A * W * A⁻¹ * V)) ∂(suNHaarMeasure N) := fun A => by
      rw [← integral_mul_left_eq_self (μ := suNHaarMeasure N)
          (fun W => f₁ W * star (S.char lam (W * V))) A,
        ← integral_mul_right_eq_self (μ := suNHaarMeasure N)
          (fun W => f₁ (A * W) * star (S.char lam (A * W * V))) A⁻¹]
      exact integral_congr_ae (Filter.Eventually.of_forall fun W => by
        dsimp only; rw [show A * (W * A⁻¹) = A * W * A⁻¹ by group, hconj₁ A W])
    have havg : ∫ W : CompactSU N, f₁ W * star (S.char lam (W * V)) ∂(suNHaarMeasure N) =
        ∫ A : CompactSU N, (∫ W : CompactSU N, f₁ W * star (S.char lam (A * W * A⁻¹ * V)) ∂(suNHaarMeasure N))
          ∂(suNHaarMeasure N) := by
      simp_rw [← hconj_eq]; simp
    have hswap2 :
        ∫ A : CompactSU N, (∫ W : CompactSU N, f₁ W * star (S.char lam (A * W * A⁻¹ * V)) ∂(suNHaarMeasure N))
            ∂(suNHaarMeasure N) =
          ∫ W : CompactSU N, (∫ A : CompactSU N, f₁ W * star (S.char lam (A * W * A⁻¹ * V)) ∂(suNHaarMeasure N))
            ∂(suNHaarMeasure N) :=
      integral_integral_swap
        (((hf₁.comp continuous_snd).mul
          ((continuous_star.comp (S.char_cont lam)).comp
            ((((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_const)))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
    have hA_avg (W : CompactSU N) :
        ∫ A : CompactSU N, star (S.char lam (A * W * A⁻¹ * V)) ∂(suNHaarMeasure N) =
          (star (S.char lam W) / (S.dim lam : ℂ)) * star (S.char lam V) := by
      change ∫ A : CompactSU N, starRingEnd ℂ (S.char lam (A * W * A⁻¹ * V)) ∂S.μ = _
      rw [integral_conj, S.char_conj_avg lam W V, map_mul, map_div₀, Complex.conj_natCast]; rfl
    rw [hshift, havg, hswap2]
    simp_rw [integral_const_mul, hA_avg]
    rw [show (fun W : CompactSU N => f₁ W * ((star (S.char lam W) / (S.dim lam : ℂ)) * star (S.char lam V))) =
        fun W => ((1 / (S.dim lam : ℂ)) * star (S.char lam V)) * (f₁ W * star (S.char lam W)) from
        funext fun W => by ring, integral_const_mul]
  calc ∫ U : CompactSU N, convG (suNHaarMeasure N) f₁ f₂ U * star (S.char lam U) ∂(suNHaarMeasure N)
      = ∫ U : CompactSU N, (∫ V : CompactSU N, f₁ (U * V⁻¹) * f₂ V * star (S.char lam U) ∂(suNHaarMeasure N))
          ∂(suNHaarMeasure N) :=
        integral_congr_ae (Filter.Eventually.of_forall fun U => by
          dsimp only [convG]; exact (integral_mul_const _ _).symm)
    _ = ∫ V : CompactSU N, (∫ U : CompactSU N, f₁ (U * V⁻¹) * f₂ V * star (S.char lam U) ∂(suNHaarMeasure N))
          ∂(suNHaarMeasure N) := hswap1
    _ = ∫ V : CompactSU N, f₂ V * (∫ U : CompactSU N, f₁ (U * V⁻¹) * star (S.char lam U) ∂(suNHaarMeasure N))
          ∂(suNHaarMeasure N) :=
        integral_congr_ae (Filter.Eventually.of_forall fun V => by
          dsimp only; rw [← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun U => by ring))
    _ = ∫ V : CompactSU N,
          f₂ V * (((1 / (S.dim lam : ℂ)) * star (S.char lam V)) *
            ∫ W : CompactSU N, f₁ W * star (S.char lam W) ∂(suNHaarMeasure N)) ∂(suNHaarMeasure N) :=
        integral_congr_ae (Filter.Eventually.of_forall fun V => by dsimp only; rw [hinner V])
    _ = (1 / (S.dim lam : ℂ)) *
          (∫ W : CompactSU N, f₁ W * star (S.char lam W) ∂(suNHaarMeasure N)) *
          (∫ V : CompactSU N, f₂ V * star (S.char lam V) ∂(suNHaarMeasure N)) := by
        rw [show (fun V : CompactSU N =>
            f₂ V * (((1 / (S.dim lam : ℂ)) * star (S.char lam V)) *
              ∫ W : CompactSU N, f₁ W * star (S.char lam W) ∂(suNHaarMeasure N))) =
          fun V => ((1 / (S.dim lam : ℂ)) * ∫ W : CompactSU N, f₁ W * star (S.char lam W) ∂(suNHaarMeasure N)) *
            (f₂ V * star (S.char lam V)) from funext fun V => by ring, integral_const_mul]

/-- Exact character-Fourier coefficient of the single-plaquette Wilson Boltzmann weight `linkWeight N β`. -/
lemma integral_linkWeight_star_char {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (β : ℝ) :
    ∫ U : CompactSU N, (linkWeight N β U : ℂ) * star ((suNYM2DSystem N hN).char lam U) ∂(suNHaarMeasure N) =
      (suNWeylDimReal N lam.val : ℂ) * ((linkPartition N β * suNPlaqCharRatioReal N hN lam β : ℝ) : ℂ) := by
  have hr := suNPlaqCharRatio_eq_ofReal hN lam β
  unfold suNPlaqCharRatio at hr
  have hd_pos : 0 < suNWeylDimReal N lam.val := suNWeylDimReal_pos lam.antitone
  have hZ_pos : 0 < linkPartition N β := linkPartition_pos N β
  have hdZ_ne : (suNWeylDimReal N lam.val : ℂ) * (linkPartition N β : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hd_pos.ne') (Complex.ofReal_ne_zero.mpr hZ_pos.ne')
  have hmul := congrArg (fun z : ℂ => ((suNWeylDimReal N lam.val : ℂ) * (linkPartition N β : ℂ)) * z) hr
  rw [← mul_assoc, mul_one_div_cancel hdZ_ne, one_mul] at hmul
  change ∫ U : CompactSU N, (Real.exp ((β / (N : ℝ)) * (U.1.trace).re) : ℂ) *
      star ((suNYM2DSystem N hN).char lam U) ∂(suNHaarMeasure N) = _
  rw [hmul, Complex.ofReal_mul]; ring

/-- Exact character-Fourier coefficient of the `P`-fold plaquette convolution `(linkWeight N β)^{*P}`
for every `N ≥ 2`, `P ≥ 1`, `lam : SUNDomPart N`, and `β : ℝ`. -/
theorem integral_suNConvPow_linkWeight_star_char {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (β : ℝ) :
    ∀ {P : ℕ}, 1 ≤ P →
      ∫ U : CompactSU N,
          (suNConvPow N (linkWeight N β) P U : ℂ) * star ((suNYM2DSystem N hN).char lam U)
          ∂(suNHaarMeasure N) =
        (suNWeylDimReal N lam.val : ℂ) *
          ((linkPartition N β * suNPlaqCharRatioReal N hN lam β : ℝ) : ℂ) ^ P := by
  intro P hP
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hP
  clear hP
  induction k with
  | zero =>
    simpa [suNConvPow_one] using integral_linkWeight_star_char hN lam β
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, suNConvPow_succ N _ (by omega)]
    simp_rw [suNConv_coe_complex]
    have hconv := integral_convG_star_char hN
      (f₁ := fun W : CompactSU N => (suNConvPow N (linkWeight N β) (k + 1) W : ℂ))
      (f₂ := fun W : CompactSU N => (linkWeight N β W : ℂ))
      (Complex.continuous_ofReal.comp (continuous_suNConvPow (continuous_linkWeight N β) (k + 1)))
      (Complex.continuous_ofReal.comp (continuous_linkWeight N β))
      (fun V U => congrArg Complex.ofReal (suNConvPow_conj (linkWeight_conj N β) (k + 1) V U)) lam
    rw [hconv, ih, integral_linkWeight_star_char hN lam β]
    have hd_eq : ((suNYM2DSystem N hN).dim lam : ℂ) = (suNWeylDimReal N lam.val : ℂ) := by
      rw [← Complex.ofReal_natCast, suNYM2DSystem_dim_cast hN lam]
    have hd_ne : (suNWeylDimReal N lam.val : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (suNWeylDimReal_pos lam.antitone).ne'
    rw [hd_eq, pow_succ]
    field_simp [hd_ne]; ring

end
end SymmetryPhysics.YangMills2D.SUN
