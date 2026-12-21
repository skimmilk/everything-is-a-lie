/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Geometry.SU2MigdalWitten
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Continuum Physical Hilbert Space, Diagonal `C₀`-Semigroup Infrastructure, and Peter–Weyl Embedding for 2D `SU(2)` Yang–Mills

Provides the analytic Hilbert-space foundation for continuum Osterwalder–Schrader (OS)
reconstruction in 2D Yang–Mills theory on the cylinder `S¹_L × ℝ`:

1. **Generic Diagonal `C₀`-Semigroup Infrastructure on `lp (fun _ : ι => ℂ) 2`:**
   bounded diagonal contraction operators `diagOp w hw`, exact self-adjointness, positivity,
   spectral gap contraction on the orthogonal complement of the ground-state index, connected
   correlator exponential clustering, and strong continuity (`C₀`-semigroup property) as `t → 0⁺`
   via dominated convergence on `ℓ²`.
2. **Continuum Physical Hilbert Space `YM2DHilbert := lp (fun _ : ℕ => ℂ) 2`:**
   orthonormal Peter–Weyl character basis `charKet n`, unique vacuum state `vacuumState := charKet 0`,
   and orthogonal complement `vacuumOrth := (ℂ ∙ vacuumState)ᗮ`.
3. **Peter–Weyl Fourier Embedding of Continuous Class Functions on `CompactSU 2`:**
   Fourier coefficients `su2FourierCoeff`, Bessel's inequality `bessel_su2FourierCoeff`,
   embedding `classFnToHilbert`, injectivity on continuous conjugation-invariant functions,
   exact Parseval inner-product equality `inner_classFnToHilbert_charPoly` on character polynomials,
   and exact heat-kernel convolution diagonalization
   `∫ V, heatKernel (g² L t) (U V⁻¹) * χ_n(V) dμ(V) = exp(-g² L C₂(n/2) t) * χ_n(U)`.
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
open MeasureTheory Filter Topology

noncomputable section

/-! ### 1. Generic Diagonal `C₀`-Semigroup Infrastructure on `ℓ²(ι, ℂ)` -/

section DiagOp

variable {ι : Type*}

lemma lp2_summable_norm_sq (ψ : lp (fun _ : ι => ℂ) 2) :
    Summable (fun i : ι => ‖ψ i‖ ^ 2) := by
  simpa using (lp.memℓp ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

lemma lp2_norm_sq_eq_tsum (ψ : lp (fun _ : ι => ℂ) 2) :
    ‖ψ‖ ^ 2 = ∑' i : ι, ‖ψ i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ

lemma lp2_hasSum_inner (φ ψ : lp (fun _ : ι => ℂ) 2) :
    HasSum (fun i : ι => starRingEnd ℂ (φ i) * ψ i) (⟪φ, ψ⟫_ℂ) := by
  simpa [Complex.inner, mul_comm] using lp.hasSum_inner (𝕜 := ℂ) φ ψ

lemma lp2_inner_eq_tsum (φ ψ : lp (fun _ : ι => ℂ) 2) :
    ⟪φ, ψ⟫_ℂ = ∑' i : ι, starRingEnd ℂ (φ i) * ψ i :=
  (lp2_hasSum_inner φ ψ).tsum_eq.symm

private def diagFun (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) (ψ : lp (fun _ : ι => ℂ) 2) :
    lp (fun _ : ι => ℂ) 2 :=
  ⟨fun i => w i • ψ i, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <| by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_) (lp2_summable_norm_sq ψ)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_eq_abs, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hw i, abs_nonneg (w i)])⟩

/-- Bounded diagonal contraction operator on `lp (fun _ : ι => ℂ) 2` multiplying component `i` by
a real weight `w i` with `|w i| ≤ 1`. -/
def diagOp (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := diagFun w hw
      map_add' := fun φ ψ => lp.ext <| funext fun i => by
        change w i • (φ i + ψ i) = w i • φ i + w i • ψ i; exact smul_add _ _ _
      map_smul' := fun c ψ => lp.ext <| funext fun i => by
        change w i • (c * ψ i) = c * (w i • ψ i)
        simp only [Complex.real_smul]; ring }
    1 fun ψ => by
      change ‖diagFun w hw ψ‖ ≤ 1 * ‖ψ‖
      rw [one_mul]
      have hsq : ‖diagFun w hw ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
        rw [lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum]
        refine (lp2_summable_norm_sq (diagFun w hw ψ)).tsum_le_tsum (fun i => ?_)
          (lp2_summable_norm_sq ψ)
        change ‖w i • ψ i‖ ^ 2 ≤ ‖ψ i‖ ^ 2
        rw [norm_smul, Real.norm_eq_abs, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hw i, abs_nonneg (w i)])
      nlinarith [norm_nonneg (diagFun w hw ψ), norm_nonneg ψ]

lemma diagOp_apply (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) (ψ : lp (fun _ : ι => ℂ) 2) (i : ι) :
    (diagOp w hw ψ) i = w i • ψ i := rfl

lemma diagOp_norm_le_one (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    ‖diagOp w hw‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma diagOp_selfAdjoint (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (φ ψ : lp (fun _ : ι => ℂ) 2) :
    ⟪diagOp w hw φ, ψ⟫_ℂ = ⟪φ, diagOp w hw ψ⟫_ℂ := by
  rw [lp2_inner_eq_tsum, lp2_inner_eq_tsum]
  refine tsum_congr fun i => ?_
  simp only [diagOp_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]; ring

lemma diagOp_inner_self (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) (ψ : lp (fun _ : ι => ℂ) 2) :
    ⟪ψ, diagOp w hw ψ⟫_ℂ = ((∑' i : ι, w i * ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  rw [lp2_inner_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  simp only [diagOp_apply, Complex.real_smul, Complex.ofReal_mul]
  rw [show starRingEnd ℂ (ψ i) * ((w i : ℂ) * ψ i) = (w i : ℂ) * (starRingEnd ℂ (ψ i) * ψ i) by ring,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

lemma diagOp_pos (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) (hnn : ∀ i, 0 ≤ w i)
    (ψ : lp (fun _ : ι => ℂ) 2) :
    0 ≤ (⟪ψ, diagOp w hw ψ⟫_ℂ).re ∧ (⟪ψ, diagOp w hw ψ⟫_ℂ).im = 0 := by
  rw [diagOp_inner_self w hw ψ, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨tsum_nonneg fun i => mul_nonneg (hnn i) (sq_nonneg _), rfl⟩

lemma diagOp_gap_bound (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) {i₀ : ι} {B : ℝ} (hB : 0 ≤ B)
    (hgap : ∀ i : ι, i ≠ i₀ → |w i| ≤ B) {ψ : lp (fun _ : ι => ℂ) 2} (hψ0 : ψ i₀ = 0) :
    ‖diagOp w hw ψ‖ ≤ B * ‖ψ‖ := by
  have hsq : ‖diagOp w hw ψ‖ ^ 2 ≤ (B * ‖ψ‖) ^ 2 := by
    rw [lp2_norm_sq_eq_tsum, mul_pow, lp2_norm_sq_eq_tsum, ← tsum_mul_left]
    refine (lp2_summable_norm_sq (diagOp w hw ψ)).tsum_le_tsum (fun i => ?_)
      ((lp2_summable_norm_sq ψ).mul_left (B ^ 2))
    by_cases hi : i = i₀
    · subst hi; simp [diagOp_apply, hψ0]
    · rw [diagOp_apply, norm_smul, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hgap i hi) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (diagOp w hw ψ), mul_nonneg hB (norm_nonneg ψ)]

lemma diagOp_connected_correlator_bound [DecidableEq ι] (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1)
    {i₀ : ι} (hw0 : w i₀ = 1) {B : ℝ} (hB : 0 ≤ B) (hgap : ∀ i : ι, i ≠ i₀ → |w i| ≤ B)
    (φ ψ : lp (fun _ : ι => ℂ) 2) :
    let Ω : lp (fun _ : ι => ℂ) 2 := lp.single 2 i₀ (1 : ℂ)
    ‖⟪φ, diagOp w hw ψ⟫_ℂ - ⟪φ, Ω⟫_ℂ * ⟪Ω, ψ⟫_ℂ‖ ≤
      B * ‖φ - ⟪Ω, φ⟫_ℂ • Ω‖ * ‖ψ - ⟪Ω, ψ⟫_ℂ • Ω‖ := by
  intro Ω
  let φPerp : lp (fun _ : ι => ℂ) 2 := φ - ⟪Ω, φ⟫_ℂ • Ω
  let ψPerp : lp (fun _ : ι => ℂ) 2 := ψ - ⟪Ω, ψ⟫_ℂ • Ω
  have hΩ_apply : ∀ i : ι, Ω i = if i = i₀ then 1 else 0 := fun i => by
    simp [Ω, lp.single_apply, Pi.single_apply]
  have hinner_Ω : ∀ v : lp (fun _ : ι => ℂ) 2, ⟪Ω, v⟫_ℂ = v i₀ := fun v => by
    simp [Ω, lp.inner_single_left]
  have hφ0 : φPerp i₀ = 0 := by
    change φ i₀ - ⟪Ω, φ⟫_ℂ * Ω i₀ = 0; rw [hinner_Ω, hΩ_apply, if_pos rfl, mul_one, sub_self]
  have hψ0 : ψPerp i₀ = 0 := by
    change ψ i₀ - ⟪Ω, ψ⟫_ℂ * Ω i₀ = 0; rw [hinner_Ω, hΩ_apply, if_pos rfl, mul_one, sub_self]
  have hΩ_fix : diagOp w hw Ω = Ω := lp.ext <| funext fun i => by
    rw [diagOp_apply, hΩ_apply]; by_cases hi : i = i₀
    · subst hi; simp [hw0]
    · simp [hi]
  have hΩ_norm : ⟪Ω, Ω⟫_ℂ = 1 := by rw [hinner_Ω, hΩ_apply, if_pos rfl]
  have hφ_orth : ⟪φPerp, Ω⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hinner_Ω, hφ0, map_zero]
  have hTψ_orth : ⟪Ω, diagOp w hw ψPerp⟫_ℂ = 0 := by
    rw [← diagOp_selfAdjoint, hΩ_fix, hinner_Ω, hψ0]
  have hdecomp : ⟪φ, diagOp w hw ψ⟫_ℂ - ⟪φ, Ω⟫_ℂ * ⟪Ω, ψ⟫_ℂ = ⟪φPerp, diagOp w hw ψPerp⟫_ℂ := by
    have hφ_eq : φ = φPerp + ⟪Ω, φ⟫_ℂ • Ω := by simp [φPerp]
    have hψ_eq : ψ = ψPerp + ⟪Ω, ψ⟫_ℂ • Ω := by simp [ψPerp]
    conv_lhs => rw [hφ_eq, hψ_eq]
    rw [map_add, map_smul, hΩ_fix, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      hφ_orth, hTψ_orth, hΩ_norm]
    have h1 : ⟪φPerp + ⟪Ω, φ⟫_ℂ • Ω, Ω⟫_ℂ = starRingEnd ℂ ⟪Ω, φ⟫_ℂ := by
      rw [inner_add_left, hφ_orth, zero_add, inner_smul_left, hΩ_norm, mul_one]
    have h2 : ⟪Ω, ψPerp + ⟪Ω, ψ⟫_ℂ • Ω⟫_ℂ = ⟪Ω, ψ⟫_ℂ := by
      rw [inner_add_right, hinner_Ω, hψ0, zero_add, inner_smul_right, hΩ_norm, mul_one]
    rw [h1, h2]; ring
  rw [hdecomp]
  calc ‖⟪φPerp, diagOp w hw ψPerp⟫_ℂ‖
      ≤ ‖φPerp‖ * ‖diagOp w hw ψPerp‖ := norm_inner_le_norm _ _
    _ ≤ ‖φPerp‖ * (B * ‖ψPerp‖) := mul_le_mul_of_nonneg_left (diagOp_gap_bound w hw hB hgap hψ0) (norm_nonneg _)
    _ = B * ‖φPerp‖ * ‖ψPerp‖ := by ring

lemma diagExpOp_tendsto_zero (E : ι → ℝ) (hE : ∀ i, 0 ≤ E i) (c : ℝ)
    (w : ℝ → ι → ℝ) (hw : ∀ t i, |w t i| ≤ 1)
    (hw_eq : ∀ t i, w t i = Real.exp (-max 0 (c * t) * E i))
    (ψ : lp (fun _ : ι => ℂ) 2) :
    Tendsto (fun t : ℝ => diagOp (w t) (hw t) ψ) (nhdsWithin 0 (Set.Ici 0)) (nhds ψ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_lim : Tendsto (fun t : ℝ => ‖diagOp (w t) (hw t) ψ - ψ‖ ^ 2)
      (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
    rw [show nhds (0 : ℝ) = nhds (∑' _i : ι, (0 : ℝ)) by simp]
    have hrew : ∀ t : ℝ, ‖diagOp (w t) (hw t) ψ - ψ‖ ^ 2 =
        ∑' i : ι, (w t i - 1) ^ 2 * ‖ψ i‖ ^ 2 := fun t => by
      rw [lp2_norm_sq_eq_tsum]
      refine tsum_congr fun i => ?_
      change ‖w t i • ψ i - ψ i‖ ^ 2 = (w t i - 1) ^ 2 * ‖ψ i‖ ^ 2
      rw [show w t i • ψ i - ψ i = (w t i - 1) • ψ i by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hrew]
    refine tendsto_tsum_of_dominated_convergence (lp2_summable_norm_sq ψ) (fun i => ?_) ?_
    · have hcont : Continuous (fun t : ℝ => (w t i - 1) ^ 2 * ‖ψ i‖ ^ 2) := by
        simp_rw [hw_eq]; fun_prop
      simpa [hw_eq] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)))
    · filter_upwards with t i
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hw_pos : 0 < w t i := by rw [hw_eq]; exact Real.exp_pos _
      have hw_le : w t i ≤ 1 := by
        rw [hw_eq]; exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_left (0 : ℝ) (c * t), hE i])
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have hsqrt : Tendsto (fun t : ℝ => Real.sqrt (‖diagOp (w t) (hw t) ψ - ψ‖ ^ 2))
      (nhdsWithin 0 (Set.Ici 0)) (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

end DiagOp

/-! ### 2. Continuum Physical Hilbert Space `YM2DHilbert` and Peter–Weyl Embedding -/

/-- Continuum physical Hilbert space `L²_class(SU(2), dμ) ≅ ℓ²(ℕ, ℂ)` of 2D `SU(2)` Yang–Mills on
the spatial circle `S¹_L`, realized in the orthonormal Peter–Weyl character basis `{|χ_n⟩}`. -/
abbrev YM2DHilbert := lp (fun _ : ℕ => ℂ) 2

/-- Orthonormal spin-`n/2` character basis vector `|χ_n⟩ ∈ YM2DHilbert`. -/
def charKet (n : ℕ) : YM2DHilbert := lp.single 2 n (1 : ℂ)

/-- Unique continuum gauge-invariant vacuum state `|Ω⟩ = |χ_0⟩` (trivial representation). -/
def vacuumState : YM2DHilbert := charKet 0

/-- Orthogonal complement `(ℂ ∙ |Ω⟩)ᗮ` of the vacuum ray in `YM2DHilbert`. -/
def vacuumOrth : Submodule ℂ YM2DHilbert := (ℂ ∙ vacuumState)ᗮ

@[simp] lemma inner_charKet_left (n : ℕ) (ψ : YM2DHilbert) :
    ⟪charKet n, ψ⟫_ℂ = ψ n := by
  simp [charKet, lp.inner_single_left]

@[simp] lemma inner_charKet_right (n : ℕ) (ψ : YM2DHilbert) :
    ⟪ψ, charKet n⟫_ℂ = starRingEnd ℂ (ψ n) := by
  rw [← inner_conj_symm, inner_charKet_left]

lemma charKet_inner (m n : ℕ) :
    ⟪charKet m, charKet n⟫_ℂ = if m = n then 1 else 0 := by
  rw [inner_charKet_left]; simp [charKet, lp.single_apply, Pi.single_apply]

lemma norm_charKet (n : ℕ) : ‖charKet n‖ = 1 := by
  simp [charKet, lp.norm_single]

lemma mem_vacuumOrth_iff (ψ : YM2DHilbert) : ψ ∈ vacuumOrth ↔ ψ 0 = 0 := by
  rw [vacuumOrth, Submodule.mem_orthogonal_singleton_iff_inner_right, vacuumState, inner_charKet_left]

lemma charKet_mem_vacuumOrth {n : ℕ} (hn : 1 ≤ n) : charKet n ∈ vacuumOrth := by
  rw [mem_vacuumOrth_iff]; simp [charKet, lp.single_apply, show (0 : ℕ) ≠ n by omega]

/-- Peter–Weyl Fourier coefficient `⟨χ_n, f⟩_{L²(SU(2))}` of a function `f : CompactSU 2 → ℂ`. -/
def su2FourierCoeff (f : CompactSU 2 → ℂ) (n : ℕ) : ℂ :=
  ∫ U, f U * (su2CharOnGroup n U : ℂ) ∂su2HaarMeasure

lemma integral_ofReal_su2 (h : CompactSU 2 → ℝ) (hh : Continuous h) :
    ∫ U, (h U : ℂ) ∂su2HaarMeasure = ((∫ U, h U ∂su2HaarMeasure : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm
    (hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

lemma integral_su2CharOnGroup_mul_complex (m n : ℕ) :
    ∫ U, (su2CharOnGroup m U : ℂ) * (su2CharOnGroup n U : ℂ) ∂su2HaarMeasure =
      if m = n then (1 : ℂ) else 0 := by
  have h : (fun U : CompactSU 2 => (su2CharOnGroup m U : ℂ) * (su2CharOnGroup n U : ℂ)) =
      fun U => ((su2CharOnGroup m U * su2CharOnGroup n U : ℝ) : ℂ) :=
    funext fun U => (Complex.ofReal_mul _ _).symm
  rw [h, integral_ofReal_su2 (fun U => su2CharOnGroup m U * su2CharOnGroup n U)
      ((continuous_su2CharOnGroup m).mul (continuous_su2CharOnGroup n)),
    integral_su2CharOnGroup_mul]
  split_ifs <;> simp

/-- **Bessel's inequality on `CompactSU 2`:** for every continuous function `f : CompactSU 2 → ℂ`
and every finite set `s : Finset ℕ`, `∑_{n ∈ s} ‖⟨χ_n, f⟩‖² ≤ ∫ ‖f(U)‖² dμ(U)`. -/
theorem bessel_su2FourierCoeff {f : CompactSU 2 → ℂ} (hf : Continuous f) (s : Finset ℕ) :
    ∑ n ∈ s, ‖su2FourierCoeff f n‖ ^ 2 ≤ ∫ U, ‖f U‖ ^ 2 ∂su2HaarMeasure := by
  let p : CompactSU 2 → ℂ := fun U => ∑ n ∈ s, su2FourierCoeff f n * (su2CharOnGroup n U : ℂ)
  have hp_cont : Continuous p :=
    continuous_finsetSum s fun n _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_su2CharOnGroup n))
  let g : CompactSU 2 → ℂ := fun U => f U - p U
  have hg_cont : Continuous g := hf.sub hp_cont
  have hnn : 0 ≤ ∫ U, ‖g U‖ ^ 2 ∂su2HaarMeasure := integral_nonneg fun _ => sq_nonneg _
  have hC : ((∫ U, ‖g U‖ ^ 2 ∂su2HaarMeasure : ℝ) : ℂ) =
      ∫ U, starRingEnd ℂ (g U) * g U ∂su2HaarMeasure := by
    rw [← integral_ofReal_su2 (fun U => ‖g U‖ ^ 2) (hg_cont.norm.pow 2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
      dsimp only; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self])
  have hint : ∀ h : CompactSU 2 → ℂ, Continuous h → Integrable h su2HaarMeasure := fun h hc =>
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp : ∫ U, starRingEnd ℂ (g U) * g U ∂su2HaarMeasure =
      ((∫ U, ‖f U‖ ^ 2 ∂su2HaarMeasure : ℝ) : ℂ) - ∑ n ∈ s, ((‖su2FourierCoeff f n‖ ^ 2 : ℝ) : ℂ) := by
    have hsplit : (fun U => starRingEnd ℂ (g U) * g U) =
        fun U => (starRingEnd ℂ (f U) * f U - starRingEnd ℂ (f U) * p U) -
          (starRingEnd ℂ (p U) * f U - starRingEnd ℂ (p U) * p U) :=
      funext fun U => by simp only [g, map_sub]; ring
    have hi1 : Integrable (fun U => starRingEnd ℂ (f U) * f U) su2HaarMeasure :=
      hint _ ((Complex.continuous_conj.comp hf).mul hf)
    have hi2 : Integrable (fun U => starRingEnd ℂ (f U) * p U) su2HaarMeasure :=
      hint _ ((Complex.continuous_conj.comp hf).mul hp_cont)
    have hi3 : Integrable (fun U => starRingEnd ℂ (p U) * f U) su2HaarMeasure :=
      hint _ ((Complex.continuous_conj.comp hp_cont).mul hf)
    have hi4 : Integrable (fun U => starRingEnd ℂ (p U) * p U) su2HaarMeasure :=
      hint _ ((Complex.continuous_conj.comp hp_cont).mul hp_cont)
    rw [hsplit, integral_sub (f := fun U => starRingEnd ℂ (f U) * f U - starRingEnd ℂ (f U) * p U)
        (g := fun U => starRingEnd ℂ (p U) * f U - starRingEnd ℂ (p U) * p U) (hi1.sub hi2) (hi3.sub hi4),
      integral_sub hi1 hi2, integral_sub hi3 hi4]
    have hff : ∫ U, starRingEnd ℂ (f U) * f U ∂su2HaarMeasure = ((∫ U, ‖f U‖ ^ 2 ∂su2HaarMeasure : ℝ) : ℂ) := by
      rw [← integral_ofReal_su2 (fun U => ‖f U‖ ^ 2) (hf.norm.pow 2)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
        dsimp only; rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq])
    have hpf : ∫ U, starRingEnd ℂ (p U) * f U ∂su2HaarMeasure = ∑ n ∈ s, ((‖su2FourierCoeff f n‖ ^ 2 : ℝ) : ℂ) := by
      have hrew : (fun U => starRingEnd ℂ (p U) * f U) =
          fun U => ∑ n ∈ s, starRingEnd ℂ (su2FourierCoeff f n) * (f U * (su2CharOnGroup n U : ℂ)) :=
        funext fun U => by
          simp only [p, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew, integral_finsetSum (f := fun n U => starRingEnd ℂ (su2FourierCoeff f n) * (f U * (su2CharOnGroup n U : ℂ)))
        s fun n _ => hint _ (continuous_const.mul (hf.mul (Complex.continuous_ofReal.comp (continuous_su2CharOnGroup n))))]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_const_mul, ← su2FourierCoeff, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    have hfp : ∫ U, starRingEnd ℂ (f U) * p U ∂su2HaarMeasure = ∑ n ∈ s, ((‖su2FourierCoeff f n‖ ^ 2 : ℝ) : ℂ) := by
      have hconj : ∫ U, starRingEnd ℂ (f U) * p U ∂su2HaarMeasure =
          starRingEnd ℂ (∫ U, starRingEnd ℂ (p U) * f U ∂su2HaarMeasure) := by
        rw [← integral_conj]
        exact integral_congr_ae (Filter.Eventually.of_forall fun U => by simp [mul_comm])
      rw [hconj, hpf, map_sum]
      exact Finset.sum_congr rfl fun n _ => Complex.conj_ofReal _
    have hpp : ∫ U, starRingEnd ℂ (p U) * p U ∂su2HaarMeasure = ∑ n ∈ s, ((‖su2FourierCoeff f n‖ ^ 2 : ℝ) : ℂ) := by
      have hrew : (fun U => starRingEnd ℂ (p U) * p U) =
          fun U => ∑ m ∈ s, ∑ n ∈ s,
            (starRingEnd ℂ (su2FourierCoeff f m) * su2FourierCoeff f n) *
              ((su2CharOnGroup m U : ℂ) * (su2CharOnGroup n U : ℂ)) :=
        funext fun U => by
          simp only [p, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      rw [hrew, integral_finsetSum (f := fun m U => ∑ n ∈ s,
          (starRingEnd ℂ (su2FourierCoeff f m) * su2FourierCoeff f n) *
            ((su2CharOnGroup m U : ℂ) * (su2CharOnGroup n U : ℂ))) s fun m _ =>
        hint _ (continuous_finsetSum s fun n _ => continuous_const.mul
          ((Complex.continuous_ofReal.comp (continuous_su2CharOnGroup m)).mul
            (Complex.continuous_ofReal.comp (continuous_su2CharOnGroup n))))]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [integral_finsetSum (f := fun n U =>
          (starRingEnd ℂ (su2FourierCoeff f m) * su2FourierCoeff f n) *
            ((su2CharOnGroup m U : ℂ) * (su2CharOnGroup n U : ℂ))) s fun n _ =>
        hint _ (continuous_const.mul
          ((Complex.continuous_ofReal.comp (continuous_su2CharOnGroup m)).mul
            (Complex.continuous_ofReal.comp (continuous_su2CharOnGroup n))))]
      simp_rw [integral_const_mul, integral_su2CharOnGroup_mul_complex]
      rw [Finset.sum_eq_single m (fun n _ hnm => by simp [Ne.symm hnm]) (fun h => absurd hm h),
        if_pos rfl, mul_one, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [hff, hfp, hpf, hpp]; ring
  have hre := congr_arg Complex.re (hC.trans hexp)
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.re_sum] at hre
  linarith

theorem summable_su2FourierCoeff_sq {f : CompactSU 2 → ℂ} (hf : Continuous f) :
    Summable (fun n : ℕ => ‖su2FourierCoeff f n‖ ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (bessel_su2FourierCoeff hf)

/-- Peter–Weyl Fourier coefficient map `CompactSU 2 → ℂ` into `YM2DHilbert = ℓ²(ℕ, ℂ)`. -/
def classFnToHilbert (f : CompactSU 2 → ℂ) : YM2DHilbert := by
  classical
  exact if h : Summable (fun n : ℕ => ‖su2FourierCoeff f n‖ ^ 2) then
    ⟨su2FourierCoeff f, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by simpa using h)⟩
  else 0

lemma classFnToHilbert_apply {f : CompactSU 2 → ℂ} (hf : Continuous f) (n : ℕ) :
    classFnToHilbert f n = su2FourierCoeff f n := by
  classical
  simp only [classFnToHilbert, dif_pos (summable_su2FourierCoeff_sq hf)]

theorem classFnToHilbert_su2Char (n : ℕ) :
    classFnToHilbert (fun U => (su2CharOnGroup n U : ℂ)) = charKet n := by
  refine lp.ext <| funext fun m => ?_
  have hc : Continuous (fun U : CompactSU 2 => (su2CharOnGroup n U : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_su2CharOnGroup n)
  rw [classFnToHilbert_apply hc m, su2FourierCoeff, integral_su2CharOnGroup_mul_complex]
  simp [charKet, lp.single_apply, Pi.single_apply, eq_comm]

/-- Injectivity of `classFnToHilbert` on continuous class functions on `CompactSU 2`. -/
theorem classFnToHilbert_injective_on_classFn {f : CompactSU 2 → ℂ}
    (hf : Continuous f) (hconj : ∀ U V : CompactSU 2, f (V * U * V⁻¹) = f U)
    (h0 : classFnToHilbert f = 0) : ∀ U : CompactSU 2, f U = 0 := by
  have horth : ∀ n : ℕ, su2FourierCoeff f n = 0 := fun n => by
    rw [← classFnToHilbert_apply hf n, h0]; rfl
  have hre : ∀ U : CompactSU 2, (f U).re = 0 :=
    su2_classFn_eq_zero_of_orthogonal_chars (Complex.continuous_re.comp hf)
      (fun U V => by rw [hconj U V]) fun m => by
        have hint : Integrable (fun U => f U * (su2CharOnGroup m U : ℂ)) su2HaarMeasure :=
          (hf.mul (Complex.continuous_ofReal.comp (continuous_su2CharOnGroup m))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hcomm := Complex.reCLM.integral_comp_comm hint
        have hm := congr_arg Complex.re (horth m)
        change Complex.reCLM (∫ U, f U * (su2CharOnGroup m U : ℂ) ∂su2HaarMeasure) = 0 at hm
        rw [← hcomm] at hm
        simpa [Complex.reCLM_apply] using hm
  have him : ∀ U : CompactSU 2, (f U).im = 0 :=
    su2_classFn_eq_zero_of_orthogonal_chars (Complex.continuous_im.comp hf)
      (fun U V => by rw [hconj U V]) fun m => by
        have hint : Integrable (fun U => f U * (su2CharOnGroup m U : ℂ)) su2HaarMeasure :=
          (hf.mul (Complex.continuous_ofReal.comp (continuous_su2CharOnGroup m))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hcomm := Complex.imCLM.integral_comp_comm hint
        have hm := congr_arg Complex.im (horth m)
        change Complex.imCLM (∫ U, f U * (su2CharOnGroup m U : ℂ) ∂su2HaarMeasure) = 0 at hm
        rw [← hcomm] at hm
        simpa [Complex.imCLM_apply] using hm
  intro U; exact Complex.ext (hre U) (him U)

/-- Finite linear combination of irreducible `SU(2)` characters (`charPoly c U = ∑ c_n χ_n(U)`). -/
def charPoly (c : ℕ →₀ ℂ) (U : CompactSU 2) : ℂ :=
  c.sum fun n a => a * (su2CharOnGroup n U : ℂ)

lemma continuous_charPoly (c : ℕ →₀ ℂ) : Continuous (charPoly c) := by
  unfold charPoly Finsupp.sum
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_su2CharOnGroup n))

lemma classFnToHilbert_charPoly_apply (c : ℕ →₀ ℂ) (m : ℕ) :
    classFnToHilbert (charPoly c) m = c m := by
  rw [classFnToHilbert_apply (continuous_charPoly c) m, su2FourierCoeff]
  have hrew : (fun U => charPoly c U * (su2CharOnGroup m U : ℂ)) =
      fun U => ∑ n ∈ c.support, c n * ((su2CharOnGroup n U : ℂ) * (su2CharOnGroup m U : ℂ)) :=
    funext fun U => by
      simp only [charPoly, Finsupp.sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew, integral_finsetSum (f := fun n U => c n * ((su2CharOnGroup n U : ℂ) * (su2CharOnGroup m U : ℂ)))
    c.support fun n _ =>
      (continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_su2CharOnGroup n)).mul
        (Complex.continuous_ofReal.comp (continuous_su2CharOnGroup m)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
  simp_rw [integral_const_mul, integral_su2CharOnGroup_mul_complex]
  by_cases hm : m ∈ c.support
  · rw [Finset.sum_eq_single m (fun n _ hnm => by simp [hnm]) (fun h => absurd hm h), if_pos rfl, mul_one]
  · rw [Finset.sum_eq_zero fun n hn => by simp [show n ≠ m from fun h => hm (h ▸ hn)],
      Finsupp.notMem_support_iff.mp hm]

/-- **Exact Parseval / Inner-Product Isometry on Character Polynomials:**
`⟪classFnToHilbert (charPoly c₁), classFnToHilbert (charPoly c₂)⟫ = ∫ conj(p₁(U)) p₂(U) dμ(U)`. -/
theorem inner_classFnToHilbert_charPoly (c₁ c₂ : ℕ →₀ ℂ) :
    ⟪classFnToHilbert (charPoly c₁), classFnToHilbert (charPoly c₂)⟫_ℂ =
      ∫ U, starRingEnd ℂ (charPoly c₁ U) * charPoly c₂ U ∂su2HaarMeasure := by
  rw [lp2_inner_eq_tsum]
  simp_rw [classFnToHilbert_charPoly_apply]
  rw [tsum_eq_sum (s := c₁.support) fun m hm => by simp [Finsupp.notMem_support_iff.mp hm]]
  have hrew : (fun U => starRingEnd ℂ (charPoly c₁ U) * charPoly c₂ U) =
      fun U => ∑ m ∈ c₁.support, ∑ n ∈ c₂.support,
        (starRingEnd ℂ (c₁ m) * c₂ n) * ((su2CharOnGroup m U : ℂ) * (su2CharOnGroup n U : ℂ)) :=
    funext fun U => by
      simp only [charPoly, Finsupp.sum, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrew, integral_finsetSum (f := fun m U => ∑ n ∈ c₂.support,
      (starRingEnd ℂ (c₁ m) * c₂ n) * ((su2CharOnGroup m U : ℂ) * (su2CharOnGroup n U : ℂ)))
    c₁.support fun m _ =>
      (continuous_finsetSum c₂.support fun n _ => continuous_const.mul
        ((Complex.continuous_ofReal.comp (continuous_su2CharOnGroup m)).mul
          (Complex.continuous_ofReal.comp (continuous_su2CharOnGroup n)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum (f := fun n U =>
      (starRingEnd ℂ (c₁ m) * c₂ n) * ((su2CharOnGroup m U : ℂ) * (su2CharOnGroup n U : ℂ)))
    c₂.support fun n _ =>
      (continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_su2CharOnGroup m)).mul
        (Complex.continuous_ofReal.comp (continuous_su2CharOnGroup n)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
  simp_rw [integral_const_mul, integral_su2CharOnGroup_mul_complex]
  by_cases hm : m ∈ c₂.support
  · rw [Finset.sum_eq_single m (fun n _ hnm => by simp [Ne.symm hnm]) (fun h => absurd hm h), if_pos rfl, mul_one]
  · rw [Finset.sum_eq_zero fun n hn => by simp [show m ≠ n from fun h => hm (h ▸ hn)],
      Finsupp.notMem_support_iff.mp hm, mul_zero]

/-- **Exact Heat-Kernel Convolution Action on `SU(2)` Characters:**
`∫ V, heatKernel (g² L t) (U V⁻¹) * χ_n(V) dμ(V) = exp(-g² L C₂(n/2) t) * χ_n(U)`
for all `g2 > 0`, `L > 0`, `t > 0`, `n : ℕ`, and `U ∈ CompactSU 2`. -/
theorem heatKernel_conv_su2CharOnGroup {g2 L t : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (ht : 0 < t)
    (n : ℕ) (U : CompactSU 2) :
    ∫ V, heatKernel (g2 * L * t) (U * V⁻¹) * su2CharOnGroup n V ∂su2HaarMeasure =
      Real.exp (-(g2 * L * su2Casimir n) * t) * su2CharOnGroup n U := by
  set A : ℝ := g2 * L * t
  have hA : 0 < A := by positivity
  let b : ℕ → ℝ := fun m => if m = n then 1 / ((n : ℝ) + 1) else 0
  have hb_sum : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ 2 * |b m|) :=
    summable_of_ne_finset_zero (s := {n}) fun m hm => by simp [b, Finset.mem_singleton.not.mp hm]
  have hb_hasSum : ∀ V : CompactSU 2,
      HasSum (fun m : ℕ => ((m : ℝ) + 1) * b m * su2CharOnGroup m V) (su2CharOnGroup n V) := fun V => by
    refine (hasSum_ite_eq n (su2CharOnGroup n V)).congr_fun fun m => ?_
    by_cases hmn : m = n
    · subst hmn; have hn : (m : ℝ) + 1 ≠ 0 := by positivity
      simp only [b, ite_true]; field_simp [hn]
    · simp [b, hmn]
  have ha_sum : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ 2 * |Real.exp (-A * su2Casimir m)|) :=
    (summable_sq_weight_heatKernel hA).congr fun m => by rw [abs_of_pos (Real.exp_pos _)]
  have hconv := (su2Conv_hasSum_char (continuous_heatKernel hA) ha_sum hb_sum
    (hasSum_heatKernel hA) hb_hasSum).2 U
  have hsingle : HasSum (fun m : ℕ => ((m : ℝ) + 1) * (Real.exp (-A * su2Casimir m) * b m) * su2CharOnGroup m U)
      (Real.exp (-(g2 * L * su2Casimir n) * t) * su2CharOnGroup n U) := by
    refine (hasSum_ite_eq n (Real.exp (-(g2 * L * su2Casimir n) * t) * su2CharOnGroup n U)).congr_fun fun m => ?_
    by_cases hmn : m = n
    · subst hmn; have hn : (m : ℝ) + 1 ≠ 0 := by positivity
      simp only [b, ite_true, A]
      rw [show -(g2 * L * t) * su2Casimir m = -(g2 * L * su2Casimir m) * t by ring]
      field_simp [hn]
    · simp [b, hmn]
  exact hconv.unique hsingle

end

end EverythingIsALie.YangMills2D.ContinuumOS
