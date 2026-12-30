/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletU4LebowitzBase
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.UnconditionalPhi4R2SO2

/-!
# Unconditional Continuum Half-Dirichlet `φ⁴₂` Lebowitz Inequality (`u₄ ≤ 0`)

Transfers the multi-site ferromagnetic `φ⁴` Lebowitz inequality `ferroPhi4_u4_le_zero`
(`DirichletU4LebowitzBase`) to the lattice Half-Dirichlet `φ⁴₂` Schwinger functions, passes the
lattice spacing `δ → 0` via `tendsto_latHDSchwinger_rotSquare`, and passes the volume `Ω ↑ ℝ²`
via `phi4R2HDSchwinger_tendsto_of_cofinal` to prove unconditionally for every mass `m > 0`,
every coupling `lam ≥ 0`, and all nonnegative test functions `f : Fin 4 → TestFnR2`:

- `latHDSchwinger_u4_le_zero`: lattice Half-Dirichlet `u₄ ≤ 0` (`lam > 0`).
- `dirHDSchwinger_u4_le_zero`: finite-volume continuum Half-Dirichlet `u₄ ≤ 0` (`lam > 0`).
- `phi4R2HD_u4_le_zero`: unconditional infinite-volume continuum Half-Dirichlet `u₄ ≤ 0`
  (`m > 0`, `lam ≥ 0`), with the `lam = 0` case proved by exact polarization of
  `dirHDInfSchwinger_free_u4_eq_zero`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

private lemma sum4_u4_le_zero {ι : Type*} [Fintype ι] (c : ℝ)
    (f : Fin 4 → ι → ℝ) (hf_nn : ∀ r i, 0 ≤ f r i)
    (M4 : ι → ι → ι → ι → ℝ) (M2 : ι → ι → ℝ)
    (hle : ∀ i₁ i₂ i₃ i₄, M4 i₁ i₂ i₃ i₄ - M2 i₁ i₂ * M2 i₃ i₄ - M2 i₁ i₃ * M2 i₂ i₄ - M2 i₁ i₄ * M2 i₂ i₃ ≤ 0) :
    (∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, (c ^ 8 * f 0 i₁ * f 1 i₂ * f 2 i₃ * f 3 i₄) * M4 i₁ i₂ i₃ i₄) -
      (∑ i₁, ∑ i₂, (c ^ 4 * f 0 i₁ * f 1 i₂) * M2 i₁ i₂) *
        (∑ i₃, ∑ i₄, (c ^ 4 * f 2 i₃ * f 3 i₄) * M2 i₃ i₄) -
      (∑ i₁, ∑ i₃, (c ^ 4 * f 0 i₁ * f 2 i₃) * M2 i₁ i₃) *
        (∑ i₂, ∑ i₄, (c ^ 4 * f 1 i₂ * f 3 i₄) * M2 i₂ i₄) -
      (∑ i₁, ∑ i₄, (c ^ 4 * f 0 i₁ * f 3 i₄) * M2 i₁ i₄) *
        (∑ i₂, ∑ i₃, (c ^ 4 * f 1 i₂ * f 2 i₃) * M2 i₂ i₃) ≤ 0 := by
  let w : ι → ι → ι → ι → ℝ := fun i₁ i₂ i₃ i₄ => c ^ 8 * f 0 i₁ * f 1 i₂ * f 2 i₃ * f 3 i₄
  have hp12 : (∑ i₁, ∑ i₂, (c ^ 4 * f 0 i₁ * f 1 i₂) * M2 i₁ i₂) *
      (∑ i₃, ∑ i₄, (c ^ 4 * f 2 i₃ * f 3 i₄) * M2 i₃ i₄) =
      ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, w i₁ i₂ i₃ i₄ * (M2 i₁ i₂ * M2 i₃ i₄) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [w]; ring
  have hp13 : (∑ i₁, ∑ i₃, (c ^ 4 * f 0 i₁ * f 2 i₃) * M2 i₁ i₃) *
      (∑ i₂, ∑ i₄, (c ^ 4 * f 1 i₂ * f 3 i₄) * M2 i₂ i₄) =
      ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, w i₁ i₂ i₃ i₄ * (M2 i₁ i₃ * M2 i₂ i₄) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by dsimp only [w]; ring
  have hp14 : (∑ i₁, ∑ i₄, (c ^ 4 * f 0 i₁ * f 3 i₄) * M2 i₁ i₄) *
      (∑ i₂, ∑ i₃, (c ^ 4 * f 1 i₂ * f 2 i₃) * M2 i₂ i₃) =
      ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, w i₁ i₂ i₃ i₄ * (M2 i₁ i₄ * M2 i₂ i₃) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by dsimp only [w]; ring
  rw [hp12, hp13, hp14]; simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonpos fun i₁ _ => Finset.sum_nonpos fun i₂ _ =>
    Finset.sum_nonpos fun i₃ _ => Finset.sum_nonpos fun i₄ _ => ?_
  have hfac : w i₁ i₂ i₃ i₄ * M4 i₁ i₂ i₃ i₄ - w i₁ i₂ i₃ i₄ * (M2 i₁ i₂ * M2 i₃ i₄) -
      w i₁ i₂ i₃ i₄ * (M2 i₁ i₃ * M2 i₂ i₄) - w i₁ i₂ i₃ i₄ * (M2 i₁ i₄ * M2 i₂ i₃) =
      w i₁ i₂ i₃ i₄ * (M4 i₁ i₂ i₃ i₄ - M2 i₁ i₂ * M2 i₃ i₄ - M2 i₁ i₃ * M2 i₂ i₄ - M2 i₁ i₄ * M2 i₂ i₃) := by ring
  rw [hfac]
  exact mul_nonpos_of_nonneg_of_nonpos
    (by dsimp only [w]; have := hf_nn 0 i₁; have := hf_nn 1 i₂; have := hf_nn 2 i₃; have := hf_nn 3 i₄; positivity)
    (hle i₁ i₂ i₃ i₄)

private lemma integral_prod4_sum {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ))
    (hint4 : ∀ i₁ i₂ i₃ i₄ : ι, Integrable (fun φ : ι → ℝ => φ i₁ * φ i₂ * φ i₃ * φ i₄) μ)
    (c : ℝ) (f : Fin 4 → ι → ℝ) :
    ∫ φ : ι → ℝ, (∏ r : Fin 4, c ^ 2 * ∑ i : ι, f r i * φ i) ∂μ =
      ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
        (c ^ 8 * f 0 i₁ * f 1 i₂ * f 2 i₃ * f 3 i₄) * ∫ φ, φ i₁ * φ i₂ * φ i₃ * φ i₄ ∂μ := by
  have hmul4 : ∀ (φ : ι → ℝ), (∏ r : Fin 4, c ^ 2 * ∑ i : ι, f r i * φ i) =
      ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
        (c ^ 8 * f 0 i₁ * f 1 i₂ * f 2 i₃ * f 3 i₄) * (φ i₁ * φ i₂ * φ i₃ * φ i₄) := fun φ => by
    rw [Fin.prod_univ_four]
    have h4 : ∀ i₁ i₂ i₃, ∑ i₄ : ι, (c ^ 8 * f 0 i₁ * f 1 i₂ * f 2 i₃ * f 3 i₄) * (φ i₁ * φ i₂ * φ i₃ * φ i₄) =
        (c ^ 6 * (f 0 i₁ * φ i₁) * (f 1 i₂ * φ i₂) * (f 2 i₃ * φ i₃)) * (c ^ 2 * ∑ i₄ : ι, f 3 i₄ * φ i₄) := fun i₁ i₂ i₃ => by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [h4, ← Finset.sum_mul]
    have h3 : ∀ i₁ i₂, ∑ i₃ : ι, c ^ 6 * (f 0 i₁ * φ i₁) * (f 1 i₂ * φ i₂) * (f 2 i₃ * φ i₃) =
        (c ^ 4 * (f 0 i₁ * φ i₁) * (f 1 i₂ * φ i₂)) * (c ^ 2 * ∑ i₃ : ι, f 2 i₃ * φ i₃) := fun i₁ i₂ => by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [h3, ← Finset.sum_mul]
    have h2 : ∀ i₁, ∑ i₂ : ι, c ^ 4 * (f 0 i₁ * φ i₁) * (f 1 i₂ * φ i₂) =
        (c ^ 2 * (f 0 i₁ * φ i₁)) * (c ^ 2 * ∑ i₂ : ι, f 1 i₂ * φ i₂) := fun i₁ => by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [h2, ← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [hmul4]
  rw [integral_finsetSum _ fun i₁ _ => integrable_finsetSum _ fun i₂ _ =>
      integrable_finsetSum _ fun i₃ _ => integrable_finsetSum _ fun i₄ _ => (hint4 i₁ i₂ i₃ i₄).const_mul _]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [integral_finsetSum _ fun i₂ _ => integrable_finsetSum _ fun i₃ _ =>
      integrable_finsetSum _ fun i₄ _ => (hint4 i₁ i₂ i₃ i₄).const_mul _]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  rw [integral_finsetSum _ fun i₃ _ => integrable_finsetSum _ fun i₄ _ => (hint4 i₁ i₂ i₃ i₄).const_mul _]
  refine Finset.sum_congr rfl fun i₃ _ => ?_
  rw [integral_finsetSum _ fun i₄ _ => (hint4 i₁ i₂ i₃ i₄).const_mul _]
  exact Finset.sum_congr rfl fun i₄ _ => integral_const_mul _ _

private lemma integral_prod2_sum {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ))
    (hint2 : ∀ i₁ i₂ : ι, Integrable (fun φ : ι → ℝ => φ i₁ * φ i₂) μ)
    (c : ℝ) (g₁ g₂ : ι → ℝ) :
    ∫ φ : ι → ℝ, (∏ r : Fin 2, c ^ 2 * ∑ i : ι, (![g₁, g₂] r) i * φ i) ∂μ =
      ∑ i₁ : ι, ∑ i₂ : ι, (c ^ 4 * g₁ i₁ * g₂ i₂) * ∫ φ, φ i₁ * φ i₂ ∂μ := by
  have hmul2 : ∀ (φ : ι → ℝ), (∏ r : Fin 2, c ^ 2 * ∑ i : ι, (![g₁, g₂] r) i * φ i) =
      ∑ i₁ : ι, ∑ i₂ : ι, (c ^ 4 * g₁ i₁ * g₂ i₂) * (φ i₁ * φ i₂) := fun φ => by
    rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : ∀ i₁, ∑ i₂ : ι, (c ^ 4 * g₁ i₁ * g₂ i₂) * (φ i₁ * φ i₂) =
        (c ^ 2 * (g₁ i₁ * φ i₁)) * (c ^ 2 * ∑ i₂ : ι, g₂ i₂ * φ i₂) := fun i₁ => by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [h2, ← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [hmul2]
  rw [integral_finsetSum _ fun i₁ _ => integrable_finsetSum _ fun i₂ _ => (hint2 i₁ i₂).const_mul _]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [integral_finsetSum _ fun i₂ _ => (hint2 i₁ i₂).const_mul _]
  exact Finset.sum_congr rfl fun i₂ _ => integral_const_mul _ _

/-- Lattice Half-Dirichlet Lebowitz inequality (`u₄ ≤ 0`) for `lam > 0` and nonnegative `f`. -/
theorem latHDSchwinger_u4_le_zero {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN2 : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam) (Δc : ℝ)
    (Ω : Finset (Fin N × Fin N)) (f : Fin 4 → (Fin N × Fin N) → ℝ)
    (hf_nn : ∀ r x, 0 ≤ f r x) :
    let hN : 1 ≤ N := by omega
    latHDSchwinger L hL m hm N hN lam Δc Ω f -
      latHDSchwinger L hL m hm N hN lam Δc Ω ![f 0, f 1] *
        latHDSchwinger L hL m hm N hN lam Δc Ω ![f 2, f 3] -
      latHDSchwinger L hL m hm N hN lam Δc Ω ![f 0, f 2] *
        latHDSchwinger L hL m hm N hN lam Δc Ω ![f 1, f 3] -
      latHDSchwinger L hL m hm N hN lam Δc Ω ![f 0, f 3] *
        latHDSchwinger L hL m hm N hN lam Δc Ω ![f 1, f 2] ≤ 0 := by
  intro hN
  let μ := latHDMeasure L hL m hm N hN lam Δc Ω
  have hμ_eq := latHDMeasure_eq_ferroMeasure hL hm hN2 hlam Δc Ω
  let δ := latSpacing L N
  have hδ : 0 ≤ δ := (latSpacing_pos hL hN).le
  have hint_all : ∀ (α : ↥Ω → ℕ), Integrable (fun φ : ↥Ω → ℝ => monomial α φ) μ := fun α => by
    rw [show μ = ferroMeasure _ _ from hμ_eq]
    have hprob : IsProbabilityMeasure (phi4SiteMeasure (latHDSiteQuad L m N lam Δc) (latHDSiteQuartic L N lam)) :=
      isProbabilityMeasure_phi4SiteMeasure _ (latHDSiteQuartic_pos hL hN hlam)
    have hfi := ferroIntegrable_phi4 (ι := ↥Ω) (fun _ => latHDSiteQuad L m N lam Δc)
      (fun _ => latHDSiteQuartic L N lam) (fun _ => latHDSiteQuartic_pos hL hN hlam)
      (fun i j => latTorusCoupling N hN i.1 j.1)
    have hZpos := @ferroPartition_pos ↥Ω _ (fun _ => phi4SiteMeasure (latHDSiteQuad L m N lam Δc) (latHDSiteQuartic L N lam))
      (fun _ => hprob) (fun i j => latTorusCoupling N hN i.1 j.1) hfi
    have hm_fw : Measurable (fun x : ↥Ω → ℝ => ENNReal.ofReal (ferroWeight (fun i j => latTorusCoupling N hN i.1 j.1) x)) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_pairEnergy _))
    unfold ferroMeasure
    rw [integrable_smul_measure (ENNReal.ofReal_pos.mpr (inv_pos.mpr hZpos)).ne' ENNReal.ofReal_ne_top,
      integrable_withDensity_iff hm_fw (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact (integrable_monomial_mul_ferroWeight hfi α).congr (Eventually.of_forall fun φ => by
      dsimp only [Pi.mul_apply]; unfold ferroWeight; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le])
  have hmon_single : ∀ (i : ↥Ω) (φ : ↥Ω → ℝ), monomial (Pi.single i 1) φ = φ i := fun i φ => by
    unfold monomial
    rw [Finset.prod_eq_single i (fun j _ hji => by rw [Pi.single_eq_of_ne hji, pow_zero]) (fun h => absurd (Finset.mem_univ i) h),
      Pi.single_eq_same, pow_one]
  have hint4 : ∀ i₁ i₂ i₃ i₄ : ↥Ω, Integrable (fun φ : ↥Ω → ℝ => φ i₁ * φ i₂ * φ i₃ * φ i₄) μ := fun i₁ i₂ i₃ i₄ =>
    (hint_all (Pi.single i₁ 1 + Pi.single i₂ 1 + Pi.single i₃ 1 + Pi.single i₄ 1)).congr (Eventually.of_forall fun φ => by
      dsimp only; rw [monomial_add, monomial_add, monomial_add, hmon_single, hmon_single, hmon_single, hmon_single])
  have hint2 : ∀ i₁ i₂ : ↥Ω, Integrable (fun φ : ↥Ω → ℝ => φ i₁ * φ i₂) μ := fun i₁ i₂ =>
    (hint_all (Pi.single i₁ 1 + Pi.single i₂ 1)).congr (Eventually.of_forall fun φ => by
      dsimp only; rw [monomial_add, hmon_single, hmon_single])
  have h4_eq : latHDSchwinger L hL m hm N hN lam Δc Ω f =
      ∑ i₁ : ↥Ω, ∑ i₂ : ↥Ω, ∑ i₃ : ↥Ω, ∑ i₄ : ↥Ω,
        (δ ^ 8 * f 0 i₁.1 * f 1 i₂.1 * f 2 i₃.1 * f 3 i₄.1) * ∫ φ, φ i₁ * φ i₂ * φ i₃ * φ i₄ ∂μ :=
    integral_prod4_sum μ hint4 δ (fun r i => f r i.1)
  have h2_eq : ∀ r₁ r₂ : Fin 4, latHDSchwinger L hL m hm N hN lam Δc Ω ![f r₁, f r₂] =
      ∑ i₁ : ↥Ω, ∑ i₂ : ↥Ω, (δ ^ 4 * f r₁ i₁.1 * f r₂ i₂.1) * ∫ φ, φ i₁ * φ i₂ ∂μ := fun r₁ r₂ => by
    have hrew : (fun (r : Fin 2) (i : ↥Ω) => (![f r₁, f r₂] r) i.1) = ![fun i : ↥Ω => f r₁ i.1, fun i : ↥Ω => f r₂ i.1] := by
      funext r i; fin_cases r <;> rfl
    unfold latHDSchwinger
    rw [← integral_prod2_sum μ hint2 δ (fun i => f r₁ i.1) (fun i => f r₂ i.1)]
    refine integral_congr_ae (Eventually.of_forall fun φ => Finset.prod_congr rfl fun r _ => ?_)
    congr 1; exact Finset.sum_congr rfl fun i _ => by
      rw [show (![f r₁, f r₂] r) i.1 = (![fun i : ↥Ω => f r₁ i.1, fun i : ↥Ω => f r₂ i.1] r) i from congrFun (congrFun hrew r) i]
  rw [h4_eq, h2_eq 0 1, h2_eq 2 3, h2_eq 0 2, h2_eq 1 3, h2_eq 0 3, h2_eq 1 2]
  exact sum4_u4_le_zero δ (fun r i => f r i.1) (fun r i => hf_nn r i.1)
    (fun i₁ i₂ i₃ i₄ => ∫ φ, φ i₁ * φ i₂ * φ i₃ * φ i₄ ∂μ) (fun i₁ i₂ => ∫ φ, φ i₁ * φ i₂ ∂μ) fun i₁ i₂ i₃ i₄ => by
      have hfer := ferroPhi4_u4_le_zero (ι := ↥Ω) (latHDSiteQuad L m N lam Δc)
        (latHDSiteQuartic_pos hL hN hlam) (fun i j => latTorusCoupling_nonneg N hN i.1 j.1) i₁ i₂ i₃ i₄
      dsimp only at hfer
      rw [show μ = ferroMeasure (fun _ => phi4SiteMeasure (latHDSiteQuad L m N lam Δc) (latHDSiteQuartic L N lam))
        (fun i j => latTorusCoupling N hN i.1 j.1) from hμ_eq]
      exact hfer

/-- **Unconditional Finite-Volume Continuum Half-Dirichlet Lebowitz Inequality (`dirHDSchwinger_u4_le_zero`):**
for every `m > 0`, `lam > 0`, rotated open square `dirSquare θ a L`, and nonnegative `f : Fin 4 → TestFnR2`,
the continuum connected 4-point function is `≤ 0`. -/
theorem dirHDSchwinger_u4_le_zero {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    (f : Fin 4 → TestFnR2) (hf_nn : ∀ r x, 0 ≤ (f r).toFun x) :
    dirHDSchwinger m hm lam hlam.le θ a L hL 4 f -
      dirHDSchwinger m hm lam hlam.le θ a L hL 2 ![f 0, f 1] *
        dirHDSchwinger m hm lam hlam.le θ a L hL 2 ![f 2, f 3] -
      dirHDSchwinger m hm lam hlam.le θ a L hL 2 ![f 0, f 2] *
        dirHDSchwinger m hm lam hlam.le θ a L hL 2 ![f 1, f 3] -
      dirHDSchwinger m hm lam hlam.le θ a L hL 2 ![f 0, f 3] *
        dirHDSchwinger m hm lam hlam.le θ a L hL 2 ![f 1, f 2] ≤ 0 := by
  obtain ⟨r_b, hr_b⟩ := (isBounded_dirSquare θ a L).subset_closedBall (0 : ℝ × ℝ)
  let L_T : ℝ := 4 * (max r_b 0 + 1)
  have hLT : 0 < L_T := by dsimp only [L_T]; positivity
  let t : ℝ × ℝ := (L_T / 4, L_T / 4)
  let f' : Fin 4 → TestFnR2 := fun r => (f r).euclidAct 0 t
  have hΩ'_sub : dirSquare (0 + θ) (euclidIsom 0 t a) L ⊆
      Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2) := by
    rw [← euclidIsom_image_dirSquare]; rintro _ ⟨x, hx, rfl⟩
    have hxb := Metric.mem_closedBall.mp (hr_b hx)
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hxb
    have hx1 : |x.1| ≤ max r_b 0 := ((le_max_left _ _).trans hxb).trans (le_max_left _ _)
    have hx2 : |x.2| ≤ max r_b 0 := ((le_max_right _ _).trans hxb).trans (le_max_left _ _)
    have hb1 := abs_le.mp hx1; have hb2 := abs_le.mp hx2
    simp only [euclidIsom, rot2D_zero, Set.mem_prod, Set.mem_Ioo, t, L_T]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let N : ℕ → ℕ := fun r => 2 * (r + 2)
  have hN4 : ∀ r, 4 ≤ N r := fun r => by dsimp only [N]; omega
  have hNeven : ∀ r, N r % 2 = 0 := fun r => by dsimp only [N]; omega
  have hδ0 : Tendsto (fun r => latSpacing L_T (N r)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun r hr => by dsimp only [N]; omega⟩))
  have hcov4 := dirHDSchwinger_euclidAct m hm lam hlam.le 0 θ t a L hL 4 f
  have hcov2 : ∀ r₁ r₂ : Fin 4, dirHDSchwinger m hm lam hlam.le (0 + θ) (euclidIsom 0 t a) L hL 2 ![f' r₁, f' r₂] =
      dirHDSchwinger m hm lam hlam.le θ a L hL 2 ![f r₁, f r₂] := fun r₁ r₂ => by
    rw [← dirHDSchwinger_euclidAct m hm lam hlam.le 0 θ t a L hL 2 ![f r₁, f r₂]]
    congr 1; funext i; fin_cases i <;> rfl
  rw [← hcov4, ← hcov2 0 1, ← hcov2 2 3, ← hcov2 0 2, ← hcov2 1 3, ← hcov2 0 3, ← hcov2 1 2]
  have hlim4 := tendsto_latHDSchwinger_rotSquare hLT hm (euclidIsom 0 t a) hL hlam.le hΩ'_sub hN4 hNeven hδ0 4 f'
  have hlim2 : ∀ r₁ r₂ : Fin 4, Tendsto (fun r =>
      latHDSchwinger L_T hLT m hm (N r) (by have := hN4 r; omega) lam
        (freeLatticeGreen (latSpacing L_T (N r)) m 0 - latFullVar L_T m (N r))
        (latQuarterSites L_T (N r) (dirSquare (0 + θ) (euclidIsom 0 t a) L))
        (fun i x => (![f' r₁, f' r₂] i).toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D x)))) atTop
      (nhds (dirHDSchwinger m hm lam hlam.le (0 + θ) (euclidIsom 0 t a) L hL 2 ![f' r₁, f' r₂])) := fun r₁ r₂ =>
    tendsto_latHDSchwinger_rotSquare hLT hm (euclidIsom 0 t a) hL hlam.le hΩ'_sub hN4 hNeven hδ0 2 ![f' r₁, f' r₂]
  have hlim := (((hlim4.sub ((hlim2 0 1).mul (hlim2 2 3))).sub ((hlim2 0 2).mul (hlim2 1 3))).sub ((hlim2 0 3).mul (hlim2 1 2)))
  refine le_of_tendsto hlim (Eventually.of_forall fun r => ?_)
  have h := latHDSchwinger_u4_le_zero hLT hm (by have := hN4 r; omega) hlam
    (freeLatticeGreen (latSpacing L_T (N r)) m 0 - latFullVar L_T m (N r))
    (latQuarterSites L_T (N r) (dirSquare (0 + θ) (euclidIsom 0 t a) L))
    (fun j x => (f' j).toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D x)))
    (fun j _ => hf_nn j _)
  have hrew : ∀ r₁ r₂ : Fin 4,
      (fun (i : Fin 2) (x : Fin (N r) × Fin (N r)) =>
          (![f' r₁, f' r₂] i).toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D x))) =
        ![fun x : Fin (N r) × Fin (N r) => (f' r₁).toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D x)),
          fun x : Fin (N r) × Fin (N r) => (f' r₂).toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D x))] := fun r₁ r₂ => by
    funext i x; fin_cases i <;> simp
  dsimp only at h ⊢; simp_rw [hrew]; exact h

/-- **Unconditional Infinite-Volume Continuum Half-Dirichlet `φ⁴₂` Lebowitz Inequality
(`phi4R2HD_u4_le_zero`):** for EVERY mass `m > 0`, EVERY coupling `lam ≥ 0`, and ALL nonnegative
test functions `f : Fin 4 → TestFnR2`, the connected 4-point Schwinger function satisfies
`S₄(f 0, f 1, f 2, f 3) - S₂(f 0, f 1) S₂(f 2, f 3) - S₂(f 0, f 2) S₂(f 1, f 3) - S₂(f 0, f 3) S₂(f 1, f 2) ≤ 0`. -/
theorem phi4R2HD_u4_le_zero {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : Fin 4 → TestFnR2) (hf_nn : ∀ r x, 0 ≤ (f r).toFun x) :
    phi4R2HDSchwinger m hm lam hlam 4 f -
      phi4R2HDSchwinger m hm lam hlam 2 ![f 0, f 1] *
        phi4R2HDSchwinger m hm lam hlam 2 ![f 2, f 3] -
      phi4R2HDSchwinger m hm lam hlam 2 ![f 0, f 2] *
        phi4R2HDSchwinger m hm lam hlam 2 ![f 1, f 3] -
      phi4R2HDSchwinger m hm lam hlam 2 ![f 0, f 3] *
        phi4R2HDSchwinger m hm lam hlam 2 ![f 1, f 2] ≤ 0 := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · have hMB := unconditionalDirichletHDMonotoneAndBounded m hm 0 le_rfl
    have hdiag : ∀ g : TestFnR2, phi4R2HDSchwinger m hm 0 le_rfl 4 ![g, g, g, g] =
        3 * (phi4R2HDSchwinger m hm 0 le_rfl 2 ![g, g]) ^ 2 := fun g =>
      sub_eq_zero.mp (dirHDInfSchwinger_free_u4_eq_zero hMB g)
    have hlin4 : ∀ (g : Fin 4 → TestFnR2) (i : Fin 4) (u v : TestFnR2),
        phi4R2HDSchwinger m hm 0 le_rfl 4 (Function.update g i (u + v)) =
          phi4R2HDSchwinger m hm 0 le_rfl 4 (Function.update g i u) +
            phi4R2HDSchwinger m hm 0 le_rfl 4 (Function.update g i v) := fun g i u v => by
      have huv : u + v - v = u := by ext x; simp
      have h1 := phi4R2HDSchwinger_update_sub hm le_rfl g i (u + v) v; rw [huv] at h1; linarith
    have hlin2 : ∀ (g : Fin 2 → TestFnR2) (i : Fin 2) (u v : TestFnR2),
        phi4R2HDSchwinger m hm 0 le_rfl 2 (Function.update g i (u + v)) =
          phi4R2HDSchwinger m hm 0 le_rfl 2 (Function.update g i u) +
            phi4R2HDSchwinger m hm 0 le_rfl 2 (Function.update g i v) := fun g i u v => by
      have huv : u + v - v = u := by ext x; simp
      have h1 := phi4R2HDSchwinger_update_sub hm le_rfl g i (u + v) v; rw [huv] at h1; linarith
    let U : TestFnR2 → TestFnR2 → TestFnR2 → TestFnR2 → ℝ := fun a b c d =>
      phi4R2HDSchwinger m hm 0 le_rfl 4 ![a, b, c, d] -
        phi4R2HDSchwinger m hm 0 le_rfl 2 ![a, b] * phi4R2HDSchwinger m hm 0 le_rfl 2 ![c, d] -
        phi4R2HDSchwinger m hm 0 le_rfl 2 ![a, c] * phi4R2HDSchwinger m hm 0 le_rfl 2 ![b, d] -
        phi4R2HDSchwinger m hm 0 le_rfl 2 ![a, d] * phi4R2HDSchwinger m hm 0 le_rfl 2 ![b, c]
    have hU_diag : ∀ g, U g g g g = 0 := fun g => by dsimp only [U]; rw [hdiag g]; ring
    have hS2_sym : ∀ a b, phi4R2HDSchwinger m hm 0 le_rfl 2 ![a, b] = phi4R2HDSchwinger m hm 0 le_rfl 2 ![b, a] := fun a b => by
      rw [← phi4R2HDSchwinger_perm hm le_rfl (Equiv.swap (0 : Fin 2) 1) ![a, b]]; congr 1; funext i; fin_cases i <;> rfl
    have hU_sym12 : ∀ a b c d, U a b c d = U b a c d := fun a b c d => by
      dsimp only [U]
      have h4 : phi4R2HDSchwinger m hm 0 le_rfl 4 ![a, b, c, d] = phi4R2HDSchwinger m hm 0 le_rfl 4 ![b, a, c, d] := by
        rw [← phi4R2HDSchwinger_perm hm le_rfl (Equiv.swap (0 : Fin 4) 1) ![a, b, c, d]]; congr 1; funext i; fin_cases i <;> rfl
      rw [h4, hS2_sym a b]; ring
    have hU_sym23 : ∀ a b c d, U a b c d = U a c b d := fun a b c d => by
      dsimp only [U]
      have h4 : phi4R2HDSchwinger m hm 0 le_rfl 4 ![a, b, c, d] = phi4R2HDSchwinger m hm 0 le_rfl 4 ![a, c, b, d] := by
        rw [← phi4R2HDSchwinger_perm hm le_rfl (Equiv.swap (1 : Fin 4) 2) ![a, b, c, d]]; congr 1; funext i; fin_cases i <;> rfl
      rw [h4, hS2_sym b c]; ring
    have hU_sym34 : ∀ a b c d, U a b c d = U a b d c := fun a b c d => by
      dsimp only [U]
      have h4 : phi4R2HDSchwinger m hm 0 le_rfl 4 ![a, b, c, d] = phi4R2HDSchwinger m hm 0 le_rfl 4 ![a, b, d, c] := by
        rw [← phi4R2HDSchwinger_perm hm le_rfl (Equiv.swap (2 : Fin 4) 3) ![a, b, c, d]]; congr 1; funext i; fin_cases i <;> rfl
      rw [h4, hS2_sym c d]; ring
    have hU_add1 : ∀ a₁ a₂ b c d, U (a₁ + a₂) b c d = U a₁ b c d + U a₂ b c d := fun a₁ a₂ b c d => by
      dsimp only [U]
      have ha4 := hlin4 ![a₁, b, c, d] 0 a₁ a₂
      have ha2b := hlin2 ![a₁, b] 0 a₁ a₂; have ha2c := hlin2 ![a₁, c] 0 a₁ a₂; have ha2d := hlin2 ![a₁, d] 0 a₁ a₂
      have hu4 : ∀ x, Function.update ![a₁, b, c, d] 0 x = ![x, b, c, d] := fun x => funext fun i => by fin_cases i <;> rfl
      have hu2 : ∀ y x, Function.update ![a₁, y] 0 x = ![x, y] := fun y x => funext fun i => by fin_cases i <;> rfl
      simp only [hu4, hu2] at ha4 ha2b ha2c ha2d; rw [ha4, ha2b, ha2c, ha2d]; ring
    have hU_add2 : ∀ a b₁ b₂ c d, U a (b₁ + b₂) c d = U a b₁ c d + U a b₂ c d := fun a b₁ b₂ c d => by
      rw [hU_sym12 a (b₁ + b₂), hU_add1, hU_sym12 b₁ a, hU_sym12 b₂ a]
    have hU_add3 : ∀ a b c₁ c₂ d, U a b (c₁ + c₂) d = U a b c₁ d + U a b c₂ d := fun a b c₁ c₂ d => by
      rw [hU_sym23 a b (c₁ + c₂), hU_add2, hU_sym23 a c₁ b, hU_sym23 a c₂ b]
    have hU_add4 : ∀ a b c d₁ d₂, U a b c (d₁ + d₂) = U a b c d₁ + U a b c d₂ := fun a b c d₁ d₂ => by
      rw [hU_sym34 a b c (d₁ + d₂), hU_add3, hU_sym34 a b d₁ c, hU_sym34 a b d₂ c]
    have hF1 : ∀ a x, 4 * U a x x x + 6 * U a a x x + 4 * U a a a x = 0 := fun a x => by
      have h := hU_diag (x + a); simp only [hU_add1, hU_add2, hU_add3, hU_add4, hU_diag] at h
      have h1 : U x a x x = U a x x x := hU_sym12 _ _ _ _
      have h2 : U x x a x = U a x x x := by rw [hU_sym23, hU_sym12]
      have h3 : U x x x a = U a x x x := by rw [hU_sym34, hU_sym23, hU_sym12]
      have h4 : U a x a x = U a a x x := by rw [hU_sym23]
      have h5 : U a x x a = U a a x x := by rw [hU_sym34, hU_sym23]
      have h6 : U x a a x = U a a x x := by rw [hU_sym12, hU_sym23]
      have h7 : U x a x a = U a a x x := by rw [hU_sym12, hU_sym34, hU_sym23]
      have h8 : U x x a a = U a a x x := by rw [hU_sym23, hU_sym12, hU_sym34, hU_sym23]
      have h9 : U a a x a = U a a a x := hU_sym34 _ _ _ _
      have h10 : U a x a a = U a a a x := by rw [hU_sym23, hU_sym34]
      have h11 : U x a a a = U a a a x := by rw [hU_sym12, hU_sym23, hU_sym34]
      linarith
    have hF2 : ∀ a b x, 12 * U a b x x + 12 * U a b b x + 12 * U a a b x = 0 := fun a b x => by
      have h := hF1 a (x + b); have hx := hF1 a x; have hb := hF1 a b
      simp only [hU_add2, hU_add3, hU_add4] at h
      have s1 : U a x b x = U a b x x := hU_sym23 _ _ _ _
      have s2 : U a x x b = U a b x x := by rw [hU_sym34, hU_sym23]
      have s3 : U a b x b = U a b b x := hU_sym34 _ _ _ _
      have s4 : U a x b b = U a b b x := by rw [hU_sym23, hU_sym34]
      have s5 : U a a x b = U a a b x := hU_sym34 _ _ _ _
      linarith
    have hF3 : ∀ a b c d, 24 * U a b c d = 0 := fun a b c d => by
      have h := hF2 a b (d + c); have hd := hF2 a b d; have hc := hF2 a b c
      simp only [hU_add3, hU_add4] at h
      have s1 : U a b d c = U a b c d := hU_sym34 _ _ _ _
      linarith
    have hUf : U (f 0) (f 1) (f 2) (f 3) = 0 := by linarith [hF3 (f 0) (f 1) (f 2) (f 3)]
    have hf_eq : ![f 0, f 1, f 2, f 3] = f := funext fun i => by fin_cases i <;> rfl
    dsimp only [U] at hUf; rw [hf_eq] at hUf; linarith
  · let Λ : ℕ → Set (ℝ × ℝ) := fun k => dirSquare 0 (0, 0) ((k : ℝ) + 1)
    have hsq : ∀ k, IsDirSquare (Λ k) := fun k => ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩
    have hcof : IsCofinalRegions (0 : ℝ × ℝ) Λ := isCofinal_dirSquare_seq 0 (0, 0)
    have hlim4 := phi4R2HDSchwinger_tendsto_of_cofinal hm hlam_pos.le hsq hcof 4 f
    have hlim2 : ∀ r₁ r₂ : Fin 4, Tendsto (fun k => dirHDSchwingerSet m hm lam hlam_pos.le (Λ k) 2 ![f r₁, f r₂])
        atTop (nhds (phi4R2HDSchwinger m hm lam hlam_pos.le 2 ![f r₁, f r₂])) := fun r₁ r₂ =>
      phi4R2HDSchwinger_tendsto_of_cofinal hm hlam_pos.le hsq hcof 2 ![f r₁, f r₂]
    have hlim := (((hlim4.sub ((hlim2 0 1).mul (hlim2 2 3))).sub ((hlim2 0 2).mul (hlim2 1 3))).sub
      ((hlim2 0 3).mul (hlim2 1 2)))
    refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    simp only [Λ, dirHDSchwingerSet_dirSquare m hm lam hlam_pos.le 0 (0, 0) ((k : ℝ) + 1) (by positivity)]
    exact dirHDSchwinger_u4_le_zero hm hlam_pos 0 (0, 0) (by positivity) f hf_nn

end

end SymmetryPhysics.QFT2D.Phi42D
