/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.WeakCouplingNonGaussian.WeakCouplingOneStepSetup

/-!
# One-Step (`|Γ| = 1`) Taylor Expansion of `pinnedAct {Δ₀} (Φ^{q+1}) {Δ}`

Proves the `(M, Λ₀)`-uniform one-sided (`0 ≤ lam ≤ 1 / 2`) expansion `pinnedAct_singleton_taylor`:
for `mCluster0 ≤ m`, `m * M⁻¹ ≤ 1`, `0 ≤ lam ≤ 1 / 2`, `Δ ∈ Λ₀ \ {Δ₀}`, and `f` supported on `{Δ₀}`
with `|f x| ≤ Mf` (`1 ≤ Mf`):
`|pinnedAct {Δ₀} (Φ^{q+1}) {Δ} * bulkRatio ({Δ₀} ∪ {Δ}) - (-lam * Cov₀(Φ^{q+1}, V_Δ))|
  ≤ lam ^ 2 * oneStepFullConst q Mf * exp (-(m / 8) * gridDist Δ₀ Δ)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Explicit `(M, Λ₀, m)`-free constant for the `|Γ| = 1` Taylor remainder. -/
def oneStepFullConst (q : ℕ) (Mf : ℝ) : ℝ :=
  let cB := bulkDiffPairL2Const * oneStepObsConst q Mf + bulkPairL2Const * oneStepBulkConst (q + 1) Mf
  let cInv2 := Real.exp (6 * wickShiftL2Const)
  let cD1 := 2 * sqZ0Err1Const + sqZ0Err1Const ^ 2
  let c1 := cInv2 * (cB + cD1 * oneStepObsConst q Mf)
  c1 + (oneStepObsConst q Mf + c1) * Real.exp 1

theorem oneStepFullConst_nonneg (q : ℕ) {Mf : ℝ} (hMf : 0 ≤ Mf) : 0 ≤ oneStepFullConst q Mf := by
  unfold oneStepFullConst
  have h1 := bulkDiffPairL2Const_nonneg
  have h2 := oneStepObsConst_nonneg q hMf
  have h3 := bulkPairL2Const_nonneg
  have h4 := oneStepBulkConst_nonneg (q + 1) hMf
  have h5 := sqZ0Err1Const_nonneg
  positivity

/-- **Uniform `(M, Λ₀)` One-Sided Taylor Bound for Singleton Polymers (`|Γ| = 1`):**
for `mCluster0 ≤ m`, `m * M⁻¹ ≤ 1`, `0 ≤ lam ≤ 1 / 2`, `Δ ∈ Λ₀ \ {Δ₀}`, and `f` supported on `{Δ₀}`
with `|f x| ≤ Mf` (`1 ≤ Mf`):
`|pinnedAct {Δ₀} (Φ^{q+1}) {Δ} * bulkRatio ({Δ₀} ∪ {Δ}) - (-lam * Cov₀(Φ^{q+1}, V_Δ))|
  ≤ lam ^ 2 * oneStepFullConst q Mf * exp (-(m / 8) * gridDist Δ₀ Δ)`. -/
theorem pinnedAct_singleton_taylor {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : mCluster0 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam_half : lam ≤ 1 / 2) {Δ₀ Δ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ Λ₀) (hΔ : Δ ∈ Λ₀) (hne : Δ ≠ Δ₀)
    (q : ℕ) (f : ↥(unionUnitSquares M Λ₀) → ℝ)
    (hf_supp : ∀ x, sqOf M x.1 ≠ Δ₀ → f x = 0)
    {Mf : ℝ} (hMf1 : 1 ≤ Mf) (hf_bd : ∀ x, |f x| ≤ Mf) :
    let hm_pos : 0 < m := lt_of_lt_of_le mCluster0_pos hm
    let μ₀ := gaussianMeasureOfCov (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm_pos Λ₀ Λ₀).1
    let F : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ := fun φ => (smearedField M Λ₀ f φ) ^ (q + 1)
    let cov0 : ℝ := (∫ φ, F φ * sqActionHD M m Λ₀ Δ φ ∂μ₀) -
        (∫ φ, F φ ∂μ₀) * (∫ φ, sqActionHD M m Λ₀ Δ φ ∂μ₀)
    |pinnedAct hM hm_pos Λ₀ lam {Δ₀} F {Δ} * bulkRatio hM hm_pos Λ₀ lam ({Δ₀} ∪ {Δ}) -
      (-lam * cov0)| ≤
      lam ^ 2 * oneStepFullConst q Mf * Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ)) := by
  intro hm_pos μ₀ F cov0
  have hm32 : 32 ≤ m := mCluster0_ge_32.trans hm
  have hm8 : 8 ≤ m := by linarith
  have hm1 : 1 ≤ m := by linarith
  have hlam1 : lam ≤ 1 := by linarith
  have hMf0 : 0 ≤ Mf := zero_le_one.trans hMf1
  let Ω := unionUnitSquares M Λ₀
  let b2 := snocBlock (fun _ : Fin 1 => ({Δ₀} : Finset (ℤ × ℤ))) {Δ}
  let V₀ := sqActionHD M m Λ₀ Δ₀
  let V₁ := sqActionHD M m Λ₀ Δ
  let W₀ := bulkW M m Λ₀ lam Δ₀
  let W₁ := bulkW M m Λ₀ lam Δ
  let W₂ := blockBulkW M m Λ₀ lam ({Δ₀} ∪ {Δ})
  have hF_sp : IsSmoothPoly F := (isSmoothPoly_smearedField M Λ₀ f).pow (q + 1)
  have hF_dep : DependsOnlyOn M Λ₀ {Δ₀} F := fun φ ψ h => by
    dsimp only [F]; congr 1; unfold smearedField; congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : sqOf M x.1 = Δ₀
    · rw [h x (Finset.mem_singleton.mpr hx)]
    · rw [hf_supp x hx, zero_mul, zero_mul]
  have hW2_eq : ∀ φ, W₀ φ * W₁ φ = W₂ φ := fun φ => by
    dsimp only [W₀, W₁, W₂, blockBulkW]
    rw [Finset.prod_union (Finset.disjoint_singleton.mpr hne.symm), Finset.prod_singleton, Finset.prod_singleton]
  -- Step 1: expand `bbfAct` at singleton `{Δ}` and split integrand into 3 pieces
  let num : ℝ := bbfAct hM hm_pos Λ₀ (obsWeight1 M m Λ₀ lam {Δ₀} F)
      (fun _ : Fin 1 => {Δ₀}) (fun i : Fin 0 => Fin.elim0 i)
      (obsWeight1 M m Λ₀ lam {Δ₀} F {Δ₀}) (toSingletons {Δ})
  let g1 : ℝ → ℝ := fun u =>
    ∑ x : ↥Ω, ∑ y : ↥Ω, if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
      latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
        ∫ φ, coordDeriv x F φ * coordDeriv y V₁ φ
          ∂gaussianMeasureOfCov (chainCov M m Λ₀ b2 (snocReal (fun i : Fin 0 => Fin.elim0 i) u))
            (chainCov_psd_and_le_blockNeu hM hm_pos Λ₀ b2 _).1 else 0
  let g2 : ℝ → ℝ := fun u =>
    ∑ x : ↥Ω, ∑ y : ↥Ω, if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
      latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
        ∫ φ, (W₂ φ - 1) * (coordDeriv x F φ * coordDeriv y V₁ φ)
          ∂gaussianMeasureOfCov (chainCov M m Λ₀ b2 (snocReal (fun i : Fin 0 => Fin.elim0 i) u))
            (chainCov_psd_and_le_blockNeu hM hm_pos Λ₀ b2 _).1 else 0
  let g3 : ℝ → ℝ := fun u =>
    ∑ x : ↥Ω, ∑ y : ↥Ω, if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
      latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
        ∫ φ, W₂ φ * (F φ * coordDeriv x V₀ φ * coordDeriv y V₁ φ)
          ∂gaussianMeasureOfCov (chainCov M m Λ₀ b2 (snocReal (fun i : Fin 0 => Fin.elim0 i) u))
            (chainCov_psd_and_le_blockNeu hM hm_pos Λ₀ b2 _).1 else 0
  have hcont_g : ∀ (H : ↥Ω → ↥Ω → (↥Ω → ℝ) → ℝ), (∀ x y, IsSmoothPoly (H x y)) →
      Continuous (fun u : ℝ => ∑ x : ↥Ω, ∑ y : ↥Ω, if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
        latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
          ∫ φ, H x y φ ∂gaussianMeasureOfCov (chainCov M m Λ₀ b2 (snocReal (fun i : Fin 0 => Fin.elim0 i) u))
            (chainCov_psd_and_le_blockNeu hM hm_pos Λ₀ b2 _).1 else 0) := fun H hH => by
    refine continuous_finsetSum Finset.univ fun x _ => continuous_finsetSum Finset.univ fun y _ => ?_
    by_cases hxy : sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ
    · simp only [hxy, and_self, ↓reduceIte]
      have hsnoc : Continuous (fun u : ℝ => snocReal (fun i : Fin 0 => Fin.elim0 i) u) :=
        continuous_pi fun j => by
          have hj : j = Fin.last 0 := Fin.ext (by omega)
          rw [hj]; simp only [Fin.snoc_last]; exact continuous_id
      exact continuous_const.mul ((continuous_chainCov_expect hM hm_pos Λ₀ b2
        ((hH x y).contDiff 0).continuous (hH x y).hasPolyBound).comp hsnoc)
    · simp only [hxy, ↓reduceIte]; exact continuous_const
  have hg1_c : Continuous g1 := hcont_g _ fun x y => (hF_sp.deriv x).mul ((isSmoothPoly_sqActionHD M m Λ₀ Δ).deriv y)
  have hg2_c : Continuous g2 := hcont_g _ fun x y =>
    (isSmoothPoly_sub_const (isSmoothPoly_blockBulkW M m Λ₀ hlam0 ({Δ₀} ∪ {Δ})) 1).mul
      ((hF_sp.deriv x).mul ((isSmoothPoly_sqActionHD M m Λ₀ Δ).deriv y))
  have hg3_c : Continuous g3 := hcont_g _ fun x y =>
    (isSmoothPoly_blockBulkW M m Λ₀ hlam0 ({Δ₀} ∪ {Δ})).mul
      ((hF_sp.mul ((isSmoothPoly_sqActionHD M m Λ₀ Δ₀).deriv x)).mul
        ((isSmoothPoly_sqActionHD M m Λ₀ Δ).deriv y))
  have hnum_eq : num = -lam * cov0 + (-lam * ∫ u in (0 : ℝ)..(1 : ℝ), g2 u) +
      lam ^ 2 * ∫ u in (0 : ℝ)..(1 : ℝ), g3 u := by
    have hts : toSingletons ({Δ} : Finset (ℤ × ℤ)) = {{Δ}} := by simp [toSingletons]
    have hbbf : num = ∫ u in (0 : ℝ)..(1 : ℝ), (-lam * g1 u + -lam * g2 u + lam ^ 2 * g3 u) := by
      dsimp only [num]
      rw [hts, bbfAct_nonempty hM hm_pos Λ₀ _ _ _ _ (Finset.singleton_ne_empty _),
        Finset.sum_singleton, Fin.sum_univ_one]
      have htp : chainTailProd (fun i : Fin 0 => Fin.elim0 i) (0 : Fin 1) = 1 := by
        unfold chainTailProd; exact Finset.prod_eq_one fun j _ => Fin.elim0 j
      rw [htp, one_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have hsing_ne : ({Δ} : Finset (ℤ × ℤ)) ≠ {Δ₀} := fun h => hne (Finset.singleton_injective h)
      have hobsA : obsWeight1 M m Λ₀ lam {Δ₀} F {Δ₀} = fun φ => F φ * W₀ φ :=
        funext fun φ => by simp [obsWeight1, blockBulkW, W₀]
      have hobsB : obsWeight1 M m Λ₀ lam {Δ₀} F {Δ} = W₁ :=
        funext fun φ => by simp [obsWeight1, hsing_ne, blockBulkW, W₁]
      simp only [Finset.erase_singleton, bbfAct_empty, Finset.mem_singleton, hobsA, hobsB]
      let C := chainCov M m Λ₀ b2 (snocReal (fun i : Fin 0 => Fin.elim0 i) u)
      let hC := (chainCov_psd_and_le_blockNeu hM hm_pos Λ₀ b2 (snocReal (fun i : Fin 0 => Fin.elim0 i) u)).1
      let μu := gaussianMeasureOfCov C hC
      have hsum_comb : -lam * g1 u + -lam * g2 u + lam ^ 2 * g3 u =
          ∑ x : ↥Ω, ∑ y : ↥Ω, if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
            latticeDirichletGreen (M : ℝ)⁻¹ m Ω x.1 y.1 *
              (-lam * ∫ φ, coordDeriv x F φ * coordDeriv y V₁ φ ∂μu +
               -lam * ∫ φ, (W₂ φ - 1) * (coordDeriv x F φ * coordDeriv y V₁ φ) ∂μu +
               lam ^ 2 * ∫ φ, W₂ φ * (F φ * coordDeriv x V₀ φ * coordDeriv y V₁ φ) ∂μu) else 0 := by
        dsimp only [g1, g2, g3]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      rw [hsum_comb]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      · congr 1
        have hsp1 := (hF_sp.deriv x).mul ((isSmoothPoly_sqActionHD M m Λ₀ Δ).deriv y)
        have hsp2 := (isSmoothPoly_sub_const (isSmoothPoly_blockBulkW M m Λ₀ hlam0 ({Δ₀} ∪ {Δ})) 1).mul hsp1
        have hsp3 := (isSmoothPoly_blockBulkW M m Λ₀ hlam0 ({Δ₀} ∪ {Δ})).mul
          ((hF_sp.mul ((isSmoothPoly_sqActionHD M m Λ₀ Δ₀).deriv x)).mul
            ((isSmoothPoly_sqActionHD M m Λ₀ Δ).deriv y))
        have hi1 : Integrable (fun φ => -lam * (coordDeriv x F φ * coordDeriv y V₁ φ)) μu :=
          (isSmoothPoly_integrable hsp1 C hC).const_mul (-lam)
        have hi2 : Integrable (fun φ => -lam * ((W₂ φ - 1) * (coordDeriv x F φ * coordDeriv y V₁ φ))) μu :=
          (isSmoothPoly_integrable hsp2 C hC).const_mul (-lam)
        have hi3 : Integrable (fun φ => lam ^ 2 * (W₂ φ * (F φ * coordDeriv x V₀ φ * coordDeriv y V₁ φ))) μu :=
          (isSmoothPoly_integrable hsp3 C hC).const_mul (lam ^ 2)
        have hadd12 : Integrable (fun φ => -lam * (coordDeriv x F φ * coordDeriv y V₁ φ) +
            -lam * ((W₂ φ - 1) * (coordDeriv x F φ * coordDeriv y V₁ φ))) μu := hi1.add hi2
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral_add hi1 hi2, ← integral_add hadd12 hi3]
        refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
        have hF_d : DifferentiableAt ℝ F φ := (hF_sp.contDiff 1).differentiable (by decide) φ
        have hV0_d : DifferentiableAt ℝ V₀ φ :=
          ((isSmoothPoly_sqActionHD M m Λ₀ Δ₀).contDiff 1).differentiable (by decide) φ
        have hV1_d : DifferentiableAt ℝ V₁ φ :=
          ((isSmoothPoly_sqActionHD M m Λ₀ Δ).contDiff 1).differentiable (by decide) φ
        have hW0_d : DifferentiableAt ℝ W₀ φ :=
          ((isSmoothPoly_exp_neg_sqActionHD M m Λ₀ hlam0 Δ₀).contDiff 1).differentiable (by decide) φ
        have hdW0 : coordDeriv x W₀ φ = -lam * coordDeriv x V₀ φ * W₀ φ := by
          change coordDeriv x (fun ψ => Real.exp (-lam * V₀ ψ)) φ = _
          rw [coordDeriv_exp (hV0_d.const_mul (-lam)) x, coordDeriv_const_mul hV0_d (-lam) x]; rfl
        have hdW1 : coordDeriv y W₁ φ = -lam * coordDeriv y V₁ φ * W₁ φ := by
          change coordDeriv y (fun ψ => Real.exp (-lam * V₁ ψ)) φ = _
          rw [coordDeriv_exp (hV1_d.const_mul (-lam)) y, coordDeriv_const_mul hV1_d (-lam) y]; rfl
        dsimp only
        rw [coordDeriv_mul hF_d hW0_d x, hdW0, hdW1]
        have hprod := hW2_eq φ
        calc (coordDeriv x F φ * W₀ φ + F φ * (-lam * coordDeriv x V₀ φ * W₀ φ)) *
              (-lam * coordDeriv y V₁ φ * W₁ φ)
            = -lam * (W₀ φ * W₁ φ) * (coordDeriv x F φ * coordDeriv y V₁ φ) +
              lam ^ 2 * (W₀ φ * W₁ φ) * (F φ * coordDeriv x V₀ φ * coordDeriv y V₁ φ) := by ring
          _ = -lam * (coordDeriv x F φ * coordDeriv y V₁ φ) +
              -lam * ((W₂ φ - 1) * (coordDeriv x F φ * coordDeriv y V₁ φ)) +
              lam ^ 2 * (W₂ φ * (F φ * coordDeriv x V₀ φ * coordDeriv y V₁ φ)) := by rw [hprod]; ring
      · rfl
    have hg1_int : ∫ u in (0 : ℝ)..(1 : ℝ), g1 u = cov0 :=
      oneStep_cov_eq_integral hM hm_pos Λ₀ hne hF_sp hF_dep
    have hc1 : Continuous (fun u => -lam * g1 u) := continuous_const.mul hg1_c
    have hc2 : Continuous (fun u => -lam * g2 u) := continuous_const.mul hg2_c
    have hc3 : Continuous (fun u => lam ^ 2 * g3 u) := continuous_const.mul hg3_c
    have hc12 : Continuous (fun u => -lam * g1 u + -lam * g2 u) := hc1.add hc2
    rw [hbbf, intervalIntegral.integral_add (hc12.intervalIntegrable 0 1) (hc3.intervalIntegrable 0 1),
      intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hg1_int]
  -- Step 2: bound `|num - (-lam * cov0)| ≤ lam^2 * cB * exp(-(m/8) * gridDist Δ₀ Δ)`
  set eDist : ℝ := Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ))
  have he_nn : 0 ≤ eDist := (Real.exp_pos _).le
  set cB : ℝ := bulkDiffPairL2Const * oneStepObsConst q Mf + bulkPairL2Const * oneStepBulkConst (q + 1) Mf
  have hg2_bd : |∫ u in (0 : ℝ)..(1 : ℝ), g2 u| ≤ lam * bulkDiffPairL2Const * oneStepObsConst q Mf * eDist := by
    have hpt : ∀ u : ℝ, |g2 u| ≤ lam * bulkDiffPairL2Const * oneStepObsConst q Mf * eDist := fun u => by
      let C := chainCov M m Λ₀ b2 (snocReal (fun i : Fin 0 => Fin.elim0 i) u)
      let hpsd := chainCov_psd_and_le_blockNeu hM hm_pos Λ₀ b2 (snocReal (fun i : Fin 0 => Fin.elim0 i) u)
      exact abs_oneStep_obs_graph_le hM hm8 hmδ Λ₀ hΔ₀ hΔ C hpsd.1
        (chainCov_diag M m Λ₀ b2 _) (chainCov_abs_le_free hM hm_pos Λ₀ b2 _)
        (isSmoothPoly_sub_const (isSmoothPoly_blockBulkW M m Λ₀ hlam0 ({Δ₀} ∪ {Δ})) 1)
        (mul_nonneg hlam0 bulkDiffPairL2Const_nonneg)
        (bulkDiff_pair_L2_le hM hm8 hmδ Λ₀ hΔ₀ hΔ hne hlam0 hlam_half C hpsd.1 hpsd.2
          (chainCov_diag M m Λ₀ b2 _) (chainCov_abs_le_free hM hm_pos Λ₀ b2 _))
        q f hf_supp hMf1 hf_bd
    calc |∫ u in (0 : ℝ)..(1 : ℝ), g2 u|
        ≤ ∫ u in (0 : ℝ)..(1 : ℝ), |g2 u| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _u in (0 : ℝ)..(1 : ℝ), lam * bulkDiffPairL2Const * oneStepObsConst q Mf * eDist :=
          intervalIntegral.integral_mono_on zero_le_one (hg2_c.abs.intervalIntegrable 0 1)
            intervalIntegrable_const fun u _ => hpt u
      _ = lam * bulkDiffPairL2Const * oneStepObsConst q Mf * eDist := by simp
  have hg3_bd : |∫ u in (0 : ℝ)..(1 : ℝ), g3 u| ≤ bulkPairL2Const * oneStepBulkConst (q + 1) Mf * eDist := by
    have hpt : ∀ u : ℝ, |g3 u| ≤ bulkPairL2Const * oneStepBulkConst (q + 1) Mf * eDist := fun u => by
      let C := chainCov M m Λ₀ b2 (snocReal (fun i : Fin 0 => Fin.elim0 i) u)
      let hpsd := chainCov_psd_and_le_blockNeu hM hm_pos Λ₀ b2 (snocReal (fun i : Fin 0 => Fin.elim0 i) u)
      have hW2_L2 : ∫ φ, (W₂ φ) ^ 2 ∂gaussianMeasureOfCov C hpsd.1 ≤ bulkPairL2Const ^ 2 := by
        have hS_sub : ({Δ₀} ∪ {Δ} : Finset (ℤ × ℤ)) ⊆ Λ₀ :=
          Finset.union_subset (Finset.singleton_subset_iff.mpr hΔ₀) (Finset.singleton_subset_iff.mpr hΔ)
        have hS_card : ({Δ₀} ∪ {Δ} : Finset (ℤ × ℤ)).card = 2 := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne.symm)]; simp
        simpa only [bulkPairL2Const, hS_card] using blockBulkW_L2_le hM hm1 hmδ Λ₀ hlam0 hlam1 hS_sub
          C hpsd.1 hpsd.2 (chainCov_diag M m Λ₀ b2 _)
      exact abs_oneStep_bulk_graph_le hM hm8 hmδ Λ₀ hΔ₀ hΔ C hpsd.1
        (chainCov_diag M m Λ₀ b2 _) (chainCov_abs_le_free hM hm_pos Λ₀ b2 _)
        (isSmoothPoly_blockBulkW M m Λ₀ hlam0 ({Δ₀} ∪ {Δ})) bulkPairL2Const_nonneg hW2_L2
        (q + 1) f hf_supp hMf1 hf_bd
    calc |∫ u in (0 : ℝ)..(1 : ℝ), g3 u|
        ≤ ∫ u in (0 : ℝ)..(1 : ℝ), |g3 u| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _u in (0 : ℝ)..(1 : ℝ), bulkPairL2Const * oneStepBulkConst (q + 1) Mf * eDist :=
          intervalIntegral.integral_mono_on zero_le_one (hg3_c.abs.intervalIntegrable 0 1)
            intervalIntegrable_const fun u _ => hpt u
      _ = bulkPairL2Const * oneStepBulkConst (q + 1) Mf * eDist := by simp
  have hnum_err : |num - (-lam * cov0)| ≤ lam ^ 2 * cB * eDist := by
    rw [show num - (-lam * cov0) = (-lam * ∫ u in (0 : ℝ)..(1 : ℝ), g2 u) +
        lam ^ 2 * ∫ u in (0 : ℝ)..(1 : ℝ), g3 u by linarith [hnum_eq]]
    calc |(-lam * ∫ u in (0 : ℝ)..(1 : ℝ), g2 u) + lam ^ 2 * ∫ u in (0 : ℝ)..(1 : ℝ), g3 u|
        ≤ |-lam * ∫ u in (0 : ℝ)..(1 : ℝ), g2 u| + |lam ^ 2 * ∫ u in (0 : ℝ)..(1 : ℝ), g3 u| := abs_add_le _ _
      _ = lam * |∫ u in (0 : ℝ)..(1 : ℝ), g2 u| + lam ^ 2 * |∫ u in (0 : ℝ)..(1 : ℝ), g3 u| := by
          rw [abs_mul, abs_neg, abs_of_nonneg hlam0, abs_mul, abs_of_nonneg (sq_nonneg lam)]
      _ ≤ lam * (lam * bulkDiffPairL2Const * oneStepObsConst q Mf * eDist) +
          lam ^ 2 * (bulkPairL2Const * oneStepBulkConst (q + 1) Mf * eDist) :=
          add_le_add (mul_le_mul_of_nonneg_left hg2_bd hlam0) (mul_le_mul_of_nonneg_left hg3_bd (sq_nonneg lam))
      _ = lam ^ 2 * cB * eDist := by dsimp only [cB]; ring
  -- Step 3: divide by `D₂ = sqZ0 Δ₀ * sqZ0 Δ` and multiply by `bulkRatio ({Δ₀} ∪ {Δ})`
  set D₂ : ℝ := ∏ Δ' ∈ ({Δ₀} ∪ {Δ} : Finset (ℤ × ℤ)), sqZ0 hM hm_pos Λ₀ lam Δ'
  have hD₂_lb : Real.exp (-6 * wickShiftL2Const) ≤ D₂ := by
    have hS_sub : ({Δ₀} ∪ {Δ} : Finset (ℤ × ℤ)) ⊆ Λ₀ :=
      Finset.union_subset (Finset.singleton_subset_iff.mpr hΔ₀) (Finset.singleton_subset_iff.mpr hΔ)
    have hS_card : ({Δ₀} ∪ {Δ} : Finset (ℤ × ℤ)).card = 2 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne.symm)]; simp
    have h1 := sqZ0_prod_ge_exp hM hm1 hmδ Λ₀ hlam0 hlam1 hS_sub
    rw [hS_card, ← Real.exp_nat_mul] at h1
    have h2 : ((2 : ℕ) : ℝ) * (-3 * wickShiftL2Const) = -6 * wickShiftL2Const := by push_cast; ring
    rwa [h2] at h1
  have hD₂_pos : 0 < D₂ := lt_of_lt_of_le (Real.exp_pos _) hD₂_lb
  set cD1 : ℝ := 2 * sqZ0Err1Const + sqZ0Err1Const ^ 2
  have hD₂_err : |D₂ - 1| ≤ lam * cD1 := by
    have hprod : D₂ = sqZ0 hM hm_pos Λ₀ lam Δ₀ * sqZ0 hM hm_pos Λ₀ lam Δ := by
      dsimp only [D₂]
      rw [Finset.prod_union (Finset.disjoint_singleton.mpr hne.symm), Finset.prod_singleton, Finset.prod_singleton]
    have he0 := abs_sqZ0_sub_one_le hM hm8 hmδ Λ₀ hlam0 hlam1 hΔ₀
    have he1 := abs_sqZ0_sub_one_le hM hm8 hmδ Λ₀ hlam0 hlam1 hΔ
    have hrew : D₂ - 1 = (sqZ0 hM hm_pos Λ₀ lam Δ₀ - 1) + (sqZ0 hM hm_pos Λ₀ lam Δ - 1) +
        (sqZ0 hM hm_pos Λ₀ lam Δ₀ - 1) * (sqZ0 hM hm_pos Λ₀ lam Δ - 1) := by rw [hprod]; ring
    rw [hrew]
    have h1 := abs_add_le ((sqZ0 hM hm_pos Λ₀ lam Δ₀ - 1) + (sqZ0 hM hm_pos Λ₀ lam Δ - 1))
      ((sqZ0 hM hm_pos Λ₀ lam Δ₀ - 1) * (sqZ0 hM hm_pos Λ₀ lam Δ - 1))
    have h2 := abs_add_le (sqZ0 hM hm_pos Λ₀ lam Δ₀ - 1) (sqZ0 hM hm_pos Λ₀ lam Δ - 1)
    have h3 : |(sqZ0 hM hm_pos Λ₀ lam Δ₀ - 1) * (sqZ0 hM hm_pos Λ₀ lam Δ - 1)| ≤ lam * sqZ0Err1Const ^ 2 := by
      rw [abs_mul]
      calc |sqZ0 hM hm_pos Λ₀ lam Δ₀ - 1| * |sqZ0 hM hm_pos Λ₀ lam Δ - 1|
          ≤ (lam * sqZ0Err1Const) * (lam * sqZ0Err1Const) :=
            mul_le_mul he0 he1 (abs_nonneg _) (mul_nonneg hlam0 sqZ0Err1Const_nonneg)
        _ = (lam * lam) * sqZ0Err1Const ^ 2 := by ring
        _ ≤ (lam * 1) * sqZ0Err1Const ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam1 hlam0) (sq_nonneg _)
        _ = lam * sqZ0Err1Const ^ 2 := by ring
    dsimp only [cD1]; linarith
  have hcov_bd : |cov0| ≤ oneStepObsConst q Mf * eDist :=
    abs_cov0_pow_le_exp hM hm8 hmδ Λ₀ hΔ₀ hΔ hne q f hf_supp hMf1 hf_bd
  set cInv2 : ℝ := Real.exp (6 * wickShiftL2Const)
  set c1 : ℝ := cInv2 * (cB + cD1 * oneStepObsConst q Mf)
  have hpin_eq : pinnedAct hM hm_pos Λ₀ lam {Δ₀} F {Δ} = num / D₂ := rfl
  have hpin_err : |pinnedAct hM hm_pos Λ₀ lam {Δ₀} F {Δ} - (-lam * cov0)| ≤ lam ^ 2 * c1 * eDist := by
    rw [hpin_eq, show num / D₂ - (-lam * cov0) =
      ((num - (-lam * cov0)) + (D₂ - 1) * (lam * cov0)) / D₂ by field_simp [hD₂_pos.ne']; ring,
      abs_div, abs_of_pos hD₂_pos]
    have hnum2 : |(num - (-lam * cov0)) + (D₂ - 1) * (lam * cov0)| ≤
        lam ^ 2 * (cB + cD1 * oneStepObsConst q Mf) * eDist := by
      have h1 := abs_add_le (num - (-lam * cov0)) ((D₂ - 1) * (lam * cov0))
      have h2 : |(D₂ - 1) * (lam * cov0)| ≤ lam ^ 2 * (cD1 * oneStepObsConst q Mf) * eDist := by
        rw [abs_mul, abs_mul, abs_of_nonneg hlam0]
        have hcD1_nn : 0 ≤ cD1 := by dsimp only [cD1]; have := sqZ0Err1Const_nonneg; positivity
        calc |D₂ - 1| * (lam * |cov0|)
            ≤ (lam * cD1) * (lam * (oneStepObsConst q Mf * eDist)) :=
              mul_le_mul hD₂_err (mul_le_mul_of_nonneg_left hcov_bd hlam0)
                (mul_nonneg hlam0 (abs_nonneg _)) (mul_nonneg hlam0 hcD1_nn)
          _ = lam ^ 2 * (cD1 * oneStepObsConst q Mf) * eDist := by ring
      linarith
    have hc1_nn : 0 ≤ lam ^ 2 * (cB + cD1 * oneStepObsConst q Mf) * eDist := by
      have h1 := bulkDiffPairL2Const_nonneg; have h2 := oneStepObsConst_nonneg q hMf0
      have h3 := bulkPairL2Const_nonneg; have h4 := oneStepBulkConst_nonneg (q + 1) hMf0
      have h5 := sqZ0Err1Const_nonneg
      dsimp only [cB, cD1, eDist]; positivity
    have hdiv := div_le_div₀ hc1_nn hnum2 (Real.exp_pos _) hD₂_lb
    refine hdiv.trans_eq ?_
    rw [div_eq_mul_inv, ← Real.exp_neg, show -(-6 * wickShiftL2Const) = 6 * wickShiftL2Const by ring]
    dsimp only [c1, cInv2]; ring
  -- Step 4: multiply by `bulkRatio ({Δ₀} ∪ {Δ})`
  have hS_sub : ({Δ₀} ∪ {Δ} : Finset (ℤ × ℤ)) ⊆ Λ₀ :=
    Finset.union_subset (Finset.singleton_subset_iff.mpr hΔ₀) (Finset.singleton_subset_iff.mpr hΔ)
  have hS_card : ({Δ₀} ∪ {Δ} : Finset (ℤ × ℤ)).card = 2 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne.symm)]; simp
  have hR_err := abs_bulkRatio_sub_one_le_lam_sq hM hm hmδ Λ₀ hlam0 hlam1 hS_sub
  rw [hS_card] at hR_err
  have hR_err' : |bulkRatio hM hm_pos Λ₀ lam ({Δ₀} ∪ {Δ}) - 1| ≤ Real.exp 1 * lam ^ 2 := by
    simpa [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num] using hR_err
  have hc1_nn : 0 ≤ c1 := by
    have h1 := bulkDiffPairL2Const_nonneg; have h2 := oneStepObsConst_nonneg q hMf0
    have h3 := bulkPairL2Const_nonneg; have h4 := oneStepBulkConst_nonneg (q + 1) hMf0
    have h5 := sqZ0Err1Const_nonneg
    dsimp only [c1, cInv2, cB, cD1]; positivity
  have hpin_abs : |pinnedAct hM hm_pos Λ₀ lam {Δ₀} F {Δ}| ≤ (oneStepObsConst q Mf + c1) * eDist := by
    have h1 := abs_add_le (-lam * cov0) (pinnedAct hM hm_pos Λ₀ lam {Δ₀} F {Δ} - (-lam * cov0))
    rw [show -lam * cov0 + (pinnedAct hM hm_pos Λ₀ lam {Δ₀} F {Δ} - (-lam * cov0)) =
      pinnedAct hM hm_pos Λ₀ lam {Δ₀} F {Δ} by ring] at h1
    have h2 : |-lam * cov0| ≤ oneStepObsConst q Mf * eDist := by
      rw [abs_mul, abs_neg, abs_of_nonneg hlam0]
      exact (mul_le_mul hlam1 hcov_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h3 : lam ^ 2 * c1 * eDist ≤ c1 * eDist := by
      have hlam2 : lam ^ 2 ≤ 1 := by nlinarith
      calc lam ^ 2 * c1 * eDist = lam ^ 2 * (c1 * eDist) := by ring
        _ ≤ 1 * (c1 * eDist) := mul_le_mul_of_nonneg_right hlam2 (mul_nonneg hc1_nn he_nn)
        _ = c1 * eDist := one_mul _
    linarith
  have hdecomp : pinnedAct hM hm_pos Λ₀ lam {Δ₀} F {Δ} * bulkRatio hM hm_pos Λ₀ lam ({Δ₀} ∪ {Δ}) - (-lam * cov0) =
      (pinnedAct hM hm_pos Λ₀ lam {Δ₀} F {Δ} - (-lam * cov0)) +
      pinnedAct hM hm_pos Λ₀ lam {Δ₀} F {Δ} * (bulkRatio hM hm_pos Λ₀ lam ({Δ₀} ∪ {Δ}) - 1) := by ring
  rw [hdecomp]
  have hobs_nn := oneStepObsConst_nonneg q hMf0
  calc |(pinnedAct hM hm_pos Λ₀ lam {Δ₀} F {Δ} - (-lam * cov0)) +
        pinnedAct hM hm_pos Λ₀ lam {Δ₀} F {Δ} * (bulkRatio hM hm_pos Λ₀ lam ({Δ₀} ∪ {Δ}) - 1)|
      ≤ |pinnedAct hM hm_pos Λ₀ lam {Δ₀} F {Δ} - (-lam * cov0)| +
        |pinnedAct hM hm_pos Λ₀ lam {Δ₀} F {Δ}| * |bulkRatio hM hm_pos Λ₀ lam ({Δ₀} ∪ {Δ}) - 1| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ lam ^ 2 * c1 * eDist + ((oneStepObsConst q Mf + c1) * eDist) * (Real.exp 1 * lam ^ 2) :=
        add_le_add hpin_err (mul_le_mul hpin_abs hR_err' (abs_nonneg _)
          (mul_nonneg (add_nonneg hobs_nn hc1_nn) he_nn))
    _ = lam ^ 2 * oneStepFullConst q Mf * eDist := by
        unfold oneStepFullConst; dsimp only [c1, cInv2, cB, cD1]; ring

end

end SymmetryPhysics.QFT2D.Phi42D
