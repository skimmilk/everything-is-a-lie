/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.WeakCouplingNonGaussian.WeakCouplingOneStepBulkGraph
import SymmetryPhysics.QFT2D.Phi42D.WeakCouplingNonGaussian.WeakCouplingObsSumLam

/-!
# One-Step (`|Γ| = 1`) Integral Identity, Exponential Decay of `Cov₀`, and Pair Bulk `L²` Bound

Provides the three core ingredients for the `|Γ| = 1` Taylor expansion of `pinnedAct`:

1. `oneStep_cov_eq_integral`: exact BBF one-step `[0, 1]`-integral representation of `Cov₀(F, V_Δ)`
   over `chainCov ![{Δ₀}, {Δ}] ![u]`.
2. `abs_cov0_pow_le_exp`: uniform exponential decay bound
   `|Cov₀(Φ^{q+1}, V_Δ)| ≤ oneStepObsConst q Mf * exp (-(m / 8) * gridDist Δ₀ Δ)`.
3. `bulkDiff_pair_L2_le`: uniform `L²` bound
   `∫ (blockBulkW {Δ₀, Δ} - 1)^2 ∂μ_C ≤ (lam * bulkDiffPairL2Const)^2` for `0 ≤ lam ≤ 1 / 2`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

theorem isSmoothPoly_sub_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsSmoothPoly F) (c : ℝ) :
    IsSmoothPoly (fun φ => F φ - c) := by
  have heq : (fun φ => F φ - c) = fun φ => F φ + (-c) := funext fun _ => by ring
  rw [heq]; exact hF.add (isSmoothPoly_const (-c))

/-! ### 1. Exact One-Step Integral Representation of `Cov₀(F, V_Δ)` -/

private theorem chainCov_pair_one_eq_subCov (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ))
    {Δ₀ Δ : ℤ × ℤ} (hne : Δ ≠ Δ₀) :
    chainCov M m Λ₀ (snocBlock (fun _ : Fin 1 => ({Δ₀} : Finset (ℤ × ℤ))) {Δ})
      (snocReal (fun i : Fin 0 => Fin.elim0 i) 1) =
    subCov M m Λ₀ ({Δ₀} ∪ {Δ}) := by
  let b2 := snocBlock (fun _ : Fin 1 => ({Δ₀} : Finset (ℤ × ℤ))) {Δ}
  let t1 := snocReal (fun i : Fin 0 => Fin.elim0 i) 1
  have hb2_0 : b2 0 = {Δ₀} := by
    change snocBlock (fun _ : Fin 1 => ({Δ₀} : Finset (ℤ × ℤ))) {Δ} (0 : Fin 1).castSucc = {Δ₀}
    exact Fin.snoc_castSucc _ _ _
  have hb2_1 : b2 1 = {Δ} := by
    change snocBlock (fun _ : Fin 1 => ({Δ₀} : Finset (ℤ × ℤ))) {Δ} (Fin.last 1) = {Δ}
    exact Fin.snoc_last _ _
  have ht1_0 : t1 (Fin.last 0) = 1 := Fin.snoc_last _ _
  have hdisj2 : PairwiseDisjointBlocks b2 :=
    snocBlock_pairwiseDisjoint (fun i j h => (h (Fin.ext (by omega))).elim)
      (fun _ => Finset.disjoint_singleton.mpr hne.symm)
  have hdisj1 : PairwiseDisjointBlocks (fun _ : Fin 1 => ({Δ₀} ∪ {Δ} : Finset (ℤ × ℤ))) :=
    fun i j h => (h (Fin.ext (by omega))).elim
  have hcc : ∀ a b : ℤ × ℤ,
      chainCoupling b2 t1 a b =
      chainCoupling (fun _ : Fin 1 => ({Δ₀} ∪ {Δ} : Finset (ℤ × ℤ))) (fun i : Fin 0 => Fin.elim0 i) a b := by
    intro a b
    have hmem_iff : ∀ z : ℤ × ℤ, (∃ i : Fin 2, z ∈ b2 i) ↔ z ∈ ({Δ₀} ∪ {Δ} : Finset (ℤ × ℤ)) := fun z => by
      constructor
      · rintro ⟨i, hi⟩; fin_cases i
        · exact Finset.mem_union_left _ (hb2_0 ▸ hi)
        · exact Finset.mem_union_right _ (hb2_1 ▸ hi)
      · intro hz; rcases Finset.mem_union.mp hz with h | h
        · exact ⟨0, hb2_0.symm ▸ h⟩
        · exact ⟨1, hb2_1.symm ▸ h⟩
    by_cases ha : a ∈ ({Δ₀} ∪ {Δ} : Finset (ℤ × ℤ))
    · by_cases hb : b ∈ ({Δ₀} ∪ {Δ} : Finset (ℤ × ℤ))
      · obtain ⟨ia, hia⟩ := (hmem_iff a).mpr ha
        obtain ⟨ib, hib⟩ := (hmem_iff b).mpr hb
        have h1 : chainCoupling (fun _ : Fin 1 => ({Δ₀} ∪ {Δ} : Finset (ℤ × ℤ)))
            (fun i : Fin 0 => Fin.elim0 i) a b = 1 := by
          rw [chainCoupling_mem hdisj1 _ (le_refl (0 : Fin 1)) ha hb]
          exact Finset.prod_eq_one fun j _ => Fin.elim0 j
        have h2 : chainCoupling b2 t1 a b = 1 := by
          rcases le_total ia ib with hle | hle
          · rw [chainCoupling_mem hdisj2 t1 hle hia hib]
            exact Finset.prod_eq_one fun j _ => by
              have hj : j = Fin.last 0 := Fin.ext (by omega)
              rw [hj, ht1_0]; simp [clamp01]
          · rw [chainCoupling_symm, chainCoupling_mem hdisj2 t1 hle hib hia]
            exact Finset.prod_eq_one fun j _ => by
              have hj : j = Fin.last 0 := Fin.ext (by omega)
              rw [hj, ht1_0]; simp [clamp01]
        rw [h1, h2]
      · have hnb2 : ∀ i : Fin 2, b ∉ b2 i := fun i hi => hb ((hmem_iff b).mp ⟨i, hi⟩)
        have hnb1 : ∀ _i : Fin 1, b ∉ ({Δ₀} ∪ {Δ} : Finset (ℤ × ℤ)) := fun _ => hb
        rw [chainCoupling_symm, chainCoupling_not_mem_left b2 t1 hnb2,
          chainCoupling_symm (fun _ : Fin 1 => {Δ₀} ∪ {Δ}),
          chainCoupling_not_mem_left _ _ hnb1]
    · have hna2 : ∀ i : Fin 2, a ∉ b2 i := fun i hi => ha ((hmem_iff a).mp ⟨i, hi⟩)
      have hna1 : ∀ _i : Fin 1, a ∉ ({Δ₀} ∪ {Δ} : Finset (ℤ × ℤ)) := fun _ => ha
      rw [chainCoupling_not_mem_left b2 t1 hna2, chainCoupling_not_mem_left _ _ hna1]
  ext x y
  simp only [subCov, chainCov, bkarCovMat, Matrix.of_apply]
  rw [hcc]

/-- Exact BBF one-step integral representation of `Cov₀(F, V_Δ)` for `F` localized on `{Δ₀}`
and `Δ ≠ Δ₀`. -/
theorem oneStep_cov_eq_integral {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m)
    (Λ₀ : Finset (ℤ × ℤ)) {Δ₀ Δ : ℤ × ℤ} (hne : Δ ≠ Δ₀)
    {F : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ} (hF_sp : IsSmoothPoly F)
    (hF_dep : DependsOnlyOn M Λ₀ {Δ₀} F) :
    let μ₀ := gaussianMeasureOfCov (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm Λ₀ Λ₀).1
    let V := sqActionHD M m Λ₀ Δ
    let b2 := snocBlock (fun _ : Fin 1 => ({Δ₀} : Finset (ℤ × ℤ))) {Δ}
    (∫ u in (0 : ℝ)..(1 : ℝ),
      ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
        if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
          latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
            ∫ φ, coordDeriv x F φ * coordDeriv y V φ
              ∂gaussianMeasureOfCov (chainCov M m Λ₀ b2 (snocReal (fun i : Fin 0 => Fin.elim0 i) u))
                (chainCov_psd_and_le_blockNeu hM hm Λ₀ b2 _).1
        else 0) =
      (∫ φ, F φ * V φ ∂μ₀) - (∫ φ, F φ ∂μ₀) * (∫ φ, V φ ∂μ₀) := by
  intro μ₀ V b2
  let w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ := fun _ => V
  have hV_sp : IsSmoothPoly V := isSmoothPoly_sqActionHD M m Λ₀ Δ
  have hV_dep : DependsOnlyOn M Λ₀ {Δ} V := fun φ ψ h => by
    unfold V sqActionHD; congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : sqOf M x.1 = Δ
    · simp only [hx, ↓reduceIte]; rw [h x (Finset.mem_singleton.mpr hx)]
    · simp only [hx, ↓reduceIte]
  have hstep := bbf_one_step hM hm Λ₀ (fun _ : Fin 1 => ({Δ₀} : Finset (ℤ × ℤ)))
    (fun i j h => (h (Fin.ext (by omega))).elim) (fun i : Fin 0 => Fin.elim0 i)
    hF_sp (by simpa [blocksUnion] using hF_dep) (w := w) (R := {{Δ}})
    (fun B₁ h₁ B₂ h₂ hne' => by simp only [Finset.mem_singleton] at h₁ h₂; exact absurd (h₁.trans h₂.symm) hne')
    (fun B hB => by
      simp only [Finset.mem_singleton] at hB; subst hB
      simpa [blocksUnion] using Finset.disjoint_singleton.mpr hne.symm)
    (fun B hB => by simp only [Finset.mem_singleton] at hB; subst hB; exact ⟨hV_sp, hV_dep⟩)
  have hUeq : (({{Δ}} : Finset (Finset (ℤ × ℤ))).biUnion id) = {Δ} := by simp
  have hLHS : ∫ φ, F φ * (∏ B ∈ ({{Δ}} : Finset (Finset (ℤ × ℤ))), w B φ)
      ∂gaussianMeasureOfCov (chainCov M m Λ₀ (snocBlock (fun _ : Fin 1 => {Δ₀}) (({{Δ}} : Finset (Finset (ℤ × ℤ))).biUnion id))
          (snocReal (fun i : Fin 0 => Fin.elim0 i) 1))
        (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1 =
      ∫ φ, F φ * V φ ∂μ₀ := by
    have hcov : chainCov M m Λ₀ (snocBlock (fun _ : Fin 1 => {Δ₀}) (({{Δ}} : Finset (Finset (ℤ × ℤ))).biUnion id))
          (snocReal (fun i : Fin 0 => Fin.elim0 i) 1) = subCov M m Λ₀ ({Δ₀} ∪ {Δ}) := by
      rw [hUeq]; exact chainCov_pair_one_eq_subCov M m Λ₀ hne
    rw [gaussianMeasureOfCov_congr _ (subCov_psd_and_le_blockNeu hM hm Λ₀ ({Δ₀} ∪ {Δ})).1 hcov]
    simp only [Finset.prod_singleton, w]
    exact integral_subCov_eq_of_dependsOnlyOn hM hm Λ₀ ({Δ₀} ∪ {Δ}) (hF_sp.mul hV_sp)
      ((dependsOnlyOn_mono Finset.subset_union_left hF_dep).mul (dependsOnlyOn_mono Finset.subset_union_right hV_dep))
  have hF0 : ∫ φ, F φ ∂gaussianMeasureOfCov (chainCov M m Λ₀ (fun _ : Fin 1 => {Δ₀}) (fun i : Fin 0 => Fin.elim0 i))
        (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1 = ∫ φ, F φ ∂μ₀ :=
    integral_subCov_eq_of_dependsOnlyOn hM hm Λ₀ {Δ₀} hF_sp hF_dep
  have hZ0 : blockZ hM hm Λ₀ w {{Δ}} = ∫ φ, V φ ∂μ₀ := by
    unfold blockZ
    have hcov : subCov M m Λ₀ (({{Δ}} : Finset (Finset (ℤ × ℤ))).biUnion id) = subCov M m Λ₀ {Δ} := by rw [hUeq]
    rw [gaussianMeasureOfCov_congr _ (subCov_psd_and_le_blockNeu hM hm Λ₀ {Δ}).1 hcov]
    simp only [Finset.prod_singleton, w]
    exact integral_subCov_eq_of_dependsOnlyOn hM hm Λ₀ {Δ} hV_sp hV_dep
  have hIntEq : (∑ B' ∈ ({{Δ}} : Finset (Finset (ℤ × ℤ))), ∑ i : Fin 1,
      chainTailProd (fun i : Fin 0 => Fin.elim0 i) i *
        ∫ u in (0 : ℝ)..(1 : ℝ),
          ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
            if sqOf M x.1 ∈ ({Δ₀} : Finset (ℤ × ℤ)) ∧ sqOf M y.1 ∈ B' then
              latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
                ∫ φ, (coordDeriv x F φ * coordDeriv y (w B') φ) *
                    (∏ B ∈ ({{Δ}} : Finset (Finset (ℤ × ℤ))).erase B', w B φ)
                  ∂gaussianMeasureOfCov
                    (chainCov M m Λ₀ (snocBlock (snocBlock (fun _ : Fin 1 => {Δ₀}) B')
                        ((({{Δ}} : Finset (Finset (ℤ × ℤ))).erase B').biUnion id))
                      (snocReal (snocReal (fun i : Fin 0 => Fin.elim0 i) u) 1))
                    (chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _).1
            else 0) =
      ∫ u in (0 : ℝ)..(1 : ℝ),
        ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
          if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
            latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
              ∫ φ, coordDeriv x F φ * coordDeriv y V φ
                ∂gaussianMeasureOfCov (chainCov M m Λ₀ b2 (snocReal (fun i : Fin 0 => Fin.elim0 i) u))
                  (chainCov_psd_and_le_blockNeu hM hm Λ₀ b2 _).1
          else 0 := by
    rw [Finset.sum_singleton, Fin.sum_univ_one]
    have htp : chainTailProd (fun i : Fin 0 => Fin.elim0 i) (0 : Fin 1) = 1 := by
      unfold chainTailProd; exact Finset.prod_eq_one fun j _ => Fin.elim0 j
    rw [htp, one_mul]
    refine intervalIntegral.integral_congr fun u _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [Finset.mem_singleton, Finset.erase_singleton, Finset.prod_empty, mul_one, w]
    split_ifs
    · congr 1
      have hdisj3 : PairwiseDisjointBlocks (snocBlock (snocBlock (fun _ : Fin 1 => ({Δ₀} : Finset (ℤ × ℤ))) {Δ}) ∅) :=
        snocBlock_pairwiseDisjoint
          (snocBlock_pairwiseDisjoint (fun i j h => (h (Fin.ext (by omega))).elim)
            (fun _ => Finset.disjoint_singleton.mpr hne.symm))
          (fun _ => Finset.disjoint_empty_right _)
      have hcov : chainCov M m Λ₀ (snocBlock (snocBlock (fun _ : Fin 1 => ({Δ₀} : Finset (ℤ × ℤ))) {Δ})
            ((∅ : Finset (Finset (ℤ × ℤ))).biUnion id))
          (snocReal (snocReal (fun i : Fin 0 => Fin.elim0 i) u) 1) =
          chainCov M m Λ₀ b2 (snocReal (fun i : Fin 0 => Fin.elim0 i) u) := by
        rw [Finset.biUnion_empty, chainCov_snoc_one_eq M m Λ₀ _ {Δ} ∅ hdisj3 _ u, Finset.union_empty]
      exact congrArg (fun ν => ∫ φ, coordDeriv x F φ * coordDeriv y V φ ∂ν)
        (gaussianMeasureOfCov_congr _ _ hcov)
    · rfl
  dsimp only at hstep
  rw [hLHS, hF0, hZ0, hIntEq] at hstep
  linarith

/-! ### 2. Exponential Decay of `Cov₀(Φ^{q+1}, V_Δ)` and `L²` Bound on `blockBulkW {Δ₀, Δ} - 1` -/

/-- Uniform exponential decay of `Cov₀(Φ^{q+1}, V_Δ)` for `Δ ≠ Δ₀`. -/
theorem abs_cov0_pow_le_exp {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm8 : 8 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {Δ₀ Δ : ℤ × ℤ}
    (hΔ₀ : Δ₀ ∈ Λ₀) (hΔ : Δ ∈ Λ₀) (hne : Δ ≠ Δ₀)
    (q : ℕ) (f : ↥(unionUnitSquares M Λ₀) → ℝ)
    (hf_supp : ∀ x, sqOf M x.1 ≠ Δ₀ → f x = 0)
    {Mf : ℝ} (hMf1 : 1 ≤ Mf) (hf_bd : ∀ x, |f x| ≤ Mf) :
    let hm : 0 < m := by linarith
    let μ₀ := gaussianMeasureOfCov (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm Λ₀ Λ₀).1
    let Φ := smearedField M Λ₀ f
    |(∫ φ, (Φ φ) ^ (q + 1) * sqActionHD M m Λ₀ Δ φ ∂μ₀) -
      (∫ φ, (Φ φ) ^ (q + 1) ∂μ₀) * (∫ φ, sqActionHD M m Λ₀ Δ φ ∂μ₀)| ≤
      oneStepObsConst q Mf * Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ)) := by
  intro hm μ₀ Φ
  have hF_sp : IsSmoothPoly (fun φ => (Φ φ) ^ (q + 1)) := (isSmoothPoly_smearedField M Λ₀ f).pow (q + 1)
  have hF_dep : DependsOnlyOn M Λ₀ {Δ₀} (fun φ => (Φ φ) ^ (q + 1)) := fun φ ψ h => by
    have hsf : Φ φ = Φ ψ := by
      dsimp only [Φ, smearedField]; congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : sqOf M x.1 = Δ₀
      · rw [h x (Finset.mem_singleton.mpr hx)]
      · rw [hf_supp x hx, zero_mul, zero_mul]
    dsimp only; rw [hsf]
  have hcov_int := oneStep_cov_eq_integral hM hm Λ₀ hne hF_sp hF_dep
  rw [← hcov_int]
  let b2 := snocBlock (fun _ : Fin 1 => ({Δ₀} : Finset (ℤ × ℤ))) {Δ}
  let g : ℝ → ℝ := fun u =>
    ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
      if sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ then
        latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
          ∫ φ, coordDeriv x (fun ψ => (Φ ψ) ^ (q + 1)) φ * coordDeriv y (sqActionHD M m Λ₀ Δ) φ
            ∂gaussianMeasureOfCov (chainCov M m Λ₀ b2 (snocReal (fun i : Fin 0 => Fin.elim0 i) u))
              (chainCov_psd_and_le_blockNeu hM hm Λ₀ b2 _).1
      else 0
  have hg_bd : ∀ u : ℝ, |g u| ≤ oneStepObsConst q Mf * Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ)) := fun u => by
    let C := chainCov M m Λ₀ b2 (snocReal (fun i : Fin 0 => Fin.elim0 i) u)
    let hC := (chainCov_psd_and_le_blockNeu hM hm Λ₀ b2 (snocReal (fun i : Fin 0 => Fin.elim0 i) u)).1
    have h := abs_oneStep_obs_graph_le hM hm8 hmδ Λ₀ hΔ₀ hΔ C hC
      (chainCov_diag M m Λ₀ b2 _) (chainCov_abs_le_free hM hm Λ₀ b2 _)
      (isSmoothPoly_const 1) zero_le_one (by simp) q f hf_supp hMf1 hf_bd
    simpa only [one_mul, g, Φ] using h
  have hcont : Continuous g := by
    refine continuous_finsetSum Finset.univ fun x _ => continuous_finsetSum Finset.univ fun y _ => ?_
    by_cases hxy : sqOf M x.1 = Δ₀ ∧ sqOf M y.1 = Δ
    · simp only [hxy, and_self, ↓reduceIte]
      have hsp := (hF_sp.deriv x).mul ((isSmoothPoly_sqActionHD M m Λ₀ Δ).deriv y)
      have hsnoc : Continuous (fun u : ℝ => snocReal (fun i : Fin 0 => Fin.elim0 i) u) :=
        continuous_pi fun j => by
          have hj : j = Fin.last 0 := Fin.ext (by omega)
          rw [hj]; simp only [Fin.snoc_last]; exact continuous_id
      exact continuous_const.mul ((continuous_chainCov_expect hM hm Λ₀ b2
        (hsp.contDiff 0).continuous hsp.hasPolyBound).comp hsnoc)
    · simp only [hxy, ↓reduceIte]; exact continuous_const
  calc |∫ u in (0 : ℝ)..(1 : ℝ), g u|
      ≤ ∫ u in (0 : ℝ)..(1 : ℝ), |g u| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _u in (0 : ℝ)..(1 : ℝ), oneStepObsConst q Mf * Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ)) :=
        intervalIntegral.integral_mono_on zero_le_one (hcont.abs.intervalIntegrable 0 1)
          intervalIntegrable_const fun u _ => hg_bd u
    _ = oneStepObsConst q Mf * Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ)) := by simp

/-- Explicit `(M, Λ₀, m)`-free constants for the two-square bulk difference and bulk `L²` bounds. -/
def bulkDiffPairL2Const : ℝ := 2 * sqActionL4Const * oneAddBulkL4Const 2
def bulkPairL2Const : ℝ := (max 1 (Real.sqrt sqNeuStabConst)) ^ 2

theorem bulkDiffPairL2Const_nonneg : 0 ≤ bulkDiffPairL2Const :=
  mul_nonneg (mul_nonneg (by norm_num) sqActionL4Const_pos.le) (oneAddBulkL4Const_nonneg 2)

theorem bulkPairL2Const_nonneg : 0 ≤ bulkPairL2Const := sq_nonneg _

/-- Uniform `L²` bound on `blockBulkW {Δ₀, Δ} - 1` for `Δ ≠ Δ₀`, `0 ≤ lam ≤ 1 / 2`. -/
theorem bulkDiff_pair_L2_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm8 : 8 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {Δ₀ Δ : ℤ × ℤ}
    (hΔ₀ : Δ₀ ∈ Λ₀) (hΔ : Δ ∈ Λ₀) (hne : Δ ≠ Δ₀)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_half : lam ≤ 1 / 2)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (hC_le : (blockNeuCov hM m Λ₀ - C).PosSemidef)
    (hC_diag : ∀ x : ↥(unionUnitSquares M Λ₀),
      C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1)
    (hC_entry : ∀ x y : ↥(unionUnitSquares M Λ₀),
      |C x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1)) :
    ∫ φ, (blockBulkW M m Λ₀ lam ({Δ₀} ∪ {Δ}) φ - 1) ^ 2 ∂gaussianMeasureOfCov C hC ≤
      (lam * bulkDiffPairL2Const) ^ 2 := by
  have hm1 : 1 ≤ m := by linarith
  let μ := gaussianMeasureOfCov C hC
  let S : Finset (ℤ × ℤ) := {Δ₀} ∪ {Δ}
  have hS_sub : S ⊆ Λ₀ := Finset.union_subset (Finset.singleton_subset_iff.mpr hΔ₀) (Finset.singleton_subset_iff.mpr hΔ)
  have hS_card : S.card = 2 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne.symm)]; simp
  let W := blockBulkW M m Λ₀ lam S
  let V₀ := sqActionHD M m Λ₀ Δ₀
  let V₁ := sqActionHD M m Λ₀ Δ
  have hW_eq : ∀ φ, W φ = Real.exp (-lam * (V₀ φ + V₁ φ)) := fun φ => by
    dsimp only [W, S, blockBulkW, bulkW, V₀, V₁]
    rw [Finset.prod_union (Finset.disjoint_singleton.mpr hne.symm), Finset.prod_singleton,
      Finset.prod_singleton, ← Real.exp_add]
    congr 1; ring
  have hspW : IsSmoothPoly W := isSmoothPoly_blockBulkW M m Λ₀ hlam0 S
  have hspV : IsSmoothPoly (fun φ => V₀ φ + V₁ φ) :=
    (isSmoothPoly_sqActionHD M m Λ₀ Δ₀).add (isSmoothPoly_sqActionHD M m Λ₀ Δ)
  have hsp1W : IsSmoothPoly (fun φ => 1 + W φ) := (isSmoothPoly_const 1).add hspW
  have hpt : ∀ φ, (W φ - 1) ^ 2 ≤ lam ^ 2 * ((V₀ φ + V₁ φ) ^ 2 * (1 + W φ) ^ 2) := fun φ => by
    have h1 := abs_exp_neg_sub_one_le (lam * (V₀ φ + V₁ φ))
    rw [show -(lam * (V₀ φ + V₁ φ)) = -lam * (V₀ φ + V₁ φ) by ring, ← hW_eq φ, abs_mul,
      abs_of_nonneg hlam0] at h1
    rw [← sq_abs (W φ - 1)]
    calc |W φ - 1| ^ 2 ≤ (lam * |V₀ φ + V₁ φ| * (1 + W φ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = lam ^ 2 * (|V₀ φ + V₁ φ| ^ 2 * (1 + W φ) ^ 2) := by ring
      _ = lam ^ 2 * ((V₀ φ + V₁ φ) ^ 2 * (1 + W φ) ^ 2) := by rw [sq_abs]
  have hVsum4 : ∫ φ, ((V₀ φ + V₁ φ) ^ 2) ^ 2 ∂μ ≤ ((2 * sqActionL4Const) ^ 2) ^ 2 := by
    have h4eq : (fun φ => ((V₀ φ + V₁ φ) ^ 2) ^ 2) = fun φ => (V₀ φ + V₁ φ) ^ 4 := funext fun _ => by ring
    rw [h4eq]
    have hV0_4 := sqActionHD_L4_le hM hm8 hmδ Λ₀ hΔ₀ C hC hC_diag hC_entry
    have hV1_4 := sqActionHD_L4_le hM hm8 hmδ Λ₀ hΔ C hC hC_diag hC_entry
    have hint0 := isSmoothPoly_integrable ((isSmoothPoly_sqActionHD M m Λ₀ Δ₀).pow 4) C hC
    have hint1 := isSmoothPoly_integrable ((isSmoothPoly_sqActionHD M m Λ₀ Δ).pow 4) C hC
    calc ∫ φ, (V₀ φ + V₁ φ) ^ 4 ∂μ
        ≤ ∫ φ, 8 * ((V₀ φ) ^ 4 + (V₁ φ) ^ 4) ∂μ :=
          integral_mono (isSmoothPoly_integrable (hspV.pow 4) C hC) ((hint0.add hint1).const_mul 8) fun φ => by
            nlinarith [sq_nonneg (V₀ φ - V₁ φ), sq_nonneg ((V₀ φ) ^ 2 - (V₁ φ) ^ 2),
              sq_nonneg ((V₀ φ) ^ 2 + (V₁ φ) ^ 2)]
      _ = 8 * ((∫ φ, (V₀ φ) ^ 4 ∂μ) + ∫ φ, (V₁ φ) ^ 4 ∂μ) := by
          rw [integral_const_mul, integral_add hint0 hint1]
      _ ≤ 8 * (sqActionL4Const ^ 4 + sqActionL4Const ^ 4) := by linarith
      _ = ((2 * sqActionL4Const) ^ 2) ^ 2 := by ring
  have h1W4 : ∫ φ, ((1 + W φ) ^ 2) ^ 2 ∂μ ≤ ((oneAddBulkL4Const 2) ^ 2) ^ 2 := by
    have h4eq : (fun φ => ((1 + W φ) ^ 2) ^ 2) = fun φ => (1 + W φ) ^ 4 := funext fun _ => by ring
    rw [h4eq]
    have hpow : ((oneAddBulkL4Const 2) ^ 2) ^ 2 = 8 * (1 + sqNeuStabConst ^ 2) := by
      unfold oneAddBulkL4Const
      have hst := sqNeuStabConst_pos.le
      have hnn : 0 ≤ 8 * (1 + sqNeuStabConst ^ 2) := by positivity
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
    rw [hpow, ← hS_card]
    exact one_add_blockBulkW_L4_le hM hm1 hmδ Λ₀ hS_sub hlam0 hlam_half C hC hC_le hC_diag
  have hcs := abs_integral_mul_le_of_sq_le
    (A := fun φ => (V₀ φ + V₁ φ) ^ 2) (X := fun φ => (1 + W φ) ^ 2)
    (isSmoothPoly_integrable ((hspV.pow 2).pow 2) C hC)
    (isSmoothPoly_integrable ((hsp1W.pow 2).pow 2) C hC)
    (isSmoothPoly_integrable ((hspV.pow 2).mul (hsp1W.pow 2)) C hC)
    (sq_nonneg _) (sq_nonneg _) hVsum4 h1W4
  calc ∫ φ, (W φ - 1) ^ 2 ∂μ
      ≤ ∫ φ, lam ^ 2 * ((V₀ φ + V₁ φ) ^ 2 * (1 + W φ) ^ 2) ∂μ :=
        integral_mono (isSmoothPoly_integrable ((isSmoothPoly_sub_const hspW 1).pow 2) C hC)
          ((isSmoothPoly_integrable ((hspV.pow 2).mul (hsp1W.pow 2)) C hC).const_mul _) hpt
    _ = lam ^ 2 * ∫ φ, (V₀ φ + V₁ φ) ^ 2 * (1 + W φ) ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ lam ^ 2 * ((2 * sqActionL4Const) ^ 2 * (oneAddBulkL4Const 2) ^ 2) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcs) (sq_nonneg lam)
    _ = (lam * bulkDiffPairL2Const) ^ 2 := by unfold bulkDiffPairL2Const; ring

end

end SymmetryPhysics.QFT2D.Phi42D
