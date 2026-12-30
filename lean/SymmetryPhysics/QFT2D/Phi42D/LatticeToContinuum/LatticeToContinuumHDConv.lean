/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDActionDiff
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDObsDiff
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDGKS
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletHalfSymmetry

/-!
# Unconditional Lattice-to-Continuum Half-Dirichlet Convergence & Continuum GKS Monotonicity

Assembles the observable approximation (`LatticeToContinuumHDObsDiff`), action approximation
(`LatticeToContinuumHDActionDiff`), finite-mode Gaussian law convergence (`LatticeToContinuumHDModeLaw`),
and continuum UV-cutoff convergence (`LatticeToContinuumHDCutoff`) with Nelson's uniform exponential
integrability (`latHD_nelson_uniform`, `integrable_exp_neg_dirHDActionCutoff_uniform`) to prove:

1. `eventually_latDir_deficit_bound`: uniform-in-`r` `L²` boundary-deficit bound at the free-space
   Wick shift `Δc r = G_{δ_r, free}(0) - c_{δ_r}`.
2. `tendsto_latHD_num_rotSquare` and `tendsto_latHDSchwinger_rotSquare`: unconditional convergence
   of the lattice Half-Dirichlet `n`-point Schwinger functions to `dirHDSchwinger` on every
   rotated square `dirSquare θ a L ⊆ (0, L_T/2)²` for all `m > 0`, `lam ≥ 0`, and all `f : Fin n → TestFnR2`.
3. `dirHDSchwingerSet_monotone_nonneg`: unconditional continuum Half-Dirichlet volume monotonicity
   `dirHDSchwingerSet Ω₁ n f ≤ dirHDSchwingerSet Ω₂ n f` for all `IsDirSquare Ω₁, Ω₂` with `Ω₁ ⊆ Ω₂`,
   every `m > 0`, `lam ≥ 0`, and nonnegative `f_i ≥ 0`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- Uniform-in-`r` `L²` boundary-deficit bound on `Ωq r` at `Δc r = G_{δ_r, free}(0) - c_{δ_r}`. -/
theorem eventually_latDir_deficit_bound {L_T m θ L : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    (a : ℝ × ℝ) (hL : 0 < L)
    (hΩsub : dirSquare θ a L ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2))
    {N : ℕ → ℕ} (hN4 : ∀ r, 4 ≤ N r) (hNeven : ∀ r, N r % 2 = 0)
    (hδ0 : Tendsto (fun r => latSpacing L_T (N r)) atTop (nhds 0)) :
    let B := (L ^ 2 * ∫ u in unitSquare, (dirWickShiftUnit (L * m) u) ^ 2) + 1
    0 ≤ B ∧ ∀ᶠ r in atTop,
      let δ := latSpacing L_T (N r)
      let Ωq := latQuarterSites L_T (N r) (dirSquare θ a L)
      let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m (N r)
      δ ^ 2 * ∑ i : ↥Ωq,
        (latFullVar L_T m (N r) - latDirCovMat L_T m (N r) (le_trans (by norm_num) (hN4 r)) Ωq i i + Δc) ^ 2 ≤ B := by
  intro B
  have hN1 : ∀ r, 1 ≤ N r := fun r => le_trans (by norm_num) (hN4 r)
  have hδp : ∀ r, 0 < latSpacing L_T (N r) := fun r => latSpacing_pos hLT (hN1 r)
  have hΩb : Bornology.IsBounded (dirSquare θ a L) :=
    ((Metric.isBounded_Ioo (0 : ℝ) (L_T / 2)).prod (Metric.isBounded_Ioo (0 : ℝ) (L_T / 2))).subset hΩsub
  have hB_nn : 0 ≤ B :=
    add_nonneg (mul_nonneg (sq_nonneg L) (integral_nonneg fun _ => sq_nonneg (dirWickShiftUnit (L * m) _))) zero_le_one
  refine ⟨hB_nn, ?_⟩
  have hlim := tendsto_latSum_wickShift_sq hm θ a hL hδp hδ0
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_one (L ^ 2 * ∫ u in unitSquare, (dirWickShiftUnit (L * m) u) ^ 2)))] with r hr
  dsimp only
  let e := latQuarterSitesEquiv hLT (hN4 r) (hNeven r) hΩb hΩsub
  have heq : (latSpacing L_T (N r)) ^ 2 * ∑ i : ↥(latQuarterSites L_T (N r) (dirSquare θ a L)),
        (latFullVar L_T m (N r) -
          latDirCovMat L_T m (N r) (hN1 r) (latQuarterSites L_T (N r) (dirSquare θ a L)) i i +
          (freeLatticeGreen (latSpacing L_T (N r)) m 0 - latFullVar L_T m (N r))) ^ 2 =
      (latSpacing L_T (N r)) ^ 2 * ∑ z ∈ latticeSites (latSpacing L_T (N r)) (dirSquare θ a L),
        (latticeWickShift (latSpacing L_T (N r)) m (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)) z) ^ 2 := by
    congr 1
    have h1 : ∀ i : ↥(latQuarterSites L_T (N r) (dirSquare θ a L)),
        (latFullVar L_T m (N r) -
          latDirCovMat L_T m (N r) (hN1 r) (latQuarterSites L_T (N r) (dirSquare θ a L)) i i +
          (freeLatticeGreen (latSpacing L_T (N r)) m 0 - latFullVar L_T m (N r))) ^ 2 =
        (latticeWickShift (latSpacing L_T (N r)) m (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)) (finToInt2D i.1)) ^ 2 := fun i => by
      rw [latDirCovMat_eq_latticeDirichletGreen hLT hm (hN4 r) (hNeven r) hΩb hΩsub i i]
      unfold latticeWickShift latticeDirichletGreenRegion; ring
    simp_rw [h1]
    calc ∑ i : ↥(latQuarterSites L_T (N r) (dirSquare θ a L)),
            (latticeWickShift (latSpacing L_T (N r)) m (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)) (finToInt2D i.1)) ^ 2
        = ∑ z : ↥(latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)),
            (latticeWickShift (latSpacing L_T (N r)) m (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)) z.1) ^ 2 :=
          Fintype.sum_equiv e _ _ fun _ => rfl
      _ = _ := by
          rw [Finset.univ_eq_attach]
          exact Finset.sum_attach (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L))
            (fun z => (latticeWickShift (latSpacing L_T (N r)) m (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)) z) ^ 2)
  rw [heq]; exact hr.le

/-- Unconditional convergence of the lattice Half-Dirichlet numerator (and partition function at `n = 0`)
on every rotated square `dirSquare θ a L ⊆ (0, L_T/2)²`. -/
theorem tendsto_latHD_num_rotSquare {L_T m θ L lam : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    (a : ℝ × ℝ) (hL : 0 < L) (hlam : 0 ≤ lam)
    (hΩsub : dirSquare θ a L ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2))
    {N : ℕ → ℕ} (hN4 : ∀ r, 4 ≤ N r) (hNeven : ∀ r, N r % 2 = 0)
    (hδ0 : Tendsto (fun r => latSpacing L_T (N r)) atTop (nhds 0))
    (n : ℕ) (f : Fin n → TestFnR2) :
    Tendsto (fun r =>
        let δ := latSpacing L_T (N r)
        let Ωq := latQuarterSites L_T (N r) (dirSquare θ a L)
        let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m (N r)
        ∫ φ, (∏ j : Fin n, δ ^ 2 * ∑ i : ↥Ωq, (f j).toFun (latticeScale δ (finToInt2D i.1)) * φ i) *
          Real.exp (-lam * latDirWickActionHD L_T m (N r) Δc Ωq φ)
          ∂latDirGFFMeasure L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) Ωq)
      atTop (nhds (∫ ω, (∏ j : Fin n, phiDirSquare m hm θ a L hL (f j) ω) *
        Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) (mul_pos hL hm) ω)
        ∂gffMeasure (2 * (L * m)) (by positivity))) := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hN1 : ∀ r, 1 ≤ N r := fun r => le_trans (by norm_num) (hN4 r)
  let Ωq := fun r => latQuarterSites L_T (N r) (dirSquare θ a L)
  let Δc := fun r => freeLatticeGreen (latSpacing L_T (N r)) m 0 - latFullVar L_T m (N r)
  let μD := fun r => latDirGFFMeasure L_T hLT m hm (N r) (hN1 r) (Ωq r)
  let X := fun r (φ : ↥(Ωq r) → ℝ) =>
    ∏ j : Fin n, (latSpacing L_T (N r)) ^ 2 * ∑ i : ↥(Ωq r),
      (f j).toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D i.1)) * φ i
  let XK := fun (K r : ℕ) (φ : ↥(Ωq r) → ℝ) =>
    ∏ j : Fin n, L ^ 2 * dirWick (L * m) K 1 (dirPullback θ a L (f j))
      (extendPosBox K (latModeProj L_T (N r) θ a L K (Ωq r) φ))
  let V := fun r (φ : ↥(Ωq r) → ℝ) => latDirWickActionHD L_T m (N r) (Δc r) (Ωq r) φ
  let VK := fun (K r : ℕ) (φ : ↥(Ωq r) → ℝ) =>
    L ^ 2 * dirHDActionCutoff (L * m) K (extendPosBox K (latModeProj L_T (N r) θ a L K (Ωq r) φ))
  obtain ⟨hB_nn, hev_def⟩ := eventually_latDir_deficit_bound hLT hm a hL hΩsub hN4 hNeven hδ0
  set B_def : ℝ := (L ^ 2 * ∫ u in unitSquare, (dirWickShiftUnit (L * m) u) ^ 2) + 1
  obtain ⟨⟨M_obs, _, hev_X4, hev_XK4⟩, hev_Xdiff⟩ :=
    eventually_latDir_obs_bounds_and_diff hLT hm a hL hΩsub hN4 hNeven hδ0 f
  set M_exp : ℝ := max (latNelsonBound L_T m B_def (4 * lam)) (dirHDExpBound (L * m) (4 * L ^ 2 * lam) + 1) + 1
  have hcont_lim := tendsto_dirHD_cutoff_num m hm L hL hlam θ a n f
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C1 : ℝ := Real.sqrt (Real.sqrt M_exp) + 1
  set C2 : ℝ := lam * Real.sqrt (Real.sqrt M_obs * Real.sqrt (16 * M_exp)) + 1
  have hC1 : 0 < C1 := by positivity
  have hC2 : 0 < C2 := by positivity
  set η1 : ℝ := (ε / (6 * C1)) ^ 2
  set η2 : ℝ := (ε / (6 * C2)) ^ 2
  have hη1 : 0 < η1 := by positivity
  have hη2 : 0 < η2 := by positivity
  obtain ⟨K₁, hK₁⟩ := hev_Xdiff η1 hη1
  obtain ⟨K₂, hK₂⟩ := eventually_latDir_action_diff_L2_le hLT hm a hL hΩsub hN4 hNeven hδ0 hη2
  obtain ⟨K₃, hK₃⟩ := (Metric.tendsto_atTop.mp hcont_lim) (ε / 3) (by linarith)
  set K : ℕ := max K₁ (max K₂ K₃)
  have hK1_le : K₁ ≤ K := le_max_left _ _
  have hK2_le : K₂ ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK3_le : K₃ ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hproj_num := (Metric.tendsto_atTop.mp (tendsto_latDir_proj_num hLT hm a hL hlam hΩsub hN4 hNeven hδ0 K f))
    (ε / 3) (by linarith)
  have hproj_exp4_lim := tendsto_latDir_proj_exp4 hLT hm a hL hlam hΩsub hN4 hNeven hδ0 K
  have hproj_exp4_lt : ∫ ω, Real.exp (-(4 * L ^ 2 * lam) * dirHDActionCutoff (L * m) K ω)
      ∂gffMeasure (2 * (L * m)) (by positivity) < M_exp := by
    have hbd := (integrable_exp_neg_dirHDActionCutoff_uniform (L * m) hLm K (by positivity : 0 ≤ 4 * L ^ 2 * lam)).2
    have hmax : dirHDExpBound (L * m) (4 * L ^ 2 * lam) + 1 ≤ M_exp - 1 := by
      dsimp only [M_exp]; linarith [le_max_right (latNelsonBound L_T m B_def (4 * lam)) (dirHDExpBound (L * m) (4 * L ^ 2 * lam) + 1)]
    linarith
  have hev_proj_exp4 : ∀ᶠ r in atTop, ∫ φ, Real.exp (-(4 * lam) * VK K r φ) ∂μD r ≤ M_exp := by
    filter_upwards [hproj_exp4_lim.eventually (gt_mem_nhds hproj_exp4_lt)] with r hr
    have heq : (fun φ : ↥(Ωq r) → ℝ => Real.exp (-(4 * lam) * VK K r φ)) =
        fun φ => Real.exp (-(4 * L ^ 2 * lam) * dirHDActionCutoff (L * m) K
          (extendPosBox K (latModeProj L_T (N r) θ a L K (Ωq r) φ))) := funext fun _ => by dsimp only [VK]; congr 1; ring
    rw [heq]; exact hr.le
  have hev_proj_num : ∀ᶠ r in atTop,
      dist (∫ φ, XK K r φ * Real.exp (-lam * VK K r φ) ∂μD r)
        (∫ ω, (∏ j : Fin n, L ^ 2 * dirWick (L * m) K 1 (dirPullback θ a L (f j)) ω) *
          Real.exp (-(L ^ 2 * lam) * dirHDActionCutoff (L * m) K ω) ∂gffMeasure (2 * (L * m)) (by positivity)) < ε / 3 := by
    obtain ⟨R₀, hR₀⟩ := hproj_num
    refine Filter.eventually_atTop.mpr ⟨R₀, fun r hr => ?_⟩
    have heq : (fun φ : ↥(Ωq r) → ℝ => XK K r φ * Real.exp (-lam * VK K r φ)) =
        fun φ => (∏ j : Fin n, L ^ 2 * dirWick (L * m) K 1 (dirPullback θ a L (f j))
          (extendPosBox K (latModeProj L_T (N r) θ a L K (Ωq r) φ))) *
          Real.exp (-(L ^ 2 * lam) * dirHDActionCutoff (L * m) K
            (extendPosBox K (latModeProj L_T (N r) θ a L K (Ωq r) φ))) :=
      funext fun _ => by dsimp only [XK, VK]; congr 2; ring
    rw [heq]; exact hR₀ r hr
  have hall : ∀ᶠ r in atTop,
      dist (∫ φ, X r φ * Real.exp (-lam * V r φ) ∂μD r)
        (∫ ω, (∏ j : Fin n, phiDirSquare m hm θ a L hL (f j) ω) *
          Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω) ∂gffMeasure (2 * (L * m)) (by positivity)) < ε := by
    filter_upwards [hev_def, hev_X4, hev_XK4 K, hK₁ K hK1_le, hK₂ K hK2_le, hev_proj_exp4, hev_proj_num]
      with r hdef hX4 hXK4 hXd hVd hEK4 hpn
    have hE4_nelson := latHD_nelson_uniform hLT hm hB_nn (by positivity : 0 ≤ 4 * lam) (hN1 r) (Δc r) (Ωq r) hdef
    have hE4_le : ∫ φ, Real.exp (-(4 * lam) * V r φ) ∂μD r ≤ M_exp := by
      have hmax : latNelsonBound L_T m B_def (4 * lam) ≤ M_exp - 1 := by
        dsimp only [M_exp]; linarith [le_max_left (latNelsonBound L_T m B_def (4 * lam)) (dirHDExpBound (L * m) (4 * L ^ 2 * lam) + 1)]
      linarith [hE4_nelson.2]
    have hX_cont : Continuous (X r) := by unfold X; fun_prop
    have hXK_cont : Continuous (XK K r) :=
      continuous_finsetProd _ fun j _ => continuous_const.mul
        ((continuous_and_polyGrowth_dirWick_extendPosBox (L * m) K 1 (integrableOn_dirPullback θ a L (f j)).1).1.comp
          (continuous_pi fun _ => continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)))
    have hV_cont : Continuous (V r) := continuous_latDirWickActionHD _ _ _ _ _
    have hVK_cont : Continuous (VK K r) :=
      continuous_const.mul ((continuous_dirHDActionCutoff_extendPosBox hLm K).comp
        (continuous_pi fun _ => continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)))
    have hX4_int : Integrable (fun φ => (X r φ) ^ 4) (μD r) := by
      have h := (latDir_prod_linear_pow_four_le hLT hm (hN1 r) (Ωq r)
        (fun j => latObsVec L_T (N r) (Ωq r) (f j)) (V := ∑ j : Fin n,
          latObsVec L_T (N r) (Ωq r) (f j) ⬝ᵥ (latDirCovMat L_T m (N r) (hN1 r) (Ωq r) *ᵥ latObsVec L_T (N r) (Ωq r) (f j)))
        (fun j => Finset.single_le_sum (f := fun l : Fin n =>
          latObsVec L_T (N r) (Ωq r) (f l) ⬝ᵥ (latDirCovMat L_T m (N r) (hN1 r) (Ωq r) *ᵥ latObsVec L_T (N r) (Ωq r) (f l)))
          (fun l _ => by simpa [star_trivial] using (latDirCov_posSemidef hLT hm (hN1 r) (Ωq r)).dotProduct_mulVec_nonneg _)
          (Finset.mem_univ j))).1
      exact h.congr (Eventually.of_forall fun φ => by
        dsimp only [X, latObsVec]; congr 1; refine Finset.prod_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)
    have hXK4_int : Integrable (fun φ => (XK K r φ) ^ 4) (μD r) := by
      have h := (latDir_prod_linear_pow_four_le hLT hm (hN1 r) (Ωq r)
        (fun j => latObsProjVec L_T (N r) θ a L K (Ωq r) (f j)) (V := ∑ j : Fin n,
          latObsProjVec L_T (N r) θ a L K (Ωq r) (f j) ⬝ᵥ (latDirCovMat L_T m (N r) (hN1 r) (Ωq r) *ᵥ
            latObsProjVec L_T (N r) θ a L K (Ωq r) (f j)))
        (fun j => Finset.single_le_sum (f := fun l : Fin n =>
          latObsProjVec L_T (N r) θ a L K (Ωq r) (f l) ⬝ᵥ (latDirCovMat L_T m (N r) (hN1 r) (Ωq r) *ᵥ
            latObsProjVec L_T (N r) θ a L K (Ωq r) (f l)))
          (fun l _ => by simpa [star_trivial] using (latDirCov_posSemidef hLT hm (hN1 r) (Ωq r)).dotProduct_mulVec_nonneg _)
          (Finset.mem_univ j))).1
      exact h.congr (Eventually.of_forall fun φ => by
        dsimp only [XK]; congr 1; exact Finset.prod_congr rfl fun j _ =>
          latObsProjVec_dot_eq L_T m (N r) θ a L K (Ωq r) (f j) φ)
    have hEK4_int : Integrable (fun φ => Real.exp (-(4 * lam) * VK K r φ)) (μD r) := by
      set M_bd : ℝ := Real.exp ((4 * L ^ 2 * lam) * (dirHDLogConst (L * m) * (1 + Real.log ((K : ℝ) + 1)) ^ 2))
      refine (integrable_const M_bd).mono' (Real.continuous_exp.comp (continuous_const.mul hVK_cont)).aestronglyMeasurable
        (Eventually.of_forall fun φ => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hlb := dirHDActionCutoff_ge_log (L * m) hLm K (extendPosBox K (latModeProj L_T (N r) θ a L K (Ωq r) φ))
      dsimp only [VK]; nlinarith [mul_nonneg (sq_nonneg L) hlam]
    have hstep1 := abs_integral_prod_exp_sub_le hlam
      hX_cont.aestronglyMeasurable hXK_cont.aestronglyMeasurable
      hV_cont.aestronglyMeasurable hVK_cont.aestronglyMeasurable
      hX4_int hXK4_int hX4 hE4_nelson.1 hEK4_int hE4_le hEK4
      (integrable_sq_latDirWickActionHD hLT hm (hN1 r) (Δc r) (Ωq r))
      (integrable_sq_dirHDActionCutoff_modeProj hLT hm a hL (hN1 r) K (Ωq r))
    have hpart1 : Real.sqrt (∫ φ, (X r φ - XK K r φ) ^ 2 ∂μD r) * Real.sqrt (Real.sqrt M_exp) ≤ ε / 6 := by
      have hs1 : Real.sqrt (∫ φ, (X r φ - XK K r φ) ^ 2 ∂μD r) ≤ ε / (6 * C1) :=
        (Real.sqrt_le_sqrt hXd).trans_eq (Real.sqrt_sq (by positivity))
      calc Real.sqrt (∫ φ, (X r φ - XK K r φ) ^ 2 ∂μD r) * Real.sqrt (Real.sqrt M_exp)
          ≤ (ε / (6 * C1)) * C1 := mul_le_mul hs1 (by dsimp only [C1]; linarith) (Real.sqrt_nonneg _) (by positivity)
        _ = ε / 6 := by field_simp [hC1.ne']
    have hpart2 : lam * Real.sqrt (Real.sqrt M_obs * Real.sqrt (16 * M_exp)) *
        Real.sqrt (∫ φ, (V r φ - VK K r φ) ^ 2 ∂μD r) ≤ ε / 6 := by
      have hs2 : Real.sqrt (∫ φ, (V r φ - VK K r φ) ^ 2 ∂μD r) ≤ ε / (6 * C2) :=
        (Real.sqrt_le_sqrt hVd).trans_eq (Real.sqrt_sq (by positivity))
      calc lam * Real.sqrt (Real.sqrt M_obs * Real.sqrt (16 * M_exp)) * Real.sqrt (∫ φ, (V r φ - VK K r φ) ^ 2 ∂μD r)
          ≤ C2 * (ε / (6 * C2)) := mul_le_mul (by dsimp only [C2]; linarith) hs2 (Real.sqrt_nonneg _) hC2.le
        _ = ε / 6 := by field_simp [hC2.ne']
    have hd1 : dist (∫ φ, X r φ * Real.exp (-lam * V r φ) ∂μD r)
        (∫ φ, XK K r φ * Real.exp (-lam * VK K r φ) ∂μD r) ≤ ε / 3 := by
      rw [Real.dist_eq]; linarith [hstep1, hpart1, hpart2]
    have hd3 := hK₃ K hK3_le
    have htri1 := dist_triangle (∫ φ, X r φ * Real.exp (-lam * V r φ) ∂μD r)
      (∫ φ, XK K r φ * Real.exp (-lam * VK K r φ) ∂μD r)
      (∫ ω, (∏ j : Fin n, phiDirSquare m hm θ a L hL (f j) ω) *
        Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω) ∂gffMeasure (2 * (L * m)) (by positivity))
    have htri2 := dist_triangle (∫ φ, XK K r φ * Real.exp (-lam * VK K r φ) ∂μD r)
      (∫ ω, (∏ j : Fin n, L ^ 2 * dirWick (L * m) K 1 (dirPullback θ a L (f j)) ω) *
        Real.exp (-(L ^ 2 * lam) * dirHDActionCutoff (L * m) K ω) ∂gffMeasure (2 * (L * m)) (by positivity))
      (∫ ω, (∏ j : Fin n, phiDirSquare m hm θ a L hL (f j) ω) *
        Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω) ∂gffMeasure (2 * (L * m)) (by positivity))
    linarith
  exact Filter.eventually_atTop.mp hall

/-- **Unconditional Lattice-to-Continuum Half-Dirichlet Convergence:**
on every rotated square `dirSquare θ a L ⊆ (0, L_T/2)²`, for all `m > 0`, `lam ≥ 0`, every sequence
of even lattice sizes `N r ≥ 4` with `L_T / N r → 0`, and all `f : Fin n → TestFnR2`, the lattice
Half-Dirichlet `n`-point Schwinger functions converge to `dirHDSchwinger m hm lam hlam θ a L hL n f`. -/
theorem tendsto_latHDSchwinger_rotSquare {L_T m θ L lam : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    (a : ℝ × ℝ) (hL : 0 < L) (hlam : 0 ≤ lam)
    (hΩsub : dirSquare θ a L ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2))
    {N : ℕ → ℕ} (hN4 : ∀ r, 4 ≤ N r) (hNeven : ∀ r, N r % 2 = 0)
    (hδ0 : Tendsto (fun r => latSpacing L_T (N r)) atTop (nhds 0))
    (n : ℕ) (f : Fin n → TestFnR2) :
    Tendsto (fun r =>
        let δ := latSpacing L_T (N r)
        let Ωq := latQuarterSites L_T (N r) (dirSquare θ a L)
        let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m (N r)
        latHDSchwinger L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) lam Δc Ωq
          (fun j x => (f j).toFun (latticeScale δ (finToInt2D x))))
      atTop (nhds (dirHDSchwinger m hm lam hlam θ a L hL n f)) := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hnum := tendsto_latHD_num_rotSquare hLT hm a hL hlam hΩsub hN4 hNeven hδ0 n f
  have hden := tendsto_latHD_num_rotSquare hLT hm a hL hlam hΩsub hN4 hNeven hδ0 0 Fin.elim0
  have hZpos : 0 < dirHDPartition m hm L hL lam := dirHDPartition_pos m hm L hL hlam
  have hden' : Tendsto (fun r =>
      let δ := latSpacing L_T (N r)
      let Ωq := latQuarterSites L_T (N r) (dirSquare θ a L)
      let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m (N r)
      latHDPartition L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) lam Δc Ωq)
      atTop (nhds (dirHDPartition m hm L hL lam)) := by
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, latHDPartition, dirHDPartition] using hden
  have hquot := hnum.div hden' hZpos.ne'
  have htarget : (∫ ω, (∏ j : Fin n, phiDirSquare m hm θ a L hL (f j) ω) *
        Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω)
        ∂gffMeasure (2 * (L * m)) (by positivity)) / dirHDPartition m hm L hL lam =
      dirHDSchwinger m hm lam hlam θ a L hL n f := by
    unfold dirHDSchwinger
    rw [integral_dirHDMeasure_eq m hm L hL hlam, div_eq_inv_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  rw [htarget] at hquot
  refine hquot.congr' ?_
  filter_upwards [hden'.eventually (lt_mem_nhds hZpos)] with r hZr
  dsimp only
  let δ := latSpacing L_T (N r)
  let Ωq := latQuarterSites L_T (N r) (dirSquare θ a L)
  let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m (N r)
  let μD := latDirGFFMeasure L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) Ωq
  let F : (↥Ωq → ℝ) → ℝ := fun φ => ∏ j : Fin n, δ ^ 2 * ∑ i : ↥Ωq, (f j).toFun (latticeScale δ (finToInt2D i.1)) * φ i
  let Z := latHDPartition L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) lam Δc Ωq
  change (∫ φ, F φ * Real.exp (-lam * latDirWickActionHD L_T m (N r) Δc Ωq φ) ∂μD) / Z =
    ∫ φ, F φ ∂((ENNReal.ofReal Z⁻¹) • μD.withDensity (fun φ => ENNReal.ofReal (Real.exp (-lam * latDirWickActionHD L_T m (N r) Δc Ωq φ))))
  have hfm : Measurable (fun φ : ↥Ωq → ℝ => ENNReal.ofReal (Real.exp (-lam * latDirWickActionHD L_T m (N r) Δc Ωq φ))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_latDirWickActionHD _ _ _ _ _)))
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hZr.le), smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hfm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    div_eq_inv_mul]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

/-- Continuity of `dirHDSchwinger` at `lam → 0⁺` via dominated convergence. -/
theorem tendsto_dirHDSchwinger_lam_zero {m θ L : ℝ} (hm : 0 < m) (a : ℝ × ℝ) (hL : 0 < L)
    (n : ℕ) (f : Fin n → TestFnR2) :
    Tendsto (fun k : ℕ => dirHDSchwinger m hm (1 / ((k : ℝ) + 1)) (by positivity) θ a L hL n f)
      atTop (nhds (dirHDSchwinger m hm 0 le_rfl θ a L hL n f)) := by
  have hLm : 0 < L * m := mul_pos hL hm
  let μ := gffMeasure (2 * (L * m)) (by positivity)
  let V := dirHDActionUnit (L * m) hLm
  let X : GFFSample → ℝ := fun ω => ∏ i : Fin n, phiDirSquare m hm θ a L hL (f i) ω
  have hnum : ∀ (k : ℕ) (g : Fin k → TestFnR2),
      Tendsto (fun r : ℕ => ∫ ω, (∏ i : Fin k, phiDirSquare m hm θ a L hL (g i) ω) *
          Real.exp (-(L ^ 2 * (1 / ((r : ℝ) + 1))) * V ω) ∂μ)
        atTop (nhds (∫ ω, (∏ i : Fin k, phiDirSquare m hm θ a L hL (g i) ω) *
          Real.exp (-(L ^ 2 * 0) * V ω) ∂μ)) := fun k g => by
    let Y : GFFSample → ℝ := fun ω => ∏ i : Fin k, phiDirSquare m hm θ a L hL (g i) ω
    have hY2 : MemLp Y 2 μ := by
      have hprod : ∀ s : Finset (Fin k), ∀ q : ℝ≥0∞, q ≠ ∞ →
          MemLp (fun ω => ∏ i ∈ s, phiDirSquare m hm θ a L hL (g i) ω) q μ := fun s => by
        induction s using Finset.induction_on with
        | empty => intro q _; simpa using memLp_const (1 : ℝ)
        | insert j s hj ih =>
          intro q hq; simp_rw [Finset.prod_insert hj]
          exact memLp_mul_of_all (fun r hr => (memLp_phiDirUnit_all (L * m) hLm _ _ _ r hr).const_mul (L ^ 2)) ih q hq
      exact hprod Finset.univ 2 (by simp)
    have hE2 : MemLp (fun ω => Real.exp (-(L ^ 2) * V ω)) 2 μ := by
      have hm_e : Measurable (fun ω => Real.exp (-(L ^ 2) * V ω)) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionUnit (L * m) hLm))
      refine (memLp_two_iff_integrable_sq hm_e.aestronglyMeasurable).mpr ?_
      exact (integrable_exp_neg_dirHDActionUnit (L * m) hLm (by positivity : 0 ≤ 2 * L ^ 2)).1.congr
        (Eventually.of_forall fun ω => by dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
    have hdom : Integrable (fun ω => |Y ω| * (1 + Real.exp (-(L ^ 2) * V ω))) μ :=
      (hY2.norm).integrable_mul ((memLp_const (1 : ℝ)).add hE2)
    refine tendsto_integral_of_dominated_convergence (fun ω => |Y ω| * (1 + Real.exp (-(L ^ 2) * V ω)))
      (fun r => (hY2.1).mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_dirHDActionUnit (L * m) hLm))).aestronglyMeasurable)
      hdom (fun r => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hlam_le : 1 / ((r : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by positivity)
      have hlam_nn : 0 ≤ 1 / ((r : ℝ) + 1) := by positivity
      have hL2_nn : 0 ≤ L ^ 2 := sq_nonneg L
      rcases le_total 0 (V ω) with hV | hV
      · have h1 : Real.exp (-(L ^ 2 * (1 / ((r : ℝ) + 1))) * V ω) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have hprod : 0 ≤ (L ^ 2 * (1 / ((r : ℝ) + 1))) * V ω := mul_nonneg (mul_nonneg hL2_nn hlam_nn) hV
            linarith)
        linarith [Real.exp_pos (-(L ^ 2) * V ω)]
      · have h2 : Real.exp (-(L ^ 2 * (1 / ((r : ℝ) + 1))) * V ω) ≤ Real.exp (-(L ^ 2) * V ω) :=
          Real.exp_le_exp.mpr (by
            have hprod : L ^ 2 * (1 / ((r : ℝ) + 1)) ≤ L ^ 2 := mul_le_of_le_one_right hL2_nn hlam_le
            nlinarith)
        linarith
    · have h0 : Tendsto (fun r : ℕ => 1 / ((r : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
        (((h0.const_mul (L ^ 2)).neg).mul_const (V ω)))
  have h1 := hnum n f
  have h0 := hnum 0 Fin.elim0
  have hZ0 : dirHDPartition m hm L hL 0 = 1 := by simp [dirHDPartition]
  have hden : Tendsto (fun k : ℕ => dirHDPartition m hm L hL (1 / ((k : ℝ) + 1))) atTop (nhds (dirHDPartition m hm L hL 0)) := by
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, dirHDPartition] using h0
  have hq := h1.div hden (by rw [hZ0]; exact one_ne_zero)
  have hgoal : (∫ ω, (∏ i : Fin n, phiDirSquare m hm θ a L hL (f i) ω) *
        Real.exp (-(L ^ 2 * 0) * V ω) ∂μ) / dirHDPartition m hm L hL 0 =
      dirHDSchwinger m hm 0 le_rfl θ a L hL n f := by
    unfold dirHDSchwinger
    rw [integral_dirHDMeasure_eq m hm L hL le_rfl, div_eq_inv_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  rw [hgoal] at hq
  refine hq.congr fun k => ?_
  dsimp only [dirHDSchwinger, Pi.div_apply]
  rw [integral_dirHDMeasure_eq m hm L hL (by positivity), div_eq_inv_mul]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

/-- **Unconditional Continuum Half-Dirichlet Volume Monotonicity:**
for ALL `m > 0`, `lam ≥ 0`, `IsDirSquare Ω₁`, `IsDirSquare Ω₂` with `Ω₁ ⊆ Ω₂`, and nonnegative
`f : Fin n → TestFnR2`, `dirHDSchwingerSet Ω₁ n f ≤ dirHDSchwingerSet Ω₂ n f`. -/
theorem dirHDSchwingerSet_monotone_nonneg {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {Ω₁ Ω₂ : Set (ℝ × ℝ)} (hΩ₁ : IsDirSquare Ω₁) (hΩ₂ : IsDirSquare Ω₂) (hsub : Ω₁ ⊆ Ω₂)
    {n : ℕ} (f : Fin n → TestFnR2) (hf : ∀ i x, 0 ≤ (f i).toFun x) :
    dirHDSchwingerSet m hm lam hlam Ω₁ n f ≤ dirHDSchwingerSet m hm lam hlam Ω₂ n f := by
  have hpos : ∀ {lam' : ℝ} (hlam' : 0 < lam'),
      dirHDSchwingerSet m hm lam' hlam'.le Ω₁ n f ≤ dirHDSchwingerSet m hm lam' hlam'.le Ω₂ n f := by
    intro lam' hlam'
    obtain ⟨θ₁, a₁, L₁, hL₁, rfl⟩ := hΩ₁
    obtain ⟨θ₂, a₂, L₂, hL₂, rfl⟩ := hΩ₂
    -- Shift both squares into `(0, L_T/2)²` via a translation `t = (R + 1, R + 1)`:
    obtain ⟨R, hR⟩ := (isBounded_dirSquare θ₂ a₂ L₂).subset_closedBall (0 : ℝ × ℝ)
    set R' : ℝ := max R 1
    have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set t : ℝ × ℝ := (R' + 1, R' + 1)
    set L_T : ℝ := 4 * (R' + 2)
    have hLT : 0 < L_T := by dsimp only [L_T]; linarith
    have hsub₂ : dirSquare θ₂ (euclidIsom 0 t a₂) L₂ ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2) := by
      rw [← show 0 + θ₂ = θ₂ from zero_add θ₂, ← euclidIsom_image_dirSquare]
      rintro _ ⟨x, hx, rfl⟩
      have hxb := Metric.mem_closedBall.mp (hR hx)
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hxb
      have hx1 : |x.1| ≤ R' := (le_max_left _ _).trans (hxb.trans (le_max_left _ _))
      have hx2 : |x.2| ≤ R' := (le_max_right _ _).trans (hxb.trans (le_max_left _ _))
      have h1 := abs_le.mp hx1; have h2 := abs_le.mp hx2
      simp only [euclidIsom, rot2D_zero, Set.mem_prod, Set.mem_Ioo, t, L_T]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hsub₁₂ : dirSquare θ₁ (euclidIsom 0 t a₁) L₁ ⊆ dirSquare θ₂ (euclidIsom 0 t a₂) L₂ := by
      rw [← show 0 + θ₁ = θ₁ from zero_add θ₁, ← show 0 + θ₂ = θ₂ from zero_add θ₂,
        ← euclidIsom_image_dirSquare, ← euclidIsom_image_dirSquare]
      exact Set.image_mono hsub
    have hsub₁ : dirSquare θ₁ (euclidIsom 0 t a₁) L₁ ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2) :=
      hsub₁₂.trans hsub₂
    let f' : Fin n → TestFnR2 := fun j => (f j).euclidAct 0 t
    have hf'_nn : ∀ j x, 0 ≤ (f' j).toFun x := fun j x => hf j _
    let N : ℕ → ℕ := fun r => 2 * (r + 2)
    have hN4 : ∀ r, 4 ≤ N r := fun r => by dsimp only [N]; omega
    have hNeven : ∀ r, N r % 2 = 0 := fun r => by dsimp only [N]; omega
    have hδ0 : Tendsto (fun r => latSpacing L_T (N r)) atTop (nhds 0) := by
      unfold latSpacing
      have h1 : Tendsto (fun r : ℕ => L_T / ((2 : ℝ) * ((r : ℝ) + 2))) atTop (nhds 0) := by
        have h := (tendsto_const_nhds (x := L_T / 2)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
        refine h.congr fun r => by field_simp
      exact h1.congr fun r => by dsimp only [N]; push_cast; ring
    have hlim₁ := tendsto_latHDSchwinger_rotSquare hLT hm (euclidIsom 0 t a₁) hL₁ hlam'.le hsub₁ hN4 hNeven hδ0 n f'
    have hlim₂ := tendsto_latHDSchwinger_rotSquare hLT hm (euclidIsom 0 t a₂) hL₂ hlam'.le hsub₂ hN4 hNeven hδ0 n f'
    have hle_lat : ∀ r,
        let δ := latSpacing L_T (N r)
        let Ωq₁ := latQuarterSites L_T (N r) (dirSquare θ₁ (euclidIsom 0 t a₁) L₁)
        let Ωq₂ := latQuarterSites L_T (N r) (dirSquare θ₂ (euclidIsom 0 t a₂) L₂)
        let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m (N r)
        latHDSchwinger L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) lam' Δc Ωq₁
            (fun j x => (f' j).toFun (latticeScale δ (finToInt2D x))) ≤
          latHDSchwinger L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) lam' Δc Ωq₂
            (fun j x => (f' j).toFun (latticeScale δ (finToInt2D x))) := fun r => by
      dsimp only
      let δ := latSpacing L_T (N r)
      let Ωq₁ := latQuarterSites L_T (N r) (dirSquare θ₁ (euclidIsom 0 t a₁) L₁)
      let Ωq₂ := latQuarterSites L_T (N r) (dirSquare θ₂ (euclidIsom 0 t a₂) L₂)
      let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m (N r)
      have hΩq_sub : Ωq₁ ⊆ Ωq₂ := fun x hx => by
        simp only [Ωq₁, Ωq₂, latQuarterSites, Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hsub₁₂ hx.2⟩
      let g₁ : Fin n → (Fin (N r) × Fin (N r)) → ℝ := fun j x =>
        if x ∈ Ωq₁ then (f' j).toFun (latticeScale δ (finToInt2D x)) else 0
      let g₂ : Fin n → (Fin (N r) × Fin (N r)) → ℝ := fun j x =>
        if x ∈ Ωq₂ then (f' j).toFun (latticeScale δ (finToInt2D x)) else 0
      have heq₁ : latHDSchwinger L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) lam' Δc Ωq₁
            (fun j x => (f' j).toFun (latticeScale δ (finToInt2D x))) =
          latHDSchwinger L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) lam' Δc Ωq₁ g₁ := by
        unfold latHDSchwinger; refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
        refine Finset.prod_congr rfl fun j _ => ?_; congr 1
        exact Finset.sum_congr rfl fun i _ => by dsimp only [g₁]; rw [if_pos i.2]
      have heq₂ : latHDSchwinger L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) lam' Δc Ωq₂
            (fun j x => (f' j).toFun (latticeScale δ (finToInt2D x))) =
          latHDSchwinger L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) lam' Δc Ωq₂ g₂ := by
        unfold latHDSchwinger; refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
        refine Finset.prod_congr rfl fun j _ => ?_; congr 1
        exact Finset.sum_congr rfl fun i _ => by dsimp only [g₂]; rw [if_pos i.2]
      rw [heq₁, heq₂]
      exact latHDSchwinger_mono_volume_and_test hLT hm (le_trans (by norm_num) (hN4 r)) hlam' Δc hΩq_sub
        (fun j x => by dsimp only [g₁]; split_ifs; exact hf'_nn j _; exact le_rfl)
        (fun j x => by
          dsimp only [g₁, g₂]; split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (hΩq_sub h1) h2
          · exact hf'_nn j _
          · exact le_rfl)
        (fun j x hx => by dsimp only [g₁]; rw [if_neg hx])
        (fun j x hx => by dsimp only [g₂]; rw [if_neg hx])
    have hcont_le : dirHDSchwinger m hm lam' hlam'.le θ₁ (euclidIsom 0 t a₁) L₁ hL₁ n f' ≤
        dirHDSchwinger m hm lam' hlam'.le θ₂ (euclidIsom 0 t a₂) L₂ hL₂ n f' :=
      le_of_tendsto_of_tendsto hlim₁ hlim₂ (Eventually.of_forall hle_lat)
    rw [dirHDSchwingerSet_dirSquare m hm lam' hlam'.le θ₁ a₁ L₁ hL₁,
      dirHDSchwingerSet_dirSquare m hm lam' hlam'.le θ₂ a₂ L₂ hL₂]
    have h1 := dirHDSchwinger_euclidAct m hm lam' hlam'.le 0 θ₁ t a₁ L₁ hL₁ n f
    have h2 := dirHDSchwinger_euclidAct m hm lam' hlam'.le 0 θ₂ t a₂ L₂ hL₂ n f
    simp only [zero_add] at h1 h2
    rwa [← h1, ← h2]
  rcases lt_or_eq_of_le hlam with hlt | rfl
  · exact hpos hlt
  · obtain ⟨θ₁, a₁, L₁, hL₁, rfl⟩ := hΩ₁
    obtain ⟨θ₂, a₂, L₂, hL₂, rfl⟩ := hΩ₂
    rw [dirHDSchwingerSet_dirSquare m hm 0 le_rfl θ₁ a₁ L₁ hL₁,
      dirHDSchwingerSet_dirSquare m hm 0 le_rfl θ₂ a₂ L₂ hL₂]
    refine le_of_tendsto_of_tendsto (tendsto_dirHDSchwinger_lam_zero hm a₁ hL₁ n f)
      (tendsto_dirHDSchwinger_lam_zero hm a₂ hL₂ n f) (Eventually.of_forall fun k => ?_)
    have h := hpos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
    rwa [dirHDSchwingerSet_dirSquare m hm _ _ θ₁ a₁ L₁ hL₁,
      dirHDSchwingerSet_dirSquare m hm _ _ θ₂ a₂ L₂ hL₂] at h

end

end SymmetryPhysics.QFT2D.Phi42D
