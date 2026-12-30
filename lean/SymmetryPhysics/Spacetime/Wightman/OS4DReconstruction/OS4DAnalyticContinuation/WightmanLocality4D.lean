/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.SpacelikeApprox4D

/-!
# Minkowski Spacelike Commutativity (`osWightmanDist_spacelike_comm`)

Derives distributional Minkowski locality (adjacent-pair spacelike commutativity) for
`osWightmanDist E` from extended-tube swap symmetry `osWightmanExt4D_adjSwap_eq` and the
Schwartz-topology spacelike cutoff approximation `tendsto_spacelikeCutoff_smul`:

1. `tubeLaplaceEtaVal_etaZeroAt_eq_integral`: for any compactly-supported `φ` with
   `tsupport φ ⊆ {ξ | minkowskiQuad (ξ k) < 0}` and any `ε > 0`, identifies
   `tubeLaplaceEtaVal (osWightmanDiff4D E (n + 1)) (etaZeroAt k ε) _ φ` with the
   extended-tube integral `∫ ξ, φ ξ * osWightmanExt4D E (n + 1) (ofRealConfig ξ + I • ofRealConfig (etaZeroAt k ε))`.
2. `osWightmanDiff4D_adjSwap_eq_of_compactSupport`: uses `osWightmanExt4D_adjSwap_eq`,
   `adjSwapDiff_etaZeroAt`, and `measurePreserving_adjSwapDiff` at every `ε > 0`, then takes
   `ε → 0⁺` via `tendsto_tubeLaplaceEtaVal` and `tubeLaplaceEtaVal_zero`.
3. `osWightmanDiff4D_adjSwap_eq_of_support`: extends from compactly-supported strictly spacelike
   test functions to all `G : SchwartzConfig (n + 1)` vanishing on `{ξ | 0 ≤ minkowskiQuad (ξ k)}`
   by two-stage approximation (`tendsto_cutBall4D_smul` followed by `tendsto_spacelikeCutoff_smul`).
4. `osWightmanDist_spacelike_comm`: proves adjacent-pair spacelike commutativity of
   `osWightmanDist E (n + 2)` on all `SpacelikeSeparated (f k.castSucc) (f k.succ)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped Matrix BigOperators Classical

noncomputable section

/-! ### Imaginary-Shift Helpers for `etaZeroAt` and `etaAtDelta` -/

private lemma etaZeroAt_mem_closedForwardCone {n : ℕ} (k : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε)
    (j : Fin (n + 1)) : etaZeroAt k ε j ∈ Spacetime.WightmanTube.ClosedForwardCone := by
  unfold etaZeroAt
  split_ifs
  · exact ⟨le_rfl, by simp [minkowskiQuad]⟩
  · exact timeVec_mem_closedForwardCone hε

/-- Regularized imaginary shift with `δ` at index `k` and `ε` at all `j ≠ k`. -/
private def etaAtDelta {n : ℕ} (k : Fin (n + 1)) (ε δ : ℝ) : Fin (n + 1) → Momentum :=
  fun j => if j = k then ![δ, 0, 0, 0] else ![ε, 0, 0, 0]

private lemma etaAtDelta_mem_forwardCone {n : ℕ} (k : Fin (n + 1)) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (j : Fin (n + 1)) :
    etaAtDelta k ε δ j ∈ Spacetime.WightmanTube.ForwardCone := by
  unfold etaAtDelta
  split_ifs
  · exact timeVec_mem_forwardCone hδ
  · exact timeVec_mem_forwardCone hε

private lemma etaAtDelta_zero {n : ℕ} (k : Fin (n + 1)) (ε : ℝ) :
    etaAtDelta k ε 0 = etaZeroAt k ε := by
  ext j μ; unfold etaAtDelta etaZeroAt
  split_ifs
  · fin_cases μ <;> simp
  · rfl

private lemma tendsto_etaAtDelta_zero {n : ℕ} (k : Fin (n + 1)) (ε : ℝ) :
    Tendsto (fun δ : ℝ => etaAtDelta k ε δ) (𝓝[>] (0 : ℝ)) (𝓝 (etaZeroAt k ε)) := by
  have hcont : Continuous (fun δ : ℝ => etaAtDelta k ε δ) := by
    refine continuous_pi fun j => continuous_pi fun μ => ?_
    unfold etaAtDelta; split_ifs
    · fin_cases μ <;> fun_prop
    · exact continuous_const
  simpa [etaAtDelta_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_etaZeroAt_zero {n : ℕ} (k : Fin (n + 1)) :
    Tendsto (fun ε : ℝ => etaZeroAt k ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : Fin (n + 1) → Momentum)) := by
  have hcont : Continuous (fun ε : ℝ => etaZeroAt k ε) := by
    refine continuous_pi fun j => continuous_pi fun μ => ?_
    unfold etaZeroAt; split_ifs
    · exact continuous_const
    · fin_cases μ <;> fun_prop
  have h0 : etaZeroAt k 0 = 0 := by
    ext j μ; unfold etaZeroAt; split_ifs
    · simp
    · fin_cases μ <;> simp
  simpa [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

private lemma adjSwapDiff_etaZeroAt {n : ℕ} (k : Fin (n + 1)) (ε : ℝ) :
    adjSwapDiff k (etaZeroAt k ε) = etaZeroAt k ε := by
  have hk : etaZeroAt k ε k = 0 := if_pos rfl
  ext j μ; unfold adjSwapDiff
  by_cases h1 : j = k
  · subst h1; simp [hk]
  · by_cases h2 : j.1 + 1 = k.1 ∨ j.1 = k.1 + 1 <;> simp [h1, h2, hk]

private lemma adjSwapDiffC_ofReal_etaZeroAt {n : ℕ} (k : Fin (n + 1))
    (ξ : Fin (n + 1) → Momentum) (ε : ℝ) :
    adjSwapDiffC k (ofRealConfig ξ + I • ofRealConfig (etaZeroAt k ε)) =
      ofRealConfig (adjSwapDiff k ξ) + I • ofRealConfig (etaZeroAt k ε) := by
  change adjSwapDiffCLM k (ofRealConfig ξ + I • ofRealConfig (etaZeroAt k ε)) = _
  rw [map_add, map_smul]
  change adjSwapDiffC k (ofRealConfig ξ) + I • adjSwapDiffC k (ofRealConfig (etaZeroAt k ε)) = _
  rw [adjSwapDiffC_ofRealConfig, adjSwapDiffC_ofRealConfig, adjSwapDiff_etaZeroAt]

/-! ### Compact-Support Boundary Integral Representation at `etaZeroAt k ε` -/

private lemma tubeLaplaceEtaVal_etaZeroAt_eq_integral (E : OS1975SchwingerSystem4D) {n : ℕ}
    (k : Fin (n + 1)) {ε : ℝ} (hε : 0 < ε) {φ : SchwartzConfig (n + 1)}
    (hφ_comp : HasCompactSupport (φ : (Fin (n + 1) → Momentum) → ℂ))
    (hφ_sub : tsupport (φ : (Fin (n + 1) → Momentum) → ℂ) ⊆
      {ξ : Fin (n + 1) → Momentum | minkowskiQuad (ξ k) < 0}) :
    tubeLaplaceEtaVal (osWightmanDiff4D E (n + 1)) (etaZeroAt k ε)
        (etaZeroAt_mem_closedForwardCone k hε.le) φ =
      ∫ ξ : Fin (n + 1) → Momentum,
        φ ξ * osWightmanExt4D E (n + 1) (ofRealConfig ξ + I • ofRealConfig (etaZeroAt k ε)) := by
  let K : Set (Fin (n + 1) → Momentum) := tsupport (φ : (Fin (n + 1) → Momentum) → ℂ)
  have hK_comp : IsCompact K := hφ_comp
  let γ : (Fin (n + 1) → Momentum) × ℝ → (Fin (n + 1) → (Fin 4 → ℂ)) :=
    fun p => ofRealConfig p.1 + I • ofRealConfig (etaAtDelta k ε p.2)
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun j => continuous_pi fun μ => ?_
    change Continuous fun p : (Fin (n + 1) → Momentum) × ℝ =>
      (p.1 j μ : ℂ) + I * (etaAtDelta k ε p.2 j μ : ℂ)
    have hη_cont : Continuous fun p : (Fin (n + 1) → Momentum) × ℝ => etaAtDelta k ε p.2 j μ := by
      unfold etaAtDelta; split_ifs
      · fin_cases μ <;> simp [continuous_snd, continuous_const]
      · exact continuous_const
    exact (Complex.continuous_ofReal.comp ((continuous_apply μ).comp ((continuous_apply j).comp continuous_fst))).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hη_cont))
  have hcont_ext : ContinuousOn (osWightmanExt4D E (n + 1)) (Spacetime.WightmanTube.ExtendedTube (n + 1)) :=
    (osWightmanExt4D_differentiableOn E (n + 1)).continuousOn
  let U_open : Set ((Fin (n + 1) → Momentum) × ℝ) := γ ⁻¹' Spacetime.WightmanTube.ExtendedTube (n + 1)
  have hU_open : IsOpen U_open := (isOpen_extendedTube (n + 1)).preimage hγ_cont
  have hK0_sub : K ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ U_open := by
    rintro ⟨ξ, δ⟩ ⟨hξ, hδ⟩
    rw [Set.mem_singleton_iff] at hδ; subst hδ
    change ofRealConfig ξ + I • ofRealConfig (etaAtDelta k ε 0) ∈ Spacetime.WightmanTube.ExtendedTube (n + 1)
    rw [etaAtDelta_zero]
    exact (osWightmanExt4D_adjSwap_eq E k (hφ_sub hξ) hε).1
  obtain ⟨V, W, _, hW_open, hKV, h0W, hVW_sub⟩ :=
    generalized_tube_lemma hK_comp isCompact_singleton hU_open hK0_sub
  obtain ⟨δ₀, hδ₀_pos, hball_W⟩ := Metric.isOpen_iff.mp hW_open 0 (h0W rfl)
  let r : ℝ := δ₀ / 2
  have hr_pos : 0 < r := half_pos hδ₀_pos
  have hKI_sub : K ×ˢ Set.Icc (0 : ℝ) r ⊆ U_open := fun p ⟨hpK, hpI⟩ =>
    hVW_sub ⟨hKV hpK, hball_W (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hpI.1]
      exact hpI.2.trans_lt (half_lt_self hδ₀_pos))⟩
  have hcont_on : ContinuousOn (fun p : (Fin (n + 1) → Momentum) × ℝ => φ p.1 * osWightmanExt4D E (n + 1) (γ p))
      (K ×ˢ Set.Icc (0 : ℝ) r) :=
    (φ.continuous.comp continuous_fst).continuousOn.mul
      (hcont_ext.comp hγ_cont.continuousOn hKI_sub)
  obtain ⟨M, hM⟩ := (hK_comp.prod isCompact_Icc).exists_bound_of_continuousOn hcont_on
  let M' : ℝ := max M 0
  have hbound_int : Integrable (K.indicator fun _ : Fin (n + 1) → Momentum => M') volume :=
    (integrableOn_const (hs := hK_comp.measure_lt_top.ne)).integrable_indicator hK_comp.measurableSet
  have hft_mem (ξ : Fin (n + 1) → Momentum) {δ : ℝ} (hδ : 0 < δ) :
      γ (ξ, δ) ∈ Spacetime.WightmanTube.ForwardTube (n + 1) := fun j => by
    have him : imVec (γ (ξ, δ) j) = etaAtDelta k ε δ j := by
      ext μ; simp [γ, imVec, ofRealConfig, ofRealVec]
    rw [him]; exact etaAtDelta_mem_forwardCone k hε hδ j
  have hdom : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∀ ξ : Fin (n + 1) → Momentum,
      ‖φ ξ * osWightmanExt4D E (n + 1) (γ (ξ, δ))‖ ≤ K.indicator (fun _ => M') ξ := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hr_pos) fun δ hδ ξ => ?_
    by_cases hξK : ξ ∈ K
    · rw [Set.indicator_of_mem hξK]
      exact (hM (ξ, δ) ⟨hξK, hδ.1.le, hδ.2.le⟩).trans (le_max_left M 0)
    · rw [Set.indicator_of_notMem hξK]
      have hφ0 : φ ξ = 0 := by by_contra hne; exact hξK (subset_closure hne)
      rw [hφ0, zero_mul, norm_zero]
  have hmeas : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ξ : Fin (n + 1) → Momentum => φ ξ * osWightmanExt4D E (n + 1) (γ (ξ, δ))) volume := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) => ?_
    have hcont_δ : Continuous fun ξ : Fin (n + 1) → Momentum => φ ξ * osWightmanExt4D E (n + 1) (γ (ξ, δ)) :=
      φ.continuous.mul (hcont_ext.comp_continuous (hγ_cont.comp (continuous_id.prodMk continuous_const))
        fun ξ => Spacetime.WightmanTube.forwardTube_subset_extendedTube (n + 1) (hft_mem ξ hδ))
    exact hcont_δ.aestronglyMeasurable
  have hpt : ∀ ξ : Fin (n + 1) → Momentum,
      Tendsto (fun δ : ℝ => φ ξ * osWightmanExt4D E (n + 1) (γ (ξ, δ))) (𝓝[>] (0 : ℝ))
        (𝓝 (φ ξ * osWightmanExt4D E (n + 1) (ofRealConfig ξ + I • ofRealConfig (etaZeroAt k ε)))) := fun ξ => by
    by_cases hξK : ξ ∈ K
    · have hγ0 : γ (ξ, 0) = ofRealConfig ξ + I • ofRealConfig (etaZeroAt k ε) := by
        simp [γ, etaAtDelta_zero]
      have hmem0 : γ (ξ, 0) ∈ Spacetime.WightmanTube.ExtendedTube (n + 1) := by
        rw [hγ0]; exact (osWightmanExt4D_adjSwap_eq E k (hφ_sub hξK) hε).1
      have hc : ContinuousAt (fun δ : ℝ => φ ξ * osWightmanExt4D E (n + 1) (γ (ξ, δ))) 0 :=
        continuousAt_const.mul ((hcont_ext.continuousAt ((isOpen_extendedTube (n + 1)).mem_nhds hmem0)).comp
          (g := osWightmanExt4D E (n + 1)) (f := fun δ : ℝ => γ (ξ, δ))
          ((hγ_cont.comp (continuous_const.prodMk continuous_id)).continuousAt (x := 0)))
      simpa [hγ0] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · have hφ0 : φ ξ = 0 := by by_contra hne; exact hξK (subset_closure hne)
      simp [hφ0]
  have hlim_rhs := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun ξ => K.indicator (fun _ => M') ξ) hmeas (hdom.mono fun δ hδ => ae_of_all _ hδ) hbound_int (ae_of_all _ hpt)
  have hlim_lhs : Tendsto (fun δ : ℝ => ∫ ξ : Fin (n + 1) → Momentum,
      φ ξ * osWightmanExt4D E (n + 1) (γ (ξ, δ))) (𝓝[>] (0 : ℝ))
      (𝓝 (tubeLaplaceEtaVal (osWightmanDiff4D E (n + 1)) (etaZeroAt k ε)
        (etaZeroAt_mem_closedForwardCone k hε.le) φ)) := by
    refine (tendsto_tubeLaplace_schwartz_eta (osWightmanDiff4D E (n + 1)) φ
      (etaZeroAt_mem_closedForwardCone k hε.le)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) => etaAtDelta_mem_forwardCone k hε hδ)
      (tendsto_etaAtDelta_zero k ε)).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) => ?_)
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    congr 1
    exact (osWightmanExt4D_eq_tubeLaplace E (n + 1) (hft_mem ξ hδ)).symm
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-! ### Adjacent-Swap Invariance of `osWightmanDiff4D` on Spacelike Supports -/

private lemma osWightmanDiff4D_adjSwap_eq_of_compactSupport (E : OS1975SchwingerSystem4D) {n : ℕ}
    (k : Fin (n + 1)) {φ : SchwartzConfig (n + 1)}
    (hφ_comp : HasCompactSupport (φ : (Fin (n + 1) → Momentum) → ℂ))
    (hφ_sub : tsupport (φ : (Fin (n + 1) → Momentum) → ℂ) ⊆
      {ξ : Fin (n + 1) → Momentum | minkowskiQuad (ξ k) < 0}) :
    osWightmanDiff4D E (n + 1) (adjSwapDiffSchwartz k φ) = osWightmanDiff4D E (n + 1) φ := by
  have htsupp_swap : tsupport ((adjSwapDiffSchwartz k φ : SchwartzConfig (n + 1)) :
      (Fin (n + 1) → Momentum) → ℂ) =
      (adjSwapDiffCLE k) ⁻¹' tsupport (φ : (Fin (n + 1) → Momentum) → ℂ) := by
    have hsupp_eq : Function.support ((adjSwapDiffSchwartz k φ : SchwartzConfig (n + 1)) :
        (Fin (n + 1) → Momentum) → ℂ) =
        (adjSwapDiffCLE k) ⁻¹' Function.support (φ : (Fin (n + 1) → Momentum) → ℂ) := by
      ext ξ; simp [Function.mem_support, adjSwapDiffSchwartz_apply, adjSwapDiffCLE]
    change closure (Function.support _) = _
    rw [hsupp_eq]
    exact ((adjSwapDiffCLE k).toHomeomorph.preimage_closure (Function.support (φ : (Fin (n + 1) → Momentum) → ℂ))).symm
  have hswap_comp : HasCompactSupport ((adjSwapDiffSchwartz k φ : SchwartzConfig (n + 1)) :
      (Fin (n + 1) → Momentum) → ℂ) := by
    change IsCompact (tsupport _)
    rw [htsupp_swap]
    exact (adjSwapDiffCLE k).toHomeomorph.isCompact_preimage.mpr hφ_comp
  have hswap_sub : tsupport ((adjSwapDiffSchwartz k φ : SchwartzConfig (n + 1)) :
      (Fin (n + 1) → Momentum) → ℂ) ⊆
      {ξ : Fin (n + 1) → Momentum | minkowskiQuad (ξ k) < 0} := by
    intro ξ hξ
    rw [htsupp_swap] at hξ
    have hlt := hφ_sub hξ
    change minkowskiQuad (adjSwapDiff k ξ k) < 0 at hlt
    have hk : adjSwapDiff k ξ k = -ξ k := by unfold adjSwapDiff; rw [if_pos rfl]
    rw [hk] at hlt
    have hneg : minkowskiQuad (-ξ k) = minkowskiQuad (ξ k) := by
      simp [minkowskiQuad]
    rwa [hneg] at hlt
  have heq_eps (ε : ℝ) (hε : 0 < ε) :
      tubeLaplaceEtaVal (osWightmanDiff4D E (n + 1)) (etaZeroAt k ε)
          (etaZeroAt_mem_closedForwardCone k hε.le) (adjSwapDiffSchwartz k φ) =
        tubeLaplaceEtaVal (osWightmanDiff4D E (n + 1)) (etaZeroAt k ε)
          (etaZeroAt_mem_closedForwardCone k hε.le) φ := by
    rw [tubeLaplaceEtaVal_etaZeroAt_eq_integral E k hε hswap_comp hswap_sub,
      tubeLaplaceEtaVal_etaZeroAt_eq_integral E k hε hφ_comp hφ_sub]
    have hmp := (measurePreserving_adjSwapDiff k).integral_comp
      (adjSwapDiffCLE k).toHomeomorph.measurableEmbedding
      (fun ξ => adjSwapDiffSchwartz k φ ξ *
        osWightmanExt4D E (n + 1) (ofRealConfig ξ + I • ofRealConfig (etaZeroAt k ε)))
    rw [← hmp]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    change φ (adjSwapDiff k (adjSwapDiff k ξ)) *
        osWightmanExt4D E (n + 1) (ofRealConfig (adjSwapDiff k ξ) + I • ofRealConfig (etaZeroAt k ε)) = _
    rw [adjSwapDiff_invol, ← adjSwapDiffC_ofReal_etaZeroAt]
    by_cases hφ0 : φ ξ = 0
    · simp [hφ0]
    · have hξ_lt : minkowskiQuad (ξ k) < 0 := hφ_sub (subset_closure hφ0)
      dsimp only
      rw [← (osWightmanExt4D_adjSwap_eq E k hξ_lt hε).2.2]
  have hzero_mem : ∀ j : Fin (n + 1), (0 : Fin (n + 1) → Momentum) j ∈ Spacetime.WightmanTube.ClosedForwardCone :=
    fun _ => ⟨le_rfl, by simp [minkowskiQuad]⟩
  have hlim1 : Tendsto (fun ε : ℝ => tubeLaplaceEtaVal (osWightmanDiff4D E (n + 1)) (etaZeroAt k (max ε 0))
      (etaZeroAt_mem_closedForwardCone k (le_max_right ε 0)) (adjSwapDiffSchwartz k φ))
      (𝓝[>] (0 : ℝ)) (𝓝 (osWightmanDiff4D E (n + 1) (adjSwapDiffSchwartz k φ))) := by
    rw [← tubeLaplaceEtaVal_zero (osWightmanDiff4D_forwardConeSupport E (n + 1)) (adjSwapDiffSchwartz k φ)]
    refine tendsto_tubeLaplaceEtaVal (osWightmanDiff4D E (n + 1)) (adjSwapDiffSchwartz k φ) hzero_mem
      (fun ε => etaZeroAt_mem_closedForwardCone k (le_max_right ε 0)) ?_
    exact (tendsto_etaZeroAt_zero k).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => by dsimp only; rw [max_eq_left hε.le])
  have hlim2 : Tendsto (fun ε : ℝ => tubeLaplaceEtaVal (osWightmanDiff4D E (n + 1)) (etaZeroAt k (max ε 0))
      (etaZeroAt_mem_closedForwardCone k (le_max_right ε 0)) φ)
      (𝓝[>] (0 : ℝ)) (𝓝 (osWightmanDiff4D E (n + 1) φ)) := by
    rw [← tubeLaplaceEtaVal_zero (osWightmanDiff4D_forwardConeSupport E (n + 1)) φ]
    refine tendsto_tubeLaplaceEtaVal (osWightmanDiff4D E (n + 1)) φ hzero_mem
      (fun ε => etaZeroAt_mem_closedForwardCone k (le_max_right ε 0)) ?_
    exact (tendsto_etaZeroAt_zero k).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => by dsimp only; rw [max_eq_left hε.le])
  have hlim1' : Tendsto (fun ε : ℝ => tubeLaplaceEtaVal (osWightmanDiff4D E (n + 1)) (etaZeroAt k (max ε 0))
      (etaZeroAt_mem_closedForwardCone k (le_max_right ε 0)) φ)
      (𝓝[>] (0 : ℝ)) (𝓝 (osWightmanDiff4D E (n + 1) (adjSwapDiffSchwartz k φ))) :=
    hlim1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => by
      simp only [max_eq_left hε.le]; exact heq_eps ε hε)
  exact tendsto_nhds_unique hlim1' hlim2

/-- Adjacent-swap invariance of `osWightmanDiff4D E (n + 1)` on any Schwartz function vanishing
on `{ξ | 0 ≤ minkowskiQuad (ξ k)}`. -/
theorem osWightmanDiff4D_adjSwap_eq_of_support (E : OS1975SchwingerSystem4D) {n : ℕ}
    (k : Fin (n + 1)) (G : SchwartzConfig (n + 1))
    (hsupp : ∀ ξ : Fin (n + 1) → Momentum, G ξ ≠ 0 → minkowskiQuad (ξ k) < 0) :
    osWightmanDiff4D E (n + 1) (adjSwapDiffSchwartz k G) = osWightmanDiff4D E (n + 1) G := by
  have hR1 (R₁ : ℕ) :
      osWightmanDiff4D E (n + 1) (adjSwapDiffSchwartz k (SchwartzMap.smulLeftCLM ℂ (spacelikeCutoff k R₁) G)) =
        osWightmanDiff4D E (n + 1) (SchwartzMap.smulLeftCLM ℂ (spacelikeCutoff k R₁) G) := by
    let G₁ : SchwartzConfig (n + 1) := SchwartzMap.smulLeftCLM ℂ (spacelikeCutoff k R₁) G
    have hR2 (R₂ : ℕ) :
        osWightmanDiff4D E (n + 1) (adjSwapDiffSchwartz k (SchwartzMap.smulLeftCLM ℂ (cutBall4D (n + 1) R₂) G₁)) =
          osWightmanDiff4D E (n + 1) (SchwartzMap.smulLeftCLM ℂ (cutBall4D (n + 1) R₂) G₁) := by
      let φ : SchwartzConfig (n + 1) := SchwartzMap.smulLeftCLM ℂ (cutBall4D (n + 1) R₂) G₁
      have hφ_comp : HasCompactSupport (φ : (Fin (n + 1) → Momentum) → ℂ) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : Fin (n + 1) → Momentum) (Real.sqrt (2 * (4 : ℝ) ^ R₂))) ?_
        intro ξ hξ
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt; push Not at hgt
        have hnsq : 2 * (4 : ℝ) ^ R₂ ≤ normSqConfig4D (n + 1) ξ := by
          have hsq : 2 * (4 : ℝ) ^ R₂ < ‖ξ‖ ^ 2 := by
            have h1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (4 : ℝ) ^ R₂)
            nlinarith [Real.sqrt_nonneg (2 * (4 : ℝ) ^ R₂), norm_nonneg ξ]
          exact hsq.le.trans (norm_sq_le_normSqConfig4D (n + 1) ξ)
        have h0 : φ ξ = 0 := by
          change SchwartzMap.smulLeftCLM ℂ (cutBall4D (n + 1) R₂) G₁ ξ = 0
          rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutBall4D (n + 1) R₂),
            cutBall4D_eq_zero hnsq, zero_smul]
        exact hξ h0
      have hφ_sub : tsupport (φ : (Fin (n + 1) → Momentum) → ℂ) ⊆
          {ξ : Fin (n + 1) → Momentum | minkowskiQuad (ξ k) < 0} := by
        let C : Set (Fin (n + 1) → Momentum) :=
          {ξ | 1 / (2 * ((R₁ : ℝ) + 1)) ≤ negMinkQuadAt k ξ}
        have hC_closed : IsClosed C :=
          isClosed_le continuous_const (by
            show Continuous fun ξ : Fin (n + 1) → Momentum => -minkowskiQuad (ξ k)
            unfold minkowskiQuad; fun_prop)
        have hsupp_C : Function.support (φ : (Fin (n + 1) → Momentum) → ℂ) ⊆ C := fun ξ hξ => by
          change 1 / (2 * ((R₁ : ℝ) + 1)) ≤ negMinkQuadAt k ξ
          by_contra hlt; push Not at hlt
          have h0 : φ ξ = 0 := by
            change SchwartzMap.smulLeftCLM ℂ (cutBall4D (n + 1) R₂) G₁ ξ = 0
            rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutBall4D (n + 1) R₂)]
            have hG10 : G₁ ξ = 0 := by
              change SchwartzMap.smulLeftCLM ℂ (spacelikeCutoff k R₁) G ξ = 0
              rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_spacelikeCutoff k R₁),
                spacelikeCutoff_eq_zero k R₁ hlt.le, zero_smul]
            rw [hG10, smul_zero]
          exact hξ h0
        refine (closure_minimal hsupp_C hC_closed).trans fun ξ (hξ : 1 / (2 * ((R₁ : ℝ) + 1)) ≤ negMinkQuadAt k ξ) => ?_
        change minkowskiQuad (ξ k) < 0
        have hpos : (0 : ℝ) < 1 / (2 * ((R₁ : ℝ) + 1)) := by positivity
        unfold negMinkQuadAt at hξ; linarith
      exact osWightmanDiff4D_adjSwap_eq_of_compactSupport E k hφ_comp hφ_sub
    have hlim_L := (((osWightmanDiff4D E (n + 1)).comp (adjSwapDiffSchwartz k).toContinuousLinearMap).continuous.tendsto G₁).comp
      (tendsto_cutBall4D_smul (n + 1) G₁)
    have hlim_R := ((osWightmanDiff4D E (n + 1)).continuous.tendsto G₁).comp
      (tendsto_cutBall4D_smul (n + 1) G₁)
    exact tendsto_nhds_unique (hlim_L.congr fun R₂ => hR2 R₂) hlim_R
  have hlim_L := (((osWightmanDiff4D E (n + 1)).comp (adjSwapDiffSchwartz k).toContinuousLinearMap).continuous.tendsto G).comp
    (tendsto_spacelikeCutoff_smul k G hsupp)
  have hlim_R := ((osWightmanDiff4D E (n + 1)).continuous.tendsto G).comp
    (tendsto_spacelikeCutoff_smul k G hsupp)
  exact tendsto_nhds_unique (hlim_L.congr fun R₁ => hR1 R₁) hlim_R

/-! ### Minkowski Spacelike Commutativity (`osWightmanDist_spacelike_comm`) -/

/-- **Distributional Minkowski Spacelike Commutativity (`osWightmanDist_spacelike_comm`):**
For any `E : OS1975SchwingerSystem4D`, `k : Fin (n + 1)`, and `f : Fin (n + 2) → TestFn4D` with
`SpacelikeSeparated (f k.castSucc) (f k.succ)`, swapping the adjacent arguments `k.castSucc` and
`k.succ` leaves `osWightmanDist E (n + 2) (prodSchwartz f)` invariant. -/
theorem osWightmanDist_spacelike_comm (E : OS1975SchwingerSystem4D) {n : ℕ} (k : Fin (n + 1))
    (f : Fin (n + 2) → TestFn4D) (hsep : SpacelikeSeparated (f k.castSucc) (f k.succ)) :
    osWightmanDist E (n + 2) (prodSchwartz (f ∘ Equiv.swap k.castSucc k.succ)) =
      osWightmanDist E (n + 2) (prodSchwartz f) := by
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap k.castSucc k.succ
  have hprod : prodSchwartz (f ∘ σ) = permConfigSchwartz (n + 2) σ (prodSchwartz f) := by
    ext x
    change ∏ i : Fin (n + 2), f (σ i) (x i) = ∏ i : Fin (n + 2), f i (x (σ i))
    exact (Finset.prod_congr rfl fun i _ => by simp [σ]).trans
      (Equiv.prod_comp σ fun i => f i (x (σ i)))
  have hsupp : ∀ ξ : Fin (n + 1) → Momentum,
      diffMarginal (n + 1) (prodSchwartz f) ξ ≠ 0 → minkowskiQuad (ξ k) < 0 := by
    intro ξ hne
    by_contra hge; push Not at hge
    apply hne
    rw [diffMarginal_apply_integral]
    have hzero : ∀ u : Momentum, prodSchwartz f ((diffCoordEquiv (n + 1)).symm (u, ξ)) = 0 := fun u => by
      let x : Fin (n + 2) → Momentum := (diffCoordEquiv (n + 1)).symm (u, ξ)
      have hdiff : x k.succ - x k.castSucc = ξ k := by
        have h := congrFun (congrArg Prod.snd ((diffCoordEquiv (n + 1)).apply_symm_apply (u, ξ))) k
        simpa [diffCoordEquiv, x] using h
      have hnot_sp : x k.castSucc - x k.succ ∉ SpacelikeSet := by
        intro hsp
        change minkNormSq (x k.castSucc - x k.succ) < 0 at hsp
        have hneg : x k.castSucc - x k.succ = -ξ k := by rw [← hdiff]; abel
        rw [hneg, minkNormSq_eq] at hsp
        unfold minkowskiQuad at hge
        simp only [Pi.neg_apply, neg_sq] at hsp
        linarith
      change ∏ i : Fin (n + 2), f i (x i) = 0
      by_cases h1 : f k.castSucc (x k.castSucc) = 0
      · exact Finset.prod_eq_zero (Finset.mem_univ k.castSucc) h1
      · by_cases h2 : f k.succ (x k.succ) = 0
        · exact Finset.prod_eq_zero (Finset.mem_univ k.succ) h2
        · exact absurd (hsep (x k.castSucc) (x k.succ) h1 h2) hnot_sp
    simp [hzero]
  rw [hprod]
  change osWightmanDiff4D E (n + 1) (diffMarginal (n + 1) (permConfigSchwartz (n + 2) σ (prodSchwartz f))) =
    osWightmanDiff4D E (n + 1) (diffMarginal (n + 1) (prodSchwartz f))
  rw [diffMarginal_perm_swap]
  exact osWightmanDiff4D_adjSwap_eq_of_support E k (diffMarginal (n + 1) (prodSchwartz f)) hsupp

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
