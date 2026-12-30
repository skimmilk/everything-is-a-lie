/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.GevreyTimeFourier4D

/-!
# Euclidean Wick-Rotated Forward-Tube Spatial Slice Matching

Connects Lebesgue spatial integration of `tubeLaplace m (osWightmanDiff4D E m)` along the
Euclidean Wick-rotated slice `euclidWickOfDiff m (joinTimeSpace4D m τ y)` (`τ ∈ (0, ∞)^m`) directly
to `osMomDist4D E m (euclidWaveSchwartz m (fun j => (τ j : ℂ)) _ g)` by applying
`temperedLaplace_schwartz_pairing` to `timeMollify4D 0 r g` and passing to `r → 0⁺`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical

noncomputable section

/-! ### Spatial Slice Matching against `tubeLaplace m (osWightmanDiff4D E m)` -/

/-- **Spatial Slice Matching:** For every `τ ∈ (0, ∞)^m` and every spatial Schwartz function `g`,
Lebesgue integration of `tubeLaplace m (osWightmanDiff4D E m)` along the Euclidean Wick-rotated
slice `euclidWickOfDiff m (joinTimeSpace4D m τ y)` equals
`osMomDist4D E m (euclidWaveSchwartz m (fun j => (τ j : ℂ)) _ g)`. -/
theorem integral_mul_tubeLaplace_euclidWick_slice (E : OS1975SchwingerSystem4D) (m : ℕ)
    (τ : Fin m → ℝ) (hτ : ∀ j : Fin m, 0 < τ j) (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ) :
    ∫ y : Fin m → Fin 3 → ℝ,
        g y * tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m (joinTimeSpace4D m τ y)) =
      osMomDist4D E m (euclidWaveSchwartz m (fun j => (τ j : ℂ)) (fun j => by simpa using hτ j) g) := by
  let η : Fin m → Momentum := joinTimeSpace4D m τ 0
  have hη_eq (j : Fin m) : η j = ![τ j, 0, 0, 0] := by
    ext μ; refine Fin.cases ?_ (fun a => ?_) μ
    · simp [η, joinTimeSpace4D_apply_zero]
    · fin_cases a
      · simpa [η] using joinTimeSpace4D_apply_succ τ 0 j 0
      · simpa [η] using joinTimeSpace4D_apply_succ τ 0 j 1
      · simpa [η] using joinTimeSpace4D_apply_succ τ 0 j 2
  have hη : ∀ j : Fin m, η j ∈ Spacetime.WightmanTube.ForwardCone := fun j => by
    rw [hη_eq j]; exact ⟨by simp [hτ j], by simp [minkowskiQuad]; exact sq_pos_of_pos (hτ j)⟩
  have hz_η : (((1 : ℝ) : ℂ) * I) • ofRealConfig η ∈ Spacetime.WightmanTube.ForwardTube m := by
    have h := ofReal_add_imag_mem_forwardTube (0 : Fin m → Momentum) hη zero_lt_one
    have h0 : ofRealConfig (0 : Fin m → Momentum) = 0 := by ext k μ; simp [ofRealConfig, ofRealVec]
    simpa [h0] using h
  let A : SchwartzConfig m := laplaceSchwartz m ((((1 : ℝ) : ℂ) * I) • ofRealConfig η) hz_η
  let projSp : (Fin m → Momentum) →L[ℝ] (Fin m → Fin 3 → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → Fin 3 → ℝ)).comp (splitTimeSpace4D m).toContinuousLinearMap
  have hsp_tg : Function.HasTemperateGrowth (fun p : Fin m → Momentum => spatialFT4DCLE m g (projSp p)) :=
    (spatialFT4DCLE m g).hasTemperateGrowth.comp projSp.hasTemperateGrowth
  let ψ₀ : SchwartzConfig m := SchwartzMap.smulLeftCLM ℂ (fun p => spatialFT4DCLE m g (projSp p)) A
  have hτ_pt : (fun j : Fin m => (τ j : ℂ)) ∈ RightPolytube (Fin m) := fun j => by simpa using hτ j
  -- Step 1: `osMomDist4D E m ψ₀ = osMomDist4D E m (euclidWaveSchwartz m (fun j => (τ j : ℂ)) _ g)`.
  have hψ₀_eq : osMomDist4D E m ψ₀ =
      osMomDist4D E m (euclidWaveSchwartz m (fun j => (τ j : ℂ)) hτ_pt g) := by
    rw [← sub_eq_zero, ← map_sub]
    have hsupp := osWightmanDiff4D_forwardConeSupport E m
      (ψ₀ - euclidWaveSchwartz m (fun j => (τ j : ℂ)) hτ_pt g)
    have hdisj : Disjoint (tsupport (⇑(ψ₀ - euclidWaveSchwartz m (fun j => (τ j : ℂ))
        hτ_pt g) : (Fin m → Momentum) → ℂ)) (ClosedForwardConeConfig m) := by
      let U : Set (Fin m → Momentum) := coneOpenNbhd m 1 ∩ {p | ∀ j : Fin m, -1 < p j 0}
      have hU_open : IsOpen U := (isOpen_coneOpenNbhd m 1).inter (by
        have h : {p : Fin m → Momentum | ∀ j : Fin m, -1 < p j 0} =
            ⋂ j : Fin m, {p : Fin m → Momentum | -1 < p j 0} := by ext p; simp
        rw [h]; exact isOpen_iInter_of_finite fun j =>
          isOpen_lt continuous_const ((continuous_apply 0).comp (continuous_apply j)))
      have hU_zero : ∀ p ∈ U,
          (ψ₀ - euclidWaveSchwartz m (fun j => (τ j : ℂ)) hτ_pt g) p = 0 := fun p ⟨hpC, hpT⟩ => by
        rw [_root_.sub_apply, SchwartzMap.smulLeftCLM_apply_apply hsp_tg, smul_eq_mul,
          euclidWaveSchwartz_apply, halfSpaceCutoff_eq_one fun j => (hpT j).le, one_mul]
        dsimp only [A]; rw [laplaceSchwartz_apply]
        unfold coneCutoff; rw [coneCutoffScale_eq_one_of_mem_nbhd hpC, one_mul]
        have hph : phaseCLM ((((1 : ℝ) : ℂ) * I) • ofRealConfig η) p = -∑ j : Fin m, (τ j : ℂ) * (p j 0 : ℂ) := by
          rw [phaseCLM_apply]
          have hterm (j : Fin m) : minkowskiBilinC (ofRealVec (p j)) (((((1 : ℝ) : ℂ) * I) • ofRealConfig η) j) =
              I * ((p j 0 : ℂ) * (τ j : ℂ)) := by
            simp [minkowskiBilinC, ofRealVec, ofRealConfig, hη_eq j]; ring
          simp_rw [hterm, ← Finset.mul_sum]
          have hcomm : (∑ j : Fin m, (p j 0 : ℂ) * (τ j : ℂ)) = ∑ j : Fin m, (τ j : ℂ) * (p j 0 : ℂ) :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
          rw [hcomm]
          linear_combination (∑ j : Fin m, (τ j : ℂ) * (p j 0 : ℂ)) * Complex.I_sq
        rw [hph]; change spatialFT4DCLE m g (fun j a => p j a.succ) * _ - _ = 0; ring
      refine Set.disjoint_left.mpr fun p hp hcone => ?_
      have hpU : p ∈ U := ⟨fun k => closedForwardCone_subset_coneOpenNbhd1 zero_lt_one (hcone k),
        fun k => by linarith [(hcone k).1]⟩
      have hev : (⇑(ψ₀ - euclidWaveSchwartz m (fun j => (τ j : ℂ)) hτ_pt g) :
          (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hpU) hU_zero
      exact notMem_tsupport_iff_eventuallyEq.mpr hev hp
    have h0 := hsupp hdisj
    rwa [osWightmanDiff4D_apply, ContinuousLinearEquiv.apply_symm_apply] at h0
  -- Step 2: pairing identity for `r ∈ (0, 1]` and passage to the limit `r → 0⁺`.
  have hpair (r : ℝ) (hr : 0 < r) :
      ∫ ξ : Fin m → Momentum, timeMollify4D 0 r g ξ *
        tubeLaplace m (osWightmanDiff4D E m) (ofRealConfig ξ + (((1 : ℝ) : ℂ) * I) • ofRealConfig η) =
      osMomDist4D E m (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m (timeMollify4D 0 r g)) A) := by
    have h := temperedLaplace_schwartz_pairing (osWightmanDiff4D E m) hη zero_lt_one (timeMollify4D 0 r g)
    simpa only [tubeLaplace, osWightmanDiff4D_apply, ContinuousLinearEquiv.apply_symm_apply] using h
  -- Step 2a: RHS converges to `osMomDist4D E m ψ₀` as `r → 0⁺`.
  have hrhs_tendsto : Tendsto (fun r : ℝ =>
      osMomDist4D E m (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m (timeMollify4D 0 r g)) A))
      (𝓝[>] (0 : ℝ)) (𝓝 (osMomDist4D E m ψ₀)) := by
    refine ((osMomDist4D E m).continuous.tendsto ψ₀).comp ?_
    rw [(schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ).tendsto_nhds _ _]
    intro ⟨k, N⟩ ε hε
    let C_bnd : ℝ := ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
      (if i = 0 then (m : ℝ) * SchwartzMap.seminorm ℂ (k + 1) N ψ₀
       else (m : ℝ) ^ i * SchwartzMap.seminorm ℂ k (N - i) ψ₀)
    have hC_nn : 0 ≤ C_bnd := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (by
      split_ifs <;> exact mul_nonneg (by positivity) (apply_nonneg _ _))
    let r₀ : ℝ := min 1 (ε / (C_bnd + 1))
    have hr₀ : 0 < r₀ := lt_min zero_lt_one (div_pos hε (by linarith))
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hr₀) fun r hr => ?_
    have hr_pos : 0 < r := hr.1
    have hr1 : r ≤ 1 := hr.2.le.trans (min_le_left _ _)
    have hrε : r < ε / (C_bnd + 1) := lt_of_lt_of_le hr.2 (min_le_right _ _)
    have hpt : (⇑(SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m (timeMollify4D 0 r g)) A - ψ₀) :
        (Fin m → Momentum) → ℂ) = fun p => (gevreyFourierProd m r p - 1) * ψ₀ p := funext fun p => by
      rw [_root_.sub_apply, SchwartzMap.smulLeftCLM_apply_apply (nPointMinkFourierPosCLE m (timeMollify4D 0 r g)).hasTemperateGrowth,
        smul_eq_mul, nPointMinkFourierPos_timeMollify4D hr_pos g p]
      change _ - (SchwartzMap.smulLeftCLM ℂ (fun p => spatialFT4DCLE m g (projSp p)) A) p = _
      rw [SchwartzMap.smulLeftCLM_apply_apply hsp_tg, smul_eq_mul]
      have hproj : projSp p = (fun j a => p j a.succ) := rfl
      rw [hproj]; ring
    have hsem : SchwartzMap.seminorm ℂ k N
        (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m (timeMollify4D 0 r g)) A - ψ₀) ≤ r * C_bnd := by
      refine SchwartzMap.seminorm_le_bound ℂ k N _ (mul_nonneg hr_pos.le hC_nn) fun p => ?_
      rw [hpt]
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := N) (N := (⊤ : ℕ∞))
        ((contDiff_gevreyFourierProd m r).sub (contDiff_const (c := (1 : ℂ)))) (ψ₀.smooth ⊤) p (WithTop.coe_le_coe.mpr le_top)
      refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) k)).trans ?_
      rw [Finset.mul_sum]; dsimp only [C_bnd]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi0 : i = 0
      · subst hi0; simp only [↓reduceIte, Nat.sub_zero, norm_iteratedFDeriv_zero]
        have h0 := norm_gevreyFourierProd_sub_one_le (m := m) hr_pos p
        have hs := SchwartzMap.le_seminorm ℂ (k + 1) N ψ₀ p
        calc ‖p‖ ^ k * ((N.choose 0 : ℝ) * ‖gevreyFourierProd m r p - 1‖ * ‖iteratedFDeriv ℝ N (⇑ψ₀) p‖)
            ≤ ‖p‖ ^ k * ((N.choose 0 : ℝ) * ((m : ℝ) * r * ‖p‖) * ‖iteratedFDeriv ℝ N (⇑ψ₀) p‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)) (norm_nonneg _)) (pow_nonneg (norm_nonneg p) k)
          _ = r * ((N.choose 0 : ℝ) * (m : ℝ)) * (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ N (⇑ψ₀) p‖) := by rw [pow_succ]; ring
          _ ≤ r * ((N.choose 0 : ℝ) * (m : ℝ)) * SchwartzMap.seminorm ℂ (k + 1) N ψ₀ :=
              mul_le_mul_of_nonneg_left hs (by positivity)
          _ = _ := by ring
      · simp only [if_neg hi0]
        have hsub : iteratedFDeriv ℝ i (fun q => gevreyFourierProd m r q - 1) p =
            iteratedFDeriv ℝ i (gevreyFourierProd m r) p := by
          have h1 : iteratedFDeriv ℝ i (fun _ : Fin m → Momentum => (1 : ℂ)) p = 0 := by
            rw [iteratedFDeriv_const_of_ne hi0 (1 : ℂ), Pi.zero_apply]
          have h2 := iteratedFDeriv_sub_apply (f := gevreyFourierProd m r) (g := fun _ => (1 : ℂ))
            ((contDiff_gevreyFourierProd m r).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
            (contDiffAt_const (c := (1 : ℂ))) (x := p) (i := i)
          change iteratedFDeriv ℝ i (gevreyFourierProd m r - fun _ => (1 : ℂ)) p = _
          rw [h2, h1, sub_zero]
        have hri : r ^ i ≤ r := (pow_le_pow_of_le_one hr_pos.le hr1 (Nat.one_le_iff_ne_zero.mpr hi0)).trans_eq (pow_one r)
        have hbd : ‖iteratedFDeriv ℝ i (fun q => gevreyFourierProd m r q - 1) p‖ ≤ (m : ℝ) ^ i * r := by
          rw [hsub]
          have h1 := norm_iteratedFDeriv_gevreyFourierProd_le (m := m) hr_pos i p
          rw [mul_pow] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hri (by positivity))
        have hs := SchwartzMap.le_seminorm ℂ k (N - i) ψ₀ p
        calc ‖p‖ ^ k * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q => gevreyFourierProd m r q - 1) p‖ *
                ‖iteratedFDeriv ℝ (N - i) (⇑ψ₀) p‖)
            ≤ ‖p‖ ^ k * ((N.choose i : ℝ) * ((m : ℝ) ^ i * r) * ‖iteratedFDeriv ℝ (N - i) (⇑ψ₀) p‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg _)) (norm_nonneg _)) (pow_nonneg (norm_nonneg p) k)
          _ = r * ((N.choose i : ℝ) * (m : ℝ) ^ i) * (‖p‖ ^ k * ‖iteratedFDeriv ℝ (N - i) (⇑ψ₀) p‖) := by ring
          _ ≤ r * ((N.choose i : ℝ) * (m : ℝ) ^ i) * SchwartzMap.seminorm ℂ k (N - i) ψ₀ :=
              mul_le_mul_of_nonneg_left hs (by positivity)
          _ = _ := by ring
    calc SchwartzMap.seminorm ℂ k N _ ≤ r * C_bnd := hsem
      _ < (ε / (C_bnd + 1)) * (C_bnd + 1) := by nlinarith
      _ = ε := div_mul_cancel₀ ε (by linarith)
  -- Step 2b: LHS converges to the spatial slice integral as `r → 0⁺` via DCT!
  obtain ⟨C_tub, P_tub, Q_tub, hCtub_nn, htub_bd⟩ :=
    tubeLaplace_poly_growth (osWightmanDiff4D_forwardConeSupport E m)
  have hmargin_const (ξ : Fin m → Momentum) :
      configConeMargin (ofRealConfig ξ + (((1 : ℝ) : ℂ) * I) • ofRealConfig η) =
        configConeMargin ((((1 : ℝ) : ℂ) * I) • ofRealConfig η) := by
    unfold configConeMargin
    split_ifs with hm
    · rfl
    · refine Finset.inf'_congr (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩) rfl fun k _ => ?_
      have him : imVec ((ofRealConfig ξ + (((1 : ℝ) : ℂ) * I) • ofRealConfig η) k) =
          imVec (((((1 : ℝ) : ℂ) * I) • ofRealConfig η) k) := by
        ext μ; simp [imVec, ofRealConfig, ofRealVec]
      rw [him]
  let M_tub : ℝ := C_tub * (1 + (configConeMargin ((((1 : ℝ) : ℂ) * I) • ofRealConfig η))⁻¹) ^ Q_tub
  have hmargin_pos : 0 < configConeMargin ((((1 : ℝ) : ℂ) * I) • ofRealConfig η) :=
    configConeMargin_pos hz_η
  have hMtub_nn : 0 ≤ M_tub := by dsimp only [M_tub]; positivity
  have htub_poly (ξ : Fin m → Momentum) :
      ‖tubeLaplace m (osWightmanDiff4D E m) (ofRealConfig ξ + (((1 : ℝ) : ℂ) * I) • ofRealConfig η)‖ ≤
        M_tub * (1 + ‖ξ‖ + ‖η‖) ^ P_tub := by
    have hz := ofReal_add_imag_mem_forwardTube ξ hη zero_lt_one
    have h1 := htub_bd _ hz
    rw [hmargin_const ξ] at h1
    have hnorm : ‖ofRealConfig ξ + (((1 : ℝ) : ℂ) * I) • ofRealConfig η‖ ≤ ‖ξ‖ + ‖η‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg ξ)).mpr fun k =>
          (pi_norm_le_iff_of_nonneg (norm_nonneg ξ)).mpr fun μ => ?_
        change ‖(ξ k μ : ℂ)‖ ≤ ‖ξ‖
        rw [Complex.norm_real]; exact (norm_le_pi_norm (ξ k) μ).trans (norm_le_pi_norm ξ k)
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg η)).mpr fun k =>
          (pi_norm_le_iff_of_nonneg (norm_nonneg η)).mpr fun μ => ?_
        change ‖((1 : ℝ) : ℂ) * I * (η k μ : ℂ)‖ ≤ ‖η‖
        rw [Complex.ofReal_one, one_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        exact (norm_le_pi_norm (η k) μ).trans (norm_le_pi_norm η k)
    calc ‖tubeLaplace m (osWightmanDiff4D E m) (ofRealConfig ξ + (((1 : ℝ) : ℂ) * I) • ofRealConfig η)‖
        ≤ C_tub * (1 + ‖ofRealConfig ξ + (((1 : ℝ) : ℂ) * I) • ofRealConfig η‖) ^ P_tub *
            (1 + (configConeMargin ((((1 : ℝ) : ℂ) * I) • ofRealConfig η))⁻¹) ^ Q_tub := h1
      _ = M_tub * (1 + ‖ofRealConfig ξ + (((1 : ℝ) : ℂ) * I) • ofRealConfig η‖) ^ P_tub := by dsimp only [M_tub]; ring
      _ ≤ M_tub * (1 + ‖ξ‖ + ‖η‖) ^ P_tub :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) P_tub) hMtub_nn
  have hlhs_rew (r : ℝ) (hr : 0 < r) :
      ∫ ξ : Fin m → Momentum, timeMollify4D 0 r g ξ *
        tubeLaplace m (osWightmanDiff4D E m) (ofRealConfig ξ + (((1 : ℝ) : ℂ) * I) • ofRealConfig η) =
      ∫ q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
        (∏ j : Fin m, (gevreyScaled1D 1 (q.1 j) : ℂ)) * g q.2 *
          tubeLaplace m (osWightmanDiff4D E m)
            (ofRealConfig (joinTimeSpace4D m (r • q.1) q.2) + (((1 : ℝ) : ℂ) * I) • ofRealConfig η) := by
    let e := (splitTimeSpace4D m).toHomeomorph.toMeasurableEquiv.symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (measurePreserving_splitTimeSpace4D m).symm (splitTimeSpace4D m).toHomeomorph.toMeasurableEquiv
    rw [← hmp.integral_comp']
    let F_sub : (Fin m → ℝ) → (Fin m → Fin 3 → ℝ) → ℂ := fun t y =>
      (∏ j : Fin m, (gevreyScaled1D r (t j) : ℂ)) * g y *
        tubeLaplace m (osWightmanDiff4D E m)
          (ofRealConfig (joinTimeSpace4D m t y) + (((1 : ℝ) : ℂ) * I) • ofRealConfig η)
    have hcont_F : Continuous (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) => F_sub q.1 q.2) := by
      have hcont_t : Continuous (fun t : Fin m → ℝ => ∏ j : Fin m, (gevreyScaled1D r (t j) : ℂ)) :=
        continuous_finsetProd _ fun j _ => Complex.continuous_ofReal.comp
          (gevreyScaled1D_contDiff.continuous.comp (continuous_apply j))
      have hcont_tub : Continuous (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
          tubeLaplace m (osWightmanDiff4D E m)
            (ofRealConfig (joinTimeSpace4D m q.1 q.2) + (((1 : ℝ) : ℂ) * I) • ofRealConfig η)) := by
        have hmap : Continuous (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
            ofRealConfig (joinTimeSpace4D m q.1 q.2) + (((1 : ℝ) : ℂ) * I) • ofRealConfig η) := by
          refine continuous_pi fun k => continuous_pi fun μ => ?_
          change Continuous fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
            ((joinTimeSpace4D m q.1 q.2 k μ : ℝ) : ℂ) + _
          exact (Complex.continuous_ofReal.comp (((continuous_apply μ).comp (continuous_apply k)).comp
            (splitTimeSpace4D m).symm.continuous)).add continuous_const
        exact (differentiableOn_tubeLaplace m (osWightmanDiff4D E m)).continuousOn.comp_continuous hmap
          fun q => ofReal_add_imag_mem_forwardTube (joinTimeSpace4D m q.1 q.2) hη zero_lt_one
      exact ((hcont_t.comp continuous_fst).mul (g.continuous.comp continuous_snd)).mul hcont_tub
    have hdom_g : Integrable (fun y : Fin m → Fin 3 → ℝ => (1 + r + ‖η‖ + ‖y‖) ^ P_tub * ‖g y‖) volume := by
      have h1 : ∀ y : Fin m → Fin 3 → ℝ, (1 + r + ‖η‖ + ‖y‖) ^ P_tub * ‖g y‖ ≤
          (1 + r + ‖η‖) ^ P_tub * (1 + ‖y‖) ^ P_tub * ‖g y‖ := fun y => by
        have hle : 1 + r + ‖η‖ + ‖y‖ ≤ (1 + r + ‖η‖) * (1 + ‖y‖) := by nlinarith [norm_nonneg η, norm_nonneg y]
        rw [← mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle P_tub) (norm_nonneg _)
      have hpow : Integrable (fun y : Fin m → Fin 3 → ℝ => (1 + ‖y‖) ^ P_tub * ‖g y‖) volume := by
        have hbin : (fun y : Fin m → Fin 3 → ℝ => (1 + ‖y‖) ^ P_tub * ‖g y‖) =
            fun y => ∑ i ∈ Finset.range (P_tub + 1), (P_tub.choose i : ℝ) * (‖y‖ ^ i * ‖g y‖) := funext fun y => by
          rw [show (1 + ‖y‖) ^ P_tub = (‖y‖ + 1) ^ P_tub by ring, add_pow, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [one_pow, mul_one]; ring
        rw [hbin]
        exact integrable_finsetSum _ fun i _ => (integrable_pow_mul_pi_schwartz g i).const_mul _
      exact (hpow.const_mul ((1 + r + ‖η‖) ^ P_tub)).mono'
        (((continuous_const.add continuous_norm).pow P_tub).mul g.continuous.norm).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]; exact (h1 y).trans_eq (by ring))
    have hdom_t : Integrable (fun t : Fin m → ℝ => ∏ j : Fin m, gevreyScaled1D r (t j)) volume := by
      rw [volume_pi]
      exact Integrable.fintype_prod fun _ => integrable_gevreyScaled1D hr
    have hint_F : Integrable (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) => F_sub q.1 q.2) (volume.prod volume) := by
      refine ((hdom_t.mul_prod hdom_g).const_mul M_tub).mono' hcont_F.aestronglyMeasurable (ae_of_all _ fun ⟨t, y⟩ => ?_)
      dsimp only [F_sub]
      by_cases ht : ∀ j : Fin m, |t j| < r / 2
      · have hnorm_j : ‖joinTimeSpace4D m t y‖ ≤ r + ‖y‖ :=
          (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
            (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => by
              refine Fin.cases ?_ (fun a => ?_) μ
              · rw [joinTimeSpace4D_apply_zero, Real.norm_eq_abs]; linarith [ht j, norm_nonneg y]
              · rw [joinTimeSpace4D_apply_succ]
                linarith [(norm_le_pi_norm (y j) a).trans (norm_le_pi_norm y j)]
        rw [norm_mul, norm_mul, norm_prod]
        have hpr : (∏ j : Fin m, ‖(gevreyScaled1D r (t j) : ℂ)‖) = ∏ j : Fin m, gevreyScaled1D r (t j) :=
          Finset.prod_congr rfl fun j _ => by
            rw [Complex.norm_real, Real.norm_of_nonneg (gevreyScaled1D_nonneg hr _)]
        rw [hpr]
        have htp := (htub_poly (joinTimeSpace4D m t y)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (by linarith : 1 + ‖joinTimeSpace4D m t y‖ + ‖η‖ ≤ 1 + r + ‖η‖ + ‖y‖) P_tub) hMtub_nn)
        calc (∏ j : Fin m, gevreyScaled1D r (t j)) * ‖g y‖ * _
            ≤ (∏ j : Fin m, gevreyScaled1D r (t j)) * ‖g y‖ * (M_tub * (1 + r + ‖η‖ + ‖y‖) ^ P_tub) :=
              mul_le_mul_of_nonneg_left htp (mul_nonneg (Finset.prod_nonneg fun _ _ => gevreyScaled1D_nonneg hr _) (norm_nonneg _))
          _ = M_tub * ((∏ j : Fin m, gevreyScaled1D r (t j)) * ((1 + r + ‖η‖ + ‖y‖) ^ P_tub * ‖g y‖)) := by ring
      · push Not at ht; obtain ⟨j₀, hj₀⟩ := ht
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [gevreyScaled1D_eq_zero_of_abs_ge hr hj₀]),
          zero_mul, zero_mul, norm_zero]
        exact mul_nonneg hMtub_nn (mul_nonneg (Finset.prod_nonneg fun _ _ => gevreyScaled1D_nonneg hr _)
          (mul_nonneg (by positivity) (norm_nonneg _)))
    have hstep1 : (∫ q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
        timeMollify4D 0 r g (e q) *
          tubeLaplace m (osWightmanDiff4D E m) (ofRealConfig (e q) + (((1 : ℝ) : ℂ) * I) • ofRealConfig η)
        ∂(volume.prod volume)) =
        ∫ q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ), F_sub q.1 q.2 ∂(volume.prod volume) := by
      refine integral_congr_ae (ae_of_all _ fun ⟨t, y⟩ => ?_)
      dsimp only
      have he_eq : e (t, y) = joinTimeSpace4D m t y := rfl
      rw [he_eq]
      dsimp only [F_sub]
      change (∏ j : Fin m, (gevreyScaled1D r (joinTimeSpace4D m t y j 0 - 0) : ℂ)) *
        g (fun j a => joinTimeSpace4D m t y j a.succ) * _ = _
      simp_rw [joinTimeSpace4D_apply_zero, joinTimeSpace4D_apply_succ, sub_zero]
    rw [hstep1, MeasureTheory.integral_prod _ hint_F]
    have hsc := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin m → ℝ)))
      (fun t => ∫ y, F_sub t y) r (hR := hr.le)
    have hdim : Module.finrank ℝ (Fin m → ℝ) = m := Module.finrank_fin_fun ℝ
    rw [hdim] at hsc
    have h1 := congrArg ((r ^ m) • ·) hsc
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero m hr.ne'), one_smul] at h1
    rw [← h1, Complex.real_smul, ← integral_const_mul]
    have hpull : (∫ s : Fin m → ℝ, ((r ^ m : ℝ) : ℂ) * ∫ y : Fin m → Fin 3 → ℝ, F_sub (r • s) y) =
        ∫ s : Fin m → ℝ, ∫ y : Fin m → Fin 3 → ℝ,
          (∏ j : Fin m, (gevreyScaled1D 1 (s j) : ℂ)) * g y *
            tubeLaplace m (osWightmanDiff4D E m)
              (ofRealConfig (joinTimeSpace4D m (r • s) y) + (((1 : ℝ) : ℂ) * I) • ofRealConfig η) := by
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only [F_sub]
      have hsc_prod : ((r ^ m : ℝ) : ℂ) * ∏ j : Fin m, (gevreyScaled1D r (r * s j) : ℂ) =
          ∏ j : Fin m, (gevreyScaled1D 1 (s j) : ℂ) := by
        rw [show ((r ^ m : ℝ) : ℂ) = ∏ _j : Fin m, (r : ℂ) by simp, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [gevreyScaled1D, mul_div_cancel_left₀ _ hr.ne', div_one, inv_one, one_mul,
          Complex.ofReal_mul, Complex.ofReal_inv]
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, hsc_prod]
    rw [hpull]
    -- Recombine iterated integral into product integral using integrability:
    have hint_s : Integrable (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
        (∏ j : Fin m, (gevreyScaled1D 1 (q.1 j) : ℂ)) * g q.2 *
          tubeLaplace m (osWightmanDiff4D E m)
            (ofRealConfig (joinTimeSpace4D m (r • q.1) q.2) + (((1 : ℝ) : ℂ) * I) • ofRealConfig η))
        (volume.prod volume) := by
      have hdom_1 : Integrable (fun s : Fin m → ℝ => ∏ j : Fin m, gevreyScaled1D 1 (s j)) volume := by
        rw [volume_pi]; exact Integrable.fintype_prod fun _ => integrable_gevreyScaled1D zero_lt_one
      refine ((hdom_1.mul_prod hdom_g).const_mul M_tub).mono' ?_ (ae_of_all _ fun ⟨s, y⟩ => ?_)
      · have hmap : Continuous (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
            ofRealConfig (joinTimeSpace4D m (r • q.1) q.2) + (((1 : ℝ) : ℂ) * I) • ofRealConfig η) := by
          refine continuous_pi fun k => continuous_pi fun μ => ?_
          change Continuous fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
            ((joinTimeSpace4D m (r • q.1) q.2 k μ : ℝ) : ℂ) + _
          exact (Complex.continuous_ofReal.comp (((continuous_apply μ).comp (continuous_apply k)).comp
            ((splitTimeSpace4D m).symm.continuous.comp (((continuous_const (y := r)).smul continuous_fst).prodMk continuous_snd)))).add continuous_const
        have hc1 : Continuous (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) => ∏ j : Fin m, (gevreyScaled1D 1 (q.1 j) : ℂ)) :=
          continuous_finsetProd _ fun j _ => Complex.continuous_ofReal.comp
            (gevreyScaled1D_contDiff.continuous.comp ((continuous_apply j).comp continuous_fst))
        exact ((hc1.mul (g.continuous.comp continuous_snd)).mul
          ((differentiableOn_tubeLaplace m (osWightmanDiff4D E m)).continuousOn.comp_continuous hmap
            fun q => ofReal_add_imag_mem_forwardTube _ hη zero_lt_one)).aestronglyMeasurable
      · by_cases hs : ∀ j : Fin m, |s j| < 1 / 2
        · have hnorm_j : ‖joinTimeSpace4D m (r • s) y‖ ≤ r + ‖y‖ :=
            (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
              (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => by
                refine Fin.cases ?_ (fun a => ?_) μ
                · rw [joinTimeSpace4D_apply_zero, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
                    abs_mul, abs_of_pos hr]
                  nlinarith [hs j, norm_nonneg y]
                · rw [joinTimeSpace4D_apply_succ]; linarith [(norm_le_pi_norm (y j) a).trans (norm_le_pi_norm y j)]
          rw [norm_mul, norm_mul, norm_prod]
          have hpr : (∏ j : Fin m, ‖(gevreyScaled1D 1 (s j) : ℂ)‖) = ∏ j : Fin m, gevreyScaled1D 1 (s j) :=
            Finset.prod_congr rfl fun j _ => by
              rw [Complex.norm_real, Real.norm_of_nonneg (gevreyScaled1D_nonneg zero_lt_one _)]
          rw [hpr]
          have htp := (htub_poly (joinTimeSpace4D m (r • s) y)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (by linarith : 1 + ‖joinTimeSpace4D m (r • s) y‖ + ‖η‖ ≤ 1 + r + ‖η‖ + ‖y‖) P_tub) hMtub_nn)
          calc (∏ j : Fin m, gevreyScaled1D 1 (s j)) * ‖g y‖ * _
              ≤ (∏ j : Fin m, gevreyScaled1D 1 (s j)) * ‖g y‖ * (M_tub * (1 + r + ‖η‖ + ‖y‖) ^ P_tub) :=
                mul_le_mul_of_nonneg_left htp (mul_nonneg (Finset.prod_nonneg fun _ _ => gevreyScaled1D_nonneg zero_lt_one _) (norm_nonneg _))
            _ = M_tub * ((∏ j : Fin m, gevreyScaled1D 1 (s j)) * ((1 + r + ‖η‖ + ‖y‖) ^ P_tub * ‖g y‖)) := by ring
        · push Not at hs; obtain ⟨j₀, hj₀⟩ := hs
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [gevreyScaled1D_eq_zero_of_abs_ge zero_lt_one hj₀]),
            zero_mul, zero_mul, norm_zero]
          exact mul_nonneg hMtub_nn (mul_nonneg (Finset.prod_nonneg fun _ _ => gevreyScaled1D_nonneg zero_lt_one _)
            (mul_nonneg (by positivity) (norm_nonneg _)))
    rw [Measure.volume_eq_prod]
    exact (MeasureTheory.integral_prod _ hint_s).symm
  have hlhs_tendsto : Tendsto (fun r : ℝ =>
      ∫ q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
        (∏ j : Fin m, (gevreyScaled1D 1 (q.1 j) : ℂ)) * g q.2 *
          tubeLaplace m (osWightmanDiff4D E m)
            (ofRealConfig (joinTimeSpace4D m (r • q.1) q.2) + (((1 : ℝ) : ℂ) * I) • ofRealConfig η))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
        (∏ j : Fin m, (gevreyScaled1D 1 (q.1 j) : ℂ)) * g q.2 *
          tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m (joinTimeSpace4D m τ q.2)))) := by
    have hdom_1 : Integrable (fun s : Fin m → ℝ => ∏ j : Fin m, gevreyScaled1D 1 (s j)) volume := by
      rw [volume_pi]; exact Integrable.fintype_prod fun _ => integrable_gevreyScaled1D zero_lt_one
    have hdom_g1 : Integrable (fun y : Fin m → Fin 3 → ℝ => (2 + ‖η‖ + ‖y‖) ^ P_tub * ‖g y‖) volume := by
      have hpow : Integrable (fun y : Fin m → Fin 3 → ℝ => (1 + ‖y‖) ^ P_tub * ‖g y‖) volume := by
        have hbin : (fun y : Fin m → Fin 3 → ℝ => (1 + ‖y‖) ^ P_tub * ‖g y‖) =
            fun y => ∑ i ∈ Finset.range (P_tub + 1), (P_tub.choose i : ℝ) * (‖y‖ ^ i * ‖g y‖) := funext fun y => by
          rw [show (1 + ‖y‖) ^ P_tub = (‖y‖ + 1) ^ P_tub by ring, add_pow, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [one_pow, mul_one]; ring
        rw [hbin]; exact integrable_finsetSum _ fun i _ => (integrable_pow_mul_pi_schwartz g i).const_mul _
      refine (hpow.const_mul ((2 + ‖η‖) ^ P_tub)).mono'
        (((continuous_const.add continuous_norm).pow P_tub).mul g.continuous.norm).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
          have hle : 2 + ‖η‖ + ‖y‖ ≤ (2 + ‖η‖) * (1 + ‖y‖) := by nlinarith [norm_nonneg η, norm_nonneg y]
          calc (2 + ‖η‖ + ‖y‖) ^ P_tub * ‖g y‖ ≤ ((2 + ‖η‖) * (1 + ‖y‖)) ^ P_tub * ‖g y‖ :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle P_tub) (norm_nonneg _)
            _ = _ := by rw [mul_pow]; ring)
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun q => M_tub * ((∏ j : Fin m, gevreyScaled1D 1 (q.1 j)) * ((2 + ‖η‖ + ‖q.2‖) ^ P_tub * ‖g q.2‖)))
      ?_ ?_ ((hdom_1.mul_prod hdom_g1).const_mul M_tub) (ae_of_all _ fun ⟨s, y⟩ => ?_)
    · refine Filter.eventually_of_mem self_mem_nhdsWithin fun r _ => ?_
      have hmap : Continuous (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
          ofRealConfig (joinTimeSpace4D m (r • q.1) q.2) + (((1 : ℝ) : ℂ) * I) • ofRealConfig η) := by
        refine continuous_pi fun k => continuous_pi fun μ => ?_
        change Continuous fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
          ((joinTimeSpace4D m (r • q.1) q.2 k μ : ℝ) : ℂ) + _
        exact (Complex.continuous_ofReal.comp (((continuous_apply μ).comp (continuous_apply k)).comp
          ((splitTimeSpace4D m).symm.continuous.comp (((continuous_const (y := r)).smul continuous_fst).prodMk continuous_snd)))).add continuous_const
      have hc1 : Continuous (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) => ∏ j : Fin m, (gevreyScaled1D 1 (q.1 j) : ℂ)) :=
        continuous_finsetProd _ fun j _ => Complex.continuous_ofReal.comp
          (gevreyScaled1D_contDiff.continuous.comp ((continuous_apply j).comp continuous_fst))
      exact ((hc1.mul (g.continuous.comp continuous_snd)).mul
        ((differentiableOn_tubeLaplace m (osWightmanDiff4D E m)).continuousOn.comp_continuous hmap
          fun q => ofReal_add_imag_mem_forwardTube _ hη zero_lt_one)).aestronglyMeasurable
    · refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun r hr => ae_of_all _ fun ⟨s, y⟩ => ?_
      by_cases hs : ∀ j : Fin m, |s j| < 1 / 2
      · have hnorm_j : ‖joinTimeSpace4D m (r • s) y‖ ≤ 1 + ‖y‖ :=
          (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
            (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => by
              refine Fin.cases ?_ (fun a => ?_) μ
              · rw [joinTimeSpace4D_apply_zero, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
                  abs_mul, abs_of_pos hr.1]
                nlinarith [hs j, hr.1, hr.2, norm_nonneg y]
              · rw [joinTimeSpace4D_apply_succ]; linarith [(norm_le_pi_norm (y j) a).trans (norm_le_pi_norm y j)]
        rw [norm_mul, norm_mul, norm_prod]
        have hpr : (∏ j : Fin m, ‖(gevreyScaled1D 1 (s j) : ℂ)‖) = ∏ j : Fin m, gevreyScaled1D 1 (s j) :=
          Finset.prod_congr rfl fun j _ => by
            rw [Complex.norm_real, Real.norm_of_nonneg (gevreyScaled1D_nonneg zero_lt_one _)]
        rw [hpr]
        have htp := (htub_poly (joinTimeSpace4D m (r • s) y)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (by linarith : 1 + ‖joinTimeSpace4D m (r • s) y‖ + ‖η‖ ≤ 2 + ‖η‖ + ‖y‖) P_tub) hMtub_nn)
        calc (∏ j : Fin m, gevreyScaled1D 1 (s j)) * ‖g y‖ * _
            ≤ (∏ j : Fin m, gevreyScaled1D 1 (s j)) * ‖g y‖ * (M_tub * (2 + ‖η‖ + ‖y‖) ^ P_tub) :=
              mul_le_mul_of_nonneg_left htp (mul_nonneg (Finset.prod_nonneg fun _ _ => gevreyScaled1D_nonneg zero_lt_one _) (norm_nonneg _))
          _ = M_tub * ((∏ j : Fin m, gevreyScaled1D 1 (s j)) * ((2 + ‖η‖ + ‖y‖) ^ P_tub * ‖g y‖)) := by ring
      · push Not at hs; obtain ⟨j₀, hj₀⟩ := hs
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [gevreyScaled1D_eq_zero_of_abs_ge zero_lt_one hj₀]),
          zero_mul, zero_mul, norm_zero]
        exact mul_nonneg hMtub_nn (mul_nonneg (Finset.prod_nonneg fun _ _ => gevreyScaled1D_nonneg zero_lt_one _)
          (mul_nonneg (by positivity) (norm_nonneg _)))
    · have hmap : Continuous fun r : ℝ =>
          ofRealConfig (joinTimeSpace4D m (r • s) y) + (((1 : ℝ) : ℂ) * I) • ofRealConfig η := by
        refine continuous_pi fun k => continuous_pi fun μ => ?_
        change Continuous fun r : ℝ => ((joinTimeSpace4D m (r • s) y k μ : ℝ) : ℂ) + _
        exact (Complex.continuous_ofReal.comp (((continuous_apply μ).comp (continuous_apply k)).comp
          ((splitTimeSpace4D m).symm.continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const)))).add continuous_const
      have hcont := ((differentiableOn_tubeLaplace m (osWightmanDiff4D E m)).continuousOn.comp_continuous hmap
        fun r => ofReal_add_imag_mem_forwardTube _ hη zero_lt_one).tendsto (0 : ℝ)
      dsimp only [Function.comp_apply] at hcont
      have h0 : ofRealConfig (joinTimeSpace4D m ((0 : ℝ) • s) y) + (((1 : ℝ) : ℂ) * I) • ofRealConfig η =
          euclidWickOfDiff m (joinTimeSpace4D m τ y) := by
        rw [zero_smul]; exact (euclidWickOfDiff_joinTimeSpace4D m τ y).symm
      rw [h0] at hcont
      exact (tendsto_const_nhds.mul (hcont.mono_left nhdsWithin_le_nhds))
  have hlim_eq : ∫ q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
      (∏ j : Fin m, (gevreyScaled1D 1 (q.1 j) : ℂ)) * g q.2 *
        tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m (joinTimeSpace4D m τ q.2)) =
      osMomDist4D E m ψ₀ := by
    have hcongr : Tendsto (fun r : ℝ =>
        ∫ q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
          (∏ j : Fin m, (gevreyScaled1D 1 (q.1 j) : ℂ)) * g q.2 *
            tubeLaplace m (osWightmanDiff4D E m)
              (ofRealConfig (joinTimeSpace4D m (r • q.1) q.2) + (((1 : ℝ) : ℂ) * I) • ofRealConfig η))
        (𝓝[>] (0 : ℝ)) (𝓝 (osMomDist4D E m ψ₀)) :=
      hrhs_tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) => by
        rw [← hpair r hr, hlhs_rew r hr])
    exact tendsto_nhds_unique hlhs_tendsto hcongr
  have hprod_eval : ∫ q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
      (∏ j : Fin m, (gevreyScaled1D 1 (q.1 j) : ℂ)) * g q.2 *
        tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m (joinTimeSpace4D m τ q.2)) =
      ∫ y : Fin m → Fin 3 → ℝ,
        g y * tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m (joinTimeSpace4D m τ y)) := by
    have hrw : (fun q : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
        (∏ j : Fin m, (gevreyScaled1D 1 (q.1 j) : ℂ)) * g q.2 *
          tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m (joinTimeSpace4D m τ q.2))) =
        fun q => (∏ j : Fin m, (gevreyScaled1D 1 (q.1 j) : ℂ)) *
          (g q.2 * tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m (joinTimeSpace4D m τ q.2))) :=
      funext fun _ => mul_assoc _ _ _
    rw [hrw, Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (f := fun s : Fin m → ℝ => ∏ j : Fin m, (gevreyScaled1D 1 (s j) : ℂ))
        (g := fun y : Fin m → Fin 3 → ℝ =>
          g y * tubeLaplace m (osWightmanDiff4D E m) (euclidWickOfDiff m (joinTimeSpace4D m τ y)))]
    have h1 : (∫ s : Fin m → ℝ, ∏ j : Fin m, (gevreyScaled1D 1 (s j) : ℂ)) = 1 := by
      rw [volume_pi, MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (_ : Fin m) (t : ℝ) => (gevreyScaled1D 1 t : ℂ))]
      refine Finset.prod_eq_one fun j _ => ?_
      change (∫ s : ℝ, Complex.ofRealCLM (gevreyScaled1D 1 s)) = 1
      rw [Complex.ofRealCLM.integral_comp_comm (integrable_gevreyScaled1D zero_lt_one),
        Complex.ofRealCLM_apply, gevreyScaled1D_integral zero_lt_one, Complex.ofReal_one]
    rw [h1, one_mul]
  rw [← hprod_eval, hlim_eq, hψ₀_eq]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
