/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.SchwartzKernel.WightmanDiffDistMaster
import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanCPT

/-!
# General Tempered-Distribution Fourier–Laplace Tube Analytic Continuation

Provides the general-word Fourier–Laplace tube continuation `tubeLaplace m T` for any tempered
distribution `T : SchwartzConfig m →L[ℂ] ℂ` with distributional forward-cone Fourier support
`HasForwardConeFourierSupport m T`, requiring zero spectral-measure, density, or growth axioms:

1. **Holomorphy, Polynomial Growth & Cutoff Independence (`differentiableOn_tubeLaplace`,
   `tubeLaplace_poly_growth`, `tubeLaplace_cutoff_indep`):**
   `tubeLaplace m T` is Fréchet `ℂ`-differentiable on `WightmanTube.ForwardTube m`, obeys an
   exponential-free polynomial growth bound, and is independent of the choice of smooth forward-cone
   cutoff equal to `1` on an open neighborhood of `(ClosedForwardCone)^m`.
2. **Distributional Boundary Values & Jost-Region Integral Representation
   (`tendsto_tubeLaplace_schwartz`, `temperedDist_eq_integral_of_compactSupport_extendedTube`):**
   Recovers `T φ` as `ε → 0⁺` along every open forward-cone ray `η ∈ (V₊)^m`, and proves that on
   compactly supported test functions inside the real points of `ExtendedTube m`, `T` agrees with
   Lebesgue integration against any continuous extension `W_ext` on `ExtendedTube m`.
3. **General Mixed-Word Real `SL(2, ℂ)` Covariance Transfer (`tubeLaplace_sl2c_covariant_general`,
   `tubeLaplace_wightmanDiffDist_sl2c_covariant`):**
   Transfers arbitrary real `SL(2, ℂ)` matrix covariance (in particular, mixed field/adjoint spinor
   covariance of `wightmanDiffDist F b α`) directly to `ForwardTube m`.
4. **Non-Vacuous Sanity Checks (`constDist_tubeLaplace_witness`,
   `freeScalar_tubeLaplace_nonzero_witness`):**
   Verifies `tubeLaplace` explicitly on the constant distribution (Fourier transform `δ₀`,
   giving `tubeLaplace = 1`) and on the 4D free massive Klein–Gordon 2-point difference distribution.
-/

namespace SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped Matrix InnerProductSpace

noncomputable section

/-! ### Section 1: General Tempered Fourier–Laplace Transform & Cutoff Independence -/

/-- Holomorphic Fourier–Laplace transform of any tempered distribution `T : SchwartzConfig m →L[ℂ] ℂ`
with distributional forward-cone Fourier support, defined on `WightmanTube.ForwardTube m` via the
smooth forward-cone cutoff kernel `laplaceSchwartz m z hz`. -/
def tubeLaplace (m : ℕ) (T : SchwartzConfig m →L[ℂ] ℂ) (z : Fin m → (Fin 4 → ℂ)) : ℂ :=
  temperedLaplace m T z

/-- `tubeLaplace m T` is Fréchet `ℂ`-differentiable on `ForwardTube m`. -/
theorem differentiableOn_tubeLaplace (m : ℕ) (T : SchwartzConfig m →L[ℂ] ℂ) :
    DifferentiableOn ℂ (tubeLaplace m T) (Spacetime.WightmanTube.ForwardTube m) :=
  differentiableOn_temperedLaplace T

/-- Exponential-free polynomial growth bound for `tubeLaplace m T` on `ForwardTube m`. -/
theorem tubeLaplace_poly_growth {m : ℕ} {T : SchwartzConfig m →L[ℂ] ℂ}
    (hsupp : HasForwardConeFourierSupport m T) :
    ∃ (C : ℝ) (P Q : ℕ), 0 ≤ C ∧
      ∀ z ∈ Spacetime.WightmanTube.ForwardTube m,
        ‖tubeLaplace m T z‖ ≤ C * (1 + ‖z‖) ^ P * (1 + (configConeMargin z)⁻¹) ^ Q :=
  temperedLaplace_poly_growth hsupp

/-- Distributional boundary value of `tubeLaplace m T` along any open forward-cone direction
`η ∈ (V₊)^m`: `∫ ξ, φ ξ * tubeLaplace m T (ofRealConfig ξ + (ε * I) • ofRealConfig η) → T φ`
as `ε → 0⁺`. -/
theorem tendsto_tubeLaplace_schwartz {m : ℕ} {T : SchwartzConfig m →L[ℂ] ℂ}
    (hsupp : HasForwardConeFourierSupport m T)
    {η : Fin m → Momentum} (hη : ∀ k, η k ∈ Spacetime.WightmanTube.ForwardCone)
    (φ : SchwartzConfig m) :
    Tendsto (fun ε : ℝ =>
      ∫ ξ : Fin m → Momentum,
        φ ξ * tubeLaplace m T (ofRealConfig ξ + ((ε : ℂ) * I) • ofRealConfig η))
      (𝓝[>] (0 : ℝ)) (𝓝 (T φ)) :=
  tendsto_temperedLaplace_schwartz hsupp hη φ

/-- Canonical timelike unit direction `e₀ = (1, 0, 0, 0)` in each of the `m` coordinates. -/
def timeUnitConfig (m : ℕ) : Fin m → Momentum := fun _ => ![1, 0, 0, 0]

lemma timeUnitConfig_mem_forwardCone (m : ℕ) (k : Fin m) :
    timeUnitConfig m k ∈ Spacetime.WightmanTube.ForwardCone :=
  ⟨by simp [timeUnitConfig], by simp [timeUnitConfig, minkowskiQuad]⟩

theorem tendsto_tubeLaplace_schwartz_e0 {m : ℕ} {T : SchwartzConfig m →L[ℂ] ℂ}
    (hsupp : HasForwardConeFourierSupport m T) (φ : SchwartzConfig m) :
    Tendsto (fun ε : ℝ =>
      ∫ ξ : Fin m → Momentum,
        φ ξ * tubeLaplace m T (ofRealConfig ξ + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m)))
      (𝓝[>] (0 : ℝ)) (𝓝 (T φ)) :=
  tendsto_tubeLaplace_schwartz hsupp (timeUnitConfig_mem_forwardCone m) φ

/-- **Cutoff Independence of `tubeLaplace m T`:** Any Schwartz function `ψ : SchwartzConfig m`
that agrees with the pure exponential `p ↦ exp (phaseCLM z p)` on an open neighborhood `U` of
`ClosedForwardConeConfig m` evaluates via `T ∘ ℱ⁻¹` to `tubeLaplace m T z`. -/
theorem tubeLaplace_cutoff_indep {m : ℕ} {T : SchwartzConfig m →L[ℂ] ℂ}
    (hsupp : HasForwardConeFourierSupport m T)
    {z : Fin m → (Fin 4 → ℂ)} (hz : z ∈ Spacetime.WightmanTube.ForwardTube m)
    (ψ : SchwartzConfig m) {U : Set (Fin m → Momentum)} (hU_open : IsOpen U)
    (hU_sub : ClosedForwardConeConfig m ⊆ U)
    (hψ_eq : ∀ p ∈ U, ψ p = Complex.exp (phaseCLM z p)) :
    T ((nPointMinkFourierPosCLE m).symm ψ) = tubeLaplace m T z := by
  rw [tubeLaplace, temperedLaplace, dif_pos hz, ← sub_eq_zero, ← map_sub, ← map_sub]
  refine hsupp (ψ - laplaceSchwartz m z hz) ?_
  let V : Set (Fin m → Momentum) := U ∩ coneOpenNbhd m 1
  have hV_open : IsOpen V := hU_open.inter (isOpen_coneOpenNbhd m 1)
  have hV_zero : ∀ p ∈ V, (ψ - laplaceSchwartz m z hz) p = 0 := by
    intro p ⟨hpU, hpC⟩
    change ψ p - laplaceSchwartz m z hz p = 0
    rw [hψ_eq p hpU, laplaceSchwartz_apply, coneCutoff, coneCutoffScale_eq_one_of_mem_nbhd hpC,
      one_mul, sub_self]
  refine Set.disjoint_left.mpr fun p hp_tsupp hp_cone => ?_
  have hpV : p ∈ V :=
    ⟨hU_sub hp_cone, fun k => closedForwardCone_subset_coneOpenNbhd1 zero_lt_one (hp_cone k)⟩
  have hsub : Function.support (⇑(ψ - laplaceSchwartz m z hz)) ⊆ Vᶜ :=
    fun q hq hqV => hq (hV_zero q hqV)
  exact closure_minimal hsub hV_open.isClosed_compl hp_tsupp hpV

/-! ### Section 2: General Mixed-Word Real `SL(2, ℂ)` Covariance Transfer -/

private lemma phaseCLM_real_sl2c' {m : ℕ} (A : SL2C) (p : Fin m → Momentum)
    (z : Fin m → (Fin 4 → ℂ)) :
    phaseCLM (sl2cPairActConfig (realSL2CEmbed A) z) p = phaseCLM z (sl2ActConfig A⁻¹ p) := by
  have hact : sl2cPairActConfig (realSL2CEmbed A) z =
      complexLorentzActConfig (sl2cPairToComplexLorentz (A, sl2cConj A)) z := by
    rw [sl2cPairActConfig_real, sl2cPairToComplexLorentz_real]
  rw [hact, phaseCLM_apply, phaseCLM_apply]; congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hof : ofRealVec (sl2Act A (sl2Act A⁻¹ (p k))) =
      (sl2cPairToComplexLorentz (A, sl2cConj A)).val *ᵥ ofRealVec (sl2Act A⁻¹ (p k)) := by
    have h := congr_fun (complexLorentzActConfig_ofReal_sl2Act A (fun _ : Fin 1 => sl2Act A⁻¹ (p k))) 0
    simpa [complexLorentzActConfig, ofRealConfig] using h.symm
  have hcancel : sl2Act A (sl2Act A⁻¹ (p k)) = p k := by
    rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one]
  rw [← hcancel, hof]
  exact complexLorentz_preserves_bilin (sl2cPairToComplexLorentz (A, sl2cConj A))
    (ofRealVec (sl2Act A⁻¹ (p k))) (z k)

/-- **General Real `SL(2, ℂ)` Covariance Transfer to `ForwardTube m`:**
For any finite index family `W : ι → (SchwartzConfig m →L[ℂ] ℂ)` with forward-cone Fourier support
transforming linearly under `sl2ActSchwartz m A` by an arbitrary matrix `M : ι → ι → ℂ`,
`tubeLaplace m (W ·)` transforms by the exact same matrix `M` on `ForwardTube m`. -/
theorem tubeLaplace_sl2c_covariant_general {ι : Type*} [Fintype ι] {m : ℕ}
    {W : ι → (SchwartzConfig m →L[ℂ] ℂ)}
    (hsupp : ∀ α, HasForwardConeFourierSupport m (W α))
    (A : SL2C) (M : ι → ι → ℂ)
    (hcov : ∀ (α : ι) (φ : SchwartzConfig m), W α (sl2ActSchwartz m A φ) = ∑ β : ι, M α β * W β φ)
    (α : ι) {z : Fin m → (Fin 4 → ℂ)} (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) :
    tubeLaplace m (W α) (sl2cPairActConfig (realSL2CEmbed A) z) =
      ∑ β : ι, M α β * tubeLaplace m (W β) z := by
  have hzA : sl2cPairActConfig (realSL2CEmbed A) z ∈ Spacetime.WightmanTube.ForwardTube m :=
    forwardTube_real_sl2c_invariant_n A hz
  rw [tubeLaplace, temperedLaplace, dif_pos hzA]
  have hdiff0 : W α ((nPointMinkFourierPosCLE m).symm
      (laplaceSchwartz m (sl2cPairActConfig (realSL2CEmbed A) z) hzA -
        sl2ActSchwartz m A (laplaceSchwartz m z hz))) = 0 := by
    refine hsupp α _ ?_
    let U : Set (Fin m → Momentum) := coneOpenNbhd m 1 ∩ (sl2ActConfig A⁻¹) ⁻¹' coneOpenNbhd m 1
    have hU_open : IsOpen U := (isOpen_coneOpenNbhd m 1).inter
      ((isOpen_coneOpenNbhd m 1).preimage (continuous_sl2ActConfig A⁻¹))
    have hU_zero : ∀ p ∈ U, (laplaceSchwartz m (sl2cPairActConfig (realSL2CEmbed A) z) hzA -
        sl2ActSchwartz m A (laplaceSchwartz m z hz)) p = 0 := by
      intro p ⟨hp1, hp2⟩
      change laplaceSchwartz m (sl2cPairActConfig (realSL2CEmbed A) z) hzA p -
        sl2ActSchwartz m A (laplaceSchwartz m z hz) p = 0
      rw [sl2ActSchwartz_apply, laplaceSchwartz_apply, laplaceSchwartz_apply, phaseCLM_real_sl2c']
      unfold coneCutoff
      rw [coneCutoffScale_eq_one_of_mem_nbhd hp1, coneCutoffScale_eq_one_of_mem_nbhd hp2, sub_self]
    refine Set.disjoint_left.mpr fun p hp_tsupp hp_cone => ?_
    have hpU : p ∈ U := ⟨fun k => closedForwardCone_subset_coneOpenNbhd1 zero_lt_one (hp_cone k),
      fun k => closedForwardCone_subset_coneOpenNbhd1 zero_lt_one
        ((sl2Act_mem_closedForwardCone_iff A⁻¹ (p k)).mpr (hp_cone k))⟩
    have hsub : Function.support (⇑(laplaceSchwartz m (sl2cPairActConfig (realSL2CEmbed A) z) hzA -
        sl2ActSchwartz m A (laplaceSchwartz m z hz))) ⊆ Uᶜ := fun q hq hqU => hq (hU_zero q hqU)
    exact closure_minimal hsub hU_open.isClosed_compl hp_tsupp hpU
  rw [map_sub, map_sub, sub_eq_zero] at hdiff0
  rw [hdiff0, nPointMinkFourierPosCLE_symm_sl2ActSchwartz, hcov α]
  refine Finset.sum_congr rfl fun β _ => ?_
  dsimp only [tubeLaplace, temperedLaplace]; rw [dif_pos hz]

/-- **Mixed-Word Real `SL(2, ℂ)` Spinor Covariance of `tubeLaplace m (wightmanDiffDist F b α)`:**
Directly transfers `wightmanDiffDist_sl2c_covariant` (arbitrary mixed field/adjoint words `b` and
spinor indices `α`) to `ForwardTube m`. -/
theorem tubeLaplace_wightmanDiffDist_sl2c_covariant {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m : ℕ} (b : Fin (m + 1) → Bool)
    (A : SL2C) (α : Fin (m + 1) → Fin d) {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) :
    tubeLaplace m (wightmanDiffDist F b α) (sl2cPairActConfig (realSL2CEmbed A) z) =
      ∑ β : Fin (m + 1) → Fin d,
        (∏ k : Fin (m + 1), spinorOrConjEntry ρ (b k) A (α k) (β k)) *
          tubeLaplace m (wightmanDiffDist F b β) z :=
  tubeLaplace_sl2c_covariant_general
    (W := fun γ => wightmanDiffDist F b γ)
    (fun γ => wightmanDiffDist_fourierSupport F b γ)
    A (fun γ β => ∏ k : Fin (m + 1), spinorOrConjEntry ρ (b k) A (γ k) (β k))
    (fun γ φ => wightmanDiffDist_sl2c_covariant F b γ A φ) α hz

/-! ### Section 3: Compact-Support Real Extended-Tube (Jost-Region) Integral Identity -/

/-- **Real Extended-Tube Integral Identity:** If `T : SchwartzConfig m →L[ℂ] ℂ` has forward-cone
Fourier support, `W_ext` is continuous on `ExtendedTube m` and agrees with `tubeLaplace m T` on
`ForwardTube m`, and `φ : SchwartzConfig m` has compact support inside
`{ ξ | ofRealConfig ξ ∈ ExtendedTube m }`, then `T φ = ∫ ξ, φ ξ * W_ext (ofRealConfig ξ)`. -/
theorem temperedDist_eq_integral_of_compactSupport_extendedTube {m : ℕ}
    {T : SchwartzConfig m →L[ℂ] ℂ} (hsupp : HasForwardConeFourierSupport m T)
    {W_ext : (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hcont : ContinuousOn W_ext (Spacetime.WightmanTube.ExtendedTube m))
    (hft : ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W_ext z = tubeLaplace m T z)
    {φ : SchwartzConfig m} (hφ_comp : HasCompactSupport (φ : (Fin m → Momentum) → ℂ))
    (hφ_sub : tsupport (φ : (Fin m → Momentum) → ℂ) ⊆
      { ξ : Fin m → Momentum | ofRealConfig ξ ∈ Spacetime.WightmanTube.ExtendedTube m }) :
    T φ = ∫ ξ : Fin m → Momentum, φ ξ * W_ext (ofRealConfig ξ) := by
  let K : Set (Fin m → Momentum) := tsupport (φ : (Fin m → Momentum) → ℂ)
  have hK_comp : IsCompact K := hφ_comp
  let γ : (Fin m → Momentum) × ℝ → (Fin m → (Fin 4 → ℂ)) :=
    fun p => ofRealConfig p.1 + ((p.2 : ℂ) * I) • ofRealConfig (timeUnitConfig m)
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun k => continuous_pi fun μ => ?_
    change Continuous fun p : (Fin m → Momentum) × ℝ =>
      (p.1 k μ : ℂ) + ((p.2 : ℂ) * I) * (timeUnitConfig m k μ : ℂ)
    fun_prop
  let U_open : Set ((Fin m → Momentum) × ℝ) := γ ⁻¹' Spacetime.WightmanTube.ExtendedTube m
  have hU_open : IsOpen U_open := (isOpen_extendedTube m).preimage hγ_cont
  have hK0_sub : K ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ U_open := by
    rintro ⟨ξ, t⟩ ⟨hξ, ht⟩
    rw [Set.mem_singleton_iff] at ht; subst ht
    change ofRealConfig ξ + ((0 : ℂ) * I) • ofRealConfig (timeUnitConfig m) ∈
      Spacetime.WightmanTube.ExtendedTube m
    simpa using hφ_sub hξ
  obtain ⟨V, W, hV_open, hW_open, hKV, h0W, hVW_sub⟩ :=
    generalized_tube_lemma hK_comp isCompact_singleton hU_open hK0_sub
  obtain ⟨ε₀, hε₀_pos, hball_W⟩ := Metric.isOpen_iff.mp hW_open 0 (h0W rfl)
  let r : ℝ := ε₀ / 2
  have hr_pos : 0 < r := half_pos hε₀_pos
  have hKI_sub : K ×ˢ Set.Icc (0 : ℝ) r ⊆ U_open := fun p ⟨hpK, hpI⟩ =>
    hVW_sub ⟨hKV hpK, hball_W (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hpI.1]
      exact hpI.2.trans_lt (half_lt_self hε₀_pos))⟩
  have hcont_on : ContinuousOn (fun p : (Fin m → Momentum) × ℝ => φ p.1 * W_ext (γ p))
      (K ×ˢ Set.Icc (0 : ℝ) r) :=
    (φ.continuous.comp continuous_fst).continuousOn.mul
      (hcont.comp hγ_cont.continuousOn hKI_sub)
  obtain ⟨M, hM⟩ := (hK_comp.prod isCompact_Icc).exists_bound_of_continuousOn hcont_on
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hbound_int : Integrable (K.indicator fun _ : Fin m → Momentum => M') volume :=
    (integrableOn_const (hs := hK_comp.measure_lt_top.ne)).integrable_indicator hK_comp.measurableSet
  have hdom : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ ξ : Fin m → Momentum,
      ‖φ ξ * W_ext (γ (ξ, ε))‖ ≤ K.indicator (fun _ => M') ξ := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hr_pos) fun ε hε ξ => ?_
    by_cases hξK : ξ ∈ K
    · rw [Set.indicator_of_mem hξK]
      exact (hM (ξ, ε) ⟨hξK, hε.1.le, hε.2.le⟩).trans (le_max_left M 0)
    · rw [Set.indicator_of_notMem hξK]
      have hφ0 : φ ξ = 0 := by by_contra hne; exact hξK (subset_closure hne)
      rw [hφ0, zero_mul, norm_zero]
  have hmeas : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ξ : Fin m → Momentum => φ ξ * W_ext (γ (ξ, ε))) volume := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_
    have hcont_ε : Continuous fun ξ : Fin m → Momentum => φ ξ * W_ext (γ (ξ, ε)) :=
      φ.continuous.mul (hcont.comp_continuous (hγ_cont.comp (continuous_id.prodMk continuous_const))
        fun ξ => Spacetime.WightmanTube.forwardTube_subset_extendedTube m
          (ofReal_add_imag_mem_forwardTube ξ (timeUnitConfig_mem_forwardCone m) hε))
    exact hcont_ε.aestronglyMeasurable
  have hpt : ∀ ξ : Fin m → Momentum,
      Tendsto (fun ε : ℝ => φ ξ * W_ext (γ (ξ, ε))) (𝓝[>] (0 : ℝ))
        (𝓝 (φ ξ * W_ext (ofRealConfig ξ))) := fun ξ => by
    by_cases hξK : ξ ∈ K
    · have hγ0 : γ (ξ, 0) = ofRealConfig ξ := by simp [γ]
      have hmem0 : γ (ξ, 0) ∈ Spacetime.WightmanTube.ExtendedTube m := by rw [hγ0]; exact hφ_sub hξK
      have hc : ContinuousAt (fun ε : ℝ => φ ξ * W_ext (γ (ξ, ε))) 0 :=
        continuousAt_const.mul ((hcont.continuousAt ((isOpen_extendedTube m).mem_nhds hmem0)).comp
          (g := W_ext) (f := fun ε : ℝ => γ (ξ, ε))
          ((hγ_cont.comp (continuous_const.prodMk continuous_id)).continuousAt (x := 0)))
      simpa [hγ0] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · have hφ0 : φ ξ = 0 := by by_contra hne; exact hξK (subset_closure hne)
      simp only [hφ0, zero_mul]; exact tendsto_const_nhds
  have hlim_ext : Tendsto (fun ε : ℝ => ∫ ξ : Fin m → Momentum, φ ξ * W_ext (γ (ξ, ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ξ : Fin m → Momentum, φ ξ * W_ext (ofRealConfig ξ))) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := K.indicator fun _ => M') hmeas (hdom.mono fun ε h => ae_of_all _ h)
      hbound_int (ae_of_all _ hpt)
  have hlim_T : Tendsto (fun ε : ℝ => ∫ ξ : Fin m → Momentum, φ ξ * W_ext (γ (ξ, ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (T φ)) :=
    (tendsto_tubeLaplace_schwartz_e0 hsupp φ).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
        integral_congr_ae (ae_of_all _ fun ξ => by
          dsimp only [γ]
          rw [hft _ (ofReal_add_imag_mem_forwardTube ξ (timeUnitConfig_mem_forwardCone m) hε)]))
  exact tendsto_nhds_unique hlim_T hlim_ext

/-! ### Section 4: Concrete Non-Vacuous Sanity Checks -/

/-- Constant Lebesgue-integral tempered distribution `φ ↦ ∫ ξ, φ ξ` (whose Fourier transform is
the Dirac delta `δ₀` supported at `0 ∈ ClosedForwardConeConfig m`). -/
def constIntDist (m : ℕ) : SchwartzConfig m →L[ℂ] ℂ :=
  let eval0 : SchwartzConfig m →L[ℂ] ℂ :=
    ⟨{ toFun := fun ψ => ψ 0
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl },
     continuous_of_schwartz_bound
       { toFun := fun ψ => ψ 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
       0 1 zero_le_one fun ψ => by
         have h0 := SchwartzMap.le_seminorm ℂ 0 0 ψ (0 : Fin m → Momentum)
         simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
         change ‖ψ 0‖ ≤ _
         linarith [apply_nonneg (SchwartzMap.seminorm ℂ 0 0) ψ]⟩
  eval0.comp (nPointMinkFourierPosCLE m).toContinuousLinearMap

lemma constIntDist_apply (m : ℕ) (φ : SchwartzConfig m) :
    constIntDist m φ = ∫ ξ : Fin m → Momentum, φ ξ := by
  change nPointMinkFourierPosCLE m φ 0 = _
  rw [nPointMinkFourierPosCLE_apply]
  unfold nPointMinkFourierPos
  simp [minkowskiBilin, minkDot]

lemma constIntDist_fourierSupport (m : ℕ) : HasForwardConeFourierSupport m (constIntDist m) := by
  intro ψ hdisj
  change nPointMinkFourierPosCLE m ((nPointMinkFourierPosCLE m).symm ψ) 0 = 0
  rw [ContinuousLinearEquiv.apply_symm_apply]
  by_contra hne
  have h0_cone : (0 : Fin m → Momentum) ∈ ClosedForwardConeConfig m := fun _ =>
    ⟨le_rfl, by simp [minkowskiQuad]⟩
  exact Set.disjoint_left.mp hdisj (subset_closure hne) h0_cone

/-- **Sanity Check 1 (`δ₀` in Momentum Space):** `constIntDist m` has forward-cone Fourier support
and its holomorphic Laplace transform equals the nonzero constant `1` on `ForwardTube m`. -/
theorem constIntDist_tubeLaplace_witness (m : ℕ) :
    HasForwardConeFourierSupport m (constIntDist m) ∧
    DifferentiableOn ℂ (tubeLaplace m (constIntDist m)) (Spacetime.WightmanTube.ForwardTube m) ∧
    (∀ z ∈ Spacetime.WightmanTube.ForwardTube m, tubeLaplace m (constIntDist m) z = 1) ∧
    tubeLaplace m (constIntDist m) (fun _ => ![I, 0, 0, 0]) ≠ 0 := by
  have h1 : ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, tubeLaplace m (constIntDist m) z = 1 := by
    intro z hz
    rw [tubeLaplace, temperedLaplace, dif_pos hz]
    change nPointMinkFourierPosCLE m ((nPointMinkFourierPosCLE m).symm (laplaceSchwartz m z hz)) 0 = 1
    rw [ContinuousLinearEquiv.apply_symm_apply, laplaceSchwartz_apply, phaseCLM_apply]
    have h0_nbhd : (0 : Fin m → Momentum) ∈ coneOpenNbhd m 1 := fun _ =>
      closedForwardCone_subset_coneOpenNbhd1 zero_lt_one ⟨le_rfl, by simp [minkowskiQuad]⟩
    rw [coneCutoff, coneCutoffScale_eq_one_of_mem_nbhd h0_nbhd, one_mul]
    simp [minkowskiBilinC, ofRealVec]
  have hz0 : (fun _ : Fin m => ![I, 0, 0, 0]) ∈ Spacetime.WightmanTube.ForwardTube m := fun _ =>
    ⟨by simp [imVec], by simp [imVec, minkowskiQuad]⟩
  exact ⟨constIntDist_fourierSupport m, differentiableOn_tubeLaplace m (constIntDist m),
    h1, by rw [h1 _ hz0]; exact one_ne_zero⟩

/-- **Sanity Check 2 (4D Free Massive Klein–Gordon 2-Point Difference Distribution):**
`tubeLaplace 1 (wightmanDiffDist (freeScalarStandardWightmanField hm) ![true, false] ![0, 0])` is
holomorphic on `ForwardTube 1` and strictly non-zero on `ForwardTube 1`. -/
theorem freeScalar_tubeLaplace_nonzero_witness {m : ℝ} (hm : 0 < m) :
    let T := wightmanDiffDist (freeScalarStandardWightmanField hm) ![true, false] ![0, 0]
    DifferentiableOn ℂ (tubeLaplace 1 T) (Spacetime.WightmanTube.ForwardTube 1) ∧
    ∃ z ∈ Spacetime.WightmanTube.ForwardTube 1, tubeLaplace 1 T z ≠ 0 := by
  let T := wightmanDiffDist (freeScalarStandardWightmanField hm) ![true, false] ![0, 0]
  refine ⟨differentiableOn_tubeLaplace 1 T, ?_⟩
  obtain ⟨G, hG_ne⟩ := (freeScalar_wightmanDiffDist_instantiation hm).2
  by_contra hall
  push Not at hall
  have hlim := tendsto_tubeLaplace_schwartz_e0
    (wightmanDiffDist_fourierSupport (freeScalarStandardWightmanField hm) ![true, false] ![0, 0]) G
  have hzero : Tendsto (fun ε : ℝ =>
      ∫ ξ : Fin 1 → Momentum,
        G ξ * tubeLaplace 1 T (ofRealConfig ξ + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
      (MeasureTheory.integral_eq_zero_of_ae (ae_of_all _ fun ξ => by
        rw [hall _ (ofReal_add_imag_mem_forwardTube ξ (timeUnitConfig_mem_forwardCone 1) hε), mul_zero]; rfl)).symm)
  exact hG_ne (tendsto_nhds_unique hlim hzero)

end
end SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
