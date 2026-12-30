/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PlanarGraphReduction.YangMillsReduction
import SymmetryPhysics.YangMills2D.Geometry.ProjectiveHolonomyField

/-!
# `SU(2)` Borel Measure Pushforward and Large-`N` Lévy Master Field on Planar-Graph Edge Variables

Builds on `YangMillsReduction`, `LevyMasterFieldSummary`, and `ProjectiveHolonomyField` to prove:

1. **Direct Link with `ProjectiveHolonomyField.ym2DMeasure` (`SU(2)`):**
   - `ym2DMeasure_map_lassoMap`: pushing `ym2DMeasure Γ.toPlanarGraphYM` forward along `Γ.lassoMap`
     produces the exact product of independent `SU(2)` heat-kernel Borel probability measures on
     `Fin F → CompactSU 2`.
   - `isProbabilityMeasure_ym2DMeasure_of_planarGraph`: every `PlanarGraph V E F` carries a genuine
     Borel probability measure `ym2DMeasure Γ.toPlanarGraphYM`.
2. **Direct Composition with Lévy's Master Field (`yang_mills_2d_levy_master_field_master`):**
   - `uNPlanarLoopExpect_levy_rate_box` and `suNPlanarLoopExpect_levy_rate_box`: uniform compact-box
     `O(1 / N²)` convergence rates for genuine edge-variable `U(N)` (`N ≥ 1`) and `SU(N)` (`N ≥ 2`)
     multi-loop Wilson expectations on any `PlanarGraph V E F`.
   - `tendsto_planarLoopExpect_factorization`: exact all-tuple large-`N` convergence and
     multi-trace factorization to `∏ γ ∈ γs, levyMasterField (Γ.loopToFaceWord γ) Γ.area`.
   - `planarLoop_twoLoop_cov_rate`: explicit `O(1 / N²)` two-loop covariance decay directly on
     edge variables `U : Fin E → U(N)` and `SU(N)`.
-/

namespace SymmetryPhysics.YangMills2D.PlanarGraphReduction

open scoped BigOperators ENNReal
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.CompactLie
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.SU2
open SymmetryPhysics.YangMills2D.HolonomyMeasure
open SymmetryPhysics.YangMills2D.ProjectiveHolonomyField
open SymmetryPhysics.LatticeGauge.SU2Temporal

noncomputable section

/-! ### 1. Direct Link with `ProjectiveHolonomyField.ym2DMeasure` (`SU(2)`) -/

/-- Project `PlanarGraph V E F` to `HolonomyMeasure.PlanarGraphYM V E F`. -/
def PlanarGraph.toPlanarGraphYM {V E F : ℕ} (Γ : PlanarGraph V E F) : PlanarGraphYM V E F where
  src := Γ.src
  tgt := Γ.tgt
  area := Γ.area
  area_pos := Γ.area_pos
  faceWord := Γ.faceBoundary

/-- Single-face continuum `SU(2)` heat-kernel Borel probability measure `K_A(U) dμ_{SU(2)}(U)`. -/
def su2HeatKernelMeasure (A : ℝ) : Measure (CompactSU 2) :=
  su2HaarMeasure.withDensity (fun U => ENNReal.ofReal (heatKernel A U))

theorem isProbabilityMeasure_su2HeatKernelMeasure {A : ℝ} (hA : 0 < A) :
    IsProbabilityMeasure (su2HeatKernelMeasure A) := by
  constructor
  unfold su2HeatKernelMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (heatKernel A) su2HaarMeasure :=
    (continuous_heatKernel hA).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun U => (heatKernel_pos hA U).le),
    integral_heatKernel hA, ENNReal.ofReal_one]

private lemma pathHol_eq_edgePathHol {E : ℕ} (g : Fin E → CompactSU 2) (w : List (Fin E × Bool)) :
    pathHol g w = edgePathHol g w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [pathHol, edgePathHol_cons, ih]; rcases s with ⟨e, b⟩; cases b <;> rfl

/-- **Exact `SU(2)` Borel Measure Pushforward:**
for every `PlanarGraph V E F`, pushing `ProjectiveHolonomyField.ym2DMeasure Γ.toPlanarGraphYM`
forward along `Γ.lassoMap` produces the product of independent `SU(2)` heat-kernel probability
measures on `Fin F → CompactSU 2`. -/
theorem ym2DMeasure_map_lassoMap {V E F : ℕ} (Γ : PlanarGraph V E F) :
    Measure.map (Γ.lassoMap (G := CompactSU 2)) (ym2DMeasure Γ.toPlanarGraphYM) =
      Measure.pi (fun f : Fin F => su2HeatKernelMeasure (Γ.area f)) := by
  have : ∀ f : Fin F, IsProbabilityMeasure (su2HeatKernelMeasure (Γ.area f)) :=
    fun f => isProbabilityMeasure_su2HeatKernelMeasure (Γ.area_pos f)
  let μF : Measure (Fin F → CompactSU 2) := Measure.pi fun _ : Fin F => su2HaarMeasure
  let wF : (Fin F → CompactSU 2) → ℝ≥0∞ :=
    fun H => ∏ f : Fin F, ENNReal.ofReal (heatKernel (Γ.area f) (H f))
  have hwF_meas : Measurable wF :=
    Finset.measurable_prod _ fun f _ =>
      ((continuous_heatKernel (Γ.area_pos f)).comp (continuous_apply f)).measurable.ennreal_ofReal
  have hdens : (fun g : Fin E → CompactSU 2 => ENNReal.ofReal (ym2DDensity Γ.toPlanarGraphYM g)) =
      wF ∘ Γ.lassoMap := funext fun g => by
    unfold ym2DDensity PlanarGraph.toPlanarGraphYM wF
    dsimp only [Function.comp_apply]
    rw [ENNReal.ofReal_prod_of_nonneg fun f _ => (heatKernel_pos (Γ.area_pos f) _).le]
    refine Finset.prod_congr rfl fun f _ => ?_
    rw [pathHol_eq_edgePathHol, Γ.edgePathHol_faceBoundary_eq_conj_lassoMap g f]
    have hconj := HolonomyMeasure.heatKernel_conj (Γ.area f) (Γ.lassoMap g f) (Γ.treeGauge g (Γ.faceBase f))⁻¹
    rw [inv_inv] at hconj; rw [hconj]
  have hpush : Measure.map (Γ.lassoMap (G := CompactSU 2)) (ym2DMeasure Γ.toPlanarGraphYM) =
      μF.withDensity wF := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply (continuous_lassoMap Γ).measurable hs, ym2DMeasure, hdens,
      withDensity_apply _ ((continuous_lassoMap Γ).measurable hs), withDensity_apply _ hs]
    have hmp := measurePreserving_lassoMap_su2 Γ
    change ∫⁻ g in Γ.lassoMap ⁻¹' s, wF (Γ.lassoMap g) ∂(Measure.pi fun _ : Fin E => su2HaarMeasure) =
      ∫⁻ H in s, wF H ∂μF
    conv_rhs => rw [show μF = Measure.map Γ.lassoMap (Measure.pi fun _ : Fin E => su2HaarMeasure) from
      hmp.map_eq.symm]
    exact (setLIntegral_map hs hwF_meas (continuous_lassoMap Γ).measurable).symm
  rw [hpush]
  symm; refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  let gR (f : Fin F) (U : CompactSU 2) : ℝ := (s f).indicator (heatKernel (Γ.area f)) U
  have hgR_nn (f : Fin F) (U : CompactSU 2) : 0 ≤ gR f U :=
    Set.indicator_nonneg (fun _ _ => (heatKernel_pos (Γ.area_pos f) _).le) U
  have hgR_int (f : Fin F) : Integrable (gR f) su2HaarMeasure :=
    ((continuous_heatKernel (Γ.area_pos f)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator (hs f)
  have hprod_int : Integrable (fun H : Fin F → CompactSU 2 => ∏ f : Fin F, gR f (H f)) μF := by
    have hcont : Continuous (fun H : Fin F → CompactSU 2 => ∏ f : Fin F, heatKernel (Γ.area f) (H f)) :=
      continuous_finsetProd _ fun f _ => (continuous_heatKernel (Γ.area_pos f)).comp (continuous_apply f)
    have hmeas : AEStronglyMeasurable (fun H : Fin F → CompactSU 2 => ∏ f : Fin F, gR f (H f)) μF :=
      (Finset.measurable_prod _ fun f _ =>
        ((continuous_heatKernel (Γ.area_pos f)).measurable.indicator (hs f)).comp
          (measurable_pi_apply f)).aestronglyMeasurable
    refine (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mono' hmeas
      (Filter.Eventually.of_forall fun H => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun f _ => hgR_nn f (H f))]
    exact Finset.prod_le_prod (fun f _ => hgR_nn f (H f)) fun f _ =>
      Set.indicator_le_self' (fun _ _ => (heatKernel_pos (Γ.area_pos f) _).le) (H f)
  have hind : (Set.univ.pi s).indicator wF =
      fun H : Fin F → CompactSU 2 => ENNReal.ofReal (∏ f : Fin F, gR f (H f)) := by
    funext H
    rw [ENNReal.ofReal_prod_of_nonneg fun f _ => hgR_nn f (H f)]
    by_cases hH : H ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hH]
      exact Finset.prod_congr rfl fun f _ => by
        simp only [gR, Set.indicator_of_mem (hH f (Set.mem_univ f))]
    · rw [Set.indicator_of_notMem hH]
      simp only [Set.mem_univ_pi, not_forall] at hH
      rcases hH with ⟨f₀, hf₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ f₀) (by simp [gR, hf₀])).symm
  rw [hind, ← ofReal_integral_eq_lintegral_ofReal hprod_int
    (Filter.Eventually.of_forall fun H => Finset.prod_nonneg fun f _ => hgR_nn f (H f)),
    integral_fintype_prod_eq_prod (μ := fun _ : Fin F => su2HaarMeasure) gR,
    ENNReal.ofReal_prod_of_nonneg fun f _ => integral_nonneg (hgR_nn f)]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hgR_int f) (Filter.Eventually.of_forall (hgR_nn f))]
  have hfn : (fun U : CompactSU 2 => ENNReal.ofReal (gR f U)) =
      (s f).indicator (fun U => ENNReal.ofReal (heatKernel (Γ.area f) U)) := by
    funext U; by_cases hU : U ∈ s f <;> simp [gR, hU]
  rw [hfn, lintegral_indicator (hs f), su2HeatKernelMeasure, withDensity_apply _ (hs f)]

/-- **Probability Normalization of `ym2DMeasure` for Every `PlanarGraph V E F`:**
`ProjectiveHolonomyField.ym2DMeasure Γ.toPlanarGraphYM` is a genuine Borel probability measure. -/
theorem isProbabilityMeasure_ym2DMeasure_of_planarGraph {V E F : ℕ} (Γ : PlanarGraph V E F) :
    IsProbabilityMeasure (ym2DMeasure Γ.toPlanarGraphYM) := by
  have : ∀ f : Fin F, IsProbabilityMeasure (su2HeatKernelMeasure (Γ.area f)) :=
    fun f => isProbabilityMeasure_su2HeatKernelMeasure (Γ.area_pos f)
  constructor
  have hmap := congrArg (fun m : Measure (Fin F → CompactSU 2) => m Set.univ)
    (ym2DMeasure_map_lassoMap Γ)
  rw [Measure.map_apply (continuous_lassoMap Γ).measurable MeasurableSet.univ, Set.preimage_univ] at hmap
  rw [hmap, measure_univ]

/-! ### 2. Direct Composition with Lévy's Master Field on Edge Variables -/

/-- **Uniform Compact-Box `O(1 / N²)` Rate for Edge-Variable `U(N)` Wilson Loops:**
for every `PlanarGraph V E F`, finite list of closed edge walks `γs`, and area cap `B > 0`,
edge-variable `U(N)` expectations converge to `∏ levyMasterField (Γ.loopToFaceWord γ) A` at rate
`C / N²` uniformly over all `A ∈ (0, B]^F` and `N ≥ 1`. -/
theorem uNPlanarLoopExpect_levy_rate_box {V E F : ℕ} (Γ : PlanarGraph V E F)
    (γs : List (List (Fin E × Bool)))
    (hclosed : ∀ γ ∈ γs, ∃ v₀ : Fin V, IsClosedWalk Γ.src Γ.tgt v₀ γ)
    {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Fin F → ℝ} (hA : ∀ f : Fin F, 0 < A f ∧ A f ≤ B),
      ∀ {N : ℕ}, 1 ≤ N →
        ‖uNPlanarLoopExpect N (Γ.withAreas A (fun f => (hA f).1)) γs -
          (γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) A : ℂ)).prod‖ ≤
          C / (N : ℝ) ^ 2 := by
  let ws := γs.map Γ.loopToFaceWord
  obtain ⟨C, hC, hrate⟩ := yang_mills_2d_levy_master_field_master.2.1 F (totalLen ws) hB
  refine ⟨C, hC, fun {A} hA {N} hN => ?_⟩
  have hred := uNPlanarLoopExpect_eq_uNMultiWordExpect hN (Γ.withAreas A (fun f => (hA f).1)) γs hclosed
  have hws : γs.map (Γ.withAreas A (fun f => (hA f).1)).loopToFaceWord = ws :=
    List.map_congr_left fun γ _ => Γ.loopToFaceWord_withAreas A (fun f => (hA f).1) γ
  have hlevy : levyMultiWord (configOfList ws) A =
      (γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) A : ℂ)).prod := by
    rw [levyMultiWord_configOfList, List.map_map]; rfl
  rw [hred, hws, ← hlevy]
  exact hrate hA hN (configOfList ws)

/-- **Uniform Compact-Box `O(1 / N²)` Rate for Edge-Variable `SU(N)` Wilson Loops (`N ≥ 2`):**
for every `PlanarGraph V E F`, finite list of closed edge walks `γs`, and area cap `B > 0`,
edge-variable `SU(N)` expectations converge to `∏ levyMasterField (Γ.loopToFaceWord γ) A` at rate
`C / N²` uniformly over all `A ∈ (0, B]^F` and `N ≥ 2`. -/
theorem suNPlanarLoopExpect_levy_rate_box {V E F : ℕ} (Γ : PlanarGraph V E F)
    (γs : List (List (Fin E × Bool)))
    (hclosed : ∀ γ ∈ γs, ∃ v₀ : Fin V, IsClosedWalk Γ.src Γ.tgt v₀ γ)
    {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Fin F → ℝ} (hA : ∀ f : Fin F, 0 < A f ∧ A f ≤ B),
      ∀ {N : ℕ} (h2 : 2 ≤ N),
        ‖suNPlanarLoopExpect N h2 (Γ.withAreas A (fun f => (hA f).1)) γs -
          (γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) A : ℂ)).prod‖ ≤
          C / (N : ℝ) ^ 2 := by
  let ws := γs.map Γ.loopToFaceWord
  obtain ⟨C, hC, hrate⟩ := yang_mills_2d_levy_master_field_master.2.2.1 F (totalLen ws) hB
  refine ⟨C, hC, fun {A} hA {N} h2 => ?_⟩
  have hred := suNPlanarLoopExpect_eq_suNMultiWordExpect h2 (Γ.withAreas A (fun f => (hA f).1)) γs hclosed
  have hws : γs.map (Γ.withAreas A (fun f => (hA f).1)).loopToFaceWord = ws :=
    List.map_congr_left fun γ _ => Γ.loopToFaceWord_withAreas A (fun f => (hA f).1) γ
  have hlevy : levyMultiWord (configOfList ws) A =
      (γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) A : ℂ)).prod := by
    rw [levyMultiWord_configOfList, List.map_map]; rfl
  rw [hred, hws, ← hlevy]
  exact hrate hA h2 (configOfList ws)

/-- **All-Tuple Large-`N` Convergence and Multi-Trace Factorization on Planar-Graph Edge Variables:**
for every `PlanarGraph V E F` and finite list of closed edge walks `γs` on `Γ`, both the `U(N)`
and `SU(N)` edge-variable expectations converge to `∏ γ ∈ γs, levyMasterField (Γ.loopToFaceWord γ) Γ.area`. -/
theorem tendsto_planarLoopExpect_factorization {V E F : ℕ} (Γ : PlanarGraph V E F)
    (γs : List (List (Fin E × Bool)))
    (hclosed : ∀ γ ∈ γs, ∃ v₀ : Fin V, IsClosedWalk Γ.src Γ.tgt v₀ γ) :
    Tendsto (fun N : ℕ => uNPlanarLoopExpect N Γ γs) atTop
      (nhds ((γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) Γ.area : ℂ)).prod)) ∧
    Tendsto (fun N : ℕ => if h2 : 2 ≤ N then suNPlanarLoopExpect N h2 Γ γs else 0) atTop
      (nhds ((γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) Γ.area : ℂ)).prod)) := by
  have ⟨hU, hSU⟩ := yang_mills_2d_levy_master_field_master.2.2.2.1 (γs.map Γ.loopToFaceWord) Γ.area_pos
  have hlim : ((γs.map Γ.loopToFaceWord).map fun w => (levyMasterField w Γ.area : ℂ)).prod =
      (γs.map fun γ => (levyMasterField (Γ.loopToFaceWord γ) Γ.area : ℂ)).prod := by
    rw [List.map_map]; rfl
  rw [hlim] at hU hSU
  constructor
  · refine hU.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
    exact (uNPlanarLoopExpect_eq_uNMultiWordExpect hN Γ γs hclosed).symm
  · refine hSU.congr' (Filter.eventually_atTop.mpr ⟨2, fun N h2 => ?_⟩)
    dsimp only; rw [dif_pos h2]
    exact (suNPlanarLoopExpect_eq_suNMultiWordExpect h2 Γ γs hclosed).symm

/-- **Explicit `O(1 / N²)` Two-Loop Covariance Decay on Edge Variables (`U(N)` and `SU(N)`):**
for any `PlanarGraph V E F` and any two closed edge walks `γ₁, γ₂`, the connected 2-loop
correlator decays as `O(1 / N²)` for both `U(N)` (`N ≥ 1`) and `SU(N)` (`N ≥ 2`). -/
theorem planarLoop_twoLoop_cov_rate {V E F : ℕ} (Γ : PlanarGraph V E F)
    {v₁ v₂ : Fin V} {γ₁ γ₂ : List (Fin E × Bool)}
    (hγ₁ : IsClosedWalk Γ.src Γ.tgt v₁ γ₁) (hγ₂ : IsClosedWalk Γ.src Γ.tgt v₂ γ₂) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ‖uNPlanarLoopExpect N Γ [γ₁, γ₂] -
        uNPlanarLoopExpect N Γ [γ₁] * uNPlanarLoopExpect N Γ [γ₂]‖ ≤ C / (N : ℝ) ^ 2) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (h2 : 2 ≤ N),
      ‖suNPlanarLoopExpect N h2 Γ [γ₁, γ₂] -
        suNPlanarLoopExpect N h2 Γ [γ₁] * suNPlanarLoopExpect N h2 Γ [γ₂]‖ ≤ C / (N : ℝ) ^ 2) := by
  have hc1 : ∀ γ ∈ [γ₁], ∃ v₀, IsClosedWalk Γ.src Γ.tgt v₀ γ := fun γ h => by
    rw [List.mem_singleton.mp h]; exact ⟨v₁, hγ₁⟩
  have hc2 : ∀ γ ∈ [γ₂], ∃ v₀, IsClosedWalk Γ.src Γ.tgt v₀ γ := fun γ h => by
    rw [List.mem_singleton.mp h]; exact ⟨v₂, hγ₂⟩
  have hc12 : ∀ γ ∈ [γ₁, γ₂], ∃ v₀, IsClosedWalk Γ.src Γ.tgt v₀ γ := fun γ h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl; exacts [⟨v₁, hγ₁⟩, ⟨v₂, hγ₂⟩]
  have hcfg1 (w : FaceWord F) : configOfList [w] = (singleWordConfig w).weaken (by simp [totalLen]) := by
    ext; unfold configOfList singleWordConfig WordConfig.weaken; cases w <;> simp
  have hcfg2 (w₁ w₂ : FaceWord F) :
      configOfList [w₁, w₂] = (pairWordConfig w₁ w₂).weaken (by simp [totalLen]) := by
    ext; unfold configOfList pairWordConfig WordConfig.weaken consNonempty
    cases w₁ <;> cases w₂ <;> simp
  obtain ⟨⟨CU, hCU, hrateU⟩, ⟨CSU, hCSU, hrateSU⟩⟩ :=
    yang_mills_2d_levy_master_field_master.2.2.2.2.1 (Γ.loopToFaceWord γ₁) (Γ.loopToFaceWord γ₂) Γ.area_pos
  have hweakenU {D D' : ℕ} (h : D ≤ D') (W : WordConfig F D) (N : ℕ) :
      uNMultiWordExpect N (W.weaken h) Γ.area = uNMultiWordExpect N W Γ.area := rfl
  have hweakenSU {D D' : ℕ} (h : D ≤ D') (W : WordConfig F D) (N : ℕ) :
      suNMultiWordExpect N (W.weaken h) Γ.area = suNMultiWordExpect N W Γ.area := rfl
  refine ⟨⟨CU, hCU, fun {N} hN => ?_⟩, ⟨CSU, hCSU, fun {N} h2 => ?_⟩⟩
  · rw [uNPlanarLoopExpect_eq_uNMultiWordExpect hN Γ [γ₁, γ₂] hc12,
      uNPlanarLoopExpect_eq_uNMultiWordExpect hN Γ [γ₁] hc1,
      uNPlanarLoopExpect_eq_uNMultiWordExpect hN Γ [γ₂] hc2]
    change ‖uNMultiWordExpect N (configOfList [Γ.loopToFaceWord γ₁, Γ.loopToFaceWord γ₂]) Γ.area -
      uNMultiWordExpect N (configOfList [Γ.loopToFaceWord γ₁]) Γ.area *
      uNMultiWordExpect N (configOfList [Γ.loopToFaceWord γ₂]) Γ.area‖ ≤ _
    rw [hcfg2, hcfg1, hcfg1, hweakenU, hweakenU, hweakenU]
    exact hrateU hN
  · rw [suNPlanarLoopExpect_eq_suNMultiWordExpect h2 Γ [γ₁, γ₂] hc12,
      suNPlanarLoopExpect_eq_suNMultiWordExpect h2 Γ [γ₁] hc1,
      suNPlanarLoopExpect_eq_suNMultiWordExpect h2 Γ [γ₂] hc2]
    change ‖suNMultiWordExpect N (configOfList [Γ.loopToFaceWord γ₁, Γ.loopToFaceWord γ₂]) Γ.area -
      suNMultiWordExpect N (configOfList [Γ.loopToFaceWord γ₁]) Γ.area *
      suNMultiWordExpect N (configOfList [Γ.loopToFaceWord γ₂]) Γ.area‖ ≤ _
    rw [hcfg2, hcfg1, hcfg1, hweakenSU, hweakenSU, hweakenSU]
    exact hrateSU h2

end

end SymmetryPhysics.YangMills2D.PlanarGraphReduction
