/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC.LocalGibbsTower
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Metrizable.Urysohn

/-!
# All-`β` Existence (by Compactness) & Small-`β` Uniqueness of Infinite-Volume DLR Gibbs Measures

Strictly separates the two distinct mathematical mechanisms for infinite-volume DLR Gibbs states
on the compact metrizable configuration space `LinkZ4 → G` (`[CompactSpace G] [T2Space G]
[SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]`):

1. **All-`β` Existence by Compactness (`exists_dlr_gibbs_measure_of_pos`):**
   Assumes ONLY continuity and strict positivity `0 < 1 + φ x` of the plaquette Boltzmann weight
   (NO small-`β` hypothesis!). Applies Tychonoff compactness to the sequence of finite-volume
   free-BC expectation functionals `L_n ∈ Π f : C(LinkZ4 → G, ℝ), [-‖f‖, ‖f‖]` to obtain a
   pointwise cluster point `L`, verifies linearity, positivity, normalization, and the full
   finite-box DLR equations (for **every** finite box `[lo, lo + L]`, not just a nested sequence)
   via `localBoxExpectFree_localGibbsKernel_eq`, and invokes Mathlib's Riesz–Markov–Kakutani
   theorem (`RealRMK.rieszMeasure`) to construct a genuine Borel probability measure `μ`.
2. **Small-`β` Exact Measure Uniqueness (`unique_dlr_gibbs_measure_of_small`,
   `existsUnique_dlr_gibbs_measure_of_small`):**
   In the explicit strong-coupling window `|φ x| ≤ ε`, `84 * (2^20 * e^3 * ε) ≤ 1`, combines
   `dlr_unique_gibbs_state_of_localPlaq`, Stone–Weierstrass density of
   `localContinuousSubalgebra G` in `C(LinkZ4 → G, ℝ)`, Urysohn metrization, and
   `Measure.ext_of_integral_eq_on_compactlySupported` to prove literal measure equality `μ₁ = μ₂`
   between any two DLR probability measures (and `∫ ω, F.fn ω ∂μ = localInfExpect μ₀ φ g₀ F`).
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC

open MeasureTheory SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4)
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.SU2D4Bulk (IsBoxExhaustion)
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

noncomputable section

/-! ### 1. All-`β` Existence of a DLR Gibbs Probability Measure by Compactness -/

section AllBetaExistence

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ₀ : Measure G) [IsProbabilityMeasure μ₀]
  (φ : G × G × G × G → ℝ)

private lemma centeredBox_isBoxExhaustion :
    IsBoxExhaustion (fun n => (centeredBox n).lo) (fun n => (centeredBox n).L) :=
  ⟨fun ρ => tendsto_atBot.mpr fun b => Filter.eventually_atTop.mpr
      ⟨(-b).toNat, fun n hn => by simp only [centeredBox]; omega⟩,
   fun ρ => tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr
      ⟨b.toNat, fun n hn => by simp only [centeredBox]; omega⟩⟩

/-- Finite-volume free-BC expectation functional on all of `C(LinkZ4 → G, ℝ)` on `centeredBox n`. -/
private def finiteVolFunc (g₀ : G) (n : ℕ) (f : C(LinkZ4 → G, ℝ)) : ℝ :=
  glExpect (boxPlaqLattice (centeredBox n).L) μ₀ (boxPlaqPerturbOf φ)
    (fun U => f (extendBoxG (centeredBox n).lo U (fun _ => g₀)))

omit [T2Space G] in
private lemma finiteVolFunc_abs_le (g₀ : G) (hφ : Continuous φ) (hφPos : ∀ x, 0 < 1 + φ x)
    (n : ℕ) (f : C(LinkZ4 → G, ℝ)) : |finiteVolFunc μ₀ φ g₀ n f| ≤ ‖f‖ := by
  obtain ⟨c, hc, hLB⟩ := exists_pos_lower_bound_one_add_phi μ₀ φ hφ hφPos
  exact abs_glExpect_le_of_pos μ₀ (continuous_boxPlaqPerturbOf hφ) hc
    (fun p U => by unfold boxPlaqPerturbOf; exact hLB _)
    (f.continuous.comp (continuous_extendBoxG _ _))
    (fun U => by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f _)

omit [T2Space G] in
private lemma finiteVolFunc_add (g₀ : G) (hφ : Continuous φ) (n : ℕ)
    (f₁ f₂ : C(LinkZ4 → G, ℝ)) :
    finiteVolFunc μ₀ φ g₀ n (f₁ + f₂) =
      finiteVolFunc μ₀ φ g₀ n f₁ + finiteVolFunc μ₀ φ g₀ n f₂ := by
  unfold finiteVolFunc glExpect
  rw [← add_div, ← integral_add
    (integrable_of_continuous_glCfg _ μ₀ ((f₁.continuous.comp (continuous_extendBoxG _ _)).mul
      (continuous_glWeight _ _ (continuous_boxPlaqPerturbOf hφ))))
    (integrable_of_continuous_glCfg _ μ₀ ((f₂.continuous.comp (continuous_extendBoxG _ _)).mul
      (continuous_glWeight _ _ (continuous_boxPlaqPerturbOf hφ))))]
  refine congrArg (· / _) (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_))
  change (f₁ _ + f₂ _) * _ = _
  rw [add_mul]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] [IsProbabilityMeasure μ₀] in
private lemma finiteVolFunc_smul (g₀ : G) (n : ℕ) (c : ℝ) (f : C(LinkZ4 → G, ℝ)) :
    finiteVolFunc μ₀ φ g₀ n (c • f) = c * finiteVolFunc μ₀ φ g₀ n f := by
  unfold finiteVolFunc glExpect
  rw [← mul_div_assoc, ← integral_const_mul]
  refine congrArg (· / _) (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_))
  change (c * f _) * _ = _
  rw [mul_assoc]

omit [T2Space G] in
private lemma finiteVolFunc_nonneg (g₀ : G) (hφ : Continuous φ) (hφPos : ∀ x, 0 < 1 + φ x)
    (n : ℕ) {f : C(LinkZ4 → G, ℝ)} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ finiteVolFunc μ₀ φ g₀ n f := by
  obtain ⟨c, hc, hLB⟩ := exists_pos_lower_bound_one_add_phi μ₀ φ hφ hφPos
  unfold finiteVolFunc glExpect
  refine div_nonneg (integral_nonneg fun U => mul_nonneg (hf _)
    (Finset.prod_nonneg fun p _ => le_trans hc.le (by unfold boxPlaqPerturbOf; exact hLB _)))
    (glZ_pos_of_pos μ₀ (continuous_boxPlaqPerturbOf hφ) hc
      (fun p U => by unfold boxPlaqPerturbOf; exact hLB _)).le

omit [T2Space G] in
private lemma finiteVolFunc_one (g₀ : G) (hφ : Continuous φ) (hφPos : ∀ x, 0 < 1 + φ x) (n : ℕ) :
    finiteVolFunc μ₀ φ g₀ n 1 = 1 := by
  obtain ⟨c, hc, hLB⟩ := exists_pos_lower_bound_one_add_phi μ₀ φ hφ hφPos
  unfold finiteVolFunc glExpect
  have hNum : (∫ U : GLCfg (boxPlaqLattice (centeredBox n).L) G,
      (1 : C(LinkZ4 → G, ℝ)) (extendBoxG (centeredBox n).lo U (fun _ => g₀)) *
        glWeight (boxPlaqLattice (centeredBox n).L) (boxPlaqPerturbOf φ) U
      ∂(μGLCfg (boxPlaqLattice (centeredBox n).L) μ₀)) =
      glZ (boxPlaqLattice (centeredBox n).L) μ₀ (boxPlaqPerturbOf φ) := by
    unfold glZ
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by simp)
  rw [hNum]
  exact div_self (glZ_pos_of_pos μ₀ (continuous_boxPlaqPerturbOf hφ) hc
    (fun p U => by unfold boxPlaqPerturbOf; exact hLB _)).ne'

private lemma exists_large_near_of_mapClusterPt {X : Type*} {L : X → ℝ} {Fseq : ℕ → X → ℝ}
    (hCl : MapClusterPt L atTop Fseq) (S : Finset X) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n ≥ N, ∀ f ∈ S, |Fseq n f - L f| < δ := by
  have hMemNhds : { ψ : X → ℝ | ∀ f ∈ S, |ψ f - L f| < δ } ∈ 𝓝 L := by
    have hOpen : IsOpen (Set.pi (S : Set X) fun f => Metric.ball (L f) δ) :=
      isOpen_set_pi S.finite_toSet fun _ _ => Metric.isOpen_ball
    have hMem : L ∈ Set.pi (S : Set X) fun f => Metric.ball (L f) δ :=
      fun f _ => Metric.mem_ball_self hδ
    exact Filter.mem_of_superset (hOpen.mem_nhds hMem) fun ψ hψ f hf => by
      simpa [Metric.mem_ball, Real.dist_eq] using hψ f hf
  have hFreq : ∃ᶠ n in atTop, ∀ f ∈ S, |Fseq n f - L f| < δ :=
    mapClusterPt_iff_frequently.mp hCl _ hMemNhds
  rw [Filter.frequently_atTop] at hFreq
  exact hFreq N

/-- **All-`β` Existence of an Infinite-Volume DLR Gibbs Probability Measure (by Compactness):**
Assuming ONLY continuity and strict positivity `∀ x, 0 < 1 + φ x` of the plaquette Boltzmann
weight (valid at **every** coupling `β ≥ 0`, with NO small-`β` assumption), there exists a genuine
regular Borel probability measure `μ : Measure (LinkZ4 → G)` satisfying the DLR equations
`IsDLRGibbsMeasure μ₀ φ μ` for **every** finite 4D box `[lo, lo + L]` and every bounded continuous
local link observable `F : LocalLinkObsG G`. -/
theorem exists_dlr_gibbs_measure_of_pos (hφ : Continuous φ) (hφPos : ∀ x, 0 < 1 + φ x) :
    ∃ μ : Measure (LinkZ4 → G), IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure μ₀ φ μ := by
  classical
  obtain ⟨g₀⟩ : Nonempty G := by
    by_contra h; rw [not_nonempty_iff] at h
    have h1 : μ₀ Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1; exact zero_ne_one h1
  let K : Set (C(LinkZ4 → G, ℝ) → ℝ) :=
    Set.pi Set.univ fun f => Set.Icc (-‖f‖) ‖f‖
  have hKcomp : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hInK : ∀ᶠ n in atTop, finiteVolFunc μ₀ φ g₀ n ∈ K :=
    Filter.Eventually.of_forall fun n f _ => abs_le.mp (finiteVolFunc_abs_le μ₀ φ g₀ hφ hφPos n f)
  obtain ⟨L, _, hCl⟩ := hKcomp.exists_mapClusterPt (Filter.tendsto_principal.mpr hInK)
  have hLadd : ∀ f₁ f₂ : C(LinkZ4 → G, ℝ), L (f₁ + f₂) = L f₁ + L f₂ := fun f₁ f₂ => by
    apply eq_of_abs_sub_le_all
    intro δ hδ
    obtain ⟨n, _, hn⟩ := exists_large_near_of_mapClusterPt hCl {f₁ + f₂, f₁, f₂} 0 (by linarith : 0 < δ / 3)
    have h0 := hn (f₁ + f₂) (by simp)
    have h1 := hn f₁ (by simp)
    have h2 := hn f₂ (by simp)
    rw [finiteVolFunc_add μ₀ φ g₀ hφ n f₁ f₂] at h0
    have hEq : L (f₁ + f₂) - (L f₁ + L f₂) =
        -(finiteVolFunc μ₀ φ g₀ n f₁ + finiteVolFunc μ₀ φ g₀ n f₂ - L (f₁ + f₂)) +
        (finiteVolFunc μ₀ φ g₀ n f₁ - L f₁) + (finiteVolFunc μ₀ φ g₀ n f₂ - L f₂) := by ring
    rw [hEq]
    calc |_| ≤ |-(finiteVolFunc μ₀ φ g₀ n f₁ + finiteVolFunc μ₀ φ g₀ n f₂ - L (f₁ + f₂)) +
            (finiteVolFunc μ₀ φ g₀ n f₁ - L f₁)| + |finiteVolFunc μ₀ φ g₀ n f₂ - L f₂| := abs_add_le _ _
      _ ≤ |-(finiteVolFunc μ₀ φ g₀ n f₁ + finiteVolFunc μ₀ φ g₀ n f₂ - L (f₁ + f₂))| +
          |finiteVolFunc μ₀ φ g₀ n f₁ - L f₁| + |finiteVolFunc μ₀ φ g₀ n f₂ - L f₂| := by linarith [abs_add_le (-(finiteVolFunc μ₀ φ g₀ n f₁ + finiteVolFunc μ₀ φ g₀ n f₂ - L (f₁ + f₂))) (finiteVolFunc μ₀ φ g₀ n f₁ - L f₁)]
      _ ≤ δ := by rw [abs_neg]; linarith
  have hLsmul : ∀ (c : ℝ) (f : C(LinkZ4 → G, ℝ)), L (c • f) = c * L f := fun c f => by
    apply eq_of_abs_sub_le_all
    intro δ hδ
    have hDenPos : 0 < 2 * (1 + |c|) := by positivity
    obtain ⟨n, _, hn⟩ := exists_large_near_of_mapClusterPt hCl {c • f, f} 0 (div_pos hδ hDenPos)
    have h1 := hn (c • f) (by simp)
    have h2 := hn f (by simp)
    rw [finiteVolFunc_smul μ₀ φ g₀ n c f] at h1
    have hEq : L (c • f) - c * L f =
        -(c * finiteVolFunc μ₀ φ g₀ n f - L (c • f)) + c * (finiteVolFunc μ₀ φ g₀ n f - L f) := by ring
    rw [hEq]
    have hBound1 : |c * finiteVolFunc μ₀ φ g₀ n f - L (c • f)| < δ / 2 :=
      h1.trans_le (div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith [abs_nonneg c]))
    have hBound2 : |c| * |finiteVolFunc μ₀ φ g₀ n f - L f| ≤ δ / 2 := by
      have hle : |c| * |finiteVolFunc μ₀ φ g₀ n f - L f| ≤ |c| * (δ / (2 * (1 + |c|))) :=
        mul_le_mul_of_nonneg_left h2.le (abs_nonneg c)
      refine hle.trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ hDenPos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg c]
    calc |_| ≤ |-(c * finiteVolFunc μ₀ φ g₀ n f - L (c • f))| + |c * (finiteVolFunc μ₀ φ g₀ n f - L f)| := abs_add_le _ _
      _ = |c * finiteVolFunc μ₀ φ g₀ n f - L (c • f)| + |c| * |finiteVolFunc μ₀ φ g₀ n f - L f| := by rw [abs_neg, abs_mul]
      _ ≤ δ := by linarith
  have hLnn : ∀ f : C(LinkZ4 → G, ℝ), (∀ ω, 0 ≤ f ω) → 0 ≤ L f := fun f hf => by
    by_contra hNeg; push Not at hNeg
    obtain ⟨n, _, hn⟩ := exists_large_near_of_mapClusterPt hCl {f} 0 (neg_pos.mpr hNeg)
    have h1 := (abs_lt.mp (hn f (by simp))).2
    have h2 := finiteVolFunc_nonneg μ₀ φ g₀ hφ hφPos n hf
    linarith
  have hLone : L 1 = 1 := by
    apply eq_of_abs_sub_le_all
    intro δ hδ
    obtain ⟨n, _, hn⟩ := exists_large_near_of_mapClusterPt hCl {1} 0 hδ
    have h1 := hn 1 (by simp)
    rw [finiteVolFunc_one μ₀ φ g₀ hφ hφPos n, abs_sub_comm] at h1
    exact h1.le
  let Λ : CompactlySupportedContinuousMap (LinkZ4 → G) ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun f => L f.toContinuousMap
      map_add' := fun f₁ f₂ => hLadd f₁.toContinuousMap f₂.toContinuousMap
      map_smul' := fun c f => by
        have hEq : (c • f).toContinuousMap = c • f.toContinuousMap := by ext ω; rfl
        simpa only [RingHom.id_apply, smul_eq_mul, hEq] using hLsmul c f.toContinuousMap
      monotone' := fun f₁ f₂ hle => by
        dsimp only
        have hEq : f₂.toContinuousMap = f₁.toContinuousMap + (f₂ - f₁).toContinuousMap := by ext ω; simp
        rw [hEq, hLadd]
        linarith [hLnn (f₂ - f₁).toContinuousMap fun ω => sub_nonneg.mpr (hle ω)] }
  let μ : Measure (LinkZ4 → G) := RealRMK.rieszMeasure Λ
  have _ : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hInt : ∀ f : C(LinkZ4 → G, ℝ), ∫ ω, f ω ∂μ = L f := fun f =>
    RealRMK.integral_rieszMeasure Λ ⟨f, HasCompactSupport.of_compactSpace _⟩
  have hProb : IsProbabilityMeasure μ := by
    have h1 := hInt 1
    rw [hLone] at h1
    change (∫ _ : LinkZ4 → G, (1 : ℝ) ∂μ) = 1 at h1
    rw [integral_const, smul_eq_mul, mul_one] at h1
    change (μ Set.univ).toReal = 1 at h1
    refine ⟨?_⟩
    have hFin : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    rw [← ENNReal.ofReal_toReal hFin, h1, ENNReal.ofReal_one]
  refine ⟨μ, hProb, fun lo L_box F => ?_⟩
  let fF : C(LinkZ4 → G, ℝ) := ⟨F.fn, F.cont⟩
  let KF := localGibbsKernelObs μ₀ φ hφ hφPos lo L_box F
  let fK : C(LinkZ4 → G, ℝ) := ⟨KF.fn, KF.cont⟩
  rw [show (∫ ω, F.fn ω ∂μ) = L fF from hInt fF,
      show (∫ ω, localGibbsKernel μ₀ φ lo L_box F ω ∂μ) = L fK from hInt fK]
  have hEvBox : ∀ᶠ n : ℕ in atTop, BoxLe lo L_box (centeredBox n).lo (centeredBox n).L := by
    have hLo := fun ρ => (tendsto_atBot.mp (centeredBox_isBoxExhaustion.1 ρ)) (lo ρ)
    have hHi := fun ρ => (tendsto_atTop.mp (centeredBox_isBoxExhaustion.2 ρ)) (lo ρ + (L_box ρ : ℤ))
    filter_upwards [hLo 0, hLo 1, hLo 2, hLo 3, hHi 0, hHi 1, hHi 2, hHi 3] with
      n l0 l1 l2 l3 u0 u1 u2 u3 ρ
    fin_cases ρ <;> exact ⟨by assumption, by assumption⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hEvBox
  apply eq_of_abs_sub_le_all
  intro δ hδ
  obtain ⟨n, hnN, hn⟩ := exists_large_near_of_mapClusterPt hCl {fF, fK} N₀ (half_pos hδ)
  have h1 := hn fF (by simp)
  have h2 := hn fK (by simp)
  have hTower : finiteVolFunc μ₀ φ g₀ n fK = finiteVolFunc μ₀ φ g₀ n fF :=
    localBoxExpectFree_localGibbsKernel_eq μ₀ φ g₀ hφ hφPos (hN₀ n hnN) F
  rw [hTower] at h2
  calc |L fF - L fK|
      = |(L fF - finiteVolFunc μ₀ φ g₀ n fF) + (finiteVolFunc μ₀ φ g₀ n fF - L fK)| := by ring_nf
    _ ≤ |L fF - finiteVolFunc μ₀ φ g₀ n fF| + |finiteVolFunc μ₀ φ g₀ n fF - L fK| := abs_add_le _ _
    _ ≤ δ := by rw [abs_sub_comm (L fF)]; linarith

end AllBetaExistence

/-! ### 2. Stone–Weierstrass Density & Small-`β` Exact Measure Uniqueness -/

section SmallBetaUniqueness

/-- The `ℝ`-subalgebra of `C(LinkZ4 → G, ℝ)` consisting of continuous functions depending on
only finitely many links. -/
def localContinuousSubalgebra (G : Type*) [TopologicalSpace G] :
    Subalgebra ℝ C(LinkZ4 → G, ℝ) where
  carrier := { f : C(LinkZ4 → G, ℝ) | ∃ S : Finset LinkZ4, ∀ ω₁ ω₂, (∀ e ∈ S, ω₁ e = ω₂ e) → f ω₁ = f ω₂ }
  mul_mem' := by
    rintro f g ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
    classical
    exact ⟨S₁ ∪ S₂, fun ω₁ ω₂ h => congrArg₂ (· * ·)
      (h₁ ω₁ ω₂ fun e he => h e (Finset.mem_union_left _ he))
      (h₂ ω₁ ω₂ fun e he => h e (Finset.mem_union_right _ he))⟩
  add_mem' := by
    rintro f g ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
    classical
    exact ⟨S₁ ∪ S₂, fun ω₁ ω₂ h => congrArg₂ (· + ·)
      (h₁ ω₁ ω₂ fun e he => h e (Finset.mem_union_left _ he))
      (h₂ ω₁ ω₂ fun e he => h e (Finset.mem_union_right _ he))⟩
  algebraMap_mem' _ := ⟨∅, fun _ _ _ => rfl⟩

lemma localContinuousSubalgebra_separatesPoints {G : Type*} [TopologicalSpace G]
    [CompactSpace G] [T2Space G] :
    (localContinuousSubalgebra G).SeparatesPoints := by
  intro ω₁ ω₂ hne
  have hDiff : ∃ e : LinkZ4, ω₁ e ≠ ω₂ e := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨e, he⟩ := hDiff
  obtain ⟨h, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := ω₁ e)) (isClosed_singleton (x := ω₂ e))
    (Set.disjoint_singleton.mpr he)
  let f : C(LinkZ4 → G, ℝ) := ⟨fun ω => h (ω e), h.continuous.comp (continuous_apply e)⟩
  refine ⟨f, ⟨f, ⟨{e}, fun u v huv => congrArg h (huv e (Finset.mem_singleton_self e))⟩, rfl⟩, ?_⟩
  change h (ω₁ e) ≠ h (ω₂ e)
  rw [h0 rfl, h1 rfl]; exact zero_ne_one

lemma localContinuousSubalgebra_dense {G : Type*} [TopologicalSpace G]
    [CompactSpace G] [T2Space G] :
    (localContinuousSubalgebra G).topologicalClosure = ⊤ :=
  ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (localContinuousSubalgebra G) localContinuousSubalgebra_separatesPoints

/-- Convert any `f ∈ localContinuousSubalgebra G` into a `LocalLinkObsG G`. -/
def localObsOfMem {G : Type*} [TopologicalSpace G] [CompactSpace G]
    {f : C(LinkZ4 → G, ℝ)} (hf : f ∈ localContinuousSubalgebra G) :
    LocalLinkObsG G where
  fn := f
  supp := Classical.choose hf
  bound := ‖f‖
  bound_nonneg := norm_nonneg f
  abs_le_bound ω := by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ω
  dep := Classical.choose_spec hf
  cont := f.continuous

private lemma mem_closure_localContinuousSubalgebra {G : Type*} [TopologicalSpace G]
    [CompactSpace G] [T2Space G] (f : C(LinkZ4 → G, ℝ)) :
    f ∈ closure (localContinuousSubalgebra G : Set C(LinkZ4 → G, ℝ)) := by
  have hMem : f ∈ (localContinuousSubalgebra G).topologicalClosure := by
    rw [localContinuousSubalgebra_dense]; exact Algebra.mem_top
  exact hMem

/-- Choose a sequence in `localContinuousSubalgebra G` converging uniformly to `f : C(LinkZ4 → G, ℝ)`. -/
private def approxLocalSeq {G : Type*} [TopologicalSpace G] [CompactSpace G] [T2Space G]
    (f : C(LinkZ4 → G, ℝ)) (n : ℕ) :
    { g : C(LinkZ4 → G, ℝ) // g ∈ localContinuousSubalgebra G } := by
  have hEx := Metric.mem_closure_iff.mp (mem_closure_localContinuousSubalgebra f)
    (1 / ((n : ℝ) + 1)) (by positivity)
  exact ⟨Classical.choose hEx, (Classical.choose_spec hEx).1⟩

private lemma tendsto_approxLocalSeq {G : Type*} [TopologicalSpace G] [CompactSpace G] [T2Space G]
    (f : C(LinkZ4 → G, ℝ)) :
    Tendsto (fun n => (approxLocalSeq f n).1) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn => ?_⟩
  have hEx := Metric.mem_closure_iff.mp (mem_closure_localContinuousSubalgebra f)
    (1 / ((n : ℝ) + 1)) (by positivity)
  have hDist : dist f (approxLocalSeq f n).1 < 1 / ((n : ℝ) + 1) := (Classical.choose_spec hEx).2
  rw [dist_comm] at hDist
  have hMono : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  exact hDist.trans_le (hMono.trans hN.le)

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ₀ : Measure G) [IsProbabilityMeasure μ₀]
  (φ : G × G × G × G → ℝ)

/-- **Small-`β` Exact Measure Uniqueness:** In the explicit strong-coupling window
`|φ x| ≤ ε`, `84 * (2 ^ 20 * e ^ 3 * ε) ≤ 1`, any two Borel probability measures `μ₁, μ₂` on
`LinkZ4 → G` satisfying `IsDLRGibbsMeasure μ₀ φ` are **literally equal** (`μ₁ = μ₂`). -/
theorem unique_dlr_gibbs_measure_of_small (hφ : Continuous φ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hφB : ∀ x, |φ x| ≤ ε) (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {μ₁ μ₂ : Measure (LinkZ4 → G)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hDLR₁ : IsDLRGibbsMeasure μ₀ φ μ₁) (hDLR₂ : IsDLRGibbsMeasure μ₀ φ μ₂) :
    μ₁ = μ₂ := by
  have _ : TopologicalSpace.MetrizableSpace (LinkZ4 → G) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  let _ := TopologicalSpace.metrizableSpaceMetric (LinkZ4 → G)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have hContInt : ∀ (μ : Measure (LinkZ4 → G)) [IsProbabilityMeasure μ],
      Continuous (fun g : C(LinkZ4 → G, ℝ) => ∫ ω, g ω ∂μ) := fun μ _ => by
    rw [Metric.continuous_iff]
    intro g δ hδ
    refine ⟨δ, hδ, fun h hh => ?_⟩
    rw [Real.dist_eq, ← integral_sub
      (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    calc |∫ ω, (h ω - g ω) ∂μ| = ‖∫ ω, (h ω - g ω) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖h ω - g ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, ‖h - g‖ ∂μ := integral_mono
          ((h.continuous.sub g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm
          (integrable_const _) (fun ω => ContinuousMap.norm_coe_le_norm (h - g) ω)
      _ = ‖h - g‖ := by simp
      _ = dist h g := (dist_eq_norm h g).symm
      _ < δ := hh
  have hAgreeLocal : ∀ g ∈ localContinuousSubalgebra G, ∫ ω, g ω ∂μ₁ = ∫ ω, g ω ∂μ₂ := fun g hg =>
    dlr_gibbs_measures_agree_on_localObs μ₀ φ hφ hε0 hφB hSmall centeredBox_isBoxExhaustion
      μ₁ μ₂ (localObsOfMem hg)
      (fun k => hDLR₁ (centeredBox k).lo (centeredBox k).L (localObsOfMem hg))
      (fun k => hDLR₂ (centeredBox k).lo (centeredBox k).L (localObsOfMem hg))
  have hT₁ : Tendsto (fun n => ∫ ω, (approxLocalSeq f.toContinuousMap n).1 ω ∂μ₁)
      atTop (𝓝 (∫ ω, f ω ∂μ₁)) :=
    (hContInt μ₁).continuousAt.tendsto.comp (tendsto_approxLocalSeq f.toContinuousMap)
  have hT₂ : Tendsto (fun n => ∫ ω, (approxLocalSeq f.toContinuousMap n).1 ω ∂μ₂)
      atTop (𝓝 (∫ ω, f ω ∂μ₂)) :=
    (hContInt μ₂).continuousAt.tendsto.comp (tendsto_approxLocalSeq f.toContinuousMap)
  exact tendsto_nhds_unique hT₁ (hT₂.congr fun n => (hAgreeLocal _ (approxLocalSeq _ n).2).symm)

/-- **Combined Small-`β` Existence & Exact Measure Uniqueness:** Combines all-`β` existence
(`exists_dlr_gibbs_measure_of_pos`, using `0 < 1 - ε ≤ 1 + φ x`) with small-`β` uniqueness
(`unique_dlr_gibbs_measure_of_small`). -/
theorem existsUnique_dlr_gibbs_measure_of_small (hφ : Continuous φ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hφB : ∀ x, |φ x| ≤ ε) (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1) :
    ∃! μ : Measure (LinkZ4 → G), IsProbabilityMeasure μ ∧ IsDLRGibbsMeasure μ₀ φ μ := by
  have hφPos : ∀ x, 0 < 1 + φ x := fun x => by
    have hlt := eps_lt_one_of_small hSmall
    linarith [(abs_le.mp (hφB x)).1]
  obtain ⟨μ, hProb, hDLR⟩ := exists_dlr_gibbs_measure_of_pos μ₀ φ hφ hφPos
  refine ⟨μ, ⟨hProb, hDLR⟩, ?_⟩
  rintro ν ⟨hProbν, hDLRν⟩
  exact unique_dlr_gibbs_measure_of_small μ₀ φ hφ hε0 hφB hSmall hDLRν hDLR

omit [T2Space G] in
/-- In the small-`β` window, EVERY DLR Gibbs probability measure integrates every local link
observable `F : LocalLinkObsG G` to `localInfExpect μ₀ φ g₀ F`. -/
theorem integral_dlr_gibbs_measure_eq_localInfExpect_of_small (g₀ : G) (hφ : Continuous φ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hφB : ∀ x, |φ x| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {μ : Measure (LinkZ4 → G)} [IsProbabilityMeasure μ]
    (hDLR : IsDLRGibbsMeasure μ₀ φ μ) (F : LocalLinkObsG G) :
    ∫ ω, F.fn ω ∂μ = localInfExpect μ₀ φ g₀ F :=
  dlr_unique_gibbs_state_of_localPlaq μ₀ φ g₀ hφ hε0 hφB hSmall centeredBox_isBoxExhaustion μ F
    (fun k => hDLR (centeredBox k).lo (centeredBox k).L F)

end SmallBetaUniqueness

end
end SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC
