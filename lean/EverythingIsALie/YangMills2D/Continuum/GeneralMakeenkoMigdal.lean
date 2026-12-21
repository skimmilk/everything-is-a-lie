/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.CrossingLeibniz
import EverythingIsALie.YangMills2D.Continuum.MakeenkoMigdal

/-!
# General Planar-Graph Makeenko–Migdal Loop Equations for All `SU(N)` (`N ≥ 2`) and `U(N)` (`N ≥ 1`)

Establishes the exact continuum 2D Yang–Mills Makeenko–Migdal loop equations at any simple
four-face crossing in an arbitrary planar graph for every gauge group `SU(N)` (`N ≥ 2`) and
`U(N)` (`N ≥ 1`):
1. `makeenko_migdal_suN_general_crossing`: `(∂_{A₁} - ∂_{A₂} + ∂_{A₃} - ∂_{A₄}) E_cross = E_split - (1/N) E_cross`
   for any four face areas `A₁, A₂, A₃, A₄ > 0` and any Borel probability measure `ν` on `(CompactSU N)⁶`.
2. `makeenko_migdal_uN_general_crossing`: `(∂_{A₁} - ∂_{A₂} + ∂_{A₃} - ∂_{A₄}) E_cross = E_split`
   for any four face areas `A₁, A₂, A₃, A₄ > 0` and any Borel probability measure `ν` on `(CompactU N)⁶`.
3. Concrete all-`N` `SU(N)` disjoint figure-eight Makeenko–Migdal check (`makeenko_migdal_suN_disjoint_fig8`),
   `N = 2` agreement with `YangMills2DMakeenkoMigdal` (`suNDisjointFig8Loop_two_eq_su2`), exact all-`N`
   `U(N)` fundamental Wilson loop area law (`uN_wilsonLoop_fund_trace`), and
   `yang_mills_2d_general_makeenko_migdal_master`.
-/

namespace EverythingIsALie.YangMills2D.GeneralMakeenkoMigdal
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter Topology
open EverythingIsALie.Lie EverythingIsALie.CompactLie.LieGeneralHaar
open EverythingIsALie.YangMills2D.FierzIdentities
open EverythingIsALie.YangMills2D.CompactGroup EverythingIsALie.YangMills2D.SUN
open EverythingIsALie.YangMills2D.AbelianContinuum
open EverythingIsALie.YangMills2D.LieGroupHeatEquation
open EverythingIsALie.YangMills2D.UNHeatEquation

noncomputable section
/-- General planar-graph crossing Wilson-loop expectation on `CompactSU N` (`N ≥ 2`), averaged over
any Borel probability measure `ν` on `(CompactSU N)⁶`. -/
def suNCrossingExpect (N : ℕ) (hN : 2 ≤ N) (A₁ A₂ A₃ A₄ : ℝ) (ν : Measure (ExtConfig (CompactSU N))) : ℂ :=
  let μ := suNHaarMeasure N; let K := heatKernelG (suNYM2DSystem N hN)
  ∫ p : ExtConfig (CompactSU N) × EdgeConfig (CompactSU N),
    (K A₁ (p.2.1 * p.1.1 * p.2.2.1⁻¹) * K A₂ (p.2.2.1 * p.1.2.1 * p.2.2.2.1⁻¹) *
     K A₃ (p.2.2.2.1 * p.1.2.2.1 * p.2.2.2.2⁻¹) * K A₄ (p.2.2.2.2 * p.1.2.2.2.1 * p.2.1⁻¹)) *
      ((p.2.2.2.1 * p.1.2.2.2.2.1 * p.2.2.1⁻¹).1 * (p.2.2.2.2 * p.1.2.2.2.2.2 * p.2.1⁻¹).1).trace
    ∂(ν.prod (μ.prod (μ.prod (μ.prod μ))))

/-- Corresponding split-loop expectation `⟨Tr(L₁) Tr(L₂)⟩` on `CompactSU N` (`N ≥ 2`). -/
def suNSplitExpect (N : ℕ) (hN : 2 ≤ N) (A₁ A₂ A₃ A₄ : ℝ) (ν : Measure (ExtConfig (CompactSU N))) : ℂ :=
  let μ := suNHaarMeasure N; let K := heatKernelG (suNYM2DSystem N hN)
  ∫ p : ExtConfig (CompactSU N) × EdgeConfig (CompactSU N),
    (K A₁ (p.2.1 * p.1.1 * p.2.2.1⁻¹) * K A₂ (p.2.2.1 * p.1.2.1 * p.2.2.2.1⁻¹) *
     K A₃ (p.2.2.2.1 * p.1.2.2.1 * p.2.2.2.2⁻¹) * K A₄ (p.2.2.2.2 * p.1.2.2.2.1 * p.2.1⁻¹)) *
      ((p.2.2.2.1 * p.1.2.2.2.2.1 * p.2.2.1⁻¹).1.trace * (p.2.2.2.2 * p.1.2.2.2.2.2 * p.2.1⁻¹).1.trace)
    ∂(ν.prod (μ.prod (μ.prod (μ.prod μ))))

private lemma suN_heatKernel_hd1 {N : ℕ} (hN : 2 ≤ N) {A : ℝ} (hA : 0 < A) (a : SUNGenIdx N) (U : CompactSU N) (s : ℝ) :
    HasDerivAt (fun t => heatKernelG (suNYM2DSystem N hN) A (U * suNExp N a t))
      (suNLeftDeriv N a (heatKernelG (suNYM2DSystem N hN) A) (U * suNExp N a s)) s :=
  hasDerivAt_shift_of_zero (suNExp_add N a) (fun V =>
    let h := hasDerivAt_suN_heatKernel_leftDeriv hN hA a V 0
    h.congr_deriv h.deriv.symm) U s

private lemma suN_heatKernel_hd2 {N : ℕ} (hN : 2 ≤ N) {A : ℝ} (hA : 0 < A) (a : SUNGenIdx N) (U : CompactSU N) (s : ℝ) :
    HasDerivAt (fun t => suNLeftDeriv N a (heatKernelG (suNYM2DSystem N hN) A) (U * suNExp N a t))
      (suNLeftDeriv N a (suNLeftDeriv N a (heatKernelG (suNYM2DSystem N hN) A)) (U * suNExp N a s)) s :=
  hasDerivAt_shift_of_zero (suNExp_add N a) (fun V =>
    let h := hasDerivAt_suN_heatKernel_leftDeriv_second hN hA a V 0
    h.congr_deriv h.deriv.symm) U s

private lemma makeenko_migdal_general_of_leibniz_sub {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ]
    (K ΔK : ℝ → G → ℂ) (hK : ∀ s > 0, Continuous (K s)) (hΔK : ∀ s > 0, Continuous (ΔK s))
    (hdK : ∀ s > 0, ∀ g, HasDerivAt (fun r => K r g) (ΔK s g) s)
    (hbd : ∀ t₀ > 0, ∃ M : ℝ, ∀ s ≥ t₀, ∀ g, ‖ΔK s g‖ ≤ M)
    (W Sp : ExtConfig G × EdgeConfig G → ℂ) (hcW : Continuous W) (hcSp : Continuous Sp) (c : ℂ)
    {A₁ A₂ A₃ A₄ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄)
    (hleib : ∀ ext : ExtConfig G,
      ∫ e : EdgeConfig G, (ΔK A₁ (e.1 * ext.1 * e.2.1⁻¹) * K A₂ (e.2.1 * ext.2.1 * e.2.2.1⁻¹) *
        K A₃ (e.2.2.1 * ext.2.2.1 * e.2.2.2⁻¹) * K A₄ (e.2.2.2 * ext.2.2.2.1 * e.1⁻¹) -
        K A₁ (e.1 * ext.1 * e.2.1⁻¹) * ΔK A₂ (e.2.1 * ext.2.1 * e.2.2.1⁻¹) *
        K A₃ (e.2.2.1 * ext.2.2.1 * e.2.2.2⁻¹) * K A₄ (e.2.2.2 * ext.2.2.2.1 * e.1⁻¹) +
        K A₁ (e.1 * ext.1 * e.2.1⁻¹) * K A₂ (e.2.1 * ext.2.1 * e.2.2.1⁻¹) *
        ΔK A₃ (e.2.2.1 * ext.2.2.1 * e.2.2.2⁻¹) * K A₄ (e.2.2.2 * ext.2.2.2.1 * e.1⁻¹) -
        K A₁ (e.1 * ext.1 * e.2.1⁻¹) * K A₂ (e.2.1 * ext.2.1 * e.2.2.1⁻¹) *
        K A₃ (e.2.2.1 * ext.2.2.1 * e.2.2.2⁻¹) * ΔK A₄ (e.2.2.2 * ext.2.2.2.1 * e.1⁻¹)) * W (ext, e)
        ∂(μ.prod (μ.prod (μ.prod μ))) =
      ∫ e : EdgeConfig G, (K A₁ (e.1 * ext.1 * e.2.1⁻¹) * K A₂ (e.2.1 * ext.2.1 * e.2.2.1⁻¹) *
        K A₃ (e.2.2.1 * ext.2.2.1 * e.2.2.2⁻¹) * K A₄ (e.2.2.2 * ext.2.2.2.1 * e.1⁻¹)) * (Sp (ext, e) - c * W (ext, e))
        ∂(μ.prod (μ.prod (μ.prod μ))))
    (ν : Measure (ExtConfig G)) [IsProbabilityMeasure ν] :
    let m := ν.prod (μ.prod (μ.prod (μ.prod μ)))
    let E (a₁ a₂ a₃ a₄ : ℝ) := ∫ p : ExtConfig G × EdgeConfig G,
      (K a₁ (p.2.1 * p.1.1 * p.2.2.1⁻¹) * K a₂ (p.2.2.1 * p.1.2.1 * p.2.2.2.1⁻¹) *
       K a₃ (p.2.2.2.1 * p.1.2.2.1 * p.2.2.2.2⁻¹) * K a₄ (p.2.2.2.2 * p.1.2.2.2.1 * p.2.1⁻¹)) * W p ∂m
    deriv (fun a => E a A₂ A₃ A₄) A₁ - deriv (fun a => E A₁ a A₃ A₄) A₂ +
    deriv (fun a => E A₁ A₂ a A₄) A₃ - deriv (fun a => E A₁ A₂ A₃ a) A₄ =
      (∫ p : ExtConfig G × EdgeConfig G,
        (K A₁ (p.2.1 * p.1.1 * p.2.2.1⁻¹) * K A₂ (p.2.2.1 * p.1.2.1 * p.2.2.2.1⁻¹) *
         K A₃ (p.2.2.2.1 * p.1.2.2.1 * p.2.2.2.2⁻¹) * K A₄ (p.2.2.2.2 * p.1.2.2.2.1 * p.2.1⁻¹)) * Sp p ∂m) -
      c * E A₁ A₂ A₃ A₄ := by
  have hmain := makeenko_migdal_general_of_leibniz μ K ΔK hK hΔK hdK hbd W (fun p => Sp p - c * W p)
    hcW (hcSp.sub (continuous_const.mul hcW)) hA₁ hA₂ hA₃ hA₄ hleib ν
  refine hmain.trans ?_
  let m := ν.prod (μ.prod (μ.prod (μ.prod μ)))
  let K4 (p : ExtConfig G × EdgeConfig G) :=
    K A₁ (p.2.1 * p.1.1 * p.2.2.1⁻¹) * K A₂ (p.2.2.1 * p.1.2.1 * p.2.2.2.1⁻¹) *
    K A₃ (p.2.2.2.1 * p.1.2.2.1 * p.2.2.2.2⁻¹) * K A₄ (p.2.2.2.2 * p.1.2.2.2.1 * p.2.1⁻¹)
  have hcK4 : Continuous K4 :=
    ((((hK A₁ hA₁).comp (((continuous_fst.comp continuous_snd).mul (continuous_fst.comp continuous_fst)).mul (continuous_fst.comp (continuous_snd.comp continuous_snd)).inv)).mul
      ((hK A₂ hA₂).comp (((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul (continuous_fst.comp (continuous_snd.comp continuous_fst))).mul (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).inv))).mul
      ((hK A₃ hA₃).comp (((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).mul (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))).mul (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).inv))).mul
      ((hK A₄ hA₄).comp (((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).mul (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))))).mul (continuous_fst.comp continuous_snd).inv))
  have hfSp : Integrable (fun p => K4 p * Sp p) m := (hcK4.mul hcSp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfW : Integrable (fun p => c * (K4 p * W p)) m := (continuous_const.mul (hcK4.mul hcW)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∫ p, K4 p * (Sp p - c * W p) ∂m = (∫ p, K4 p * Sp p ∂m) - c * ∫ p, K4 p * W p ∂m
  rw [← integral_const_mul, ← integral_sub hfSp hfW]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)

private lemma suN_heatKernel_laplacian_bound {N : ℕ} (hN : 2 ≤ N) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ M : ℝ, ∀ s ≥ t₀, ∀ U : CompactSU N,
      ‖suNGroupLaplacian N (heatKernelG (suNYM2DSystem N hN) s) U‖ ≤ M :=
  ⟨_, fun _ hs U => suN_heatKernel_laplacian_norm_le hN ht₀ hs U⟩

private lemma suN_heatKernel_crossing_leibniz {N : ℕ} (hN : 2 ≤ N)
    {A₁ A₂ A₃ A₄ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄)
    (ext : ExtConfig (CompactSU N)) :
    let K := heatKernelG (suNYM2DSystem N hN)
    let μ := suNHaarMeasure N; let μ4 := μ.prod (μ.prod (μ.prod μ))
    ∫ e : EdgeConfig (CompactSU N),
      (suNGroupLaplacian N (K A₁) (e.1 * ext.1 * e.2.1⁻¹) * K A₂ (e.2.1 * ext.2.1 * e.2.2.1⁻¹) *
       K A₃ (e.2.2.1 * ext.2.2.1 * e.2.2.2⁻¹) * K A₄ (e.2.2.2 * ext.2.2.2.1 * e.1⁻¹) -
       K A₁ (e.1 * ext.1 * e.2.1⁻¹) * suNGroupLaplacian N (K A₂) (e.2.1 * ext.2.1 * e.2.2.1⁻¹) *
       K A₃ (e.2.2.1 * ext.2.2.1 * e.2.2.2⁻¹) * K A₄ (e.2.2.2 * ext.2.2.2.1 * e.1⁻¹) +
       K A₁ (e.1 * ext.1 * e.2.1⁻¹) * K A₂ (e.2.1 * ext.2.1 * e.2.2.1⁻¹) *
       suNGroupLaplacian N (K A₃) (e.2.2.1 * ext.2.2.1 * e.2.2.2⁻¹) * K A₄ (e.2.2.2 * ext.2.2.2.1 * e.1⁻¹) -
       K A₁ (e.1 * ext.1 * e.2.1⁻¹) * K A₂ (e.2.1 * ext.2.1 * e.2.2.1⁻¹) *
       K A₃ (e.2.2.1 * ext.2.2.1 * e.2.2.2⁻¹) * suNGroupLaplacian N (K A₄) (e.2.2.2 * ext.2.2.2.1 * e.1⁻¹)) *
        ((e.2.2.1 * ext.2.2.2.2.1 * e.2.1⁻¹).1 * (e.2.2.2 * ext.2.2.2.2.2 * e.1⁻¹).1).trace ∂μ4 =
      ∫ e : EdgeConfig (CompactSU N),
        (K A₁ (e.1 * ext.1 * e.2.1⁻¹) * K A₂ (e.2.1 * ext.2.1 * e.2.2.1⁻¹) *
         K A₃ (e.2.2.1 * ext.2.2.1 * e.2.2.2⁻¹) * K A₄ (e.2.2.2 * ext.2.2.2.1 * e.1⁻¹)) *
          ((e.2.2.1 * ext.2.2.2.2.1 * e.2.1⁻¹).1.trace * (e.2.2.2 * ext.2.2.2.2.2 * e.1⁻¹).1.trace -
            (1 / (N : ℂ)) * ((e.2.2.1 * ext.2.2.2.2.1 * e.2.1⁻¹).1 * (e.2.2.2 * ext.2.2.2.2.2 * e.1⁻¹).1).trace) ∂μ4 :=
  suN_crossing_leibniz_fierz hN
    (heatKernelG (suNYM2DSystem N hN) A₁) (heatKernelG (suNYM2DSystem N hN) A₂)
    (heatKernelG (suNYM2DSystem N hN) A₃) (heatKernelG (suNYM2DSystem N hN) A₄)
    (continuous_heatKernelG (suNYM2DSystem N hN) hA₁) (continuous_heatKernelG (suNYM2DSystem N hN) hA₂)
    (continuous_heatKernelG (suNYM2DSystem N hN) hA₃) (continuous_heatKernelG (suNYM2DSystem N hN) hA₄)
    (fun V W => heatKernelG_conj (suNYM2DSystem N hN) A₁ W V)
    (fun V W => heatKernelG_conj (suNYM2DSystem N hN) A₂ W V)
    (fun V W => heatKernelG_conj (suNYM2DSystem N hN) A₃ W V)
    (fun V W => heatKernelG_conj (suNYM2DSystem N hN) A₄ W V)
    (continuous_suNLeftDeriv_heatKernel hN hA₁) (continuous_suNLeftDeriv_heatKernel hN hA₂)
    (continuous_suNLeftDeriv_heatKernel hN hA₃) (continuous_suNLeftDeriv_heatKernel hN hA₄)
    (continuous_suNLeftDeriv2_heatKernel hN hA₁) (continuous_suNLeftDeriv2_heatKernel hN hA₂)
    (continuous_suNLeftDeriv2_heatKernel hN hA₃) (continuous_suNLeftDeriv2_heatKernel hN hA₄)
    (suN_heatKernel_hd1 hN hA₁) (suN_heatKernel_hd1 hN hA₂) (suN_heatKernel_hd1 hN hA₃) (suN_heatKernel_hd1 hN hA₄)
    (suN_heatKernel_hd2 hN hA₁) (suN_heatKernel_hd2 hN hA₂) (suN_heatKernel_hd2 hN hA₃) (suN_heatKernel_hd2 hN hA₄)
    ext.1 ext.2.1 ext.2.2.1 ext.2.2.2.1 ext.2.2.2.2.1 ext.2.2.2.2.2

/-- **General Planar-Graph Makeenko–Migdal Loop Equation for ALL `SU(N)` (`N ≥ 2`):**
`(∂_{A₁} - ∂_{A₂} + ∂_{A₃} - ∂_{A₄}) E_cross = E_split - (1 / N) E_cross` for any four face areas
`A₁, A₂, A₃, A₄ > 0` and any Borel probability measure `ν` on `(CompactSU N)⁶`. -/
theorem makeenko_migdal_suN_general_crossing {N : ℕ} (hN : 2 ≤ N)
    {A₁ A₂ A₃ A₄ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄)
    (ν : Measure (ExtConfig (CompactSU N))) [IsProbabilityMeasure ν] :
    deriv (fun a => suNCrossingExpect N hN a A₂ A₃ A₄ ν) A₁ -
    deriv (fun a => suNCrossingExpect N hN A₁ a A₃ A₄ ν) A₂ +
    deriv (fun a => suNCrossingExpect N hN A₁ A₂ a A₄ ν) A₃ -
    deriv (fun a => suNCrossingExpect N hN A₁ A₂ A₃ a ν) A₄ =
      suNSplitExpect N hN A₁ A₂ A₃ A₄ ν - (1 / (N : ℂ)) * suNCrossingExpect N hN A₁ A₂ A₃ A₄ ν := by
  let L₁ (p : ExtConfig (CompactSU N) × EdgeConfig (CompactSU N)) := p.2.2.2.1 * p.1.2.2.2.2.1 * p.2.2.1⁻¹
  let L₂ (p : ExtConfig (CompactSU N) × EdgeConfig (CompactSU N)) := p.2.2.2.2 * p.1.2.2.2.2.2 * p.2.1⁻¹
  have hval : Continuous fun X : CompactSU N => X.1 := continuous_subtype_val
  have hcL₁ : Continuous fun p => (L₁ p).1 := hval.comp
    (((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).mul
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))))).mul
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).inv)
  have hcL₂ : Continuous fun p => (L₂ p).1 := hval.comp
    (((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).mul
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))))).mul
      (continuous_fst.comp continuous_snd).inv)
  have hcTr (M : ExtConfig (CompactSU N) × EdgeConfig (CompactSU N) → Matrix (Fin N) (Fin N) ℂ) (hM : Continuous M) :
      Continuous fun p => (M p).trace := continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hM)
  exact makeenko_migdal_general_of_leibniz_sub (suNHaarMeasure N) (heatKernelG (suNYM2DSystem N hN))
    (fun s => suNGroupLaplacian N (heatKernelG (suNYM2DSystem N hN) s))
    (fun s hs => continuous_heatKernelG (suNYM2DSystem N hN) hs)
    (fun s hs => continuous_finsetSum _ fun a _ => continuous_suNLeftDeriv2_heatKernel hN hs a)
    (fun s hs U => hasDerivAt_suN_heatKernel_eq_laplacian hN hs U)
    (fun _ ht₀ => suN_heatKernel_laplacian_bound hN ht₀)
    (fun p => ((L₁ p).1 * (L₂ p).1).trace) (fun p => (L₁ p).1.trace * (L₂ p).1.trace)
    (hcTr _ (hcL₁.mul hcL₂)) ((hcTr _ hcL₁).mul (hcTr _ hcL₂)) (1 / (N : ℂ)) hA₁ hA₂ hA₃ hA₄
    (suN_heatKernel_crossing_leibniz hN hA₁ hA₂ hA₃ hA₄) ν

/-- General planar-graph crossing Wilson-loop expectation on `CompactU N` (`N ≥ 1`), averaged over
any Borel probability measure `ν` on `(CompactU N)⁶`. -/
def uNCrossingExpect (N : ℕ) (A₁ A₂ A₃ A₄ : ℝ) (ν : Measure (ExtConfig (CompactU N))) : ℂ :=
  let μ := uNHaarMeasure N; let K := uNHeatKernel N
  ∫ p : ExtConfig (CompactU N) × EdgeConfig (CompactU N),
    (K A₁ (p.2.1 * p.1.1 * p.2.2.1⁻¹) * K A₂ (p.2.2.1 * p.1.2.1 * p.2.2.2.1⁻¹) *
     K A₃ (p.2.2.2.1 * p.1.2.2.1 * p.2.2.2.2⁻¹) * K A₄ (p.2.2.2.2 * p.1.2.2.2.1 * p.2.1⁻¹)) *
      ((p.2.2.2.1 * p.1.2.2.2.2.1 * p.2.2.1⁻¹).1 * (p.2.2.2.2 * p.1.2.2.2.2.2 * p.2.1⁻¹).1).trace
    ∂(ν.prod (μ.prod (μ.prod (μ.prod μ))))

/-- Corresponding split-loop expectation `⟨Tr(L₁) Tr(L₂)⟩` on `CompactU N` (`N ≥ 1`). -/
def uNSplitExpect (N : ℕ) (A₁ A₂ A₃ A₄ : ℝ) (ν : Measure (ExtConfig (CompactU N))) : ℂ :=
  let μ := uNHaarMeasure N; let K := uNHeatKernel N
  ∫ p : ExtConfig (CompactU N) × EdgeConfig (CompactU N),
    (K A₁ (p.2.1 * p.1.1 * p.2.2.1⁻¹) * K A₂ (p.2.2.1 * p.1.2.1 * p.2.2.2.1⁻¹) *
     K A₃ (p.2.2.2.1 * p.1.2.2.1 * p.2.2.2.2⁻¹) * K A₄ (p.2.2.2.2 * p.1.2.2.2.1 * p.2.1⁻¹)) *
      ((p.2.2.2.1 * p.1.2.2.2.2.1 * p.2.2.1⁻¹).1.trace * (p.2.2.2.2 * p.1.2.2.2.2.2 * p.2.1⁻¹).1.trace)
    ∂(ν.prod (μ.prod (μ.prod (μ.prod μ))))

/-- **General Planar-Graph Makeenko–Migdal Loop Equation for ALL `U(N)` (`N ≥ 1`):**
`(∂_{A₁} - ∂_{A₂} + ∂_{A₃} - ∂_{A₄}) E_cross = E_split` (zero `1 / N` term) for any four face
areas `A₁, A₂, A₃, A₄ > 0` and any Borel probability measure `ν` on `(CompactU N)⁶`. -/
theorem makeenko_migdal_uN_general_crossing {N : ℕ} [NeZero N]
    {A₁ A₂ A₃ A₄ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄)
    (ν : Measure (ExtConfig (CompactU N))) [IsProbabilityMeasure ν] :
    deriv (fun a => uNCrossingExpect N a A₂ A₃ A₄ ν) A₁ -
    deriv (fun a => uNCrossingExpect N A₁ a A₃ A₄ ν) A₂ +
    deriv (fun a => uNCrossingExpect N A₁ A₂ a A₄ ν) A₃ -
    deriv (fun a => uNCrossingExpect N A₁ A₂ A₃ a ν) A₄ =
      uNSplitExpect N A₁ A₂ A₃ A₄ ν := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  let K := uNHeatKernel N; let μ := uNHaarMeasure N
  let L₁ (p : ExtConfig (CompactU N) × EdgeConfig (CompactU N)) := p.2.2.2.1 * p.1.2.2.2.2.1 * p.2.2.1⁻¹
  let L₂ (p : ExtConfig (CompactU N) × EdgeConfig (CompactU N)) := p.2.2.2.2 * p.1.2.2.2.2.2 * p.2.1⁻¹
  have hval : Continuous fun X : CompactU N => X.1 := continuous_subtype_val
  have hcL₁ : Continuous fun p => (L₁ p).1 := hval.comp
    (((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).mul
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))))).mul
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).inv)
  have hcL₂ : Continuous fun p => (L₂ p).1 := hval.comp
    (((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).mul
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))))).mul
      (continuous_fst.comp continuous_snd).inv)
  have hcTr (M : ExtConfig (CompactU N) × EdgeConfig (CompactU N) → Matrix (Fin N) (Fin N) ℂ) (hM : Continuous M) :
      Continuous fun p => (M p).trace := continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hM)
  exact makeenko_migdal_general_of_leibniz μ K (fun s => uNGroupLaplacian N (K s))
    (fun s hs => continuous_uNHeatKernel hN hs) (fun s hs => continuous_finsetSum _ fun a _ => (uN_heatKernel_smooth_derivs hN hs a).2.1)
    (fun s hs X => hasDerivAt_uN_heatKernel_eq_laplacian hN hs X) (fun t₀ ht₀ => uN_heatKernel_laplacian_norm_le hN ht₀)
    (fun p => ((L₁ p).1 * (L₂ p).1).trace) (fun p => (L₁ p).1.trace * (L₂ p).1.trace)
    (hcTr _ (hcL₁.mul hcL₂)) ((hcTr _ hcL₁).mul (hcTr _ hcL₂)) hA₁ hA₂ hA₃ hA₄
    (fun ext => uN_crossing_leibniz_fierz (K A₁) (K A₂) (K A₃) (K A₄)
      (continuous_uNHeatKernel hN hA₁) (continuous_uNHeatKernel hN hA₂) (continuous_uNHeatKernel hN hA₃) (continuous_uNHeatKernel hN hA₄)
      (uNHeatKernel_conj hN A₁) (uNHeatKernel_conj hN A₂) (uNHeatKernel_conj hN A₃) (uNHeatKernel_conj hN A₄)
      (fun a => (uN_heatKernel_smooth_derivs hN hA₁ a).1) (fun a => (uN_heatKernel_smooth_derivs hN hA₂ a).1)
      (fun a => (uN_heatKernel_smooth_derivs hN hA₃ a).1) (fun a => (uN_heatKernel_smooth_derivs hN hA₄ a).1)
      (fun a => (uN_heatKernel_smooth_derivs hN hA₁ a).2.1) (fun a => (uN_heatKernel_smooth_derivs hN hA₂ a).2.1)
      (fun a => (uN_heatKernel_smooth_derivs hN hA₃ a).2.1) (fun a => (uN_heatKernel_smooth_derivs hN hA₄ a).2.1)
      (fun a => (uN_heatKernel_smooth_derivs hN hA₁ a).2.2.1) (fun a => (uN_heatKernel_smooth_derivs hN hA₂ a).2.2.1)
      (fun a => (uN_heatKernel_smooth_derivs hN hA₃ a).2.2.1) (fun a => (uN_heatKernel_smooth_derivs hN hA₄ a).2.2.1)
      (fun a => (uN_heatKernel_smooth_derivs hN hA₁ a).2.2.2) (fun a => (uN_heatKernel_smooth_derivs hN hA₂ a).2.2.2)
      (fun a => (uN_heatKernel_smooth_derivs hN hA₃ a).2.2.2) (fun a => (uN_heatKernel_smooth_derivs hN hA₄ a).2.2.2)
      ext.1 ext.2.1 ext.2.2.1 ext.2.2.2.1 ext.2.2.2.2.1 ext.2.2.2.2.2) ν

/-! ### 3. All-`N` Concrete Crossing Evaluations, `N = 2` Consistency, and Master Theorem -/

/-- All-`N` (`N ≥ 2`) `SU(N)` disjoint figure-eight Wilson loop `⟨Tr*(U₁ U₂)⟩_{A₁, A₂}` on `ℝ²`. -/
def suNDisjointFig8Loop (N : ℕ) (hN : 2 ≤ N) (A₁ A₂ : ℝ) : ℂ :=
  ∫ U₁, (∫ U₂, heatKernelG (suNYM2DSystem N hN) A₁ U₁ * heatKernelG (suNYM2DSystem N hN) A₂ U₂ *
    star (U₁ * U₂).1.trace ∂(suNHaarMeasure N)) ∂(suNHaarMeasure N)

/-- All-`N` (`N ≥ 2`) `SU(N)` split disjoint figure-eight expectation `⟨Tr*(U₁) Tr*(U₂)⟩_{A₁, A₂}`. -/
def suNSplitDisjointFig8Loop (N : ℕ) (hN : 2 ≤ N) (A₁ A₂ : ℝ) : ℂ :=
  ∫ U₁, (∫ U₂, heatKernelG (suNYM2DSystem N hN) A₁ U₁ * heatKernelG (suNYM2DSystem N hN) A₂ U₂ *
    (star U₁.1.trace * star U₂.1.trace) ∂(suNHaarMeasure N)) ∂(suNHaarMeasure N)

theorem suNDisjointFig8Loop_eq {N : ℕ} (hN : 2 ≤ N) {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    suNDisjointFig8Loop N hN A₁ A₂ = (N : ℂ) * (Real.exp (-(A₁ + A₂) * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ) := by
  let S := suNYM2DSystem N hN; let K := heatKernelG S; let μ := suNHaarMeasure N
  have hvalS : Continuous fun U : CompactSU N => U.1 := continuous_subtype_val
  have hc0 : Continuous fun p : CompactSU N × CompactSU N => K A₁ p.1 * K A₂ p.2 * star (p.1 * p.2).1.trace :=
    (((continuous_heatKernelG S hA₁).comp continuous_fst).mul ((continuous_heatKernelG S hA₂).comp continuous_snd)).mul
      (continuous_star.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp (hvalS.comp (continuous_fst.mul continuous_snd)))))
  unfold suNDisjointFig8Loop
  change ∫ U₁, (∫ U₂, K A₁ U₁ * K A₂ U₂ * star (U₁ * U₂).1.trace ∂μ) ∂μ = _
  rw [integral_integral_swap (hc0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hshift (U₂ : CompactSU N) : ∫ U₁, K A₁ U₁ * K A₂ U₂ * star (U₁ * U₂).1.trace ∂μ =
      ∫ V, K A₁ (V * U₂⁻¹) * K A₂ U₂ * star V.1.trace ∂μ := by
    rw [← integral_mul_right_eq_self (fun V => K A₁ (V * U₂⁻¹) * K A₂ U₂ * star V.1.trace) U₂]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U₁ => by dsimp only; rw [mul_inv_cancel_right])
  simp_rw [hshift]
  have hc1 : Continuous fun p : CompactSU N × CompactSU N => K A₁ (p.2 * p.1⁻¹) * K A₂ p.1 * star p.2.1.trace :=
    (((continuous_heatKernelG S hA₁).comp (continuous_snd.mul continuous_fst.inv)).mul ((continuous_heatKernelG S hA₂).comp continuous_fst)).mul
      (continuous_star.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp (hvalS.comp continuous_snd))))
  rw [integral_integral_swap (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hinner (V : CompactSU N) : ∫ U₂, K A₁ (V * U₂⁻¹) * K A₂ U₂ * star V.1.trace ∂μ = K (A₁ + A₂) V * star V.1.trace := by
    rw [integral_mul_const]; exact congrArg (· * star V.1.trace) (convG_heatKernelG S hA₁ hA₂ V)
  simp_rw [hinner]; exact suN_wilsonLoop_fund_trace hN (add_pos hA₁ hA₂)

theorem suNSplitDisjointFig8Loop_eq {N : ℕ} (hN : 2 ≤ N) {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    suNSplitDisjointFig8Loop N hN A₁ A₂ = ((N : ℂ) ^ 2) * (Real.exp (-(A₁ + A₂) * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ) := by
  unfold suNSplitDisjointFig8Loop
  have h1 (U₁ : CompactSU N) : ∫ U₂, heatKernelG (suNYM2DSystem N hN) A₁ U₁ * heatKernelG (suNYM2DSystem N hN) A₂ U₂ *
      (star U₁.1.trace * star U₂.1.trace) ∂(suNHaarMeasure N) =
      (heatKernelG (suNYM2DSystem N hN) A₁ U₁ * star U₁.1.trace) *
        ((N : ℂ) * (Real.exp (-A₂ * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ)) := by
    rw [show (fun U₂ : CompactSU N => heatKernelG (suNYM2DSystem N hN) A₁ U₁ * heatKernelG (suNYM2DSystem N hN) A₂ U₂ *
        (star U₁.1.trace * star U₂.1.trace)) = fun U₂ => (heatKernelG (suNYM2DSystem N hN) A₁ U₁ * star U₁.1.trace) *
        (heatKernelG (suNYM2DSystem N hN) A₂ U₂ * star U₂.1.trace) from funext fun _ => by ring,
      integral_const_mul, suN_wilsonLoop_fund_trace hN hA₂]
  simp_rw [h1, integral_mul_const, suN_wilsonLoop_fund_trace hN hA₁]
  have hexp : (Real.exp (-A₁ * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ) * (Real.exp (-A₂ * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ) =
      (Real.exp (-(A₁ + A₂) * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  calc (N : ℂ) * (Real.exp (-A₁ * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ) *
        ((N : ℂ) * (Real.exp (-A₂ * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ))
      = ((N : ℂ) ^ 2) * ((Real.exp (-A₁ * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ) *
          (Real.exp (-A₂ * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ)) := by ring
    _ = ((N : ℂ) ^ 2) * (Real.exp (-(A₁ + A₂) * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ) := by rw [hexp]

/-- Exact all-`N` (`N ≥ 2`) `SU(N)` disjoint figure-eight Makeenko–Migdal equation. -/
theorem makeenko_migdal_suN_disjoint_fig8 {N : ℕ} (hN : 2 ≤ N) {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    -(deriv (fun a => suNDisjointFig8Loop N hN a A₂) A₁ + deriv (fun b => suNDisjointFig8Loop N hN A₁ b) A₂) =
      suNSplitDisjointFig8Loop N hN A₁ A₂ - (1 / (N : ℂ)) * suNDisjointFig8Loop N hN A₁ A₂ := by
  set c : ℝ := ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))
  have hd_exp (k x : ℝ) : HasDerivAt (fun a => (Real.exp (k * a) : ℂ)) ((k : ℂ) * (Real.exp (k * x) : ℂ)) x := by
    simpa [mul_comm] using (((hasDerivAt_id x).const_mul k).exp).ofReal_comp
  have hd1 : deriv (fun a => suNDisjointFig8Loop N hN a A₂) A₁ = -(c : ℂ) * (N : ℂ) * (Real.exp (-(A₁ + A₂) * c) : ℂ) := by
    refine (((hd_exp (-c) A₁).const_mul ((N : ℂ) * (Real.exp (-A₂ * c) : ℂ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hA₁) fun a ha => ?_)).deriv.trans ?_
    · rw [suNDisjointFig8Loop_eq hN ha hA₂, show -(a + A₂) * c = -A₂ * c + -c * a by ring, Real.exp_add, Complex.ofReal_mul]; ring
    · rw [show -(A₁ + A₂) * c = -A₂ * c + -c * A₁ by ring, Real.exp_add, Complex.ofReal_mul]; push_cast; ring
  have hd2 : deriv (fun b => suNDisjointFig8Loop N hN A₁ b) A₂ = -(c : ℂ) * (N : ℂ) * (Real.exp (-(A₁ + A₂) * c) : ℂ) := by
    refine (((hd_exp (-c) A₂).const_mul ((N : ℂ) * (Real.exp (-A₁ * c) : ℂ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hA₂) fun b hb => ?_)).deriv.trans ?_
    · rw [suNDisjointFig8Loop_eq hN hA₁ hb, show -(A₁ + b) * c = -A₁ * c + -c * b by ring, Real.exp_add, Complex.ofReal_mul]; ring
    · rw [show -(A₁ + A₂) * c = -A₁ * c + -c * A₂ by ring, Real.exp_add, Complex.ofReal_mul]; push_cast; ring
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hd1, hd2, suNSplitDisjointFig8Loop_eq hN hA₁ hA₂, suNDisjointFig8Loop_eq hN hA₁ hA₂]
  simp only [c, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hN0]; ring

/-- Exact `N = 2` consistency check with `YangMills2DMakeenkoMigdal.fig8DisjointLoop`. -/
theorem suNDisjointFig8Loop_two_eq_su2 {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    suNDisjointFig8Loop 2 (le_refl 2) A₁ A₂ = (YangMills2DMakeenkoMigdal.fig8DisjointLoop 1 A₁ A₂ : ℂ) := by
  rw [suNDisjointFig8Loop_eq (le_refl 2) hA₁ hA₂, YangMills2DMakeenkoMigdal.fig8DisjointLoop_eq hA₁ hA₂ 1]
  simp only [YangMills2DSU2.su2Casimir, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]; norm_num

/-- Exact all-`N` (`N ≥ 1`) `U(N)` fundamental Wilson loop area law: `N exp(-A N / 2)`. -/
theorem uN_wilsonLoop_fund_trace {N : ℕ} [NeZero N] {A : ℝ} (hA : 0 < A) :
    ∫ W : CompactU N, uNHeatKernel N A W * star W.1.trace ∂(uNHaarMeasure N) =
      (N : ℂ) * (Real.exp (-A * (N : ℝ) / 2) : ℂ) := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hu1_loop {t : ℝ} (ht : 0 < t) : ∫ z : Circle, heatKernelG u1YM2DSystem t z * star (z : ℂ) ∂circleHaarMeasure =
      (Real.exp (-t / 2) : ℂ) := by
    have ha : Summable fun m : ℤ => ‖(u1YM2DSystem.dim m : ℂ) * (Real.exp (-t * u1YM2DSystem.casimir m) : ℂ)‖ * (u1YM2DSystem.dim m : ℝ) :=
      (u1YM2DSystem.heat_summable t ht).congr fun m => by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; ring
    have hb : Summable fun m : ℤ => ‖(if m = (1 : ℤ) then (1 : ℂ) else 0)‖ * (u1YM2DSystem.dim m : ℝ) :=
      summable_of_ne_finset_zero (s := {(1 : ℤ)}) fun m hm => by simp [Finset.mem_singleton.not.mp hm]
    have hglue := hasSum_integral_char_star_glue u1YM2DSystem ha hb (fun W => hasSum_heatKernelG u1YM2DSystem ht W)
      (fun W => (hasSum_ite_eq (1 : ℤ) (star (u1YM2DSystem.char 1 W))).congr_fun fun m => by by_cases hm : m = 1 <;> simp [hm])
    have heval := (hglue.congr_fun fun m => by by_cases hm : m = (1 : ℤ) <;> simp only [hm, ↓reduceIte, mul_one, mul_zero]).unique
      (hasSum_ite_eq (1 : ℤ) ((u1YM2DSystem.dim 1 : ℂ) * (Real.exp (-t * u1YM2DSystem.casimir 1) : ℂ)))
    have hchar1 (z : Circle) : u1YM2DSystem.char 1 z = (z : ℂ) := by simp [u1YM2DSystem]
    have hI : ∫ z : Circle, heatKernelG u1YM2DSystem t z * star (z : ℂ) ∂circleHaarMeasure =
        ∫ W : U1Group, heatKernelG u1YM2DSystem t W * star (u1YM2DSystem.char 1 W) ∂u1YM2DSystem.μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp only; rw [hchar1])
    rw [hI, heval, show (u1YM2DSystem.dim 1 : ℂ) = 1 by simp [u1YM2DSystem],
      show u1YM2DSystem.casimir 1 = 1 / 2 by norm_num [u1YM2DSystem], one_mul,
      show -t * (1 / 2 : ℝ) = -t / 2 by ring]
  have hu1_shift {t : ℝ} (ht : 0 < t) (c : Circle) :
      ∫ z : Circle, heatKernelG u1YM2DSystem t (z * c) * star (z : ℂ) ∂circleHaarMeasure =
        (c : ℂ) * (Real.exp (-t / 2) : ℂ) := by
    rw [← integral_mul_right_eq_self (fun z : Circle => heatKernelG u1YM2DSystem t (z * c) * star (z : ℂ)) c⁻¹]
    have hrew : (fun z : Circle => heatKernelG u1YM2DSystem t (z * c⁻¹ * c) * star ((z * c⁻¹ : Circle) : ℂ)) =
        fun z => (c : ℂ) * (heatKernelG u1YM2DSystem t z * star (z : ℂ)) := funext fun z => by
      have hsc : star ((c⁻¹ : Circle) : ℂ) = (c : ℂ) := by
        rw [Complex.star_def, ← Circle.coe_inv_eq_conj c⁻¹, inv_inv]
      rw [mul_assoc, inv_mul_cancel, mul_one, Circle.coe_mul, star_mul', hsc]; ring
    rw [hrew, integral_const_mul, hu1_loop ht]
  by_cases h2 : 2 ≤ N
  · have hval : Continuous fun W : CompactU N => W.1 := continuous_subtype_val
    have hcont : Continuous fun W : CompactU N => uNHeatKernel N A W * star W.1.trace :=
      (continuous_uNHeatKernel hN hA).mul (continuous_star.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hval)))
    rw [uNHaarMeasure, integral_map (continuous_u1MulSUN N).aemeasurable hcont.aestronglyMeasurable]
    let gU (r : Fin N) (p : Circle × CompactSU N) : ℂ :=
      (heatKernelG u1YM2DSystem (A / (N : ℝ)) (p.1 * Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ))) * star (p.1 : ℂ)) *
      (heatKernelG (suNYM2DSystem N h2) A (((suNCenterZeta N)⁻¹) ^ r.1 * p.2) * star p.2.1.trace)
    have hrew : (fun p : Circle × CompactSU N => uNHeatKernel N A (u1MulSUN N p) * star (u1MulSUN N p).1.trace) =
        fun p => ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ r : Fin N, gU r p := funext fun p => by
      rw [uNHeatKernel_u1MulSUN h2]; change _ * star ((p.1 : ℂ) • p.2.1).trace = _
      rw [Matrix.trace_smul, smul_eq_mul, star_mul', mul_assoc, Finset.sum_mul]
      exact congrArg _ (Finset.sum_congr rfl fun r _ => by dsimp only [gU]; ring)
    have hvalS : Continuous fun U : CompactSU N => U.1 := continuous_subtype_val
    have hvalC : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
    have hc_gU (r : Fin N) : Continuous (gU r) :=
      (((continuous_heatKernelG u1YM2DSystem (div_pos hA (by positivity))).comp (continuous_fst.mul continuous_const)).mul
        (continuous_star.comp (hvalC.comp continuous_fst))).mul
      (((continuous_heatKernelG (suNYM2DSystem N h2) hA).comp (continuous_const.mul continuous_snd)).mul
        (continuous_star.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp (hvalS.comp continuous_snd)))))
    rw [hrew, integral_const_mul, integral_finsetSum (f := gU) Finset.univ fun r _ => (hc_gU r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    have hterm (r : Fin N) : ∫ p : Circle × CompactSU N, gU r p ∂(circleHaarMeasure.prod (suNHaarMeasure N)) =
        (N : ℂ) * (Real.exp (-A * (N : ℝ) / 2) : ℂ) := by
      dsimp only [gU]
      rw [integral_prod_mul (f := fun z : Circle => heatKernelG u1YM2DSystem (A / (N : ℝ)) (z * Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ))) * star (z : ℂ))
        (g := fun U : CompactSU N => heatKernelG (suNYM2DSystem N h2) A (((suNCenterZeta N)⁻¹) ^ r.1 * U) * star U.1.trace),
        hu1_shift (div_pos hA (by positivity))]
      have hsu : ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N h2) A (((suNCenterZeta N)⁻¹) ^ r.1 * U) * star U.1.trace ∂(suNHaarMeasure N) =
          ((Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ)) : Circle) : ℂ)⁻¹ * ((N : ℂ) * (Real.exp (-A * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ)) := by
        rw [← integral_mul_left_eq_self (fun U : CompactSU N => heatKernelG (suNYM2DSystem N h2) A (((suNCenterZeta N)⁻¹) ^ r.1 * U) * star U.1.trace) ((suNCenterZeta N) ^ r.1)]
        have hpow : ∀ n : ℕ, ((suNCenterZeta N) ^ n).1 = (suNZeta N) ^ n • (1 : Matrix (Fin N) (Fin N) ℂ) := fun n => by
          induction n with | zero => simp | succ n ih =>
            change ((suNCenterZeta N) ^ n).1 * (suNCenterZeta N).1 = _
            rw [ih, suNCenterZeta_val hN, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, pow_succ]
        have hzeta : (Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ)) : ℂ) = (suNZeta N) ^ r.1 := by
          rw [Circle.coe_exp, suNZeta, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
        have hcan : ((suNCenterZeta N)⁻¹) ^ r.1 * (suNCenterZeta N) ^ r.1 = 1 := by rw [inv_pow, inv_mul_cancel]
        have hrew2 : (fun U : CompactSU N => heatKernelG (suNYM2DSystem N h2) A (((suNCenterZeta N)⁻¹) ^ r.1 * ((suNCenterZeta N) ^ r.1 * U)) * star ((suNCenterZeta N) ^ r.1 * U).1.trace) =
            fun U => ((Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ)) : Circle) : ℂ)⁻¹ * (heatKernelG (suNYM2DSystem N h2) A U * star U.1.trace) := funext fun U => by
          rw [← mul_assoc, hcan, one_mul]; change _ * star (((suNCenterZeta N) ^ r.1).1 * U.1).trace = _
          rw [hpow r.1, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, star_mul', ← hzeta,
            Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv]; ring
        rw [hrew2, integral_const_mul, suN_wilsonLoop_fund_trace h2 hA]
      set ζ : ℂ := ((Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ)) : Circle) : ℂ)
      have hζ0 : ζ ≠ 0 := Circle.coe_ne_zero _
      rw [hsu]
      have hcancel : ζ * (Real.exp (-(A / (N : ℝ)) / 2) : ℂ) *
          (ζ⁻¹ * ((N : ℂ) * (Real.exp (-A * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ))) =
          (Real.exp (-(A / (N : ℝ)) / 2) : ℂ) * ((N : ℂ) * (Real.exp (-A * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ)) := by
        calc ζ * (Real.exp (-(A / (N : ℝ)) / 2) : ℂ) *
                (ζ⁻¹ * ((N : ℂ) * (Real.exp (-A * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ)))
            = (ζ * ζ⁻¹) * ((Real.exp (-(A / (N : ℝ)) / 2) : ℂ) *
                ((N : ℂ) * (Real.exp (-A * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ))) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hζ0, one_mul]
      rw [hcancel]
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      calc (Real.exp (-(A / (N : ℝ)) / 2) : ℂ) * ((N : ℂ) * (Real.exp (-A * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ))
          = (N : ℂ) * ((Real.exp (-(A / (N : ℝ)) / 2) * Real.exp (-A * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℝ) : ℂ) := by push_cast; ring
        _ = (N : ℂ) * (Real.exp (-A * (N : ℝ) / 2) : ℂ) := by
          rw [← Real.exp_add, show -(A / (N : ℝ)) / 2 + -A * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) = -A * (N : ℝ) / 2 by field_simp [hN0]; ring]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN0C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hN0C]
  · have h1 : N = 1 := by omega
    subst h1
    have hval1 : Continuous fun W : CompactU 1 => W.1 := continuous_subtype_val
    have hcont : Continuous fun W : CompactU 1 => uNHeatKernel 1 A W * star W.1.trace :=
      (continuous_uNHeatKernel hN hA).mul (continuous_star.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hval1)))
    rw [uNHaarMeasure, integral_map (continuous_u1MulSUN 1).aemeasurable hcont.aestronglyMeasurable]
    have hrew : (fun p : Circle × CompactSU 1 => uNHeatKernel 1 A (u1MulSUN 1 p) * star (u1MulSUN 1 p).1.trace) =
        fun p => (heatKernelG u1YM2DSystem A p.1 * star (p.1 : ℂ)) * (1 : ℂ) := funext fun p => by
      have hp2 : p.2.1 0 0 = 1 := by have hd : p.2.1.det = 1 := p.2.2.2; simpa [Matrix.det_fin_one] using hd
      have h00 : (u1MulSUN 1 p).1 0 0 = (p.1 : ℂ) := by change (p.1 : ℂ) * p.2.1 0 0 = (p.1 : ℂ); rw [hp2, mul_one]
      have hhk : uNHeatKernel 1 A (u1MulSUN 1 p) = heatKernelG u1YM2DSystem A p.1 := by
        unfold uNHeatKernel; simp only [show ¬(2 ≤ 1) by omega, ↓reduceDIte]; congr 1; exact Subtype.ext h00
      have htr : (u1MulSUN 1 p).1.trace = (p.1 : ℂ) := by simp [Matrix.trace, Matrix.diag, h00]
      rw [hhk, htr, mul_one]
    rw [hrew, integral_prod_mul (f := fun z : Circle => heatKernelG u1YM2DSystem A z * star (z : ℂ)) (g := fun _ : CompactSU 1 => (1 : ℂ)), hu1_loop hA]; simp

/-- **Master Summary Theorem for General Planar-Graph 2D Makeenko–Migdal Loop Equations:**
packages the all-`N` `SU(N)` (`N ≥ 2`) and `U(N)` (`N ≥ 1`) Lie-group heat equations, the general
planar-graph four-face Makeenko–Migdal loop equations for arbitrary external graph measures `ν`,
and the concrete all-`N` figure-eight, `N = 2` consistency, and `U(N)` area-law checks. -/
theorem yang_mills_2d_general_makeenko_migdal_master :
    (∀ (N : ℕ) (hN : 2 ≤ N) (t : ℝ), 0 < t → ∀ U : CompactSU N,
      HasDerivAt (fun s => heatKernelG (suNYM2DSystem N hN) s U)
        (suNGroupLaplacian N (heatKernelG (suNYM2DSystem N hN) t) U) t) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ (t : ℝ), 0 < t → ∀ W : CompactU N,
      HasDerivAt (fun s => uNHeatKernel N s W) (uNGroupLaplacian N (uNHeatKernel N t) W) t) ∧
    (∀ (N : ℕ) (hN : 2 ≤ N) (A₁ A₂ A₃ A₄ : ℝ), 0 < A₁ → 0 < A₂ → 0 < A₃ → 0 < A₄ →
      ∀ (ν : Measure (ExtConfig (CompactSU N))) [IsProbabilityMeasure ν],
      deriv (fun a => suNCrossingExpect N hN a A₂ A₃ A₄ ν) A₁ -
      deriv (fun a => suNCrossingExpect N hN A₁ a A₃ A₄ ν) A₂ +
      deriv (fun a => suNCrossingExpect N hN A₁ A₂ a A₄ ν) A₃ -
      deriv (fun a => suNCrossingExpect N hN A₁ A₂ A₃ a ν) A₄ =
        suNSplitExpect N hN A₁ A₂ A₃ A₄ ν - (1 / (N : ℂ)) * suNCrossingExpect N hN A₁ A₂ A₃ A₄ ν) ∧
    (∀ (N : ℕ) [NeZero N] (A₁ A₂ A₃ A₄ : ℝ), 0 < A₁ → 0 < A₂ → 0 < A₃ → 0 < A₄ →
      ∀ (ν : Measure (ExtConfig (CompactU N))) [IsProbabilityMeasure ν],
      deriv (fun a => uNCrossingExpect N a A₂ A₃ A₄ ν) A₁ -
      deriv (fun a => uNCrossingExpect N A₁ a A₃ A₄ ν) A₂ +
      deriv (fun a => uNCrossingExpect N A₁ A₂ a A₄ ν) A₃ -
      deriv (fun a => uNCrossingExpect N A₁ A₂ A₃ a ν) A₄ =
        uNSplitExpect N A₁ A₂ A₃ A₄ ν) ∧
    (∀ (N : ℕ) (hN : 2 ≤ N) (A₁ A₂ : ℝ), 0 < A₁ → 0 < A₂ →
      -(deriv (fun a => suNDisjointFig8Loop N hN a A₂) A₁ + deriv (fun b => suNDisjointFig8Loop N hN A₁ b) A₂) =
        suNSplitDisjointFig8Loop N hN A₁ A₂ - (1 / (N : ℂ)) * suNDisjointFig8Loop N hN A₁ A₂) ∧
    (∀ (A₁ A₂ : ℝ), 0 < A₁ → 0 < A₂ →
      suNDisjointFig8Loop 2 (le_refl 2) A₁ A₂ = (YangMills2DMakeenkoMigdal.fig8DisjointLoop 1 A₁ A₂ : ℂ)) ∧
    (∀ (N : ℕ) [NeZero N] (A : ℝ), 0 < A →
      ∫ W : CompactU N, uNHeatKernel N A W * star W.1.trace ∂(uNHaarMeasure N) =
        (N : ℂ) * (Real.exp (-A * (N : ℝ) / 2) : ℂ)) :=
  ⟨fun _ hN _ ht U => hasDerivAt_suN_heatKernel_eq_laplacian hN ht U,
   fun _ hN _ ht W => hasDerivAt_uN_heatKernel_eq_laplacian hN ht W,
   fun _ hN _ _ _ _ h₁ h₂ h₃ h₄ ν _ => makeenko_migdal_suN_general_crossing hN h₁ h₂ h₃ h₄ ν,
   fun _ _ _ _ _ _ h₁ h₂ h₃ h₄ ν _ => makeenko_migdal_uN_general_crossing h₁ h₂ h₃ h₄ ν,
   fun _ hN _ _ h₁ h₂ => makeenko_migdal_suN_disjoint_fig8 hN h₁ h₂,
   fun _ _ h₁ h₂ => suNDisjointFig8Loop_two_eq_su2 h₁ h₂,
   fun _ _ _ hA => uN_wilsonLoop_fund_trace hA⟩
end
end EverythingIsALie.YangMills2D.GeneralMakeenkoMigdal
