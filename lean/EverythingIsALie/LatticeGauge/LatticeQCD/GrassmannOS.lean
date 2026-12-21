/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.GrassmannOSAction

/-!
# Full Grassmann–Gauge 4D Osterwalder–Seiler Reflection Positivity for Wilson Lattice QCD

Proves Osterwalder–Seiler (1978) reflection positivity for **all positive-time gauge-and-fermion
polynomial observables** `F(U_+, ψ_+, ψ̄_+)` (including quark bilinears, mesons, baryons, and
arbitrary gauge–fermion composites) in 4D `SU(N)` Lattice QCD with `N_f` dynamical Wilson quarks:

1. `wilson_qcd_4d_grassmann_os_numerator_nonneg`: unnormalized full Grassmann-and-gauge OS
   reflection positivity for ALL `N, Nf : ℕ`, ALL `β ≥ 0`, ALL `κ ∈ ℝ` (including `0 ≤ |κ| ≤ 1/8`
   and `κ = 1/8`), and EVERY continuous positive-time observable `F(U_+, ψ_+, ψ̄_+)`.
2. `wilson_qcd_4d_grassmann_os_reflection_positivity`: normalized full Grassmann-and-gauge OS
   reflection positivity for `N_f = 2 * NfPairs`, `β ≥ 0`, `|κ| < 1/8`.
3. Concrete corollaries for positive-time gauge–fermion composites `f(U_+) • O`, quark bilinears
   `ψ̄_+ Γ ψ_+`, and 3-quark `SU(3)` baryons `u_+ u_+ d_+`.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.LatticeGauge.Grassmann EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Matrix

noncomputable section

section FullGrassmannOS

variable {N Lx Ly Lz T : ℕ}

private lemma mp_integral_compC {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace β] [BorelSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hmp : MeasurePreserving f μ ν) {g : β → ℂ} (hg : Continuous g) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]

private lemma continuous_integral_cross_complex
    {f : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T → ℂ} (hf : Continuous f) :
    Continuous (fun w : PosConfigSUN4D N Lx Ly Lz T => ∫ g, f (g, w) ∂(muCrossSUN4D N Lx Ly Lz T)) := by
  have hre : Continuous (fun w => (∫ g, f (g, w) ∂(muCrossSUN4D N Lx Ly Lz T)).re) := by
    have heq : (fun w => (∫ g, f (g, w) ∂(muCrossSUN4D N Lx Ly Lz T)).re) =
        fun w => ∫ g, (f (g, w)).re ∂(muCrossSUN4D N Lx Ly Lz T) := funext fun w =>
      (Complex.reCLM.integral_comp_comm (integrable_of_continuous_compact (hf.comp (continuous_id.prodMk continuous_const)))).symm
    rw [heq]; exact cont_paramW ((Complex.continuous_re.comp hf).comp continuous_swap)
  have him : Continuous (fun w => (∫ g, f (g, w) ∂(muCrossSUN4D N Lx Ly Lz T)).im) := by
    have heq : (fun w => (∫ g, f (g, w) ∂(muCrossSUN4D N Lx Ly Lz T)).im) =
        fun w => ∫ g, (f (g, w)).im ∂(muCrossSUN4D N Lx Ly Lz T) := funext fun w =>
      (Complex.imCLM.integral_comp_comm (integrable_of_continuous_compact (hf.comp (continuous_id.prodMk continuous_const)))).symm
    rw [heq]; exact cont_paramW ((Complex.continuous_im.comp hf).comp continuous_swap)
  exact ((Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him).mul continuous_const)).congr fun w => Complex.re_add_im _

private lemma hermitian_exp_kernel_real_nonneg {ι α : Type*} [Fintype ι] [Fintype α]
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {β : ℝ} (hβ : 0 ≤ β)
    {Φ : ι → X → ℂ} (hΦ : ∀ i, Continuous (Φ i))
    {v : α → X → ℝ} (hv_cont : ∀ a, Continuous (v a)) (hv_bd : ∀ x a, |v a x| ≤ 1) :
    (∫ x, ∫ y, (∑ i : ι, star (Φ i x) * Φ i y) *
        (Real.exp (β * ∑ a : α, v a x * v a y) : ℂ) ∂μ ∂μ).im = 0 ∧
    0 ≤ (∫ x, ∫ y, (∑ i : ι, star (Φ i x) * Φ i y) *
        (Real.exp (β * ∑ a : α, v a x * v a y) : ℂ) ∂μ ∂μ).re := by
  let K : X → X → ℝ := fun x y => Real.exp (β * ∑ a : α, v a x * v a y)
  let I : ℂ := ∫ x, ∫ y, (∑ i : ι, star (Φ i x) * Φ i y) * (K x y : ℂ) ∂μ ∂μ
  change I.im = 0 ∧ 0 ≤ I.re
  have hKc : Continuous (fun p : X × X => K p.1 p.2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      ((hv_cont a).comp continuous_fst).mul ((hv_cont a).comp continuous_snd)))
  have hKern_cont : Continuous (fun p : X × X => (∑ i : ι, star (Φ i p.1) * Φ i p.2) * (K p.1 p.2 : ℂ)) :=
    (continuous_finsetSum _ fun i _ => (continuous_star.comp ((hΦ i).comp continuous_fst)).mul ((hΦ i).comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp hKc)
  have hKern_int := integrable_of_continuous_compact (μ := μ.prod μ) hKern_cont
  have hIm_int : Integrable (fun p : X × X => ((∑ i : ι, star (Φ i p.1) * Φ i p.2) * (K p.1 p.2 : ℂ)).im) (μ.prod μ) :=
    integrable_of_continuous_compact (Complex.continuous_im.comp hKern_cont)
  have hRe_int : Integrable (fun p : X × X => ((∑ i : ι, star (Φ i p.1) * Φ i p.2) * (K p.1 p.2 : ℂ)).re) (μ.prod μ) :=
    integrable_of_continuous_compact (Complex.continuous_re.comp hKern_cont)
  refine ⟨?_, ?_⟩
  · have hIm : I.im = ∫ x, ∫ y, (∑ i : ι, star (Φ i x) * Φ i y).im * K x y ∂μ ∂μ := by
      have him_eq : (∫ p, (∑ i : ι, star (Φ i p.1) * Φ i p.2) * (K p.1 p.2 : ℂ) ∂(μ.prod μ)).im =
          ∫ p, ((∑ i : ι, star (Φ i p.1) * Φ i p.2) * (K p.1 p.2 : ℂ)).im ∂(μ.prod μ) :=
        (Complex.imCLM.integral_comp_comm hKern_int).symm
      rw [show I = ∫ x, ∫ y, (∑ i : ι, star (Φ i x) * Φ i y) * (K x y : ℂ) ∂μ ∂μ from rfl,
        ← integral_prod _ hKern_int, him_eq, integral_prod _ hIm_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => integral_congr_ae (Filter.Eventually.of_forall fun _ => by simp [Complex.mul_im]))
    have hswapIm : I.im = -I.im := by
      calc I.im = ∫ x, ∫ y, (∑ i : ι, star (Φ i x) * Φ i y).im * K x y ∂μ ∂μ := hIm
        _ = ∫ y, ∫ x, (∑ i : ι, star (Φ i x) * Φ i y).im * K x y ∂μ ∂μ :=
            integral_integral_swap (hIm_int.congr (Filter.Eventually.of_forall fun _ => by simp [Complex.mul_im, Function.uncurry]))
        _ = ∫ x, -(∫ y, (∑ i : ι, star (Φ i x) * Φ i y).im * K x y ∂μ) ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_); dsimp only; rw [← integral_neg]
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_); dsimp only
            have hKsym : K y x = K x y := by dsimp only [K]; congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
            have hSsym : (∑ i : ι, star (Φ i y) * Φ i x).im = -(∑ i : ι, star (Φ i x) * Φ i y).im := by
              have hconj : star (∑ i : ι, star (Φ i x) * Φ i y) = ∑ i : ι, star (Φ i y) * Φ i x := by
                rw [star_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [star_mul', star_star, mul_comm]
              rw [← hconj, Complex.star_def, Complex.conj_im]
            rw [hKsym, hSsym]; ring
        _ = -I.im := by rw [integral_neg, ← hIm]
    linarith
  · have hRe : I.re = ∫ x, ∫ y, (∑ i : ι, star (Φ i x) * Φ i y).re * K x y ∂μ ∂μ := by
      have hre_eq : (∫ p, (∑ i : ι, star (Φ i p.1) * Φ i p.2) * (K p.1 p.2 : ℂ) ∂(μ.prod μ)).re =
          ∫ p, ((∑ i : ι, star (Φ i p.1) * Φ i p.2) * (K p.1 p.2 : ℂ)).re ∂(μ.prod μ) :=
        (Complex.reCLM.integral_comp_comm hKern_int).symm
      rw [show I = ∫ x, ∫ y, (∑ i : ι, star (Φ i x) * Φ i y) * (K x y : ℂ) ∂μ ∂μ from rfl,
        ← integral_prod _ hKern_int, hre_eq, integral_prod _ hRe_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => integral_congr_ae (Filter.Eventually.of_forall fun _ => by simp [Complex.mul_re]))
    rw [hRe]; exact exp_inner_pos_def_complex_sum hβ hΦ hv_cont hv_bd

private lemma integral_prod_sum_star_mul {ι X : Type*} [Fintype ι]
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (c₁ c₂ : ℝ) {f₁ f₂ : ι → X → ℂ}
    (hf₁ : ∀ i, Continuous (f₁ i)) (hf₂ : ∀ i, Continuous (f₂ i)) :
    (∫ a : X × X, ∑ i : ι, star ((c₁ : ℂ) * f₁ i a.1) * ((c₂ : ℂ) * f₂ i a.2) ∂(μ.prod μ)) =
      ∑ i : ι, star ((c₁ : ℂ) * ∫ g, f₁ i g ∂μ) * ((c₂ : ℂ) * ∫ h, f₂ i h ∂μ) := by
  have hint : ∀ i : ι, Integrable (fun a : X × X => star ((c₁ : ℂ) * f₁ i a.1) * ((c₂ : ℂ) * f₂ i a.2)) (μ.prod μ) := fun i =>
    integrable_of_continuous_compact
      ((continuous_star.comp (continuous_const.mul ((hf₁ i).comp continuous_fst))).mul
        (continuous_const.mul ((hf₂ i).comp continuous_snd)))
  rw [integral_finsetSum Finset.univ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_prod_mul (μ := μ) (ν := μ) (fun g => star ((c₁ : ℂ) * f₁ i g)) (fun h => (c₂ : ℂ) * f₂ i h),
    integral_const_mul]
  congr 1
  simp_rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [integral_const_mul]; congr 1
  exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (integrable_of_continuous_compact (hf₁ i))

private def osSlabIntegrand (N Nf : ℕ) (β κ : ℝ)
    (F : SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N Nf))
    (U : SUNConfig4D N (symL4 Lx Ly Lz T)) : ℂ :=
  (wilsonBoltzmannSUN_4D N β U : ℂ) *
    berezinInt (embedL (n := 2 * multiPosCard Lx Ly Lz T N Nf)
        (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (F (reflectConfigSUN4D U))) *
      embedR (m := 2 * multiPosCard Lx Ly Lz T N Nf) (F U) * gExp (-slabWilsonAction Nf U κ))

private def osPhi (N Nf : ℕ) (κ : ℝ)
    (F : SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N Nf))
    (S : Finset (Fin (2 * Fintype.card (Fin Nf × BdryIdx Lx Ly Lz T N))))
    (g : CrossConfigSUN4D N Lx Ly Lz T) (w : PosConfigSUN4D N Lx Ly Lz T) : ℂ :=
  ((Real.sqrt (2 * |κ|) ^ S.card : ℝ) : ℂ) *
    berezinInt (halfGaugeAutom Nf (fun e => (g e)⁻¹) (F (mergeConfigSUN4D (fun _ => 1) (gaugePosW (fun e => (g e)⁻¹) w) (fun _ => 1))) *
      gExp (-fermionAction (multiPosDirac Nf w κ)) * ((S.sort (· ≤ ·)).map (crossOddGen Nf)).prod)

private def osK4 (N : ℕ) (β : ℝ) (wM wP : PosConfigSUN4D N Lx Ly Lz T) : ℝ :=
  Real.exp (β * ∑ a : CrossPlaq4D Lx Ly Lz T × (Fin N × Fin N × Bool),
    suNEntryCoord N (wM (crossPlaqTopLink a.1)) a.2 * suNEntryCoord N (wP (crossPlaqTopLink a.1)) a.2)

private lemma continuous_osPhi (N Nf : ℕ) (κ : ℝ)
    {F : SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N Nf)}
    (hF_cont : ∀ S, Continuous fun U => F U S)
    (S : Finset (Fin (2 * Fintype.card (Fin Nf × BdryIdx Lx Ly Lz T N)))) :
    Continuous (fun p : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => osPhi N Nf κ F S p.1 p.2) := by
  have hgp_cont : Continuous (fun p : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => gaugePosW (fun e => (p.1 e)⁻¹) p.2) :=
    continuous_pi fun e =>
      ((((continuous_apply (crossLinkOf (linkSrc4D e.1))).comp continuous_fst).inv).mul
        ((continuous_apply e).comp continuous_snd)).mul
        (((continuous_apply (crossLinkOf (linkDst4D e.1))).comp continuous_fst).inv.inv)
  have hGmat : ∀ i j, Continuous (fun p : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => multiPosGauge Nf (fun e => (p.1 e)⁻¹) i j) := fun i j => by
    simp only [multiPosGauge, diagFlavorBlock, Matrix.of_apply, posGaugeOp]; split_ifs
    · exact (continuous_suN_entry N _ _).comp (((continuous_apply _).comp continuous_fst).inv)
    all_goals exact continuous_const
  have hpair : ∀ r c, Continuous (fun p : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => unitaryPairMat (multiPosGauge Nf (fun e => (p.1 e)⁻¹)) r c) := fun r c => by
    simp only [unitaryPairMat, Matrix.conjTranspose_apply]; split_ifs
    · exact continuous_star.comp (hGmat _ _)
    · exact hGmat _ _
    · exact continuous_const
  have hha : ∀ V, Continuous (fun p : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T =>
      halfGaugeAutom Nf (fun e => (p.1 e)⁻¹) (F (mergeConfigSUN4D (fun _ => 1) (gaugePosW (fun e => (p.1 e)⁻¹) p.2) (fun _ => 1))) V) := fun V =>
    continuous_grassmann_linChangeVar hpair (fun U => (hF_cont U).comp (mergeW_pos_cont.comp hgp_cont)) V
  have hact_p : ∀ V, Continuous (fun p : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T =>
      (-fermionAction (multiPosDirac Nf p.2 κ)) V) := fun V => by
    simp only [Grassmann.neg_apply, fermionAction, Grassmann.sum_apply, Grassmann.smul_apply]
    refine Continuous.neg (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => Continuous.mul ?_ continuous_const)
    simp only [multiPosDirac, diagFlavorBlock, Matrix.of_apply]; split_ifs
    · exact ((continuous_wilsonDirac_entry κ _ _).comp mergeW_pos_cont).comp continuous_snd
    · exact continuous_const
  have hG_c : ∀ V, Continuous (fun p : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T =>
      (halfGaugeAutom Nf (fun e => (p.1 e)⁻¹) (F (mergeConfigSUN4D (fun _ => 1) (gaugePosW (fun e => (p.1 e)⁻¹) p.2) (fun _ => 1))) *
        gExp (-fermionAction (multiPosDirac Nf p.2 κ))) V) :=
    fun V => continuous_grassmann_mul hha (continuous_grassmann_gExp hact_p) V
  have hmul_c : Continuous (fun p : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T =>
      (halfGaugeAutom Nf (fun e => (p.1 e)⁻¹) (F (mergeConfigSUN4D (fun _ => 1) (gaugePosW (fun e => (p.1 e)⁻¹) p.2) (fun _ => 1))) *
        gExp (-fermionAction (multiPosDirac Nf p.2 κ)) * ((S.sort (· ≤ ·)).map (crossOddGen Nf)).prod) Finset.univ) :=
    continuous_grassmann_mul (g := fun _ => ((S.sort (· ≤ ·)).map (crossOddGen Nf)).prod) hG_c (fun _ => continuous_const) Finset.univ
  unfold osPhi; simp_rw [berezinInt_apply]; exact continuous_const.mul hmul_c

private lemma continuous_osSlabIntegrand (N Nf : ℕ) (β κ : ℝ)
    {F : SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N Nf)}
    (hF_cont : ∀ S, Continuous fun U => F U S) :
    Continuous (osSlabIntegrand N Nf β κ F) := by
  have hact_cont : ∀ S, Continuous fun U : SUNConfig4D N (symL4 Lx Ly Lz T) => (-slabWilsonAction Nf U κ) S := fun S => by
    simp only [Grassmann.neg_apply, slabWilsonAction, Grassmann.sum_apply]
    refine Continuous.neg (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
    split_ifs
    · simp only [Grassmann.add_apply, Grassmann.smul_apply, Matrix.submatrix_apply]
      exact (((continuous_wilsonDirac_entry κ _ _).mul continuous_const).add
        ((continuous_wilsonDirac_entry κ _ _).mul continuous_const)).add
        ((continuous_wilsonDirac_entry κ _ _).mul continuous_const) |>.add
        ((continuous_wilsonDirac_entry κ _ _).mul continuous_const)
    · exact continuous_const
  unfold osSlabIntegrand; simp_rw [berezinInt_apply]
  exact (Complex.continuous_ofReal.comp (wilsonBoltzmannSUN_4D_continuous N β)).mul
    (continuous_grassmann_mul (continuous_grassmann_mul
      (continuous_grassmann_embedL (continuous_grassmann_thetaSign (osSignVec Lx Ly Lz T N Nf κ)
        fun S => (hF_cont S).comp reflectConfigSUN4D_continuous))
      (continuous_grassmann_embedR hF_cont)) (continuous_grassmann_gExp hact_cont) Finset.univ)

private lemma os_slab_boltzmann_factor (N : ℕ) (β : ℝ) (g h : CrossConfigSUN4D N Lx Ly Lz T)
    (wM wP : PosConfigSUN4D N Lx Ly Lz T) :
    (wilsonBoltzmannSUN_4D N β (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e)
        (gaugePosW (fun e => (h e)⁻¹) wP) (gaugePosW (fun e => (g e)⁻¹) wM)) : ℂ) =
      ((posWeightSUN4D β wM : ℝ) : ℂ) * ((posWeightSUN4D β wP : ℝ) : ℂ) * (osK4 N β wM wP : ℂ) := by
  set uM := gaugePosW (fun e => (g e)⁻¹) wM; set uP := gaugePosW (fun e => (h e)⁻¹) wP
  have hinv : ∀ (k : CrossConfigSUN4D N Lx Ly Lz T) (u : PosConfigSUN4D N Lx Ly Lz T), gaugePosW k (gaugePosW (fun e => (k e)⁻¹) u) = u :=
    fun k u => by funext e; simp only [gaugePosW]; group
  rw [wilsonBoltzmannSUN_4D_split, show posWeightSUN4D β uM = posWeightSUN4D β wM from by simp [uM, posWeightSUN4D, posAction_gauge_invW],
    show posWeightSUN4D β uP = posWeightSUN4D β wP from by simp [uP, posWeightSUN4D, posAction_gauge_invW],
    show (∏ p : CrossPlaq4D Lx Ly Lz T, Real.exp (β * suNReTr N (uM (crossPlaqTopLink p) *
      ((g (crossPlaqRightLink p))⁻¹ * h (crossPlaqRightLink p)) * (uP (crossPlaqTopLink p))⁻¹ *
      ((g (crossPlaqLeftLink p))⁻¹ * h (crossPlaqLeftLink p))⁻¹))) = osK4 N β wM wP from by
      rw [← Real.exp_sum]; unfold osK4; congr 1; rw [← Finset.mul_sum, Fintype.sum_prod_type]; congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [crossPlaq_gauge_traceW]; simp only [uM, uP, hinv]; exact suNReTr_mul_inv_eq_coord_sum N _ _]
  push_cast; ring

private lemma os_slab_berezinInt_eq (N Nf : ℕ) (κ : ℝ)
    (F : SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N Nf))
    (g h : CrossConfigSUN4D N Lx Ly Lz T) (wM wP : PosConfigSUN4D N Lx Ly Lz T) :
    let m := multiPosCard Lx Ly Lz T N Nf
    let s := osSignVec Lx Ly Lz T N Nf κ
    let uM := gaugePosW (fun e => (g e)⁻¹) wM
    let uP := gaugePosW (fun e => (h e)⁻¹) wP
    let fPos : PosConfigSUN4D N Lx Ly Lz T → Grassmann (2 * m) := fun u => F (mergeConfigSUN4D (fun _ => 1) u (fun _ => 1))
    berezinInt (embedL (n := 2 * m) (thetaSign s (fPos uM)) * embedR (m := 2 * m) (fPos uP) *
        gExp (-slabWilsonAction Nf (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) uP uM) κ)) =
      ∑ S : Finset (Fin (2 * Fintype.card (Fin Nf × BdryIdx Lx Ly Lz T N))),
        star (osPhi N Nf κ F S g wM) * osPhi N Nf κ F S h wP := by
  intro m s uM uP fPos
  let G := fun (k : CrossConfigSUN4D N Lx Ly Lz T) (w : PosConfigSUN4D N Lx Ly Lz T) =>
    halfGaugeAutom Nf (fun e => (k e)⁻¹) (fPos (gaugePosW (fun e => (k e)⁻¹) w)) * gExp (-fermionAction (multiPosDirac Nf w κ))
  rw [← berezinInt_slabGaugeAutom Nf (fun e => (g e)⁻¹) (fun e => (h e)⁻¹)]
  have hact0 : (-slabWilsonAction Nf (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) uP uM) κ) ∅ = 0 := by
    simp only [Grassmann.neg_apply, slabWilsonAction, Grassmann.sum_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_; split_ifs
    · simp [Grassmann.add_apply, Grassmann.smul_apply, psiBar, psi, embedL_gen, embedR_gen, mul_apply_empty (gen_apply_empty _)]
    · rfl
  rw [map_mul (slabGaugeAutom Nf _ _), map_mul (slabGaugeAutom Nf _ _), slabGaugeAutom_embedL, slabGaugeAutom_embedR,
    map_gExp le_rfl (slabGaugeAutom Nf (fun e => (g e)⁻¹) (fun e => (h e)⁻¹)) hact0,
    slabGaugeAutom_neg_slabWilsonAction Nf g h wM wP κ, ← thetaSign_halfGaugeAutom]
  have hL0 : (embedL (n := 2 * m) (thetaSign s (-fermionAction (multiPosDirac Nf wM κ)))) ∅ = 0 := by
    rw [thetaSign_neg, thetaSign_fermionAction, map_neg]
    simp [fermionAction, psiBar, psi, map_sum, map_smul, map_mul, embedL_gen, mul_apply_empty (gen_apply_empty _)]
  have hR0 : (embedR (m := 2 * m) (-fermionAction (multiPosDirac Nf wP κ))) ∅ = 0 := by
    rw [map_neg]; simp [fermionAction, psiBar, psi, map_sum, map_smul, map_mul, embedR_gen, mul_apply_empty (gen_apply_empty _)]
  have hC0 : (((2 * |κ| : ℝ) : ℂ) • ∑ r, embedL (n := 2 * m) (thetaSign s (crossOddGen Nf r)) * embedR (m := 2 * m) (crossOddGen Nf r)) ∅ = 0 := by
    rw [Grassmann.smul_apply, Grassmann.sum_apply, Finset.sum_eq_zero fun r _ => mul_apply_empty (embedL_isOdd (isOdd_thetaSign s (crossOddGen_isOdd Nf r))).apply_empty, mul_zero]
  have hLe := embedL_isEven (n := 2 * m) (isEven_thetaSign s (isEven_fermionAction (multiPosDirac Nf wM κ)).neg)
  have hRe := embedR_isEven (m := 2 * m) (isEven_fermionAction (multiPosDirac Nf wP κ)).neg
  have hLR0 : (embedL (n := 2 * m) (thetaSign s (-fermionAction (multiPosDirac Nf wM κ))) +
      embedR (m := 2 * m) (-fermionAction (multiPosDirac Nf wP κ))) ∅ = 0 := by
    rw [Grassmann.add_apply, hL0, hR0, add_zero]
  rw [gExp_add hLR0 hC0 ((hLe.add hRe).mul_comm _), gExp_add hL0 hR0 (hLe.mul_comm _),
    ← map_gExp (Nat.le_add_right _ _) embedL (by rw [thetaSign_neg, thetaSign_fermionAction]; simp [fermionAction_apply_empty]),
    ← map_gExp (Nat.le_add_left _ _) embedR (by simp [fermionAction_apply_empty]), ← thetaSign_gExp]
  have hgLe := embedL_isEven (n := 2 * m) (isEven_thetaSign s (isEven_gExp (isEven_fermionAction (multiPosDirac Nf wM κ)).neg))
  have hrearr : embedL (n := 2 * m) (thetaSign s (halfGaugeAutom Nf (fun e => (g e)⁻¹) (fPos uM))) *
      embedR (m := 2 * m) (halfGaugeAutom Nf (fun e => (h e)⁻¹) (fPos uP)) *
      (embedL (n := 2 * m) (thetaSign s (gExp (-fermionAction (multiPosDirac Nf wM κ)))) *
        embedR (m := 2 * m) (gExp (-fermionAction (multiPosDirac Nf wP κ))) *
        gExp (((2 * |κ| : ℝ) : ℂ) • ∑ r, embedL (n := 2 * m) (thetaSign s (crossOddGen Nf r)) * embedR (m := 2 * m) (crossOddGen Nf r))) =
      embedL (n := 2 * m) (thetaSign s (G g wM)) * embedR (m := 2 * m) (G h wP) *
        gExp (((2 * |κ| : ℝ) : ℂ) • ∑ r, embedL (n := 2 * m) (thetaSign s (crossOddGen Nf r)) * embedR (m := 2 * m) (crossOddGen Nf r)) := by
    rw [← mul_assoc _ (_ * _)]; congr 1
    dsimp only [G, uM, uP]; rw [thetaSign_mul, map_mul, map_mul]
    calc embedL (thetaSign s (halfGaugeAutom Nf (fun e => (g e)⁻¹) (fPos (gaugePosW (fun e => (g e)⁻¹) wM)))) *
          embedR (halfGaugeAutom Nf (fun e => (h e)⁻¹) (fPos (gaugePosW (fun e => (h e)⁻¹) wP))) *
          (embedL (thetaSign s (gExp (-fermionAction (multiPosDirac Nf wM κ)))) *
            embedR (gExp (-fermionAction (multiPosDirac Nf wP κ))))
        = embedL (thetaSign s (halfGaugeAutom Nf (fun e => (g e)⁻¹) (fPos (gaugePosW (fun e => (g e)⁻¹) wM)))) *
            (embedR (halfGaugeAutom Nf (fun e => (h e)⁻¹) (fPos (gaugePosW (fun e => (h e)⁻¹) wP))) *
              embedL (thetaSign s (gExp (-fermionAction (multiPosDirac Nf wM κ))))) *
            embedR (gExp (-fermionAction (multiPosDirac Nf wP κ))) := by simp only [mul_assoc]
      _ = (embedL (thetaSign s (halfGaugeAutom Nf (fun e => (g e)⁻¹) (fPos (gaugePosW (fun e => (g e)⁻¹) wM)))) *
            embedL (thetaSign s (gExp (-fermionAction (multiPosDirac Nf wM κ))))) *
            (embedR (halfGaugeAutom Nf (fun e => (h e)⁻¹) (fPos (gaugePosW (fun e => (h e)⁻¹) wP))) *
              embedR (gExp (-fermionAction (multiPosDirac Nf wP κ)))) := by
            rw [← hgLe.mul_comm (embedR _)]; simp only [mul_assoc]
      _ = _ := by rw [hgLe.mul_comm]
  rw [hrearr, berezinInt_os_crossing_kernel s (osSignVec_sq Lx Ly Lz T N Nf κ) (crossOddGen Nf) (crossOddGen_isOdd Nf) (2 * |κ|)]
  refine Finset.sum_congr rfl fun S _ => ?_
  dsimp only [osPhi, G, fPos]; rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (2 * |κ|) ^ S.card : ℝ) : ℂ) * ((Real.sqrt (2 * |κ|) ^ S.card : ℝ) : ℂ) = ((2 * |κ| : ℝ) : ℂ) ^ S.card := by
    rw [← Complex.ofReal_mul, ← mul_pow, Real.mul_self_sqrt (by positivity), Complex.ofReal_pow]
  calc ((2 * |κ| : ℝ) : ℂ) ^ S.card * (starRingEnd ℂ) (berezinInt _) * berezinInt _
      = (((Real.sqrt (2 * |κ|) ^ S.card : ℝ) : ℂ) * ((Real.sqrt (2 * |κ|) ^ S.card : ℝ) : ℂ)) *
          (starRingEnd ℂ) (berezinInt _) * berezinInt _ := by rw [hsq]
    _ = _ := by ring

private lemma os_slab_integrand_pointwise (N Nf : ℕ) (β κ : ℝ)
    {F : SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N Nf)}
    (hF_supp : ∀ uC₁ uC₂ uP uM₁ uM₂, F (mergeConfigSUN4D uC₁ uP uM₁) = F (mergeConfigSUN4D uC₂ uP uM₂))
    (g h : CrossConfigSUN4D N Lx Ly Lz T) (wM wP : PosConfigSUN4D N Lx Ly Lz T) :
    osSlabIntegrand N Nf β κ F (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e)
        (gaugePosW (fun e => (h e)⁻¹) wP) (gaugePosW (fun e => (g e)⁻¹) wM)) =
      (∑ S : Finset (Fin (2 * Fintype.card (Fin Nf × BdryIdx Lx Ly Lz T N))),
        star (((posWeightSUN4D β wM : ℝ) : ℂ) * osPhi N Nf κ F S g wM) *
          (((posWeightSUN4D β wP : ℝ) : ℂ) * osPhi N Nf κ F S h wP)) * (osK4 N β wM wP : ℂ) := by
  unfold osSlabIntegrand
  rw [os_slab_boltzmann_factor N β g h wM wP,
    show F (reflectConfigSUN4D (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) (gaugePosW (fun e => (h e)⁻¹) wP) (gaugePosW (fun e => (g e)⁻¹) wM))) =
      F (mergeConfigSUN4D (fun _ => 1) (gaugePosW (fun e => (g e)⁻¹) wM) (fun _ => 1)) from by rw [reflect_merge_sym]; exact hF_supp _ _ _ _ _,
    show F (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) (gaugePosW (fun e => (h e)⁻¹) wP) (gaugePosW (fun e => (g e)⁻¹) wM)) =
      F (mergeConfigSUN4D (fun _ => 1) (gaugePosW (fun e => (h e)⁻¹) wP) (fun _ => 1)) from hF_supp _ _ _ _ _,
    os_slab_berezinInt_eq N Nf κ F g h wM wP]
  simp only [Finset.mul_sum, Finset.sum_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma os_fubini_generic {ι X Y Z : Type*} [Fintype ι]
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [CompactSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    {μX : Measure X} [IsProbabilityMeasure μX] {μY : Measure Y} [IsProbabilityMeasure μY]
    {μZ : Measure Z} [IsProbabilityMeasure μZ]
    {merge : X × Y × Y → Z} (hmerge_cont : Continuous merge)
    (hmerge_mp : MeasurePreserving merge (μX.prod (μY.prod μY)) μZ)
    {mulInv : X → X → X} (hmulInv_mp : ∀ g, MeasurePreserving (fun h => mulInv g h) μX μX)
    {gaugeAct : X → Y → Y} (hgauge_mp : ∀ k, MeasurePreserving (gaugeAct k) μY μY)
    {H : Z → ℂ} (hH_cont : Continuous H)
    {w : Y → ℝ} (hw_cont : Continuous w)
    {φ : ι → X → Y → ℂ} (hφ_cont : ∀ i, Continuous (fun p : X × Y => φ i p.1 p.2))
    {K : Y → Y → ℝ} (hK_cont : Continuous (fun p : Y × Y => K p.1 p.2))
    (hpt : ∀ g h wM wP, H (merge (mulInv g h, gaugeAct h wP, gaugeAct g wM)) =
      (∑ i : ι, star (((w wM : ℝ) : ℂ) * φ i g wM) * (((w wP : ℝ) : ℂ) * φ i h wP)) * (K wM wP : ℂ)) :
    (∫ U, H U ∂μZ) =
      ∫ wM, ∫ wP, (∑ i : ι, star (((w wM : ℝ) : ℂ) * ∫ g, φ i g wM ∂μX) *
        (((w wP : ℝ) : ℂ) * ∫ h, φ i h wP ∂μX)) * (K wM wP : ℂ) ∂μY ∂μY := by
  let F_raw : X × Y × Y → ℂ := fun t => H (merge t)
  have hraw_cont : Continuous F_raw := hH_cont.comp hmerge_cont
  let innerC : X → ℂ := fun uC => ∫ p, F_raw (uC, p) ∂(μY.prod μY)
  have hinnerC_cont : Continuous innerC := by
    have hre : Continuous (fun uC => (innerC uC).re) := by
      have heq : (fun uC => (innerC uC).re) = fun uC => ∫ p, (F_raw (uC, p)).re ∂(μY.prod μY) := funext fun uC =>
        (Complex.reCLM.integral_comp_comm (integrable_of_continuous_compact (hraw_cont.comp (continuous_const.prodMk continuous_id)))).symm
      rw [heq]; exact cont_paramW (Complex.continuous_re.comp hraw_cont)
    have him : Continuous (fun uC => (innerC uC).im) := by
      have heq : (fun uC => (innerC uC).im) = fun uC => ∫ p, (F_raw (uC, p)).im ∂(μY.prod μY) := funext fun uC =>
        (Complex.imCLM.integral_comp_comm (integrable_of_continuous_compact (hraw_cont.comp (continuous_const.prodMk continuous_id)))).symm
      rw [heq]; exact cont_paramW (Complex.continuous_im.comp hraw_cont)
    exact ((Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp him).mul continuous_const)).congr fun uC => Complex.re_add_im _
  have hstep1 : (∫ U, H U ∂μZ) = ∫ g, ∫ h, innerC (mulInv g h) ∂μX ∂μX := by
    rw [← mp_integral_compC hmerge_mp hH_cont, integral_prod _ (integrable_of_continuous_compact hraw_cont)]
    have hconst : ∀ g : X, (∫ h, innerC (mulInv g h) ∂μX) = ∫ uC, innerC uC ∂μX := fun g =>
      mp_integral_compC (hmulInv_mp g) hinnerC_cont
    simp_rw [hconst]; simp [innerC]
  let G4 : (X × X) × (Y × Y) → ℂ := fun p =>
    (∑ i : ι, star (((w p.2.1 : ℝ) : ℂ) * φ i p.1.1 p.2.1) *
      (((w p.2.2 : ℝ) : ℂ) * φ i p.1.2 p.2.2)) * (K p.2.1 p.2.2 : ℂ)
  have hG4_cont : Continuous G4 :=
    (continuous_finsetSum _ fun i _ =>
      (continuous_star.comp ((Complex.continuous_ofReal.comp (hw_cont.comp (continuous_fst.comp continuous_snd))).mul
        ((hφ_cont i).comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))))).mul
      ((Complex.continuous_ofReal.comp (hw_cont.comp (continuous_snd.comp continuous_snd))).mul
        ((hφ_cont i).comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))))).mul
    (Complex.continuous_ofReal.comp (hK_cont.comp continuous_snd))
  have hsh : ∀ g h : X, innerC (mulInv g h) = ∫ p, G4 ((g, h), p) ∂(μY.prod μY) := fun g h => by
    have hprod_mp := ((hgauge_mp h).prod (hgauge_mp g)).comp (Measure.measurePreserving_swap (μ := μY) (ν := μY))
    have hslice : Continuous (fun p : Y × Y => F_raw (mulInv g h, p)) :=
      hraw_cont.comp (continuous_const.prodMk continuous_id)
    dsimp only [innerC]; rw [← mp_integral_compC hprod_mp hslice]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨wM, wP⟩ => ?_)
    exact hpt g h wM wP
  rw [hstep1]; simp_rw [hsh]
  have hG4_int : Integrable G4 ((μX.prod μX).prod (μY.prod μY)) := integrable_of_continuous_compact hG4_cont
  have hswap : (∫ gh : X × X, ∫ p : Y × Y, G4 (gh, p) ∂(μY.prod μY) ∂(μX.prod μX)) =
      ∫ p : Y × Y, ∫ gh : X × X, G4 (gh, p) ∂(μX.prod μX) ∂(μY.prod μY) :=
    integral_integral_swap hG4_int
  rw [← integral_prod (fun gh : X × X => ∫ p : Y × Y, G4 (gh, p) ∂(μY.prod μY)) hG4_int.integral_prod_left,
    hswap, integral_prod _ hG4_int.integral_prod_right]
  refine integral_congr_ae (Filter.Eventually.of_forall fun wM => integral_congr_ae (Filter.Eventually.of_forall fun wP => ?_))
  dsimp only [G4]; rw [integral_mul_const]; congr 1
  exact integral_prod_sum_star_mul (μ := μX) (w wM) (w wP)
    (f₁ := fun i g => φ i g wM) (f₂ := fun i h => φ i h wP)
    (fun i => (hφ_cont i).comp (continuous_id.prodMk continuous_const))
    (fun i => (hφ_cont i).comp (continuous_id.prodMk continuous_const))

/-- **Flagship Theorem: Full Grassmann-and-Gauge 4D Osterwalder–Seiler Reflection Positivity
(Unnormalized, ALL `N, Nf : ℕ`, ALL `β ≥ 0`, ALL `κ ∈ ℝ` including `0 ≤ |κ| ≤ 1/8` and `κ = 1/8`):**
For EVERY continuous positive-time gauge-and-fermion Grassmann observable `F(U_+, ψ_+, ψ̄_+)`,
the full coupled gauge+Berezin OS inner product `⟨Θ F, F⟩` is real and nonnegative. -/
theorem wilson_qcd_4d_grassmann_os_numerator_nonneg (N Nf : ℕ) {β : ℝ} (hβ : 0 ≤ β) (κ : ℝ)
    {F : SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N Nf)}
    (hF_cont : ∀ S, Continuous fun U => F U S)
    (hF_supp : ∀ uC₁ uC₂ uP uM₁ uM₂, F (mergeConfigSUN4D uC₁ uP uM₁) = F (mergeConfigSUN4D uC₂ uP uM₂)) :
    let m := multiPosCard Lx Ly Lz T N Nf
    let I := ∫ U, (wilsonBoltzmannSUN_4D N β U : ℂ) *
      berezinInt (embedL (n := 2 * m) (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (F (reflectConfigSUN4D U))) *
        embedR (m := 2 * m) (F U) * gExp (-slabWilsonAction Nf U κ))
      ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T))
    I.im = 0 ∧ 0 ≤ I.re := by
  intro m I
  have hKc : Continuous (fun p : PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => osK4 N β p.1 p.2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      ((continuous_suNEntryCoord N a.2).comp ((continuous_apply (crossPlaqTopLink a.1)).comp continuous_fst)).mul
      ((continuous_suNEntryCoord N a.2).comp ((continuous_apply (crossPlaqTopLink a.1)).comp continuous_snd))))
  have hI_eq := os_fubini_generic
    (merge := fun t : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T =>
      mergeConfigSUN4D t.1 t.2.1 t.2.2) mergeW_cont mp_mergeW
    (mulInv := fun g h e => (g e)⁻¹ * h e)
    (fun g => mp_pi_coordwiseW (fun (e : CrossLink4D Lx Ly Lz T) u => (g e)⁻¹ * u)
      fun _ => measurePreserving_mul_left (suNHaarMeasure N) _)
    (gaugeAct := fun k => gaugePosW (fun e => (k e)⁻¹))
    (fun k => mp_pi_coordwiseW (fun (e : PosLink4D Lx Ly Lz T) u =>
        (k (crossLinkOf (linkSrc4D e.1)))⁻¹ * u * ((k (crossLinkOf (linkDst4D e.1)))⁻¹)⁻¹)
      fun _ => measurePreserving_left_right_mul_suN N _ _)
    (H := osSlabIntegrand N Nf β κ F) (continuous_osSlabIntegrand N Nf β κ hF_cont)
    (w := posWeightSUN4D β) (posWeightW_cont β)
    (φ := fun S g w => osPhi N Nf κ F S g w) (fun S => continuous_osPhi N Nf κ hF_cont S)
    (K := osK4 N β) hKc
    (os_slab_integrand_pointwise N Nf β κ hF_supp)
  dsimp only [osSlabIntegrand, osK4] at hI_eq
  rw [show I = _ from hI_eq]
  exact hermitian_exp_kernel_real_nonneg (μ := muPosSUN4D N Lx Ly Lz T) hβ
    (fun S => (Complex.continuous_ofReal.comp (posWeightW_cont β)).mul
      (continuous_integral_cross_complex (continuous_osPhi N Nf κ hF_cont S)))
    (fun a => (continuous_suNEntryCoord N a.2).comp (continuous_apply (crossPlaqTopLink a.1)))
    (fun w a => abs_suNEntryCoord_le_one N (w (crossPlaqTopLink a.1)) a.2)

/-- Normalized full Grassmann-and-gauge 4D Lattice QCD OS inner product for `N_f = 2 * NfPairs`. -/
def osGrassmannExpectQCD (N : ℕ) (β κ : ℝ) (NfPairs : ℕ)
    (F : SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N (2 * NfPairs))) : ℂ :=
  (∫ U, (wilsonBoltzmannSUN_4D N β U : ℂ) *
      berezinInt (embedL (n := 2 * multiPosCard Lx Ly Lz T N (2 * NfPairs))
          (thetaSign (osSignVec Lx Ly Lz T N (2 * NfPairs) κ) (F (reflectConfigSUN4D U))) *
        embedR (m := 2 * multiPosCard Lx Ly Lz T N (2 * NfPairs)) (F U) *
        gExp (-slabWilsonAction (2 * NfPairs) U κ))
      ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T))) /
    (qcdPartitionFn N (symL4 Lx Ly Lz T) β κ NfPairs : ℂ)

/-- **Flagship Theorem: Normalized Full Grassmann-and-Gauge 4D OS Reflection Positivity**
for all `N`, `β ≥ 0`, `|κ| < 1/8`, `NfPairs : ℕ` (`N_f = 2 * NfPairs`), and every continuous
positive-time gauge-and-fermion observable `F(U_+, ψ_+, ψ̄_+)`. -/
theorem wilson_qcd_4d_grassmann_os_reflection_positivity (N : ℕ) {β κ : ℝ} (hβ : 0 ≤ β)
    (hκ : |κ| < 1 / 8) (NfPairs : ℕ)
    {F : SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N (2 * NfPairs))}
    (hF_cont : ∀ S, Continuous fun U => F U S)
    (hF_supp : ∀ uC₁ uC₂ uP uM₁ uM₂, F (mergeConfigSUN4D uC₁ uP uM₁) = F (mergeConfigSUN4D uC₂ uP uM₂)) :
    (osGrassmannExpectQCD N β κ NfPairs F).im = 0 ∧
    0 ≤ (osGrassmannExpectQCD N β κ NfPairs F).re := by
  have hnum := wilson_qcd_4d_grassmann_os_numerator_nonneg N (2 * NfPairs) hβ κ hF_cont hF_supp
  have hZpos := qcdPartitionFn_pos N (symL4 Lx Ly Lz T) β hκ NfPairs
  unfold osGrassmannExpectQCD
  rw [Complex.div_ofReal_im, Complex.div_ofReal_re]
  exact ⟨by rw [hnum.1, zero_div], div_nonneg hnum.2 hZpos.le⟩

/-- Concrete positive-time gauge-and-fermion composites `f(U_+) • O` (covering quark bilinears,
mesons, baryons, and gauge-dressed quark operators): automatically OS reflection positive. -/
theorem wilson_qcd_4d_grassmann_os_pos_composite (N : ℕ) {β κ : ℝ} (hβ : 0 ≤ β)
    (hκ : |κ| < 1 / 8) (NfPairs : ℕ)
    (f : SUNConfig4D N (symL4 Lx Ly Lz T) → ℂ) (hf_cont : Continuous f)
    (hf_supp : ∀ uC₁ uC₂ uP uM₁ uM₂, f (mergeConfigSUN4D uC₁ uP uM₁) = f (mergeConfigSUN4D uC₂ uP uM₂))
    (O : Grassmann (2 * multiPosCard Lx Ly Lz T N (2 * NfPairs))) :
    (osGrassmannExpectQCD N β κ NfPairs (fun U => f U • O)).im = 0 ∧
    0 ≤ (osGrassmannExpectQCD N β κ NfPairs (fun U => f U • O)).re :=
  wilson_qcd_4d_grassmann_os_reflection_positivity N hβ hκ NfPairs
    (fun _ => hf_cont.mul continuous_const)
    (fun uC₁ uC₂ uP uM₁ uM₂ => by rw [hf_supp uC₁ uC₂ uP uM₁ uM₂])

/-- Concrete positive-time quark bilinear `∑_{α, β, a} Γ_{αβ} ψ̄_{f₁}(x, α, a) ψ_{f₂}(x, β, a)`
(mesons for `f₁ ≠ f₂` or `f₁ = f₂`) satisfies full 4D Grassmann-and-gauge OS reflection positivity. -/
def posQuarkBilinear (Nf : ℕ) (f₁ f₂ : Fin Nf) (Γ : Matrix (Fin 4) (Fin 4) ℂ)
    (x : PosSite4D Lx Ly Lz T) : Grassmann (2 * multiPosCard Lx Ly Lz T N Nf) :=
  let e := multiPosEquiv Lx Ly Lz T N Nf
  ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N,
    Γ α β • (psiBar (e.symm (f₁, (x, α, a))) * psi (e.symm (f₂, (x, β, a))))

/-- Concrete 3-quark positive-time `SU(3)` baryon operator `∑_{a,b,c} ε_{abc} ψ_{f₁,α,a} ψ_{f₂,β,b} ψ_{f₃,γ,c}`. -/
def posBaryonOp (Nf : ℕ) (f₁ f₂ f₃ : Fin Nf) (α β γ : Fin 4)
    (x : PosSite4D Lx Ly Lz T) : Grassmann (2 * multiPosCard Lx Ly Lz T 3 Nf) :=
  let e := multiPosEquiv Lx Ly Lz T 3 Nf
  ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
    (psi (e.symm (f₁, (x, α, σ 0))) * psi (e.symm (f₂, (x, β, σ 1))) * psi (e.symm (f₃, (x, γ, σ 2))))

theorem wilson_qcd_4d_grassmann_os_quark_bilinear_and_baryon {β κ : ℝ} (hβ : 0 ≤ β)
    (hκ : |κ| < 1 / 8) (NfPairs : ℕ) (f₁ f₂ f₃ : Fin (2 * NfPairs))
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) (α β' γ : Fin 4) (x : PosSite4D Lx Ly Lz T) :
    ((osGrassmannExpectQCD 3 β κ NfPairs (fun _ => posQuarkBilinear (N := 3) (2 * NfPairs) f₁ f₂ Γ x)).im = 0 ∧
     0 ≤ (osGrassmannExpectQCD 3 β κ NfPairs (fun _ => posQuarkBilinear (N := 3) (2 * NfPairs) f₁ f₂ Γ x)).re) ∧
    ((osGrassmannExpectQCD 3 β κ NfPairs (fun _ => posBaryonOp (2 * NfPairs) f₁ f₂ f₃ α β' γ x)).im = 0 ∧
     0 ≤ (osGrassmannExpectQCD 3 β κ NfPairs (fun _ => posBaryonOp (2 * NfPairs) f₁ f₂ f₃ α β' γ x)).re) :=
  ⟨wilson_qcd_4d_grassmann_os_reflection_positivity 3 hβ hκ NfPairs (fun _ => continuous_const) (fun _ _ _ _ _ => rfl),
   wilson_qcd_4d_grassmann_os_reflection_positivity 3 hβ hκ NfPairs (fun _ => continuous_const) (fun _ _ _ _ _ => rfl)⟩

end FullGrassmannOS

end
end EverythingIsALie.LatticeGauge.WilsonFermions4D
