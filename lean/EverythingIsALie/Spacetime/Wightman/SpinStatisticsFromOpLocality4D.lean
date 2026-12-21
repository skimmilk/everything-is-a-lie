/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.RealKallenLehmann2Pt
import EverythingIsALie.Spacetime.Wightman.SpinStatistics4D
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Operator Locality to 2-Point Jost Locality and Unconditional 4D Spin–Statistics

1. Smooth compactly-supported nonnegative Schwartz bump functions (`bumpTestFn`).
2. `RealSpectralWightmanField4D`: 4D Wightman field backed ONLY by real-`SL(2, ℂ)`-covariant
   positive-semidefinite Källén–Lehmann spectral measures (zero extended-tube or 2-point locality axioms).
3. Operator-level spacelike (anti)commutativity `⇒` Jost-point 2-point locality
   (`satisfiesSpacelikeAnticomm_of_op`, `satisfiesSpacelikeComm_of_op`) via shrinking bump functions.
4. Unconditional 4D Spin–Statistics (`spin_statistics_4d_from_op_locality_boson`, `_fermion`,
   `_general`, `bhw_and_spin_statistics_4d_master`) plus the non-vacuity witness
   `constantScalarRealSpectralField`.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

/-! ### Section 1: Smooth Compactly-Supported Nonnegative Schwartz Bump Functions -/

private abbrev Vec4 := EuclideanSpace ℝ (Fin 4)
private def vec4Equiv : Momentum ≃L[ℝ] Vec4 := (WithLp.linearEquiv 2 ℝ Momentum).symm.toContinuousLinearEquiv
private lemma norm_le_vec4Equiv (x : Momentum) : ‖x‖ ≤ ‖vec4Equiv x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun μ => PiLp.norm_apply_le (vec4Equiv x) μ

/-- Smooth, compactly-supported, nonnegative Schwartz bump function centered at `x₀` of radius `r`. -/
def bumpTestFn (x₀ : Momentum) {r : ℝ} (hr : 0 < r) : TestFn4D :=
  let b : ContDiffBump (vec4Equiv x₀) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  ((b.hasCompactSupport.comp_homeomorph vec4Equiv.toHomeomorph).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp vec4Equiv.contDiff))

lemma bumpTestFn_nonneg (x₀ : Momentum) {r : ℝ} (hr : 0 < r) (x : Momentum) :
    0 ≤ (bumpTestFn x₀ hr x).re ∧ (bumpTestFn x₀ hr x).im = 0 :=
  ⟨(⟨r / 2, r, half_pos hr, half_lt_self hr⟩ : ContDiffBump (vec4Equiv x₀)).nonneg, Complex.ofReal_im _⟩

lemma bumpTestFn_hasCompactSupport (x₀ : Momentum) {r : ℝ} (hr : 0 < r) : HasCompactSupport (bumpTestFn x₀ hr) :=
  ((⟨r / 2, r, half_pos hr, half_lt_self hr⟩ : ContDiffBump (vec4Equiv x₀)).hasCompactSupport.comp_homeomorph
    vec4Equiv.toHomeomorph).comp_left Complex.ofReal_zero

lemma bumpTestFn_tsupport_subset (x₀ : Momentum) {r : ℝ} (hr : 0 < r) :
    tsupport (bumpTestFn x₀ hr) ⊆ Metric.closedBall x₀ r := by
  let b : ContDiffBump (vec4Equiv x₀) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have h1 : tsupport (bumpTestFn x₀ hr) ⊆ tsupport (fun x => b (vec4Equiv x)) := tsupport_comp_subset Complex.ofReal_zero _
  have h2 : tsupport (fun x => b (vec4Equiv x)) = vec4Equiv ⁻¹' tsupport b := tsupport_comp_eq_preimage b vec4Equiv.toHomeomorph
  intro x hx
  have hmem : vec4Equiv x ∈ Metric.closedBall (vec4Equiv x₀) r := by have hx1 := h1 hx; rw [h2, b.tsupport_eq] at hx1; exact hx1
  rw [Metric.mem_closedBall, dist_eq_norm] at hmem ⊢; rw [← map_sub] at hmem
  exact (norm_le_vec4Equiv (x - x₀)).trans hmem

lemma bumpTestFn_integral_pos (x₀ : Momentum) {r : ℝ} (hr : 0 < r) :
    0 < ∫ x : Momentum, (bumpTestFn x₀ hr x).re := by
  let b : ContDiffBump (vec4Equiv x₀) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have h1 : b (vec4Equiv x₀) ≠ 0 := by rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)]; exact one_ne_zero
  exact (b.continuous.comp vec4Equiv.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (b.hasCompactSupport.comp_homeomorph vec4Equiv.toHomeomorph) (fun _ => b.nonneg) h1

lemma bumpTestFn_spacelike_nbhd {ξ : Momentum} (hξ : ξ ∈ SpacelikeSet) :
    ∃ r > 0, ∀ x ∈ Metric.closedBall ξ r, ∀ y ∈ Metric.closedBall (0 : Momentum) r, (x - y) ∈ SpacelikeSet := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_spacelikeSet ξ hξ
  refine ⟨δ / 3, by positivity, fun x hx y hy => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]; rw [Metric.mem_closedBall, dist_eq_norm] at hx hy; rw [sub_zero] at hy
  have htri : ‖(x - y) - ξ‖ ≤ ‖x - ξ‖ + ‖y‖ := by
    rw [show (x - y) - ξ = (x - ξ) + (-y) by abel]; simpa [norm_neg] using norm_add_le (x - ξ) (-y)
  linarith

/-! ### Section 2: Real-Spectral Wightman Fields and Derivation of `WightmanField4D` -/

/-- 4D Wightman field backed ONLY by real-`SL(2, ℂ)`-covariant positive-semidefinite Källén–Lehmann
spectral measures `(spec_plus, spec_minus)` — zero extended-tube or 2-point locality axioms. -/
structure RealSpectralWightmanField4D {d : ℕ} (ρ : SpinorRep d) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  U : PoincareCover →* (H →ₗᵢ[ℂ] H)
  U_trans_cont : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ
  spectral_condition : (snagCovariantMomentumPVM U U_trans_cont).E ClosedForwardCone = 1
  Ω : H
  Ω_norm : ‖Ω‖ = 1
  Ω_inv : ∀ g : PoincareCover, U g Ω = Ω
  domain : Submodule ℂ H
  domain_dense : Dense (domain : Set H)
  Ω_mem_domain : Ω ∈ domain
  domain_poincare_inv : ∀ (g : PoincareCover) {ψ : H}, ψ ∈ domain → U g ψ ∈ domain
  field : Fin d → TestFn4D → (domain →ₗ[ℂ] domain)
  fieldAdj : Fin d → TestFn4D → (domain →ₗ[ℂ] domain)
  field_adj_inner : ∀ (α : Fin d) (f : TestFn4D) (ψ χ : domain),
    ⟪(field α f ψ : H), (χ : H)⟫_ℂ = ⟪(ψ : H), (fieldAdj α (conjTestFn f) χ : H)⟫_ℂ
  poincare_covariant : ∀ (g : PoincareCover) (α : Fin d) (f : TestFn4D) (ψ : domain),
    U g (field α f ψ : H) =
      ∑ β : Fin d, (ρ.toRealRep g.rot⁻¹ α β) •
        (field β (poincareTestAct g f) ⟨U g (ψ : H), domain_poincare_inv g ψ.2⟩ : H)
  spec_plus : RealKallenLehmannSpectral ρ
  spec_minus : RealKallenLehmannSpectral ρ
  twoPoint_integrable_plus : ∀ (α β : Fin d) (f g : TestFn4D),
    Integrable (fun p : Momentum => minkFourierNeg f p * minkFourierPos g p * spec_plus.M p α β) spec_plus.ν
  twoPoint_integrable_minus : ∀ (α β : Fin d) (f g : TestFn4D),
    Integrable (fun p : Momentum => minkFourierPos f p * minkFourierNeg g p * spec_minus.M p α β) spec_minus.ν
  twoPoint_inner_plus : ∀ (α β : Fin d) (f g : TestFn4D),
    ⟪(fieldAdj α (conjTestFn f) ⟨Ω, Ω_mem_domain⟩ : H), (fieldAdj β g ⟨Ω, Ω_mem_domain⟩ : H)⟫_ℂ =
      ∫ p : Momentum, minkFourierNeg f p * minkFourierPos g p * spec_plus.M p α β ∂spec_plus.ν
  twoPoint_inner_minus : ∀ (α β : Fin d) (f g : TestFn4D),
    ⟪(field β (conjTestFn g) ⟨Ω, Ω_mem_domain⟩ : H), (field α f ⟨Ω, Ω_mem_domain⟩ : H)⟫_ℂ =
      ∫ p : Momentum, minkFourierPos f p * minkFourierNeg g p * spec_minus.M p α β ∂spec_minus.ν

def RealOpSpacelikeComm {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : RealSpectralWightmanField4D ρ H) : Prop :=
  ∀ (α β : Fin d) (f g : TestFn4D), SpacelikeSeparated f g → ∀ ψ : F.domain,
    F.field α f (F.fieldAdj β g ψ) - F.fieldAdj β g (F.field α f ψ) = 0

def RealOpSpacelikeAnticomm {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : RealSpectralWightmanField4D ρ H) : Prop :=
  ∀ (α β : Fin d) (f g : TestFn4D), SpacelikeSeparated f g → ∀ ψ : F.domain,
    F.field α f (F.fieldAdj β g ψ) + F.fieldAdj β g (F.field α f ψ) = 0

private lemma conjTestFn_conjTestFn (f : TestFn4D) : conjTestFn (conjTestFn f) = f := by
  ext x; simp [conjTestFn_apply]

private lemma minkFourierNeg_conjTestFn (f : TestFn4D) (p : Momentum) :
    minkFourierNeg (conjTestFn f) p = star (minkFourierPos f p) := by
  dsimp only [minkFourierNeg, minkFourierPos]
  rw [show star (∫ x : Momentum, f x * Complex.exp (I * (minkDot p x : ℂ))) =
      ∫ x : Momentum, star (f x * Complex.exp (I * (minkDot p x : ℂ))) by
    simpa [Complex.star_def] using (Complex.conjCLE.integral_comp_comm
      (φ := fun x => f x * Complex.exp (I * (minkDot p x : ℂ)))).symm]
  refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only
  rw [conjTestFn_apply, star_mul', Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private lemma norm_sq_eq_diagMeasure_integral {d : ℕ} {ρ : SpinorRep d} (S : RealKallenLehmannSpectral ρ)
    (α : Fin d) (f : TestFn4D) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : H)
    (hint : Integrable (fun p : Momentum => minkFourierPos f p * minkFourierNeg (conjTestFn f) p * S.M p α α) S.ν)
    (hinner : ⟪v, v⟫_ℂ = ∫ p : Momentum, minkFourierPos f p * minkFourierNeg (conjTestFn f) p * S.M p α α ∂S.ν) :
    ‖v‖ ^ 2 = ∫ p : Momentum, ‖minkFourierPos f p‖ ^ 2 ∂(S.diagMeasure α) := by
  have hre : ‖v‖ ^ 2 = Complex.reCLM (∫ p, minkFourierPos f p * minkFourierNeg (conjTestFn f) p * S.M p α α ∂S.ν) := by
    have h1 := congr_arg Complex.re hinner
    rw [inner_self_eq_norm_sq_to_K] at h1
    change ((‖v‖ : ℂ) ^ 2).re = _ at h1
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at h1; exact h1
  have hmeas : Measurable (fun p => ENNReal.ofReal (S.M p α α).re) :=
    (Complex.continuous_re.measurable.comp (S.meas α α)).ennreal_ofReal
  rw [hre, ← Complex.reCLM.integral_comp_comm hint, RealKallenLehmannSpectral.diagMeasure,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_; filter_upwards [S.ae_mem_closedForwardCone] with p hp
  have ⟨hnn, _⟩ := S.diag_nonneg_and_im_zero hp α
  change (minkFourierPos f p * minkFourierNeg (conjTestFn f) p * S.M p α α).re = _
  rw [minkFourierNeg_conjTestFn, smul_eq_mul, ENNReal.toReal_ofReal hnn, Complex.star_def,
    Complex.mul_conj', Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_comm]

/-- Every `RealSpectralWightmanField4D` derives a full `WightmanField4D` via 2-point BHW. -/
def RealSpectralWightmanField4D.toWightmanField4D {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : RealSpectralWightmanField4D ρ H) : WightmanField4D ρ H where
  U := F.U
  U_trans_cont := F.U_trans_cont
  spectral_condition := F.spectral_condition
  Ω := F.Ω
  Ω_norm := F.Ω_norm
  Ω_inv := F.Ω_inv
  domain := F.domain
  domain_dense := F.domain_dense
  Ω_mem_domain := F.Ω_mem_domain
  domain_poincare_inv := F.domain_poincare_inv
  field := F.field
  fieldAdj := F.fieldAdj
  field_adj_inner := F.field_adj_inner
  poincare_covariant := F.poincare_covariant
  twoPoint := kallenLehmannTwoPoint_of_realSpectral hρ F.spec_plus F.spec_minus
  norm_sq_field_vac α f := norm_sq_eq_diagMeasure_integral F.spec_minus α f _
    (F.twoPoint_integrable_minus α α f (conjTestFn f))
    (by simpa [conjTestFn_conjTestFn] using F.twoPoint_inner_minus α α f (conjTestFn f))
  norm_sq_fieldAdj_vac α f := norm_sq_eq_diagMeasure_integral F.spec_plus α f _
    ((F.twoPoint_integrable_plus α α (conjTestFn f) f).congr (ae_of_all _ fun _ => by ring))
    (by have h := F.twoPoint_inner_plus α α (conjTestFn f) f; rw [conjTestFn_conjTestFn] at h
        rw [h]; exact integral_congr_ae (ae_of_all _ fun _ => by ring))

/-! ### Section 3: Operator Locality `⇒` 2-Point Jost Locality and Unconditional Spin–Statistics -/

private lemma shrinking_bump_vanishes {Hfn : Momentum → ℂ} {ξ : Momentum} (hξ : ξ ∈ SpacelikeSet)
    (hH_cont : ContinuousOn Hfn SpacelikeSet)
    (hzero : ∀ {r : ℝ} (hr : 0 < r),
      (∀ x ∈ Metric.closedBall ξ r, ∀ y ∈ Metric.closedBall (0 : Momentum) r, (x - y) ∈ SpacelikeSet) →
      (∫ x : Momentum, ∫ y : Momentum, bumpTestFn ξ hr x * bumpTestFn 0 hr y * Hfn (x - y)) = 0) :
    Hfn ξ = 0 := by
  by_contra hne; set c : ℝ := ‖Hfn ξ‖; have hc : 0 < c := norm_pos_iff.mpr hne
  obtain ⟨r₁, hr₁, hsep₁⟩ := bumpTestFn_spacelike_nbhd hξ
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hH_cont.continuousAt (isOpen_spacelikeSet.mem_nhds hξ)) (c / 2) (half_pos hc)
  let r : ℝ := min r₁ (δ / 3); have hr : 0 < r := lt_min hr₁ (by positivity)
  have hsep_r : ∀ x ∈ Metric.closedBall ξ r, ∀ y ∈ Metric.closedBall (0 : Momentum) r, (x - y) ∈ SpacelikeSet :=
    fun x hx y hy => hsep₁ x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)
      y (Metric.closedBall_subset_closedBall (min_le_left _ _) hy)
  let f := bumpTestFn ξ hr; let g := bumpTestFn 0 hr
  have hsep_fg : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, (x - y) ∈ SpacelikeSet :=
    fun x hx y hy => hsep_r x (bumpTestFn_tsupport_subset ξ hr hx) y (bumpTestFn_tsupport_subset 0 hr hy)
  have hIf := bumpTestFn_integral_pos ξ hr; have hIg := bumpTestFn_integral_pos 0 hr
  have hf_eq (x : Momentum) : f x = ((f x).re : ℂ) := Complex.ext rfl (by simp [f, (bumpTestFn_nonneg ξ hr x).2])
  have hg_eq (y : Momentum) : g y = ((g y).re : ℂ) := Complex.ext rfl (by simp [g, (bumpTestFn_nonneg 0 hr y).2])
  have hnorm_f (x : Momentum) : ‖f x‖ = (f x).re := by rw [hf_eq x, Complex.norm_real, Real.norm_of_nonneg (bumpTestFn_nonneg ξ hr x).1]; rfl
  have hnorm_g (y : Momentum) : ‖g y‖ = (g y).re := by rw [hg_eq y, Complex.norm_real, Real.norm_of_nonneg (bumpTestFn_nonneg 0 hr y).1]; rfl
  have hint_c : Integrable (fun q : Momentum × Momentum => f q.1 * g q.2 * Hfn ξ) (volume.prod volume) :=
    (f.integrable.mul_prod g.integrable).mul_const (Hfn ξ)
  have hint_v := integrable_mul_kernel_of_spacelike (bumpTestFn_hasCompactSupport ξ hr) (bumpTestFn_hasCompactSupport 0 hr) hsep_fg hH_cont
  have hprod_0 : (∫ q : Momentum × Momentum, f q.1 * g q.2 * Hfn (q.1 - q.2) ∂(volume.prod volume)) = 0 := by
    rw [integral_prod _ hint_v]; exact hzero hr hsep_r
  have hprod_c : (∫ q : Momentum × Momentum, f q.1 * g q.2 * Hfn ξ ∂(volume.prod volume)) =
      (((∫ x : Momentum, (f x).re) * (∫ y : Momentum, (g y).re) : ℝ) : ℂ) * Hfn ξ := by
    rw [integral_mul_const, integral_prod_mul,
      show (∫ x, f x) = ((∫ x, (f x).re : ℝ) : ℂ) by
        rw [show (fun x => f x) = fun x => Complex.ofRealCLM ((f x).re) from funext hf_eq,
          Complex.ofRealCLM.integral_comp_comm (show Integrable (fun x => (f x).re) volume from Complex.reCLM.integrable_comp f.integrable)]; rfl,
      show (∫ y, g y) = ((∫ y, (g y).re : ℝ) : ℂ) by
        rw [show (fun y => g y) = fun y => Complex.ofRealCLM ((g y).re) from funext hg_eq,
          Complex.ofRealCLM.integral_comp_comm (show Integrable (fun y => (g y).re) volume from Complex.reCLM.integrable_comp g.integrable)]; rfl]
    push_cast; rfl
  have hdiff : ‖∫ q : Momentum × Momentum, f q.1 * g q.2 * Hfn ξ ∂(volume.prod volume)‖ ≤
      (c / 2) * ((∫ x : Momentum, (f x).re) * (∫ y : Momentum, (g y).re)) := by
    rw [← sub_zero (∫ q, f q.1 * g q.2 * Hfn ξ ∂(volume.prod volume)), ← hprod_0, ← integral_sub hint_c hint_v]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint_c.sub hint_v).norm
      ((f.integrable.norm.mul_prod g.integrable.norm).const_mul (c / 2)) fun q => ?_).trans_eq ?_)
    · change ‖f q.1 * g q.2 * Hfn ξ - f q.1 * g q.2 * Hfn (q.1 - q.2)‖ ≤ _
      rw [← mul_sub, norm_mul, norm_mul]
      by_cases hq : q.1 ∈ tsupport f ∧ q.2 ∈ tsupport g
      · have hx := Metric.mem_closedBall.mp (bumpTestFn_tsupport_subset ξ hr hq.1)
        have hy := Metric.mem_closedBall.mp (bumpTestFn_tsupport_subset 0 hr hq.2)
        rw [dist_eq_norm] at hx hy; rw [sub_zero] at hy
        have htri : ‖(q.1 - q.2) - ξ‖ ≤ ‖q.1 - ξ‖ + ‖q.2‖ := by
          rw [show (q.1 - q.2) - ξ = (q.1 - ξ) + (-q.2) by abel]; simpa [norm_neg] using norm_add_le (q.1 - ξ) (-q.2)
        have hlt : ‖Hfn ξ - Hfn (q.1 - q.2)‖ ≤ c / 2 := by
          have := hclose (by rw [dist_eq_norm]; have : r ≤ δ / 3 := min_le_right _ _; linarith)
          rw [dist_comm, dist_eq_norm] at this; exact this.le
        have := mul_le_mul_of_nonneg_left hlt (mul_nonneg (norm_nonneg (f q.1)) (norm_nonneg (g q.2))); linarith
      · by_cases hf0 : q.1 ∈ tsupport f
        · rw [image_eq_zero_of_notMem_tsupport (fun hg0 => hq ⟨hf0, hg0⟩), norm_zero, mul_zero, zero_mul, mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport hf0, norm_zero, zero_mul, zero_mul, mul_zero]
    · rw [integral_const_mul, integral_prod_mul (f := fun x => ‖f x‖) (g := fun y => ‖g y‖)]; simp_rw [hnorm_f, hnorm_g]
  rw [hprod_c, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hIf.le hIg.le)] at hdiff
  nlinarith [mul_pos hIf hIg]

private lemma jost_locality_of_op_sign {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : RealSpectralWightmanField4D ρ H) (ε : ℂ)
    (hop : ∀ (α β : Fin d) (f g : TestFn4D), SpacelikeSeparated f g →
      F.field α f (F.fieldAdj β g ⟨F.Ω, F.Ω_mem_domain⟩) +
        ε • F.fieldAdj β g (F.field α f ⟨F.Ω, F.Ω_mem_domain⟩) = 0) :
    ∀ ξ ∈ SpacelikeSet,
      bhwExtend2Pt hρ F.spec_plus.laplaceKernel (realVecC ξ) +
        ε • bhwExtend2Pt hρ F.spec_minus.laplaceKernel (realVecC (-ξ)) = 0 := by
  have hbhw_p := bargmann_hall_wightman_2pt hρ F.spec_plus.laplaceKernel_differentiableOn_forwardTube
    (fun A _ hz => F.spec_plus.laplaceKernel_real_covariant A hz)
  have hbhw_m := bargmann_hall_wightman_2pt hρ F.spec_minus.laplaceKernel_differentiableOn_forwardTube
    (fun A _ hz => F.spec_minus.laplaceKernel_real_covariant A hz)
  intro ξ hξ; ext α β
  let Hp : Momentum → ℂ := fun ζ => bhwExtend2Pt hρ F.spec_plus.laplaceKernel (realVecC ζ) α β
  let Hm : Momentum → ℂ := fun ζ => bhwExtend2Pt hρ F.spec_minus.laplaceKernel (realVecC (-ζ)) α β
  let Hfn : Momentum → ℂ := fun ζ => Hp ζ + ε * Hm ζ
  have hrc : Continuous realVecC := continuous_pi fun μ => Complex.continuous_ofReal.comp (continuous_apply μ)
  have hHp_cont : ContinuousOn Hp SpacelikeSet := (hbhw_p.1 α β).continuousOn.comp hrc.continuousOn fun _ => spacelike_mem_extendedTube
  have hHm_cont : ContinuousOn Hm SpacelikeSet :=
    (hbhw_m.1 α β).continuousOn.comp (hrc.comp continuous_neg).continuousOn fun _ h => spacelike_mem_extendedTube (neg_mem_spacelikeSet h)
  have hH_cont : ContinuousOn Hfn SpacelikeSet := hHp_cont.add (continuousOn_const.mul hHm_cont)
  refine shrinking_bump_vanishes hξ hH_cont fun {r} hr hsep_r => ?_
  let f := bumpTestFn ξ hr; let g := bumpTestFn 0 hr
  have hf_s := bumpTestFn_hasCompactSupport ξ hr; have hg_s := bumpTestFn_hasCompactSupport 0 hr
  have hsep_fg : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, (x - y) ∈ SpacelikeSet :=
    fun x hx y hy => hsep_r x (bumpTestFn_tsupport_subset ξ hr hx) y (bumpTestFn_tsupport_subset 0 hr hy)
  have hsp : SpacelikeSeparated f g := fun x y hx hy => hsep_fg x (subset_tsupport f hx) y (subset_tsupport g hy)
  have hinner0 : ⟪(F.Ω : H), ((F.field α f (F.fieldAdj β g ⟨F.Ω, F.Ω_mem_domain⟩) : F.domain) : H)⟫_ℂ +
      ε * ⟪(F.Ω : H), ((F.fieldAdj β g (F.field α f ⟨F.Ω, F.Ω_mem_domain⟩) : F.domain) : H)⟫_ℂ = 0 := by
    simpa [inner_add_right, inner_smul_right] using
      congr_arg (fun v : H => ⟪F.Ω, v⟫_ℂ) (congr_arg Subtype.val (hop α β f g hsp))
  have ht1 : ⟪(F.Ω : H), ((F.field α f (F.fieldAdj β g ⟨F.Ω, F.Ω_mem_domain⟩) : F.domain) : H)⟫_ℂ =
      ∫ p : Momentum, minkFourierNeg f p * minkFourierPos g p * F.spec_plus.M p α β ∂F.spec_plus.ν := by
    rw [← F.twoPoint_inner_plus α β f g, ← inner_conj_symm,
      F.field_adj_inner α f (F.fieldAdj β g ⟨F.Ω, F.Ω_mem_domain⟩) ⟨F.Ω, F.Ω_mem_domain⟩, inner_conj_symm]
  have ht2 : ⟪(F.Ω : H), ((F.fieldAdj β g (F.field α f ⟨F.Ω, F.Ω_mem_domain⟩) : F.domain) : H)⟫_ℂ =
      ∫ p : Momentum, minkFourierPos f p * minkFourierNeg g p * F.spec_minus.M p α β ∂F.spec_minus.ν := by
    rw [← F.twoPoint_inner_minus α β f g]
    have h := F.field_adj_inner β (conjTestFn g) ⟨F.Ω, F.Ω_mem_domain⟩ (F.field α f ⟨F.Ω, F.Ω_mem_domain⟩)
    rw [conjTestFn_conjTestFn] at h; rw [h]
  rw [ht1, ht2, bhw_boundary_pairing_plus hρ F.spec_plus α β hf_s hg_s hsep_fg (F.twoPoint_integrable_plus α β f g),
    bhw_boundary_pairing_minus hρ F.spec_minus α β hf_s hg_s hsep_fg (F.twoPoint_integrable_minus α β f g)] at hinner0
  have hint_p := integrable_mul_kernel_of_spacelike hf_s hg_s hsep_fg hHp_cont
  have hint_m := integrable_mul_kernel_of_spacelike hf_s hg_s hsep_fg hHm_cont
  rw [← hinner0, ← integral_prod _ hint_p, ← integral_prod _ hint_m, ← integral_const_mul,
    ← integral_add hint_p (hint_m.const_mul ε), ← integral_prod _ (integrable_mul_kernel_of_spacelike hf_s hg_s hsep_fg hH_cont)]
  exact integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ => by dsimp only [Hfn]; ring)

/-- Operator-level spacelike anticommutation implies 2-point Jost-point anticommutation. -/
theorem satisfiesSpacelikeAnticomm_of_op {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : RealSpectralWightmanField4D ρ H) (hanti : RealOpSpacelikeAnticomm F) :
    SatisfiesSpacelikeAnticomm (kallenLehmannTwoPoint_of_realSpectral hρ F.spec_plus F.spec_minus) := fun ξ hξ => by
  simpa [kallenLehmannTwoPoint_of_realSpectral] using jost_locality_of_op_sign hρ F 1
    (fun α β f g hsp => by simpa using hanti α β f g hsp ⟨F.Ω, F.Ω_mem_domain⟩) ξ hξ

/-- Operator-level spacelike commutation implies 2-point Jost-point commutation. -/
theorem satisfiesSpacelikeComm_of_op {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : RealSpectralWightmanField4D ρ H) (hcomm : RealOpSpacelikeComm F) :
    SatisfiesSpacelikeComm (kallenLehmannTwoPoint_of_realSpectral hρ F.spec_plus F.spec_minus) := fun ξ hξ => by
  simpa [kallenLehmannTwoPoint_of_realSpectral, sub_eq_add_neg] using jost_locality_of_op_sign hρ F (-1)
    (fun α β f g hsp => by simpa [sub_eq_add_neg] using hcomm α β f g hsp ⟨F.Ω, F.Ω_mem_domain⟩) ξ hξ

/-- **Unconditional 4D Spin–Statistics Theorem (Bosons):** Integer spin + operator-level spacelike
anticommutation + real-`SL(2, ℂ)`-covariant spectral measures `⇒ φ_α(f) Ω = 0 ∧ φ_α†(f) Ω = 0`. -/
theorem spin_statistics_4d_from_op_locality_boson {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : RealSpectralWightmanField4D ρ H) (heven : Even ρ.parity) (hanti : RealOpSpacelikeAnticomm F) :
    ∀ (α : Fin d) (f : TestFn4D), F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 :=
  spin_statistics_4d_boson_anticomm_vanishes (F.toWightmanField4D hρ) heven (satisfiesSpacelikeAnticomm_of_op hρ F hanti)

/-- **Unconditional 4D Spin–Statistics Theorem (Fermions):** Half-integer spin + operator-level
spacelike commutation + real-`SL(2, ℂ)`-covariant spectral measures `⇒ φ_α(f) Ω = 0 ∧ φ_α†(f) Ω = 0`. -/
theorem spin_statistics_4d_from_op_locality_fermion {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : RealSpectralWightmanField4D ρ H) (hodd : Odd ρ.parity) (hcomm : RealOpSpacelikeComm F) :
    ∀ (α : Fin d) (f : TestFn4D), F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 :=
  spin_statistics_4d_fermion_comm_vanishes (F.toWightmanField4D hρ) hodd (satisfiesSpacelikeComm_of_op hρ F hcomm)

/-- **Unconditional General `(j₁, j₂)` 4D Spin–Statistics Theorem** for every `generalSpinorRep n₁ n₂`. -/
theorem spin_statistics_4d_from_op_locality_general {n₁ n₂ : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : RealSpectralWightmanField4D (generalSpinorRep n₁ n₂) H)
    (hwrong : (Even (n₁ + n₂) ∧ RealOpSpacelikeAnticomm F) ∨ (Odd (n₁ + n₂) ∧ RealOpSpacelikeComm F)) :
    ∀ (α : Fin (2 ^ n₁ * 2 ^ n₂)) (f : TestFn4D),
      F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 := by
  rcases hwrong with ⟨he, ha⟩ | ⟨ho, hc⟩
  · exact spin_statistics_4d_from_op_locality_boson (isHolomorphicSpinorRep_general n₁ n₂) F
      (by rwa [generalSpinorRep_parity]) ha
  · exact spin_statistics_4d_from_op_locality_fermion (isHolomorphicSpinorRep_general n₁ n₂) F
      (by rwa [generalSpinorRep_parity]) hc

/-- Non-vacuity witness: constant scalar field `φ(f) ψ = (∫ f) • ψ` on `H = ℂ`. -/
def constantScalarRealSpectralField : RealSpectralWightmanField4D scalarSpinorRep ℂ where
  U := constantScalarWightmanField.U
  U_trans_cont := constantScalarWightmanField.U_trans_cont
  spectral_condition := constantScalarWightmanField.spectral_condition
  Ω := constantScalarWightmanField.Ω
  Ω_norm := constantScalarWightmanField.Ω_norm
  Ω_inv := constantScalarWightmanField.Ω_inv
  domain := constantScalarWightmanField.domain
  domain_dense := constantScalarWightmanField.domain_dense
  Ω_mem_domain := constantScalarWightmanField.Ω_mem_domain
  domain_poincare_inv := constantScalarWightmanField.domain_poincare_inv
  field := constantScalarWightmanField.field
  fieldAdj := constantScalarWightmanField.fieldAdj
  field_adj_inner := constantScalarWightmanField.field_adj_inner
  poincare_covariant := constantScalarWightmanField.poincare_covariant
  spec_plus := constantScalarRealSpectral
  spec_minus := constantScalarRealSpectral
  twoPoint_integrable_plus _ _ _ _ := integrable_dirac (by exact enorm_lt_top)
  twoPoint_integrable_minus _ _ _ _ := integrable_dirac (by exact enorm_lt_top)
  twoPoint_inner_plus α β f g := by
    have hα : α = 0 := Subsingleton.elim α 0; have hβ : β = 0 := Subsingleton.elim β 0; subst hα hβ
    change ⟪(∫ x : Momentum, star (f x)) * (1 : ℂ), (∫ y : Momentum, g y) * (1 : ℂ)⟫_ℂ = _
    rw [show ∫ x : Momentum, star (f x) = star (∫ x : Momentum, f x) by
      simpa [Complex.star_def] using Complex.conjCLE.integral_comp_comm (φ := fun x => f x)]
    simp [constantScalarRealSpectral, minkFourierNeg, minkFourierPos, minkDot, mul_comm]
  twoPoint_inner_minus α β f g := by
    have hα : α = 0 := Subsingleton.elim α 0; have hβ : β = 0 := Subsingleton.elim β 0; subst hα hβ
    change ⟪(∫ y : Momentum, star (g y)) * (1 : ℂ), (∫ x : Momentum, f x) * (1 : ℂ)⟫_ℂ = _
    rw [show ∫ y : Momentum, star (g y) = star (∫ y : Momentum, g y) by
      simpa [Complex.star_def] using Complex.conjCLE.integral_comp_comm (φ := fun y => g y)]
    simp [constantScalarRealSpectral, minkFourierNeg, minkFourierPos, minkDot, mul_comm]

theorem constantScalarRealSpectralField_bosonic :
    RealOpSpacelikeComm constantScalarRealSpectralField ∧
    ¬ RealOpSpacelikeAnticomm constantScalarRealSpectralField := by
  refine ⟨fun _ _ f g _ ψ => Subtype.ext (by
      change (∫ x, f x) * ((∫ y, g y) * (ψ : ℂ)) - (∫ y, g y) * ((∫ x, f x) * (ψ : ℂ)) = 0; ring),
    fun hanti => ?_⟩
  have h0 := spin_statistics_4d_from_op_locality_boson isHolomorphicSpinorRep_scalar
    constantScalarRealSpectralField (by simp [scalarSpinorRep]) hanti 0 (bumpTestFn 0 zero_lt_one)
  have hval : (∫ x : Momentum, bumpTestFn 0 zero_lt_one x) = 0 := by
    have h := congr_arg Subtype.val h0.1; change (∫ x, bumpTestFn 0 zero_lt_one x) * (1 : ℂ) = 0 at h; simpa using h
  have hre : Complex.reCLM (∫ x : Momentum, bumpTestFn 0 zero_lt_one x) = 0 := by rw [hval, map_zero]
  rw [← Complex.reCLM.integral_comp_comm (bumpTestFn 0 zero_lt_one).integrable] at hre
  exact (bumpTestFn_integral_pos 0 zero_lt_one).ne' hre

/-- **Master Theorem (First-Principles 2-Point BHW & Unconditional 4D Spin–Statistics):**
Bundles the 2-point Bargmann–Hall–Wightman theorem, unconditional bosonic/fermionic/general
Spin–Statistics from real-covariant spectral measures and operator locality, and non-vacuity. -/
theorem bhw_and_spin_statistics_4d_master :
    (∀ {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
      {W : (Fin 4 → ℂ) → Matrix (Fin d) (Fin d) ℂ},
      (∀ α β, DifferentiableOn ℂ (fun z => W z α β) ForwardTube) →
      (∀ (A : SL2C) {z : Fin 4 → ℂ}, z ∈ ForwardTube →
        W (complexLorentzAct A (sl2cAdjInv A) z) = ρ.toRealRep A * W z * (ρ.toRealRep A)ᴴ) →
      (∀ α β, DifferentiableOn ℂ (fun z => bhwExtend2Pt hρ W z α β) ExtendedTube) ∧
      (∀ z ∈ ForwardTube, bhwExtend2Pt hρ W z = W z) ∧
      (∀ (A B : SL2C) {z : Fin 4 → ℂ}, z ∈ ExtendedTube →
        bhwExtend2Pt hρ W (complexLorentzAct A B z) =
          ρ.holoRep (A, B) * bhwExtend2Pt hρ W z * ρ.adjHoloRep A B)) ∧
    (∀ {d : ℕ} {ρ : SpinorRep d}, IsHolomorphicSpinorRep ρ → ∀ {H : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (F : RealSpectralWightmanField4D ρ H), Even ρ.parity → RealOpSpacelikeAnticomm F →
      ∀ α f, F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0) ∧
    (∀ {d : ℕ} {ρ : SpinorRep d}, IsHolomorphicSpinorRep ρ → ∀ {H : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (F : RealSpectralWightmanField4D ρ H), Odd ρ.parity → RealOpSpacelikeComm F →
      ∀ α f, F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0) ∧
    (∀ {n₁ n₂ : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (F : RealSpectralWightmanField4D (generalSpinorRep n₁ n₂) H),
      ((Even (n₁ + n₂) ∧ RealOpSpacelikeAnticomm F) ∨ (Odd (n₁ + n₂) ∧ RealOpSpacelikeComm F)) →
      ∀ α f, F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 ∧ F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0) ∧
    (RealOpSpacelikeComm constantScalarRealSpectralField ∧
      ¬ RealOpSpacelikeAnticomm constantScalarRealSpectralField) := by
  refine ⟨?_, ?_, ?_, ?_, constantScalarRealSpectralField_bosonic⟩
  · intro _ _ hρ _ hholo hreal; have ⟨h1, h2, h3, _⟩ := bargmann_hall_wightman_2pt hρ hholo hreal; exact ⟨h1, h2, h3⟩
  · intro _ _ hρ _ _ _ _ F he ha; exact spin_statistics_4d_from_op_locality_boson hρ F he ha
  · intro _ _ hρ _ _ _ _ F ho hc; exact spin_statistics_4d_from_op_locality_fermion hρ F ho hc
  · intro _ _ _ _ _ _ F hw; exact spin_statistics_4d_from_op_locality_general F hw

end
end EverythingIsALie.Spacetime.Wightman
