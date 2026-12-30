/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicMackey.TachyonicGauge
import SymmetryPhysics.Spacetime.Wigner.SNAGExistence

/-!
# Canonical Tachyonic Induced Momentum PVM & Automatic PVM Intertwining

1. **Canonical Covariant Momentum PVM (`wignerTachyonicInducedPVM`):** Equips every generic
   Mackey-induced tachyonic representation `wignerTachyonicInducedRep μ hμ ρ hρ_cont` with its
   canonical covariant momentum PVM acting by `tachyonIndMulOp μ (tachyonVec μ ⁻¹' s)`, proves
   orbit concentration on `momentumOrbit (tachyonicRep μ)` and `RegimeTachyonic`, and identifies
   it with `snagCovariantMomentumPVM`.
2. **Automatic PVM Intertwining (`intertwines_pvm_of_unitaryEquiv_tm`,
   `proj_comm_pvm_of_invariant_tm`):** Any unitary equivalence or closed invariant subspace
   projection automatically intertwines the unique covariant momentum PVM.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner.TachyonicMackey
open Complex Matrix MeasureTheory Function Filter TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology TachyonicMackey
noncomputable section

namespace TachyonicMackey

/-! ### Section 1: Canonical Covariant Momentum PVM for `wignerTachyonicInducedRep` -/

section InducedPVM
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma measurable_tachyonVec_tm (μ : ℝ) : Measurable (tachyonVec μ) :=
  (continuous_pi fun j => by
    fin_cases j
    · exact ((continuous_of_discreteTopology (f := tachyonSign)).comp continuous_fst).mul
        ((continuous_tachyonEnergy μ).comp continuous_snd)
    · exact (continuous_apply (0 : Fin 3)).comp continuous_snd
    · exact (continuous_apply (1 : Fin 3)).comp continuous_snd
    · exact (continuous_apply (2 : Fin 3)).comp continuous_snd).measurable

omit [CompleteSpace E] in
lemma tachyonIndMulOp_congr_ae {μ : ℝ} {s t : Set TachyonChart}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hae : ∀ᵐ x ∂(lorentzTachyonicMeasure μ), x ∈ s ↔ x ∈ t) :
    tachyonIndMulOp (E := E) μ s = tachyonIndMulOp (E := E) μ t :=
  ContinuousLinearMap.ext fun ψ => Lp.ext (by
    filter_upwards [tachyonIndMulOp_coeFn hs ψ, tachyonIndMulOp_coeFn ht ψ, hae] with x h1 h2 hiff
    rw [h1, h2]; by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.mpr hx)])

omit [CompleteSpace E] in
private lemma tachyonIndMulOp_comp_eq {μ : ℝ} {s t : Set TachyonChart}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    tachyonIndMulOp (E := E) μ s ∘L tachyonIndMulOp (E := E) μ t = tachyonIndMulOp (E := E) μ (s ∩ t) :=
  ContinuousLinearMap.ext fun ψ => Lp.ext (by
    filter_upwards [tachyonIndMulOp_coeFn hs (tachyonIndMulOp (E := E) μ t ψ),
      tachyonIndMulOp_coeFn ht ψ, tachyonIndMulOp_coeFn (hs.inter ht) ψ] with x h1 h2 h3
    change (tachyonIndMulOp (E := E) μ s (tachyonIndMulOp (E := E) μ t ψ)) x = _
    rw [h1, h3]; by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, h2]; by_cases hxt : x ∈ t
      · rw [Set.indicator_of_mem hxt, Set.indicator_of_mem (Set.mem_inter hxs hxt)]
      · rw [Set.indicator_of_notMem hxt, Set.indicator_of_notMem (fun h => hxt h.2)]
    · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem (fun h => hxs h.1)])

private lemma tachyonIndMulOp_selfAdj {μ : ℝ} {t : Set TachyonChart} (ht : MeasurableSet t) :
    ContinuousLinearMap.adjoint (tachyonIndMulOp (E := E) μ t) = tachyonIndMulOp (E := E) μ t :=
  ((ContinuousLinearMap.eq_adjoint_iff (tachyonIndMulOp (E := E) μ t) (tachyonIndMulOp (E := E) μ t)).mpr fun φ ψ => by
    rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [tachyonIndMulOp_coeFn ht φ, tachyonIndMulOp_coeFn ht ψ] with x h1 h2
    rw [h1, h2]; by_cases hx : x ∈ t <;> simp [Set.indicator, hx]).symm

omit [CompleteSpace E] in
private lemma tachyonIndMulOp_univ (μ : ℝ) : tachyonIndMulOp (E := E) μ Set.univ = 1 :=
  ContinuousLinearMap.ext fun ψ => Lp.ext (by
    filter_upwards [tachyonIndMulOp_coeFn MeasurableSet.univ ψ] with x h; simpa using h)

omit [CompleteSpace E] in
private lemma tachyonIndMulOp_empty (μ : ℝ) : tachyonIndMulOp (E := E) μ ∅ = 0 :=
  ContinuousLinearMap.ext fun ψ => Lp.ext (by
    filter_upwards [tachyonIndMulOp_coeFn MeasurableSet.empty ψ, Lp.coeFn_zero E 2 (lorentzTachyonicMeasure μ)] with x h1 h2
    change (tachyonIndMulOp (E := E) μ ∅ ψ) x = (0 : TachyonicInducedL2 μ E) x
    rw [h1, h2]; simp)

omit [CompleteSpace E] in
private lemma tachyonIndMulOp_sUnion_hasSum {μ : ℝ} {g : ℕ → Set TachyonChart}
    (hg : ∀ n, MeasurableSet (g n)) (hd : Pairwise (Disjoint on g)) (ψ : TachyonicInducedL2 μ E) :
    HasSum (fun n => tachyonIndMulOp (E := E) μ (g n) ψ) (tachyonIndMulOp (E := E) μ (⋃ n, g n) ψ) := by
  classical
  let ν := lorentzTachyonicMeasure μ
  let target := tachyonIndMulOp (E := E) μ (⋃ n, g n) ψ
  have hpart_ae (F : Finset ℕ) :
      ((∑ n ∈ F, tachyonIndMulOp (E := E) μ (g n) ψ) - target : TachyonicInducedL2 μ E) =ᵐ[ν]
        fun x => if (∃ n, x ∈ g n) ∧ ∀ n ∈ F, x ∉ g n then -(ψ x) else 0 := by
    have hsum_ae : ∀ S : Finset ℕ, (∑ n ∈ S, tachyonIndMulOp (E := E) μ (g n) ψ : TachyonicInducedL2 μ E) =ᵐ[ν]
        fun x => ∑ n ∈ S, (g n).indicator (fun y => ψ y) x := by
      intro S; classical induction S using Finset.induction_on with
      | empty => exact (Lp.coeFn_zero E 2 ν).mono fun _ h => by simpa using h
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (tachyonIndMulOp (E := E) μ (g a) ψ) _, tachyonIndMulOp_coeFn (hg a) ψ, ih] with x h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_sub (∑ n ∈ F, tachyonIndMulOp (E := E) μ (g n) ψ) target,
      hsum_ae F, tachyonIndMulOp_coeFn (MeasurableSet.iUnion hg) ψ] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    by_cases hex : ∃ n, x ∈ g n
    · have hxU : x ∈ ⋃ n, g n := Set.mem_iUnion.mpr hex
      rw [Set.indicator_of_mem hxU]
      by_cases hF : ∃ n ∈ F, x ∈ g n
      · obtain ⟨k, hkF, hxk⟩ := hF
        rw [Finset.sum_eq_single k (fun n _ hnk => Set.indicator_of_notMem (fun hxn => Set.disjoint_left.mp (hd hnk) hxn hxk) _)
          (fun hnot => absurd hkF hnot), Set.indicator_of_mem hxk, sub_self,
          if_neg (by push Not; exact fun _ => ⟨k, hkF, hxk⟩)]
      · push Not at hF
        rw [Finset.sum_eq_zero fun n hn => Set.indicator_of_notMem (hF n hn) _, zero_sub, if_pos ⟨hex, hF⟩]
    · have hxU : x ∉ ⋃ n, g n := fun h => hex (Set.mem_iUnion.mp h)
      rw [Finset.sum_eq_zero fun n _ => Set.indicator_of_notMem (fun h => hex ⟨n, h⟩) _,
        Set.indicator_of_notMem hxU, sub_self, if_neg (fun h => hex h.1)]
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun F : Finset ℕ => ∫ x, ‖((∑ n ∈ F, tachyonIndMulOp (E := E) μ (g n) ψ) - target) x‖ ^ 2 ∂ν)
      atTop (nhds 0) := by
    have hdom : Integrable (fun x => ‖ψ x‖ ^ 2) ν := by
      simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) ψ ψ).re
    have h0 : ∫ _x : TachyonChart, (0 : ℝ) ∂ν = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖ψ x‖ ^ 2)
      (Eventually.of_forall fun F => (Lp.aestronglyMeasurable _).norm.pow 2)
      (Eventually.of_forall fun F => (hpart_ae F).mono fun x hx => by
        rw [Real.norm_of_nonneg (sq_nonneg _), hx]; dsimp only; split_ifs <;> simp) hdom ?_
    have hall : ∀ᵐ x ∂ν, ∀ F : Finset ℕ, ((∑ n ∈ F, tachyonIndMulOp (E := E) μ (g n) ψ) - target) x =
        if (∃ n, x ∈ g n) ∧ ∀ n ∈ F, x ∉ g n then -(ψ x) else 0 := ae_all_iff.mpr hpart_ae
    refine hall.mono fun x hx => ?_
    by_cases hex : ∃ n, x ∈ g n
    · obtain ⟨k, hxk⟩ := hex
      exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨{k}, fun F hF => by
        dsimp only; rw [hx F, if_neg (fun h => h.2 k (hF (Finset.mem_singleton_self k)) hxk)]; simp⟩)
    · exact tendsto_const_nhds.congr fun F => by rw [hx F, if_neg (fun h => hex h.1)]; simp
  have hnorm_sq (F : Finset ℕ) :
      ‖(∑ n ∈ F, tachyonIndMulOp (E := E) μ (g n) ψ) - target‖ ^ 2 =
        ∫ x, ‖((∑ n ∈ F, tachyonIndMulOp (E := E) μ (g n) ψ) - target) x‖ ^ 2 ∂ν := by
    have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ)
      ((∑ n ∈ F, tachyonIndMulOp (E := E) μ (g n) ψ) - target)
      ((∑ n ∈ F, tachyonIndMulOp (E := E) μ (g n) ψ) - target))
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)] at hi
    simpa only [inner_self_eq_norm_sq] using hi
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun F => by rw [Function.comp_apply, ← hnorm_sq F, Real.sqrt_sq (norm_nonneg _)]

/-- Underlying `MomentumPVM` on `TachyonicInducedL2 μ E` acting by `tachyonIndMulOp μ (tachyonVec μ ⁻¹' s)`. -/
def wignerTachyonicInducedMomentumPVM (μ : ℝ) : MomentumPVM (TachyonicInducedL2 μ E) where
  E := fun s => tachyonIndMulOp (E := E) μ (tachyonVec μ ⁻¹' s)
  idem := fun hs => by
    rw [tachyonIndMulOp_comp_eq ((measurable_tachyonVec_tm μ) hs) ((measurable_tachyonVec_tm μ) hs), Set.inter_self]
  selfAdj := fun hs => tachyonIndMulOp_selfAdj ((measurable_tachyonVec_tm μ) hs)
  univ := by rw [Set.preimage_univ]; exact tachyonIndMulOp_univ μ
  empty := by rw [Set.preimage_empty]; exact tachyonIndMulOp_empty μ
  inter := fun hs ht => by
    rw [Set.preimage_inter]
    exact (tachyonIndMulOp_comp_eq ((measurable_tachyonVec_tm μ) hs) ((measurable_tachyonVec_tm μ) ht)).symm
  sUnion_hasSum := fun f hf hd ψ => by
    rw [Set.preimage_iUnion]
    exact tachyonIndMulOp_sUnion_hasSum (fun n => (measurable_tachyonVec_tm μ) (hf n))
      (fun i j hij => (hd hij).preimage (tachyonVec μ)) ψ

/-- Canonical covariant momentum PVM on `TachyonicInducedL2 μ E` for `wignerTachyonicInducedRep`. -/
def wignerTachyonicInducedPVM (μ : ℝ) (hμ : 0 < μ)
    (ρ : SU11 →* (E →ₗᵢ[ℂ] E)) (hρ_cont : ∀ v : E, Continuous fun h : SU11 => ρ h v) :
    CovariantMomentumPVM (wignerTachyonicInducedRep μ hμ ρ hρ_cont) where
  toMomentumPVM := wignerTachyonicInducedMomentumPVM μ
  comm_trans := fun {s} hs a => ContinuousLinearMap.ext fun ψ => Lp.ext (by
    have ht := (measurable_tachyonVec_tm μ) hs
    filter_upwards [tachyonIndMulOp_coeFn ht (wignerTachyonicInducedRep μ hμ ρ hρ_cont (poincareTrans a) ψ),
      wignerTachyonicInducedRep_coeFn μ hμ ρ hρ_cont (poincareTrans a) ψ,
      wignerTachyonicInducedRep_coeFn μ hμ ρ hρ_cont (poincareTrans a) (tachyonIndMulOp (E := E) μ (tachyonVec μ ⁻¹' s) ψ),
      tachyonIndMulOp_coeFn ht ψ, ae_mem_tachyonExt μ] with x h1 h2 h3 h4 hx
    have hrot : (poincareTrans a).rot = 1 := rfl
    have htrans : (poincareTrans a).trans = a := rfl
    have hbt : boostTachyon μ (1 : SL2C)⁻¹ x = x := by rw [inv_one]; exact boostTachyon_one_of_mem hx
    change (tachyonIndMulOp (E := E) μ (tachyonVec μ ⁻¹' s) (wignerTachyonicInducedRep μ hμ ρ hρ_cont (poincareTrans a) ψ)) x =
      (wignerTachyonicInducedRep μ hμ ρ hρ_cont (poincareTrans a) (tachyonIndMulOp (E := E) μ (tachyonVec μ ⁻¹' s) ψ)) x
    rw [h1, h3, hrot, htrans, hbt, tachyonCocycle_one hμ hx, map_one, LinearIsometry.coe_one, id_eq]
    by_cases hmem : x ∈ tachyonVec μ ⁻¹' s
    · rw [Set.indicator_of_mem hmem, h2, hrot, htrans, hbt, tachyonCocycle_one hμ hx, map_one,
        LinearIsometry.coe_one, id_eq, h4, Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem, h4, Set.indicator_of_notMem hmem, smul_zero])
  covariant := fun A {s} hs => ContinuousLinearMap.ext fun ψ => Lp.ext (by
    have hts := (measurable_tachyonVec_tm μ) hs
    have hti := (measurable_tachyonVec_tm μ) (measurableSet_sl2Act_image A hs)
    have hrotA : (poincareRot A).rot = A := rfl
    have htransA : (poincareRot A).trans = 0 := rfl
    have hrotAi : (poincareRot A⁻¹).rot = A⁻¹ := rfl
    have htransAi : (poincareRot A⁻¹).trans = 0 := rfl
    filter_upwards [wignerTachyonicInducedRep_coeFn μ hμ ρ hρ_cont (poincareRot A)
        (tachyonIndMulOp (E := E) μ (tachyonVec μ ⁻¹' s) (wignerTachyonicInducedRep μ hμ ρ hρ_cont (poincareRot A⁻¹) ψ)),
      (measurePreserving_boostTachyon μ A⁻¹).quasiMeasurePreserving.ae_eq_comp
        (tachyonIndMulOp_coeFn hts (wignerTachyonicInducedRep μ hμ ρ hρ_cont (poincareRot A⁻¹) ψ)),
      (measurePreserving_boostTachyon μ A⁻¹).quasiMeasurePreserving.ae_eq_comp
        (wignerTachyonicInducedRep_coeFn μ hμ ρ hρ_cont (poincareRot A⁻¹) ψ),
      tachyonIndMulOp_coeFn hti ψ, ae_boostTachyon_good μ A⁻¹] with x h1 h2 h3 h4 ⟨hx, h0⟩
    simp only [Function.comp_apply] at h2 h3
    obtain ⟨_, hvec1, hinv1⟩ := boostTachyon_good_spec hx h0
    rw [inv_inv] at hinv1
    have hmem : boostTachyon μ A⁻¹ x ∈ tachyonVec μ ⁻¹' s ↔ x ∈ tachyonVec μ ⁻¹' (sl2Act A '' s) := by
      rw [Set.mem_preimage, Set.mem_preimage, hvec1, sl2Act_image_eq_preimage, Set.mem_preimage]
    change (wignerTachyonicInducedRep μ hμ ρ hρ_cont (poincareRot A)
        (tachyonIndMulOp (E := E) μ (tachyonVec μ ⁻¹' s) (wignerTachyonicInducedRep μ hμ ρ hρ_cont (poincareRot A⁻¹) ψ))) x =
      (tachyonIndMulOp (E := E) μ (tachyonVec μ ⁻¹' (sl2Act A '' s)) ψ) x
    rw [h1, hrotA, htransA, h2, h4, minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
    by_cases hxs : x ∈ tachyonVec μ ⁻¹' (sl2Act A '' s)
    · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem (hmem.mpr hxs), h3, hrotAi, htransAi,
        minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, inv_inv, hinv1]
      have hmul : (ρ (tachyonCocycle μ hμ A x) * ρ (tachyonCocycle μ hμ A⁻¹ (boostTachyon μ A⁻¹ x))) (ψ x) = ψ x := by
        rw [← map_mul, ← tachyonCocycle_inv_eq hμ A hx h0, inv_mul_cancel, map_one]; rfl
      exact hmul
    · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem (mt hmem.mp hxs), map_zero])
  trans_spectral := fun a ψ => by
    let ν := lorentzTachyonicMeasure μ
    let ψm := (Lp.aestronglyMeasurable ψ).mk ψ; have hψm_eq : ψ =ᵐ[ν] ψm := (Lp.aestronglyMeasurable ψ).ae_eq_mk
    let σ : TachyonChart → ℝ≥0∞ := fun x => ENNReal.ofReal (‖ψm x‖ ^ 2)
    have hσ_m : Measurable σ := (((Lp.aestronglyMeasurable ψ).stronglyMeasurable_mk.norm.measurable).pow_const 2).ennreal_ofReal
    have hint_ψ : Integrable (fun x => ‖ψm x‖ ^ 2) ν :=
      (by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using
        (L2.integrable_inner (𝕜 := ℂ) ψ ψ).re : Integrable (fun x => ‖ψ x‖ ^ 2) ν).congr
        (hψm_eq.mono fun x hx => by dsimp only; rw [hx])
    have hspec : (wignerTachyonicInducedMomentumPVM (E := E) μ).spectralMeasure ψ =
        Measure.map (tachyonVec μ) (ν.withDensity σ) := Measure.ext fun s hs => by
      rw [MomentumPVM.spectralMeasure_apply _ ψ hs, Measure.map_apply (measurable_tachyonVec_tm μ) hs,
        withDensity_apply _ ((measurable_tachyonVec_tm μ) hs),
        ← ofReal_integral_eq_lintegral_ofReal hint_ψ.integrableOn (ae_of_all _ fun _ => sq_nonneg _),
        ← integral_indicator ((measurable_tachyonVec_tm μ) hs)]
      congr 1; let φs := tachyonIndMulOp (E := E) μ (tachyonVec μ ⁻¹' s) ψ
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) φs φs)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) φs φs)] at hi
      change ‖φs‖ ^ 2 = _
      rw [show ‖φs‖ ^ 2 = ∫ x, ‖φs x‖ ^ 2 ∂ν by simpa only [inner_self_eq_norm_sq] using hi]
      refine integral_congr_ae ?_
      filter_upwards [tachyonIndMulOp_coeFn ((measurable_tachyonVec_tm μ) hs) ψ, hψm_eq] with x h1 h2
      rw [h1]; by_cases hx : x ∈ tachyonVec μ ⁻¹' s <;> simp [Set.indicator, hx, h2]
    have hcont_exp : Continuous fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by
        unfold minkDot; exact ((((continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply 1))).sub
          (continuous_const.mul (continuous_apply 2))).sub (continuous_const.mul (continuous_apply 3))))))
    rw [hspec, integral_map (measurable_tachyonVec_tm μ).aemeasurable hcont_exp.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hσ_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [wignerTachyonicInducedRep_coeFn μ hμ ρ hρ_cont (poincareTrans a) ψ, hψm_eq, ae_mem_tachyonExt μ] with x h1 h2 hx
    have hbt : boostTachyon μ (1 : SL2C)⁻¹ x = x := by rw [inv_one]; exact boostTachyon_one_of_mem hx
    change ⟪ψ x, (wignerTachyonicInducedRep μ hμ ρ hρ_cont (poincareTrans a) ψ) x⟫_ℂ =
      ((ENNReal.ofReal (‖ψm x‖ ^ 2)).toReal : ℝ) • Complex.exp (I * (minkDot a (tachyonVec μ x) : ℂ))
    rw [h1]; change ⟪ψ x, Complex.exp (I * (minkDot a (tachyonVec μ x) : ℂ)) •
      ρ (tachyonCocycle μ hμ 1 x) (ψ (boostTachyon μ (1 : SL2C)⁻¹ x))⟫_ℂ = _
    rw [hbt, tachyonCocycle_one hμ hx, map_one, LinearIsometry.coe_one, id_eq, inner_smul_right,
      ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, ← h2, inner_self_eq_norm_sq_to_K]
    simp [mul_comm]

lemma wignerTachyonicInducedPVM_orbit (μ : ℝ) (hμ : 0 < μ)
    (ρ : SU11 →* (E →ₗᵢ[ℂ] E)) (hρ_cont : ∀ v : E, Continuous fun h : SU11 => ρ h v) :
    (wignerTachyonicInducedPVM μ hμ ρ hρ_cont).E (momentumOrbit (tachyonicRep μ)) = 1 := by
  rw [← tachyonIndMulOp_univ (E := E) μ]
  refine tachyonIndMulOp_congr_ae ((measurable_tachyonVec_tm μ) (measurableSet_momentumOrbit _)) MeasurableSet.univ ?_
  filter_upwards [ae_mem_tachyonExt μ] with x hx
  simp only [Set.mem_preimage, Set.mem_univ, iff_true, momentumOrbit_tachyonicRep hμ, Set.mem_ofPred_eq]
  rw [minkNormSq_eq]; simp only [tachyonVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_pow, tachyonSign_sq, one_mul, tachyonEnergy, Real.sq_sqrt (sub_pos.mpr hx).le, Fin.sum_univ_three]; ring

lemma snag_wignerTachyonicInduced_orbit (μ : ℝ) (hμ : 0 < μ)
    (ρ : SU11 →* (E →ₗᵢ[ℂ] E)) (hρ_cont : ∀ v : E, Continuous fun h : SU11 => ρ h v) :
    (snagCovariantMomentumPVM (wignerTachyonicInducedRep μ hμ ρ hρ_cont)
      (fun ψ => (wignerTachyonicInducedRep_strongly_continuous μ hμ ρ hρ_cont ψ).comp continuous_poincareTrans)).E
        (momentumOrbit (tachyonicRep μ)) = 1 :=
  (covariantMomentumPVM_unique _ (wignerTachyonicInducedPVM μ hμ ρ hρ_cont)
    (measurableSet_momentumOrbit _)).trans (wignerTachyonicInducedPVM_orbit μ hμ ρ hρ_cont)

lemma snag_wignerTachyonicInduced_regimeTachyonic (μ : ℝ) (hμ : 0 < μ)
    (ρ : SU11 →* (E →ₗᵢ[ℂ] E)) (hρ_cont : ∀ v : E, Continuous fun h : SU11 => ρ h v) :
    (snagCovariantMomentumPVM (wignerTachyonicInducedRep μ hμ ρ hρ_cont)
      (fun ψ => (wignerTachyonicInducedRep_strongly_continuous μ hμ ρ hρ_cont ψ).comp continuous_poincareTrans)).E
        RegimeTachyonic = 1 := by
  let P := snagCovariantMomentumPVM (wignerTachyonicInducedRep μ hμ ρ hρ_cont)
    (fun ψ => (wignerTachyonicInducedRep_strongly_continuous μ hμ ρ hρ_cont ψ).comp continuous_poincareTrans)
  have hsub : momentumOrbit (tachyonicRep μ) ⊆ RegimeTachyonic := fun p hp => by
    rw [momentumOrbit_tachyonicRep hμ] at hp; change minkNormSq p < 0; rw [hp]; nlinarith
  have h1 : P.E (momentumOrbit (tachyonicRep μ)) = 1 := snag_wignerTachyonicInduced_orbit μ hμ ρ hρ_cont
  have hinter : P.E (momentumOrbit (tachyonicRep μ) ∩ RegimeTachyonic) =
      P.E (momentumOrbit (tachyonicRep μ)) ∘L P.E RegimeTachyonic :=
    P.inter (measurableSet_momentumOrbit (tachyonicRep μ)) (measurableSet_wignerRegime .tachyonic)
  rw [Set.inter_eq_left.mpr hsub, h1] at hinter
  exact ContinuousLinearMap.ext fun v => by simpa using congr_arg (fun L : TachyonicInducedL2 μ E →L[ℂ] TachyonicInducedL2 μ E => L v) hinter.symm

end InducedPVM

/-! ### Section 2: Automatic PVM Intertwining from Unitary Equivalence & Invariant Subspaces -/

lemma intertwines_pvm_of_unitaryEquiv_tm
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {U₁ : PoincareCover →* (H₁ →ₗᵢ[ℂ] H₁)} {U₂ : PoincareCover →* (H₂ →ₗᵢ[ℂ] H₂)}
    (P₁ : CovariantMomentumPVM U₁) (P₂ : CovariantMomentumPVM U₂)
    (W : H₁ ≃ₗᵢ[ℂ] H₂) (hW : ∀ g ψ, W (U₁ g ψ) = U₂ g (W ψ))
    {s : Set Momentum} (hs : MeasurableSet s) :
    W.toLinearIsometry.toContinuousLinearMap ∘L P₁.E s = P₂.E s ∘L W.toLinearIsometry.toContinuousLinearMap := by
  let WC := W.toLinearIsometry.toContinuousLinearMap
  let WCs := W.symm.toLinearIsometry.toContinuousLinearMap
  have hWadj : ContinuousLinearMap.adjoint WC = WCs := linearIsometryEquiv_adjoint W
  have hW_symm (g : PoincareCover) (φ : H₂) : W.symm (U₂ g φ) = U₁ g (W.symm φ) :=
    W.injective (by rw [W.apply_symm_apply, hW g (W.symm φ), W.apply_symm_apply])
  let P_push_m : MomentumPVM H₂ :=
    { E := fun t => WC ∘L P₁.E t ∘L WCs
      idem := fun ht => ContinuousLinearMap.ext fun φ => by
        change W (P₁.E _ (W.symm (W (P₁.E _ (W.symm φ))))) = W (P₁.E _ (W.symm φ))
        rw [W.symm_apply_apply]; exact congr_arg W (congr_arg (fun L : H₁ →L[ℂ] H₁ => L (W.symm φ)) (P₁.idem ht))
      selfAdj := fun ht => by
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hWadj,
          show ContinuousLinearMap.adjoint WCs = WC by rw [← hWadj, ContinuousLinearMap.adjoint_adjoint],
          P₁.selfAdj ht, ContinuousLinearMap.comp_assoc]
      univ := ContinuousLinearMap.ext fun φ => by
        change W (P₁.E Set.univ (W.symm φ)) = φ; rw [P₁.univ]; exact W.apply_symm_apply φ
      empty := ContinuousLinearMap.ext fun φ => by
        change W (P₁.E ∅ (W.symm φ)) = 0; rw [P₁.empty]; simp
      inter := fun h1 h2 => ContinuousLinearMap.ext fun φ => by
        change W (P₁.E _ (W.symm φ)) = W (P₁.E _ (W.symm (W (P₁.E _ (W.symm φ)))))
        rw [W.symm_apply_apply]; exact congr_arg W (congr_arg (fun L : H₁ →L[ℂ] H₁ => L (W.symm φ)) (P₁.inter h1 h2))
      sUnion_hasSum := fun f hf hd φ => (P₁.sUnion_hasSum f hf hd (W.symm φ)).map WC WC.continuous }
  let P_push : CovariantMomentumPVM U₂ :=
    { toMomentumPVM := P_push_m
      comm_trans := fun ht a => ContinuousLinearMap.ext fun φ => W.symm.injective (by
        change W.symm (W (P₁.E _ (W.symm (U₂ (poincareTrans a) φ)))) =
          W.symm (U₂ (poincareTrans a) (W (P₁.E _ (W.symm φ))))
        rw [W.symm_apply_apply, hW_symm, hW_symm, W.symm_apply_apply]
        exact congr_arg (fun L : H₁ →L[ℂ] H₁ => L (W.symm φ)) (P₁.comm_trans ht a))
      covariant := fun A {t} ht => ContinuousLinearMap.ext fun φ => W.symm.injective (by
        change W.symm (U₂ (poincareRot A) (W (P₁.E t (W.symm (U₂ (poincareRot A⁻¹) φ))))) =
          W.symm (W (P₁.E (sl2Act A '' t) (W.symm φ)))
        rw [W.symm_apply_apply, hW_symm, W.symm_apply_apply, hW_symm]
        exact congr_arg (fun L : H₁ →L[ℂ] H₁ => L (W.symm φ)) (P₁.covariant A ht))
      trans_spectral := fun a φ => by
        have hspec : P_push_m.spectralMeasure φ = P₁.toMomentumPVM.spectralMeasure (W.symm φ) :=
          Measure.ext fun t ht => by
            rw [P_push_m.spectralMeasure_apply φ ht, P₁.toMomentumPVM.spectralMeasure_apply (W.symm φ) ht]
            change ENNReal.ofReal (‖W (P₁.E t (W.symm φ))‖ ^ 2) = _; rw [W.norm_map]
        rw [hspec, ← P₁.trans_spectral a (W.symm φ), ← W.inner_map_map (W.symm φ), W.apply_symm_apply,
          hW (poincareTrans a) (W.symm φ), W.apply_symm_apply] }
  have heq := covariantMomentumPVM_unique P_push P₂ hs
  exact ContinuousLinearMap.ext fun ψ => by
    have hv := congr_arg (fun L : H₂ →L[ℂ] H₂ => L (W ψ)) heq
    change W (P₁.E s (W.symm (W ψ))) = P₂.E s (W ψ) at hv
    rwa [W.symm_apply_apply] at hv

lemma proj_comm_pvm_of_invariant_tm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    (S : Submodule ℂ H) (hScl : IsClosed (S : Set H))
    (hSinv : ∀ g : PoincareCover, ∀ ψ ∈ S, U g ψ ∈ S)
    {s : Set Momentum} (hs : MeasurableSet s) :
    S.starProjection ∘L P.E s = P.E s ∘L S.starProjection := by
  have : CompleteSpace S := hScl.completeSpace_coe
  let Q : H →L[ℂ] H := S.starProjection
  have hQ_idem : Q ∘L Q = Q := ContinuousLinearMap.ext fun v => Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S v)
  have hQ_sa : ContinuousLinearMap.adjoint Q = Q := starProjection_selfAdj S
  have hQ_comm : ∀ g : PoincareCover, Q ∘L (U g).toContinuousLinearMap = (U g).toContinuousLinearMap ∘L Q :=
    (starProjection_comm_unitary U S).mp hSinv
  let RCLM : H →L[ℂ] H := (2 : ℂ) • Q - 1
  have hR_sq : RCLM ∘L RCLM = 1 := ContinuousLinearMap.ext fun v => by
    have hQQ : Q (Q v) = Q v := congr_arg (fun L : H →L[ℂ] H => L v) hQ_idem
    change (2 : ℂ) • Q ((2 : ℂ) • Q v - v) - ((2 : ℂ) • Q v - v) = v
    rw [map_sub, map_smul, hQQ]; module
  have hR_norm (v : H) : ‖RCLM v‖ = ‖v‖ := by
    have hR_sa : ContinuousLinearMap.adjoint RCLM = RCLM :=
      ((ContinuousLinearMap.eq_adjoint_iff RCLM RCLM).mpr fun x y => by
        change ⟪(2 : ℂ) • Q x - x, y⟫_ℂ = ⟪x, (2 : ℂ) • Q y - y⟫_ℂ
        rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          show (starRingEnd ℂ) (2 : ℂ) = 2 from map_ofNat (starRingEnd ℂ) 2, ← ContinuousLinearMap.adjoint_inner_right, hQ_sa]).symm
    have h1 : ⟪RCLM v, RCLM v⟫_ℂ = ⟪v, v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hR_sa]
      exact congr_arg (fun x => ⟪v, x⟫_ℂ) (congr_arg (fun L : H →L[ℂ] H => L v) hR_sq)
    have hre := congr_arg Complex.re h1
    simp only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at hre
    nlinarith [norm_nonneg (RCLM v), norm_nonneg v]
  let R : H ≃ₗᵢ[ℂ] H :=
    { toLinearEquiv := LinearEquiv.ofLinearMap RCLM.toLinearMap RCLM.toLinearMap
        (LinearMap.ext fun v => congr_arg (fun L : H →L[ℂ] H => L v) hR_sq)
        (LinearMap.ext fun v => congr_arg (fun L : H →L[ℂ] H => L v) hR_sq)
      norm_map' := hR_norm }
  have hR_comm (g : PoincareCover) (v : H) : R (U g v) = U g (R v) := by
    have hUg : Q (U g v) = U g (Q v) := congr_arg (fun L : H →L[ℂ] H => L v) (hQ_comm g)
    change (2 : ℂ) • Q (U g v) - U g v = U g ((2 : ℂ) • Q v - v)
    rw [map_sub, map_smul, hUg]
  have hR_P := intertwines_pvm_of_unitaryEquiv_tm P P R hR_comm hs
  refine ContinuousLinearMap.ext fun v => ?_
  have hv := congr_arg (fun L : H →L[ℂ] H => L v) hR_P
  change (2 : ℂ) • Q (P.E s v) - P.E s v = P.E s ((2 : ℂ) • Q v - v) at hv
  rw [map_sub, map_smul] at hv
  have h2 : (2 : ℂ) • Q (P.E s v) = (2 : ℂ) • P.E s (Q v) := sub_left_inj.mp hv
  exact smul_right_injective H (by norm_num : (2 : ℂ) ≠ 0) h2

end TachyonicMackey
end
end SymmetryPhysics.Spacetime.Wigner
