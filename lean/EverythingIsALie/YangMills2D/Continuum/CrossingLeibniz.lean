/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.CrossingCalculus

/-!
# Exact All-`N` `SU(N)` and `U(N)` Crossing Leibniz–Fierz Cancellation Identities

Completes the second-order crossing-shear flow (`crossing_flow1_eq`), combines it with the gauge
flow (`crossing_one_gen_identity`), applies Fierz completeness to prove the exact four-face
Leibniz–Fierz cancellation identities `suN_crossing_leibniz_fierz` (`SU(N)`, `N ≥ 2`) and
`uN_crossing_leibniz_fierz` (`U(N)`, `N ≥ 1`), and provides the parametric-differentiation bridge
`makeenko_migdal_general_of_leibniz`.
-/

namespace EverythingIsALie.YangMills2D.GeneralMakeenkoMigdal
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open EverythingIsALie.CompactLie EverythingIsALie.Lie EverythingIsALie.CompactLie.LieGeneralHaar
open EverythingIsALie.YangMills2D.FierzIdentities
open EverythingIsALie.YangMills2D.CompactGroup EverythingIsALie.YangMills2D.SUN
open EverythingIsALie.YangMills2D.AbelianContinuum
open EverythingIsALie.YangMills2D.LieGroupHeatEquation
open EverythingIsALie.YangMills2D.UNHeatEquation

noncomputable section
/-- Crossing-shear flow integral identity `∫ T₁ * Wtr dμ⁴ = 4 ∫ K₁ K₂ K₃ K₄ Tr(T L₁ T L₂) dμ⁴`. -/
private lemma crossing_flow1_eq {N : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (emb : G →* Matrix.unitaryGroup (Fin N) ℂ) (hemb : Continuous emb)
    (γ : ℝ → G) (hγ0 : γ 0 = 1) (hγadd : ∀ s t, γ (s + t) = γ s * γ t) (hγcont : Continuous γ)
    (T : Matrix (Fin N) (Fin N) ℂ) (hγd0 : ∀ r c, HasDerivAt (fun s => (emb (γ s)).1 r c) ((Complex.I • T) r c) 0)
    (K₁ K₂ K₃ K₄ K₁' K₂' K₃' K₄' K₁'' K₂'' K₃'' K₄'' : G → ℂ)
    (hK1 : Continuous K₁) (hK2 : Continuous K₂) (hK3 : Continuous K₃) (hK4 : Continuous K₄)
    (hK1' : Continuous K₁') (hK2' : Continuous K₂') (hK3' : Continuous K₃') (hK4' : Continuous K₄')
    (hK1'' : Continuous K₁'') (hK2'' : Continuous K₂'') (hK3'' : Continuous K₃'') (hK4'' : Continuous K₄'')
    (hc1 : ∀ V W, K₁ (V * W * V⁻¹) = K₁ W) (hc2 : ∀ V W, K₂ (V * W * V⁻¹) = K₂ W)
    (hc3 : ∀ V W, K₃ (V * W * V⁻¹) = K₃ W) (hc4 : ∀ V W, K₄ (V * W * V⁻¹) = K₄ W)
    (hd1 : ∀ W s, HasDerivAt (fun t => K₁ (W * γ t)) (K₁' (W * γ s)) s)
    (hd2 : ∀ W s, HasDerivAt (fun t => K₂ (W * γ t)) (K₂' (W * γ s)) s)
    (hd3 : ∀ W s, HasDerivAt (fun t => K₃ (W * γ t)) (K₃' (W * γ s)) s)
    (hd4 : ∀ W s, HasDerivAt (fun t => K₄ (W * γ t)) (K₄' (W * γ s)) s)
    (hd1' : ∀ W s, HasDerivAt (fun t => K₁' (W * γ t)) (K₁'' (W * γ s)) s)
    (hd2' : ∀ W s, HasDerivAt (fun t => K₂' (W * γ t)) (K₂'' (W * γ s)) s)
    (hd3' : ∀ W s, HasDerivAt (fun t => K₃' (W * γ t)) (K₃'' (W * γ s)) s)
    (hd4' : ∀ W s, HasDerivAt (fun t => K₄' (W * γ t)) (K₄'' (W * γ s)) s)
    (R₁ R₂ R₃ R₄ P₁ P₂ : G) :
    let μ4 := μ.prod (μ.prod (μ.prod μ))
    let h₁ (e : EdgeConfig G) := e.1 * R₁ * e.2.1⁻¹
    let h₂ (e : EdgeConfig G) := e.2.1 * R₂ * e.2.2.1⁻¹
    let h₃ (e : EdgeConfig G) := e.2.2.1 * R₃ * e.2.2.2⁻¹
    let h₄ (e : EdgeConfig G) := e.2.2.2 * R₄ * e.1⁻¹
    let L₁ (e : EdgeConfig G) := e.2.2.1 * P₁ * e.2.1⁻¹
    let L₂ (e : EdgeConfig G) := e.2.2.2 * P₂ * e.1⁻¹
    ∫ e, ((K₁'' (h₁ e) * K₃ (h₃ e) - 2 * K₁' (h₁ e) * K₃' (h₃ e) + K₁ (h₁ e) * K₃'' (h₃ e)) * (K₂ (h₂ e) * K₄ (h₄ e)) -
      (K₁ (h₁ e) * K₃ (h₃ e)) * (K₂'' (h₂ e) * K₄ (h₄ e) - 2 * K₂' (h₂ e) * K₄' (h₄ e) + K₂ (h₂ e) * K₄'' (h₄ e))) *
      ((emb (L₁ e)).1 * (emb (L₂ e)).1).trace ∂μ4 =
      4 * ∫ e, (K₁ (h₁ e) * K₂ (h₂ e) * K₃ (h₃ e) * K₄ (h₄ e)) * (T * (emb (L₁ e)).1 * T * (emb (L₂ e)).1).trace ∂μ4 := by
  let μ4 := μ.prod (μ.prod (μ.prod μ))
  let h₁ (e : EdgeConfig G) := e.1 * R₁ * e.2.1⁻¹
  let h₂ (e : EdgeConfig G) := e.2.1 * R₂ * e.2.2.1⁻¹
  let h₃ (e : EdgeConfig G) := e.2.2.1 * R₃ * e.2.2.2⁻¹
  let h₄ (e : EdgeConfig G) := e.2.2.2 * R₄ * e.1⁻¹
  let L₁ (e : EdgeConfig G) := e.2.2.1 * P₁ * e.2.1⁻¹
  let L₂ (e : EdgeConfig G) := e.2.2.2 * P₂ * e.1⁻¹
  let Wtr (e : EdgeConfig G) : ℂ := ((emb (L₁ e)).1 * (emb (L₂ e)).1).trace
  let K0 (e : EdgeConfig G) : ℂ := K₁ (h₁ e) * K₂ (h₂ e) * K₃ (h₃ e) * K₄ (h₄ e)
  have hc_h₁ : Continuous h₁ := (continuous_fst.mul continuous_const).mul (continuous_fst.comp continuous_snd).inv
  have hc_h₂ : Continuous h₂ := ((continuous_fst.comp continuous_snd).mul continuous_const).mul (continuous_fst.comp (continuous_snd.comp continuous_snd)).inv
  have hc_h₃ : Continuous h₃ := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul (continuous_snd.comp (continuous_snd.comp continuous_snd)).inv
  have hc_h₄ : Continuous h₄ := ((continuous_snd.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul continuous_fst.inv
  have hvalU : Continuous fun X : Matrix.unitaryGroup (Fin N) ℂ => X.1 := continuous_subtype_val
  have hc_L₁ : Continuous fun e : EdgeConfig G => (emb (L₁ e)).1 :=
    hvalU.comp (hemb.comp (((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul (continuous_fst.comp continuous_snd).inv))
  have hc_L₂ : Continuous fun e : EdgeConfig G => (emb (L₂ e)).1 :=
    hvalU.comp (hemb.comp (((continuous_snd.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul continuous_fst.inv))
  have hc_Wtr : Continuous Wtr := continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp (hc_L₁.mul hc_L₂))
  have hcK0 : Continuous K0 := (((hK1.comp hc_h₁).mul (hK2.comp hc_h₂)).mul (hK3.comp hc_h₃)).mul (hK4.comp hc_h₄)
  have hc_sh {F : G → ℂ} (hF : Continuous F) {h : EdgeConfig G → G} (hh : Continuous h) {a : ℝ → ℝ} (ha : Continuous a) :
      Continuous fun p : ℝ × EdgeConfig G => F (h p.2 * γ (a p.1)) :=
    hF.comp ((hh.comp continuous_snd).mul (hγcont.comp (ha.comp continuous_fst)))
  let A₁ (x : ℝ) (e : EdgeConfig G) := K₁ (h₁ e * γ (-x)) * K₃ (h₃ e * γ x)
  let A₁' (x : ℝ) (e : EdgeConfig G) := -K₁' (h₁ e * γ (-x)) * K₃ (h₃ e * γ x) + K₁ (h₁ e * γ (-x)) * K₃' (h₃ e * γ x)
  let A₂ (y : ℝ) (e : EdgeConfig G) := K₂ (h₂ e * γ (-y)) * K₄ (h₄ e * γ y)
  let A₂' (y : ℝ) (e : EdgeConfig G) := -K₂' (h₂ e * γ (-y)) * K₄ (h₄ e * γ y) + K₂ (h₂ e * γ (-y)) * K₄' (h₄ e * γ y)
  have heq_u (u : ℝ) : ∫ e, (A₁' u e * A₂ u e - A₁ u e * A₂' u e) * Wtr e ∂μ4 =
      ∫ e, K0 e * ((emb (γ (-2 * u))).1 * (emb (L₁ e)).1 * ((2 : ℂ) • (Complex.I • T)) * (emb (L₂ e)).1).trace ∂μ4 :=
    crossing_flow1_v_deriv μ emb hemb γ hγ0 hγadd hγcont T hγd0 K₁ K₂ K₃ K₄ K₁' K₂' K₃' K₄' K₁'' K₂'' K₃'' K₄''
      hK1 hK2 hK3 hK4 hK1' hK2' hK3' hK4' hc1 hc2 hc3 hc4 hd1 hd2 hd3 hd4 hd1' hd2' hd3' hd4' R₁ R₂ R₃ R₄ P₁ P₂ u
  let F1 (u : ℝ) (e : EdgeConfig G) : ℂ := (A₁' u e * A₂ u e - A₁ u e * A₂' u e) * Wtr e
  let F1' (u : ℝ) (e : EdgeConfig G) : ℂ :=
    ((K₁'' (h₁ e * γ (-u)) * K₃ (h₃ e * γ u) - 2 * K₁' (h₁ e * γ (-u)) * K₃' (h₃ e * γ u) + K₁ (h₁ e * γ (-u)) * K₃'' (h₃ e * γ u)) * (K₂ (h₂ e * γ (-u)) * K₄ (h₄ e * γ u)) -
     (K₁ (h₁ e * γ (-u)) * K₃ (h₃ e * γ u)) * (K₂'' (h₂ e * γ (-u)) * K₄ (h₄ e * γ u) - 2 * K₂' (h₂ e * γ (-u)) * K₄' (h₄ e * γ u) + K₂ (h₂ e * γ (-u)) * K₄'' (h₄ e * γ u))) * Wtr e
  have hdu_L : HasDerivAt (fun u => ∫ e, F1 u e ∂μ4) (∫ e, F1' 0 e ∂μ4) 0 :=
    hasDerivAt_integral_compact_param μ4 (F := F1) (F' := F1')
      (fun u => (((((hK1'.comp (hc_h₁.mul continuous_const)).neg.mul (hK3.comp (hc_h₃.mul continuous_const))).add
        ((hK1.comp (hc_h₁.mul continuous_const)).mul (hK3'.comp (hc_h₃.mul continuous_const)))).mul
        ((hK2.comp (hc_h₂.mul continuous_const)).mul (hK4.comp (hc_h₄.mul continuous_const)))).sub
        (((hK1.comp (hc_h₁.mul continuous_const)).mul (hK3.comp (hc_h₃.mul continuous_const))).mul
        (((hK2'.comp (hc_h₂.mul continuous_const)).neg.mul (hK4.comp (hc_h₄.mul continuous_const))).add
        ((hK2.comp (hc_h₂.mul continuous_const)).mul (hK4'.comp (hc_h₄.mul continuous_const)))))).mul hc_Wtr)
      (by
        have c1 := hc_sh hK1 hc_h₁ continuous_neg; have c1' := hc_sh hK1' hc_h₁ continuous_neg; have c1'' := hc_sh hK1'' hc_h₁ continuous_neg
        have c2 := hc_sh hK2 hc_h₂ continuous_neg; have c2' := hc_sh hK2' hc_h₂ continuous_neg; have c2'' := hc_sh hK2'' hc_h₂ continuous_neg
        have c3 := hc_sh hK3 hc_h₃ continuous_id; have c3' := hc_sh hK3' hc_h₃ continuous_id; have c3'' := hc_sh hK3'' hc_h₃ continuous_id
        have c4 := hc_sh hK4 hc_h₄ continuous_id; have c4' := hc_sh hK4' hc_h₄ continuous_id; have c4'' := hc_sh hK4'' hc_h₄ continuous_id
        exact ((((c1''.mul c3).sub ((continuous_const.mul c1').mul c3')).add (c1.mul c3'')).mul (c2.mul c4)).sub
          ((c1.mul c3).mul (((c2''.mul c4).sub ((continuous_const.mul c2').mul c4')).add (c2.mul c4''))) |>.mul (hc_Wtr.comp continuous_snd))
      (fun e u => by
        have hp := (crossing_1d_deriv_sum
          (fun r => (hd1 (h₁ e * γ (-u)) r).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl))
          (fun r => (hd2 (h₂ e * γ (-u)) r).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl))
          (fun r => (hd3 (h₃ e * γ u) r).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl))
          (fun r => (hd4 (h₄ e * γ u) r).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl))
          (by simpa [hγ0, mul_one] using hd1' (h₁ e * γ (-u)) 0) (by simpa [hγ0, mul_one] using hd2' (h₂ e * γ (-u)) 0)
          (by simpa [hγ0, mul_one] using hd3' (h₃ e * γ u) 0) (by simpa [hγ0, mul_one] using hd4' (h₄ e * γ u) 0)).2.1
        have hsh := ((show HasDerivAt _ _ ((fun r : ℝ => r - u) u) by dsimp only; rw [sub_self]; exact hp).scomp
          (h := fun r : ℝ => r - u) u ((hasDerivAt_id u).sub_const u)).mul_const (Wtr e)
        refine (hsh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)).congr_deriv (by simp [F1', hγ0, mul_one])
        simp only [Function.comp_def, F1, A₁, A₁', A₂, A₂', mul_assoc, ← hγadd, add_sub_cancel, show -u + -(r - u) = -r by ring]) 0
  have hdu_R : HasDerivAt (fun u => ∫ e, K0 e * ((emb (γ (-2 * u))).1 * (emb (L₁ e)).1 * ((2 : ℂ) • (Complex.I • T)) * (emb (L₂ e)).1).trace ∂μ4)
      (4 * ∫ e, K0 e * (T * (emb (L₁ e)).1 * T * (emb (L₂ e)).1).trace ∂μ4) 0 := by
    let B (e : EdgeConfig G) : Matrix (Fin N) (Fin N) ℂ := (emb (L₁ e)).1 * ((2 : ℂ) • (Complex.I • T)) * (emb (L₂ e)).1
    have hcB : Continuous B := (hc_L₁.mul continuous_const).mul hc_L₂
    have hmat_d (u : ℝ) (i j : Fin N) := hasDerivAt_oneParam_mat (γ := fun s => emb (γ s)) (fun s t => by rw [← map_mul, ← hγadd]) hγd0 (-2) u i j
    have hres := hasDerivAt_integral_compact_param μ4
      (F := fun u e => K0 e * ((1 : Matrix (Fin N) (Fin N) ℂ) * (emb (γ (-2 * u))).1 * B e).trace)
      (F' := fun u e => K0 e * ((1 : Matrix (Fin N) (Fin N) ℂ) * ((emb (γ (-2 * u))).1 * (((-2 : ℝ) : ℂ) • (Complex.I • T))) * B e).trace)
      (fun u => hcK0.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp ((continuous_const.mul continuous_const).mul hcB))))
      (by
        have hgm : Continuous fun p : ℝ × EdgeConfig G => (emb (γ (-2 * p.1))).1 :=
          hvalU.comp (hemb.comp (hγcont.comp (continuous_const.mul continuous_fst)))
        have hM : Continuous fun p : ℝ × EdgeConfig G =>
            (1 : Matrix (Fin N) (Fin N) ℂ) * ((emb (γ (-2 * p.1))).1 * (((-2 : ℝ) : ℂ) • (Complex.I • T))) * B p.2 :=
          (continuous_const.mul (hgm.mul continuous_const)).mul (hcB.comp continuous_snd)
        exact (hcK0.comp continuous_snd).mul (continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hM)))
      (fun e u => (hasDerivAt_trace_mul4 (f := fun r => (emb (γ (-2 * r))).1)
        (1 : Matrix (Fin N) (Fin N) ℂ) ((emb (γ (-2 * u))).1 * (((-2 : ℝ) : ℂ) • (Complex.I • T))) (B e)
        (hmat_d u)).const_mul (K0 e)) 0
    rw [show (fun u => ∫ e, K0 e * ((1 : Matrix (Fin N) (Fin N) ℂ) * (emb (γ (-2 * u))).1 * B e).trace ∂μ4) =
        fun u => ∫ e, K0 e * ((emb (γ (-2 * u))).1 * (emb (L₁ e)).1 * ((2 : ℂ) • (Complex.I • T)) * (emb (L₂ e)).1).trace ∂μ4 from
      funext fun u => integral_congr_ae (Filter.Eventually.of_forall fun e => by simp only [B, Matrix.one_mul, Matrix.mul_assoc])] at hres
    refine hres.congr_deriv ?_
    rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
    simp only [B, mul_zero, hγ0, map_one, OneMemClass.coe_one, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, ← Matrix.mul_assoc]
    linear_combination -4 * K0 e * (T * (emb (L₁ e)).1 * T * (emb (L₂ e)).1).trace * Complex.I_sq
  rw [show (fun u => ∫ e, F1 u e ∂μ4) = _ from funext heq_u] at hdu_L
  simpa only [F1', hγ0, neg_zero, mul_one] using hdu_L.unique hdu_R

/-- Combined one-generator crossing identity on any compact matrix subgroup `G ⊆ U(N)`. -/
private lemma crossing_one_gen_identity {N : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (emb : G →* Matrix.unitaryGroup (Fin N) ℂ) (hemb : Continuous emb)
    (γ : ℝ → G) (hγ0 : γ 0 = 1) (hγadd : ∀ s t, γ (s + t) = γ s * γ t) (hγcont : Continuous γ)
    (T : Matrix (Fin N) (Fin N) ℂ) (hγd0 : ∀ r c, HasDerivAt (fun s => (emb (γ s)).1 r c) ((Complex.I • T) r c) 0)
    (K₁ K₂ K₃ K₄ K₁' K₂' K₃' K₄' K₁'' K₂'' K₃'' K₄'' : G → ℂ)
    (hK1 : Continuous K₁) (hK2 : Continuous K₂) (hK3 : Continuous K₃) (hK4 : Continuous K₄)
    (hK1' : Continuous K₁') (hK2' : Continuous K₂') (hK3' : Continuous K₃') (hK4' : Continuous K₄')
    (hK1'' : Continuous K₁'') (hK2'' : Continuous K₂'') (hK3'' : Continuous K₃'') (hK4'' : Continuous K₄'')
    (hc1 : ∀ V W, K₁ (V * W * V⁻¹) = K₁ W) (hc2 : ∀ V W, K₂ (V * W * V⁻¹) = K₂ W)
    (hc3 : ∀ V W, K₃ (V * W * V⁻¹) = K₃ W) (hc4 : ∀ V W, K₄ (V * W * V⁻¹) = K₄ W)
    (hd1 : ∀ W s, HasDerivAt (fun t => K₁ (W * γ t)) (K₁' (W * γ s)) s)
    (hd2 : ∀ W s, HasDerivAt (fun t => K₂ (W * γ t)) (K₂' (W * γ s)) s)
    (hd3 : ∀ W s, HasDerivAt (fun t => K₃ (W * γ t)) (K₃' (W * γ s)) s)
    (hd4 : ∀ W s, HasDerivAt (fun t => K₄ (W * γ t)) (K₄' (W * γ s)) s)
    (hd1' : ∀ W s, HasDerivAt (fun t => K₁' (W * γ t)) (K₁'' (W * γ s)) s)
    (hd2' : ∀ W s, HasDerivAt (fun t => K₂' (W * γ t)) (K₂'' (W * γ s)) s)
    (hd3' : ∀ W s, HasDerivAt (fun t => K₃' (W * γ t)) (K₃'' (W * γ s)) s)
    (hd4' : ∀ W s, HasDerivAt (fun t => K₄' (W * γ t)) (K₄'' (W * γ s)) s)
    (R₁ R₂ R₃ R₄ P₁ P₂ : G) :
    let μ4 := μ.prod (μ.prod (μ.prod μ))
    let h₁ (e : EdgeConfig G) := e.1 * R₁ * e.2.1⁻¹
    let h₂ (e : EdgeConfig G) := e.2.1 * R₂ * e.2.2.1⁻¹
    let h₃ (e : EdgeConfig G) := e.2.2.1 * R₃ * e.2.2.2⁻¹
    let h₄ (e : EdgeConfig G) := e.2.2.2 * R₄ * e.1⁻¹
    let L₁ (e : EdgeConfig G) := e.2.2.1 * P₁ * e.2.1⁻¹
    let L₂ (e : EdgeConfig G) := e.2.2.2 * P₂ * e.1⁻¹
    ∫ e, (K₁'' (h₁ e) * K₂ (h₂ e) * K₃ (h₃ e) * K₄ (h₄ e) - K₁ (h₁ e) * K₂'' (h₂ e) * K₃ (h₃ e) * K₄ (h₄ e) +
          K₁ (h₁ e) * K₂ (h₂ e) * K₃'' (h₃ e) * K₄ (h₄ e) - K₁ (h₁ e) * K₂ (h₂ e) * K₃ (h₃ e) * K₄'' (h₄ e)) *
        ((emb (L₁ e)).1 * (emb (L₂ e)).1).trace ∂μ4 =
      2 * ∫ e, (K₁ (h₁ e) * K₂ (h₂ e) * K₃ (h₃ e) * K₄ (h₄ e)) * (T * (emb (L₁ e)).1 * T * (emb (L₂ e)).1).trace ∂μ4 := by
  let μ4 := μ.prod (μ.prod (μ.prod μ))
  let h₁ (e : EdgeConfig G) := e.1 * R₁ * e.2.1⁻¹
  let h₂ (e : EdgeConfig G) := e.2.1 * R₂ * e.2.2.1⁻¹
  let h₃ (e : EdgeConfig G) := e.2.2.1 * R₃ * e.2.2.2⁻¹
  let h₄ (e : EdgeConfig G) := e.2.2.2 * R₄ * e.1⁻¹
  let Wtr (e : EdgeConfig G) : ℂ := ((emb (e.2.2.1 * P₁ * e.2.1⁻¹)).1 * (emb (e.2.2.2 * P₂ * e.1⁻¹)).1).trace
  have hc_h₁ : Continuous h₁ := (continuous_fst.mul continuous_const).mul (continuous_fst.comp continuous_snd).inv
  have hc_h₂ : Continuous h₂ := ((continuous_fst.comp continuous_snd).mul continuous_const).mul (continuous_fst.comp (continuous_snd.comp continuous_snd)).inv
  have hc_h₃ : Continuous h₃ := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul (continuous_snd.comp (continuous_snd.comp continuous_snd)).inv
  have hc_h₄ : Continuous h₄ := ((continuous_snd.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul continuous_fst.inv
  have hc_Wtr : Continuous Wtr := continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp
    ((continuous_subtype_val.comp (hemb.comp (((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul (continuous_fst.comp continuous_snd).inv))).mul
     (continuous_subtype_val.comp (hemb.comp (((continuous_snd.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul continuous_fst.inv)))))
  have hf1 := crossing_flow1_eq μ emb hemb γ hγ0 hγadd hγcont T hγd0 K₁ K₂ K₃ K₄ K₁' K₂' K₃' K₄' K₁'' K₂'' K₃'' K₄''
    hK1 hK2 hK3 hK4 hK1' hK2' hK3' hK4' hK1'' hK2'' hK3'' hK4'' hc1 hc2 hc3 hc4 hd1 hd2 hd3 hd4 hd1' hd2' hd3' hd4' R₁ R₂ R₃ R₄ P₁ P₂
  have hf2 := crossing_flow2_zero μ emb hemb γ hγ0 hγadd hγcont K₁ K₂ K₃ K₄ K₁' K₂' K₃' K₄' K₁'' K₂'' K₃'' K₄''
    hK1 hK2 hK3 hK4 hK1' hK2' hK3' hK4' hK1'' hK2'' hK3'' hK4'' hc1 hc2 hc3 hc4 hd1 hd2 hd3 hd4 hd1' hd2' hd3' hd4' R₁ R₂ R₃ R₄ P₁ P₂
  have hi1 : Integrable (fun e : EdgeConfig G => ((K₁'' (h₁ e) * K₃ (h₃ e) - 2 * K₁' (h₁ e) * K₃' (h₃ e) + K₁ (h₁ e) * K₃'' (h₃ e)) * (K₂ (h₂ e) * K₄ (h₄ e)) -
      (K₁ (h₁ e) * K₃ (h₃ e)) * (K₂'' (h₂ e) * K₄ (h₄ e) - 2 * K₂' (h₂ e) * K₄' (h₄ e) + K₂ (h₂ e) * K₄'' (h₄ e))) * Wtr e) μ4 :=
    ((((((hK1''.comp hc_h₁).mul (hK3.comp hc_h₃)).sub ((continuous_const.mul (hK1'.comp hc_h₁)).mul (hK3'.comp hc_h₃))).add
      ((hK1.comp hc_h₁).mul (hK3''.comp hc_h₃))).mul ((hK2.comp hc_h₂).mul (hK4.comp hc_h₄))).sub
    (((hK1.comp hc_h₁).mul (hK3.comp hc_h₃)).mul
      ((((hK2''.comp hc_h₂).mul (hK4.comp hc_h₄)).sub ((continuous_const.mul (hK2'.comp hc_h₂)).mul (hK4'.comp hc_h₄))).add
      ((hK2.comp hc_h₂).mul (hK4''.comp hc_h₄))))).mul hc_Wtr |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun e : EdgeConfig G => ((K₁'' (h₁ e) * K₃ (h₃ e) + 2 * K₁' (h₁ e) * K₃' (h₃ e) + K₁ (h₁ e) * K₃'' (h₃ e)) * (K₂ (h₂ e) * K₄ (h₄ e)) -
      (K₁ (h₁ e) * K₃ (h₃ e)) * (K₂'' (h₂ e) * K₄ (h₄ e) + 2 * K₂' (h₂ e) * K₄' (h₄ e) + K₂ (h₂ e) * K₄'' (h₄ e))) * Wtr e) μ4 :=
    ((((((hK1''.comp hc_h₁).mul (hK3.comp hc_h₃)).add ((continuous_const.mul (hK1'.comp hc_h₁)).mul (hK3'.comp hc_h₃))).add
      ((hK1.comp hc_h₁).mul (hK3''.comp hc_h₃))).mul ((hK2.comp hc_h₂).mul (hK4.comp hc_h₄))).sub
    (((hK1.comp hc_h₁).mul (hK3.comp hc_h₃)).mul
      ((((hK2''.comp hc_h₂).mul (hK4.comp hc_h₄)).add ((continuous_const.mul (hK2'.comp hc_h₂)).mul (hK4'.comp hc_h₄))).add
      ((hK2.comp hc_h₂).mul (hK4''.comp hc_h₄))))).mul hc_Wtr |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : ∫ e, 2 * ((K₁'' (h₁ e) * K₂ (h₂ e) * K₃ (h₃ e) * K₄ (h₄ e) - K₁ (h₁ e) * K₂'' (h₂ e) * K₃ (h₃ e) * K₄ (h₄ e) +
        K₁ (h₁ e) * K₂ (h₂ e) * K₃'' (h₃ e) * K₄ (h₄ e) - K₁ (h₁ e) * K₂ (h₂ e) * K₃ (h₃ e) * K₄'' (h₄ e)) * Wtr e) ∂μ4 =
      4 * ∫ e, (K₁ (h₁ e) * K₂ (h₂ e) * K₃ (h₃ e) * K₄ (h₄ e)) * (T * (emb (e.2.2.1 * P₁ * e.2.1⁻¹)).1 * T * (emb (e.2.2.2 * P₂ * e.1⁻¹)).1).trace ∂μ4 := by
    rw [← add_zero (4 * _), ← hf1, ← hf2, ← integral_add hi1 hi2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun e => by ring)
  rw [integral_const_mul] at hsum; linear_combination hsum / 2

/-- **Exact All-`N` (`N ≥ 2`) `SU(N)` General Crossing Leibniz–Fierz Cancellation Identity.** -/
theorem suN_crossing_leibniz_fierz {N : ℕ} (hN : 2 ≤ N)
    (K₁ K₂ K₃ K₄ : CompactSU N → ℂ)
    (hK1 : Continuous K₁) (hK2 : Continuous K₂) (hK3 : Continuous K₃) (hK4 : Continuous K₄)
    (hc1 : ∀ V W, K₁ (V * W * V⁻¹) = K₁ W) (hc2 : ∀ V W, K₂ (V * W * V⁻¹) = K₂ W)
    (hc3 : ∀ V W, K₃ (V * W * V⁻¹) = K₃ W) (hc4 : ∀ V W, K₄ (V * W * V⁻¹) = K₄ W)
    (hK1' : ∀ a, Continuous (suNLeftDeriv N a K₁)) (hK2' : ∀ a, Continuous (suNLeftDeriv N a K₂))
    (hK3' : ∀ a, Continuous (suNLeftDeriv N a K₃)) (hK4' : ∀ a, Continuous (suNLeftDeriv N a K₄))
    (hK1'' : ∀ a, Continuous (suNLeftDeriv N a (suNLeftDeriv N a K₁)))
    (hK2'' : ∀ a, Continuous (suNLeftDeriv N a (suNLeftDeriv N a K₂)))
    (hK3'' : ∀ a, Continuous (suNLeftDeriv N a (suNLeftDeriv N a K₃)))
    (hK4'' : ∀ a, Continuous (suNLeftDeriv N a (suNLeftDeriv N a K₄)))
    (hd1 : ∀ a W s, HasDerivAt (fun t => K₁ (W * suNExp N a t)) (suNLeftDeriv N a K₁ (W * suNExp N a s)) s)
    (hd2 : ∀ a W s, HasDerivAt (fun t => K₂ (W * suNExp N a t)) (suNLeftDeriv N a K₂ (W * suNExp N a s)) s)
    (hd3 : ∀ a W s, HasDerivAt (fun t => K₃ (W * suNExp N a t)) (suNLeftDeriv N a K₃ (W * suNExp N a s)) s)
    (hd4 : ∀ a W s, HasDerivAt (fun t => K₄ (W * suNExp N a t)) (suNLeftDeriv N a K₄ (W * suNExp N a s)) s)
    (hd1' : ∀ a W s, HasDerivAt (fun t => suNLeftDeriv N a K₁ (W * suNExp N a t)) (suNLeftDeriv N a (suNLeftDeriv N a K₁) (W * suNExp N a s)) s)
    (hd2' : ∀ a W s, HasDerivAt (fun t => suNLeftDeriv N a K₂ (W * suNExp N a t)) (suNLeftDeriv N a (suNLeftDeriv N a K₂) (W * suNExp N a s)) s)
    (hd3' : ∀ a W s, HasDerivAt (fun t => suNLeftDeriv N a K₃ (W * suNExp N a t)) (suNLeftDeriv N a (suNLeftDeriv N a K₃) (W * suNExp N a s)) s)
    (hd4' : ∀ a W s, HasDerivAt (fun t => suNLeftDeriv N a K₄ (W * suNExp N a t)) (suNLeftDeriv N a (suNLeftDeriv N a K₄) (W * suNExp N a s)) s)
    (R₁ R₂ R₃ R₄ P₁ P₂ : CompactSU N) :
    let μ := suNHaarMeasure N; let μ4 := μ.prod (μ.prod (μ.prod μ))
    let h₁ (e : EdgeConfig (CompactSU N)) := e.1 * R₁ * e.2.1⁻¹
    let h₂ (e : EdgeConfig (CompactSU N)) := e.2.1 * R₂ * e.2.2.1⁻¹
    let h₃ (e : EdgeConfig (CompactSU N)) := e.2.2.1 * R₃ * e.2.2.2⁻¹
    let h₄ (e : EdgeConfig (CompactSU N)) := e.2.2.2 * R₄ * e.1⁻¹
    let L₁ (e : EdgeConfig (CompactSU N)) := e.2.2.1 * P₁ * e.2.1⁻¹
    let L₂ (e : EdgeConfig (CompactSU N)) := e.2.2.2 * P₂ * e.1⁻¹
    ∫ e, (suNGroupLaplacian N K₁ (h₁ e) * K₂ (h₂ e) * K₃ (h₃ e) * K₄ (h₄ e) -
          K₁ (h₁ e) * suNGroupLaplacian N K₂ (h₂ e) * K₃ (h₃ e) * K₄ (h₄ e) +
          K₁ (h₁ e) * K₂ (h₂ e) * suNGroupLaplacian N K₃ (h₃ e) * K₄ (h₄ e) -
          K₁ (h₁ e) * K₂ (h₂ e) * K₃ (h₃ e) * suNGroupLaplacian N K₄ (h₄ e)) *
        ((L₁ e).1 * (L₂ e).1).trace ∂μ4 =
      ∫ e, (K₁ (h₁ e) * K₂ (h₂ e) * K₃ (h₃ e) * K₄ (h₄ e)) *
        ((L₁ e).1.trace * (L₂ e).1.trace - (1 / (N : ℂ)) * ((L₁ e).1 * (L₂ e).1).trace) ∂μ4 := by
  let emb : CompactSU N →* Matrix.unitaryGroup (Fin N) ℂ :=
    { toFun := fun U => ⟨U.1, U.2.1⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hemb : Continuous emb := Continuous.subtype_mk continuous_subtype_val _
  have hone (a : SUNGenIdx N) := crossing_one_gen_identity (suNHaarMeasure N) emb hemb
    (suNExp N a) (suNExp_zero N a) (suNExp_add N a) (continuous_suNExp N a) (suNGen N a) (hasDerivAt_suNExp_zero N a)
    K₁ K₂ K₃ K₄ _ _ _ _ _ _ _ _ hK1 hK2 hK3 hK4 (hK1' a) (hK2' a) (hK3' a) (hK4' a) (hK1'' a) (hK2'' a) (hK3'' a) (hK4'' a)
    hc1 hc2 hc3 hc4 (hd1 a) (hd2 a) (hd3 a) (hd4 a) (hd1' a) (hd2' a) (hd3' a) (hd4' a) R₁ R₂ R₃ R₄ P₁ P₂
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (SUNGenIdx N)) = Finset.univ) fun a _ => hone a
  have hc_h₁ : Continuous fun e : EdgeConfig (CompactSU N) => e.1 * R₁ * e.2.1⁻¹ :=
    (continuous_fst.mul continuous_const).mul (continuous_fst.comp continuous_snd).inv
  have hc_h₂ : Continuous fun e : EdgeConfig (CompactSU N) => e.2.1 * R₂ * e.2.2.1⁻¹ :=
    ((continuous_fst.comp continuous_snd).mul continuous_const).mul (continuous_fst.comp (continuous_snd.comp continuous_snd)).inv
  have hc_h₃ : Continuous fun e : EdgeConfig (CompactSU N) => e.2.2.1 * R₃ * e.2.2.2⁻¹ :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul (continuous_snd.comp (continuous_snd.comp continuous_snd)).inv
  have hc_h₄ : Continuous fun e : EdgeConfig (CompactSU N) => e.2.2.2 * R₄ * e.1⁻¹ :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul continuous_fst.inv
  have hc_L₁ : Continuous fun e : EdgeConfig (CompactSU N) => (e.2.2.1 * P₁ * e.2.1⁻¹).1 :=
    continuous_subtype_val.comp (((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul (continuous_fst.comp continuous_snd).inv)
  have hc_L₂ : Continuous fun e : EdgeConfig (CompactSU N) => (e.2.2.2 * P₂ * e.1⁻¹).1 :=
    continuous_subtype_val.comp (((continuous_snd.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul continuous_fst.inv)
  have hc_tr (M : EdgeConfig (CompactSU N) → Matrix (Fin N) (Fin N) ℂ) (hM : Continuous M) :
      Continuous fun e => (M e).trace := continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hM)
  let fL (a : SUNGenIdx N) (e : EdgeConfig (CompactSU N)) : ℂ :=
    (suNLeftDeriv N a (suNLeftDeriv N a K₁) (e.1 * R₁ * e.2.1⁻¹) * K₂ (e.2.1 * R₂ * e.2.2.1⁻¹) *
     K₃ (e.2.2.1 * R₃ * e.2.2.2⁻¹) * K₄ (e.2.2.2 * R₄ * e.1⁻¹) -
     K₁ (e.1 * R₁ * e.2.1⁻¹) * suNLeftDeriv N a (suNLeftDeriv N a K₂) (e.2.1 * R₂ * e.2.2.1⁻¹) *
     K₃ (e.2.2.1 * R₃ * e.2.2.2⁻¹) * K₄ (e.2.2.2 * R₄ * e.1⁻¹) +
     K₁ (e.1 * R₁ * e.2.1⁻¹) * K₂ (e.2.1 * R₂ * e.2.2.1⁻¹) *
     suNLeftDeriv N a (suNLeftDeriv N a K₃) (e.2.2.1 * R₃ * e.2.2.2⁻¹) * K₄ (e.2.2.2 * R₄ * e.1⁻¹) -
     K₁ (e.1 * R₁ * e.2.1⁻¹) * K₂ (e.2.1 * R₂ * e.2.2.1⁻¹) *
     K₃ (e.2.2.1 * R₃ * e.2.2.2⁻¹) * suNLeftDeriv N a (suNLeftDeriv N a K₄) (e.2.2.2 * R₄ * e.1⁻¹)) *
      ((emb (e.2.2.1 * P₁ * e.2.1⁻¹)).1 * (emb (e.2.2.2 * P₂ * e.1⁻¹)).1).trace
  let fR (a : SUNGenIdx N) (e : EdgeConfig (CompactSU N)) : ℂ :=
    (K₁ (e.1 * R₁ * e.2.1⁻¹) * K₂ (e.2.1 * R₂ * e.2.2.1⁻¹) *
     K₃ (e.2.2.1 * R₃ * e.2.2.2⁻¹) * K₄ (e.2.2.2 * R₄ * e.1⁻¹)) *
      (suNGen N a * (emb (e.2.2.1 * P₁ * e.2.1⁻¹)).1 * suNGen N a * (emb (e.2.2.2 * P₂ * e.1⁻¹)).1).trace
  have hcfL (a : SUNGenIdx N) : Continuous (fL a) :=
    (((((((hK1'' a).comp hc_h₁).mul (hK2.comp hc_h₂)).mul (hK3.comp hc_h₃)).mul (hK4.comp hc_h₄)).sub
     ((((hK1.comp hc_h₁).mul ((hK2'' a).comp hc_h₂)).mul (hK3.comp hc_h₃)).mul (hK4.comp hc_h₄))).add
     ((((hK1.comp hc_h₁).mul (hK2.comp hc_h₂)).mul ((hK3'' a).comp hc_h₃)).mul (hK4.comp hc_h₄)) |>.sub
     ((((hK1.comp hc_h₁).mul (hK2.comp hc_h₂)).mul (hK3.comp hc_h₃)).mul ((hK4'' a).comp hc_h₄))).mul (hc_tr _ (hc_L₁.mul hc_L₂))
  have hcfR (a : SUNGenIdx N) : Continuous (fR a) :=
    ((((hK1.comp hc_h₁).mul (hK2.comp hc_h₂)).mul (hK3.comp hc_h₃)).mul (hK4.comp hc_h₄)).mul
      (hc_tr _ (((continuous_const.mul hc_L₁).mul continuous_const).mul hc_L₂))
  change ∑ a : SUNGenIdx N, ∫ e, fL a e ∂_ = ∑ a : SUNGenIdx N, 2 * ∫ e, fR a e ∂_ at hsum
  rw [← integral_finsetSum (f := fL) Finset.univ fun a _ => (hcfL a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      ← Finset.mul_sum, ← integral_finsetSum (f := fR) Finset.univ fun a _ => (hcfR a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      ← integral_const_mul] at hsum
  refine (integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)).symm.trans (hsum.trans (integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)))
  · dsimp only [fL]; rw [← Finset.sum_mul]; simp only [suNGroupLaplacian, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]; rfl
  · dsimp only [fR]; rw [← Finset.mul_sum, show ∑ a : SUNGenIdx N, (suNGen N a * (emb (e.2.2.1 * P₁ * e.2.1⁻¹)).1 * suNGen N a * (emb (e.2.2.2 * P₂ * e.1⁻¹)).1).trace =
        (1 / 2 : ℂ) * ((e.2.2.1 * P₁ * e.2.1⁻¹).1.trace * (e.2.2.2 * P₂ * e.1⁻¹).1.trace -
          (1 / (N : ℂ)) * ((e.2.2.1 * P₁ * e.2.1⁻¹).1 * (e.2.2.2 * P₂ * e.1⁻¹).1).trace) from suN_fierz_trace (by omega) _ _]; ring

/-- **Exact All-`N` (`N ≥ 1`) `U(N)` General Crossing Leibniz–Fierz Cancellation Identity** (zero `1 / N` term). -/
theorem uN_crossing_leibniz_fierz {N : ℕ} [NeZero N]
    (K₁ K₂ K₃ K₄ : CompactU N → ℂ)
    (hK1 : Continuous K₁) (hK2 : Continuous K₂) (hK3 : Continuous K₃) (hK4 : Continuous K₄)
    (hc1 : ∀ V W, K₁ (V * W * V⁻¹) = K₁ W) (hc2 : ∀ V W, K₂ (V * W * V⁻¹) = K₂ W)
    (hc3 : ∀ V W, K₃ (V * W * V⁻¹) = K₃ W) (hc4 : ∀ V W, K₄ (V * W * V⁻¹) = K₄ W)
    (hK1' : ∀ a, Continuous (uNLeftDeriv N a K₁)) (hK2' : ∀ a, Continuous (uNLeftDeriv N a K₂))
    (hK3' : ∀ a, Continuous (uNLeftDeriv N a K₃)) (hK4' : ∀ a, Continuous (uNLeftDeriv N a K₄))
    (hK1'' : ∀ a, Continuous (uNLeftDeriv N a (uNLeftDeriv N a K₁)))
    (hK2'' : ∀ a, Continuous (uNLeftDeriv N a (uNLeftDeriv N a K₂)))
    (hK3'' : ∀ a, Continuous (uNLeftDeriv N a (uNLeftDeriv N a K₃)))
    (hK4'' : ∀ a, Continuous (uNLeftDeriv N a (uNLeftDeriv N a K₄)))
    (hd1 : ∀ a W s, HasDerivAt (fun t => K₁ (W * uNExp N a t)) (uNLeftDeriv N a K₁ (W * uNExp N a s)) s)
    (hd2 : ∀ a W s, HasDerivAt (fun t => K₂ (W * uNExp N a t)) (uNLeftDeriv N a K₂ (W * uNExp N a s)) s)
    (hd3 : ∀ a W s, HasDerivAt (fun t => K₃ (W * uNExp N a t)) (uNLeftDeriv N a K₃ (W * uNExp N a s)) s)
    (hd4 : ∀ a W s, HasDerivAt (fun t => K₄ (W * uNExp N a t)) (uNLeftDeriv N a K₄ (W * uNExp N a s)) s)
    (hd1' : ∀ a W s, HasDerivAt (fun t => uNLeftDeriv N a K₁ (W * uNExp N a t)) (uNLeftDeriv N a (uNLeftDeriv N a K₁) (W * uNExp N a s)) s)
    (hd2' : ∀ a W s, HasDerivAt (fun t => uNLeftDeriv N a K₂ (W * uNExp N a t)) (uNLeftDeriv N a (uNLeftDeriv N a K₂) (W * uNExp N a s)) s)
    (hd3' : ∀ a W s, HasDerivAt (fun t => uNLeftDeriv N a K₃ (W * uNExp N a t)) (uNLeftDeriv N a (uNLeftDeriv N a K₃) (W * uNExp N a s)) s)
    (hd4' : ∀ a W s, HasDerivAt (fun t => uNLeftDeriv N a K₄ (W * uNExp N a t)) (uNLeftDeriv N a (uNLeftDeriv N a K₄) (W * uNExp N a s)) s)
    (R₁ R₂ R₃ R₄ P₁ P₂ : CompactU N) :
    let μ := uNHaarMeasure N; let μ4 := μ.prod (μ.prod (μ.prod μ))
    let h₁ (e : EdgeConfig (CompactU N)) := e.1 * R₁ * e.2.1⁻¹
    let h₂ (e : EdgeConfig (CompactU N)) := e.2.1 * R₂ * e.2.2.1⁻¹
    let h₃ (e : EdgeConfig (CompactU N)) := e.2.2.1 * R₃ * e.2.2.2⁻¹
    let h₄ (e : EdgeConfig (CompactU N)) := e.2.2.2 * R₄ * e.1⁻¹
    let L₁ (e : EdgeConfig (CompactU N)) := e.2.2.1 * P₁ * e.2.1⁻¹
    let L₂ (e : EdgeConfig (CompactU N)) := e.2.2.2 * P₂ * e.1⁻¹
    ∫ e, (uNGroupLaplacian N K₁ (h₁ e) * K₂ (h₂ e) * K₃ (h₃ e) * K₄ (h₄ e) -
          K₁ (h₁ e) * uNGroupLaplacian N K₂ (h₂ e) * K₃ (h₃ e) * K₄ (h₄ e) +
          K₁ (h₁ e) * K₂ (h₂ e) * uNGroupLaplacian N K₃ (h₃ e) * K₄ (h₄ e) -
          K₁ (h₁ e) * K₂ (h₂ e) * K₃ (h₃ e) * uNGroupLaplacian N K₄ (h₄ e)) *
        ((L₁ e).1 * (L₂ e).1).trace ∂μ4 =
      ∫ e, (K₁ (h₁ e) * K₂ (h₂ e) * K₃ (h₃ e) * K₄ (h₄ e)) *
        ((L₁ e).1.trace * (L₂ e).1.trace) ∂μ4 := by
  have hone (a : UNGenIdx N) := crossing_one_gen_identity (uNHaarMeasure N) (MonoidHom.id (CompactU N)) continuous_id
    (uNExp N a) (uNExp_zero N a) (uNExp_add N a) (continuous_uNExp N a) (uNGen N a) (hasDerivAt_uNExp_zero N a)
    K₁ K₂ K₃ K₄ _ _ _ _ _ _ _ _ hK1 hK2 hK3 hK4 (hK1' a) (hK2' a) (hK3' a) (hK4' a) (hK1'' a) (hK2'' a) (hK3'' a) (hK4'' a)
    hc1 hc2 hc3 hc4 (hd1 a) (hd2 a) (hd3 a) (hd4 a) (hd1' a) (hd2' a) (hd3' a) (hd4' a) R₁ R₂ R₃ R₄ P₁ P₂
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (UNGenIdx N)) = Finset.univ) fun a _ => hone a
  have hc_h₁ : Continuous fun e : EdgeConfig (CompactU N) => e.1 * R₁ * e.2.1⁻¹ :=
    (continuous_fst.mul continuous_const).mul (continuous_fst.comp continuous_snd).inv
  have hc_h₂ : Continuous fun e : EdgeConfig (CompactU N) => e.2.1 * R₂ * e.2.2.1⁻¹ :=
    ((continuous_fst.comp continuous_snd).mul continuous_const).mul (continuous_fst.comp (continuous_snd.comp continuous_snd)).inv
  have hc_h₃ : Continuous fun e : EdgeConfig (CompactU N) => e.2.2.1 * R₃ * e.2.2.2⁻¹ :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul (continuous_snd.comp (continuous_snd.comp continuous_snd)).inv
  have hc_h₄ : Continuous fun e : EdgeConfig (CompactU N) => e.2.2.2 * R₄ * e.1⁻¹ :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul continuous_fst.inv
  have hval : Continuous fun W : CompactU N => W.1 := continuous_subtype_val
  have hc_L₁ : Continuous fun e : EdgeConfig (CompactU N) => (e.2.2.1 * P₁ * e.2.1⁻¹).1 :=
    hval.comp (((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul (continuous_fst.comp continuous_snd).inv)
  have hc_L₂ : Continuous fun e : EdgeConfig (CompactU N) => (e.2.2.2 * P₂ * e.1⁻¹).1 :=
    hval.comp (((continuous_snd.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul continuous_fst.inv)
  have hc_tr (M : EdgeConfig (CompactU N) → Matrix (Fin N) (Fin N) ℂ) (hM : Continuous M) :
      Continuous fun e => (M e).trace := continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hM)
  let fL (a : UNGenIdx N) (e : EdgeConfig (CompactU N)) : ℂ :=
    (uNLeftDeriv N a (uNLeftDeriv N a K₁) (e.1 * R₁ * e.2.1⁻¹) * K₂ (e.2.1 * R₂ * e.2.2.1⁻¹) *
     K₃ (e.2.2.1 * R₃ * e.2.2.2⁻¹) * K₄ (e.2.2.2 * R₄ * e.1⁻¹) -
     K₁ (e.1 * R₁ * e.2.1⁻¹) * uNLeftDeriv N a (uNLeftDeriv N a K₂) (e.2.1 * R₂ * e.2.2.1⁻¹) *
     K₃ (e.2.2.1 * R₃ * e.2.2.2⁻¹) * K₄ (e.2.2.2 * R₄ * e.1⁻¹) +
     K₁ (e.1 * R₁ * e.2.1⁻¹) * K₂ (e.2.1 * R₂ * e.2.2.1⁻¹) *
     uNLeftDeriv N a (uNLeftDeriv N a K₃) (e.2.2.1 * R₃ * e.2.2.2⁻¹) * K₄ (e.2.2.2 * R₄ * e.1⁻¹) -
     K₁ (e.1 * R₁ * e.2.1⁻¹) * K₂ (e.2.1 * R₂ * e.2.2.1⁻¹) *
     K₃ (e.2.2.1 * R₃ * e.2.2.2⁻¹) * uNLeftDeriv N a (uNLeftDeriv N a K₄) (e.2.2.2 * R₄ * e.1⁻¹)) *
      ((e.2.2.1 * P₁ * e.2.1⁻¹).1 * (e.2.2.2 * P₂ * e.1⁻¹).1).trace
  let fR (a : UNGenIdx N) (e : EdgeConfig (CompactU N)) : ℂ :=
    (K₁ (e.1 * R₁ * e.2.1⁻¹) * K₂ (e.2.1 * R₂ * e.2.2.1⁻¹) *
     K₃ (e.2.2.1 * R₃ * e.2.2.2⁻¹) * K₄ (e.2.2.2 * R₄ * e.1⁻¹)) *
      (uNGen N a * (e.2.2.1 * P₁ * e.2.1⁻¹).1 * uNGen N a * (e.2.2.2 * P₂ * e.1⁻¹).1).trace
  have hcfL (a : UNGenIdx N) : Continuous (fL a) :=
    (((((((hK1'' a).comp hc_h₁).mul (hK2.comp hc_h₂)).mul (hK3.comp hc_h₃)).mul (hK4.comp hc_h₄)).sub
     ((((hK1.comp hc_h₁).mul ((hK2'' a).comp hc_h₂)).mul (hK3.comp hc_h₃)).mul (hK4.comp hc_h₄))).add
     ((((hK1.comp hc_h₁).mul (hK2.comp hc_h₂)).mul ((hK3'' a).comp hc_h₃)).mul (hK4.comp hc_h₄)) |>.sub
     ((((hK1.comp hc_h₁).mul (hK2.comp hc_h₂)).mul (hK3.comp hc_h₃)).mul ((hK4'' a).comp hc_h₄))).mul (hc_tr _ (hc_L₁.mul hc_L₂))
  have hcfR (a : UNGenIdx N) : Continuous (fR a) :=
    ((((hK1.comp hc_h₁).mul (hK2.comp hc_h₂)).mul (hK3.comp hc_h₃)).mul (hK4.comp hc_h₄)).mul
      (hc_tr _ (((continuous_const.mul hc_L₁).mul continuous_const).mul hc_L₂))
  change ∑ a : UNGenIdx N, ∫ e, fL a e ∂_ = ∑ a : UNGenIdx N, 2 * ∫ e, fR a e ∂_ at hsum
  rw [← integral_finsetSum (f := fL) Finset.univ fun a _ => (hcfL a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      ← Finset.mul_sum, ← integral_finsetSum (f := fR) Finset.univ fun a _ => (hcfR a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      ← integral_const_mul] at hsum
  refine (integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)).symm.trans (hsum.trans (integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)))
  · dsimp only [fL]; rw [← Finset.sum_mul]; simp only [uNGroupLaplacian, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  · dsimp only [fR]; rw [← Finset.mul_sum, show ∑ a : UNGenIdx N, (uNGen N a * (e.2.2.1 * P₁ * e.2.1⁻¹).1 * uNGen N a * (e.2.2.2 * P₂ * e.1⁻¹).1).trace =
        (1 / 2 : ℂ) * (e.2.2.1 * P₁ * e.2.1⁻¹).1.trace * (e.2.2.2 * P₂ * e.1⁻¹).1.trace from uN_fierz_trace N _ _]; ring

/-! ### 2. General Planar-Graph Makeenko–Migdal Loop Equations for All `SU(N)` and `U(N)` -/

private lemma hasDerivAt_integral_heat_slot {X G : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace G]
    (m : Measure X) [IsFiniteMeasure m]
    (K ΔK : ℝ → G → ℂ) (hK : ∀ s > 0, Continuous (K s)) (hΔK : ∀ s > 0, Continuous (ΔK s))
    (hdK : ∀ s > 0, ∀ g, HasDerivAt (fun r => K r g) (ΔK s g) s)
    (hbd : ∀ t₀ > 0, ∃ M : ℝ, ∀ s ≥ t₀, ∀ g, ‖ΔK s g‖ ≤ M)
    (slot : X → G) (hslot : Continuous slot) (rest : X → ℂ) (hrest : Continuous rest)
    {A : ℝ} (hA : 0 < A) :
    HasDerivAt (fun a => ∫ x, K a (slot x) * rest x ∂m) (∫ x, ΔK A (slot x) * rest x ∂m) A := by
  obtain ⟨M, hM⟩ := hbd (A / 2) (half_pos hA)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hrest.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds A (half_pos hA))
    (Filter.eventually_of_mem (Ioi_mem_nhds hA) fun s hs => ((hK s hs).comp hslot).mul hrest |>.aestronglyMeasurable)
    ((((hK A hA).comp hslot).mul hrest).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((hΔK A hA).comp hslot).mul hrest).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s hs => by
      have hs_ge : A / 2 ≤ s := by linarith [(abs_lt.mp (Metric.mem_ball.mp hs)).1]
      rw [norm_mul]
      exact mul_le_mul ((hM s hs_ge (slot x)).trans (le_max_left _ _)) ((hB x (Set.mem_univ x)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
    (integrable_const (μ := m) (max M 0 * max B 0))
    (Filter.Eventually.of_forall fun x s hs => by
      have hs_pos : 0 < s := by linarith [(abs_lt.mp (Metric.mem_ball.mp hs)).1]
      exact (hdK s hs_pos (slot x)).mul_const (rest x))).2

/-- Unified 4-face general planar-graph area-derivative theorem for any compact matrix group `G`. -/
lemma makeenko_migdal_general_of_leibniz {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ]
    (K ΔK : ℝ → G → ℂ) (hK : ∀ s > 0, Continuous (K s)) (hΔK : ∀ s > 0, Continuous (ΔK s))
    (hdK : ∀ s > 0, ∀ g, HasDerivAt (fun r => K r g) (ΔK s g) s)
    (hbd : ∀ t₀ > 0, ∃ M : ℝ, ∀ s ≥ t₀, ∀ g, ‖ΔK s g‖ ≤ M)
    (W S : ExtConfig G × EdgeConfig G → ℂ) (hcW : Continuous W) (hcS : Continuous S)
    {A₁ A₂ A₃ A₄ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄)
    (hleib : ∀ ext : ExtConfig G,
      ∫ e : EdgeConfig G,
        (ΔK A₁ (e.1 * ext.1 * e.2.1⁻¹) * K A₂ (e.2.1 * ext.2.1 * e.2.2.1⁻¹) *
         K A₃ (e.2.2.1 * ext.2.2.1 * e.2.2.2⁻¹) * K A₄ (e.2.2.2 * ext.2.2.2.1 * e.1⁻¹) -
         K A₁ (e.1 * ext.1 * e.2.1⁻¹) * ΔK A₂ (e.2.1 * ext.2.1 * e.2.2.1⁻¹) *
         K A₃ (e.2.2.1 * ext.2.2.1 * e.2.2.2⁻¹) * K A₄ (e.2.2.2 * ext.2.2.2.1 * e.1⁻¹) +
         K A₁ (e.1 * ext.1 * e.2.1⁻¹) * K A₂ (e.2.1 * ext.2.1 * e.2.2.1⁻¹) *
         ΔK A₃ (e.2.2.1 * ext.2.2.1 * e.2.2.2⁻¹) * K A₄ (e.2.2.2 * ext.2.2.2.1 * e.1⁻¹) -
         K A₁ (e.1 * ext.1 * e.2.1⁻¹) * K A₂ (e.2.1 * ext.2.1 * e.2.2.1⁻¹) *
         K A₃ (e.2.2.1 * ext.2.2.1 * e.2.2.2⁻¹) * ΔK A₄ (e.2.2.2 * ext.2.2.2.1 * e.1⁻¹)) * W (ext, e)
        ∂(μ.prod (μ.prod (μ.prod μ))) =
      ∫ e : EdgeConfig G,
        (K A₁ (e.1 * ext.1 * e.2.1⁻¹) * K A₂ (e.2.1 * ext.2.1 * e.2.2.1⁻¹) *
         K A₃ (e.2.2.1 * ext.2.2.1 * e.2.2.2⁻¹) * K A₄ (e.2.2.2 * ext.2.2.2.1 * e.1⁻¹)) * S (ext, e)
        ∂(μ.prod (μ.prod (μ.prod μ))))
    (ν : Measure (ExtConfig G)) [IsProbabilityMeasure ν] :
    let m := ν.prod (μ.prod (μ.prod (μ.prod μ)))
    let E (a₁ a₂ a₃ a₄ : ℝ) := ∫ p : ExtConfig G × EdgeConfig G,
      (K a₁ (p.2.1 * p.1.1 * p.2.2.1⁻¹) * K a₂ (p.2.2.1 * p.1.2.1 * p.2.2.2.1⁻¹) *
       K a₃ (p.2.2.2.1 * p.1.2.2.1 * p.2.2.2.2⁻¹) * K a₄ (p.2.2.2.2 * p.1.2.2.2.1 * p.2.1⁻¹)) * W p ∂m
    deriv (fun a => E a A₂ A₃ A₄) A₁ - deriv (fun a => E A₁ a A₃ A₄) A₂ +
    deriv (fun a => E A₁ A₂ a A₄) A₃ - deriv (fun a => E A₁ A₂ A₃ a) A₄ =
      ∫ p : ExtConfig G × EdgeConfig G,
        (K A₁ (p.2.1 * p.1.1 * p.2.2.1⁻¹) * K A₂ (p.2.2.1 * p.1.2.1 * p.2.2.2.1⁻¹) *
         K A₃ (p.2.2.2.1 * p.1.2.2.1 * p.2.2.2.2⁻¹) * K A₄ (p.2.2.2.2 * p.1.2.2.2.1 * p.2.1⁻¹)) * S p ∂m := by
  let m := ν.prod (μ.prod (μ.prod (μ.prod μ)))
  let h₁ (p : ExtConfig G × EdgeConfig G) := p.2.1 * p.1.1 * p.2.2.1⁻¹
  let h₂ (p : ExtConfig G × EdgeConfig G) := p.2.2.1 * p.1.2.1 * p.2.2.2.1⁻¹
  let h₃ (p : ExtConfig G × EdgeConfig G) := p.2.2.2.1 * p.1.2.2.1 * p.2.2.2.2⁻¹
  let h₄ (p : ExtConfig G × EdgeConfig G) := p.2.2.2.2 * p.1.2.2.2.1 * p.2.1⁻¹
  have hc1 : Continuous h₁ := ((continuous_fst.comp continuous_snd).mul (continuous_fst.comp continuous_fst)).mul (continuous_fst.comp (continuous_snd.comp continuous_snd)).inv
  have hc2 : Continuous h₂ := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul (continuous_fst.comp (continuous_snd.comp continuous_fst))).mul (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).inv
  have hc3 : Continuous h₃ := ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).mul (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))).mul (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).inv
  have hc4 : Continuous h₄ := ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).mul (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))))).mul (continuous_fst.comp continuous_snd).inv
  have cK1 := (hK A₁ hA₁).comp hc1; have cK2 := (hK A₂ hA₂).comp hc2; have cK3 := (hK A₃ hA₃).comp hc3; have cK4 := (hK A₄ hA₄).comp hc4
  have cD1 := (hΔK A₁ hA₁).comp hc1; have cD2 := (hΔK A₂ hA₂).comp hc2; have cD3 := (hΔK A₃ hA₃).comp hc3; have cD4 := (hΔK A₄ hA₄).comp hc4
  have hd1 := hasDerivAt_integral_heat_slot m K ΔK hK hΔK hdK hbd h₁ hc1 (fun p => K A₂ (h₂ p) * K A₃ (h₃ p) * K A₄ (h₄ p) * W p) (((cK2.mul cK3).mul cK4).mul hcW) hA₁
  have hd2 := hasDerivAt_integral_heat_slot m K ΔK hK hΔK hdK hbd h₂ hc2 (fun p => K A₁ (h₁ p) * K A₃ (h₃ p) * K A₄ (h₄ p) * W p) (((cK1.mul cK3).mul cK4).mul hcW) hA₂
  have hd3 := hasDerivAt_integral_heat_slot m K ΔK hK hΔK hdK hbd h₃ hc3 (fun p => K A₁ (h₁ p) * K A₂ (h₂ p) * K A₄ (h₄ p) * W p) (((cK1.mul cK2).mul cK4).mul hcW) hA₃
  have hd4 := hasDerivAt_integral_heat_slot m K ΔK hK hΔK hdK hbd h₄ hc4 (fun p => K A₁ (h₁ p) * K A₂ (h₂ p) * K A₃ (h₃ p) * W p) (((cK1.mul cK2).mul cK3).mul hcW) hA₄
  dsimp only
  have e1 : deriv (fun a => ∫ p, K a (h₁ p) * K A₂ (h₂ p) * K A₃ (h₃ p) * K A₄ (h₄ p) * W p ∂m) A₁ =
      ∫ p, ΔK A₁ (h₁ p) * K A₂ (h₂ p) * K A₃ (h₃ p) * K A₄ (h₄ p) * W p ∂m := by
    rw [show (fun a => ∫ p, K a (h₁ p) * K A₂ (h₂ p) * K A₃ (h₃ p) * K A₄ (h₄ p) * W p ∂m) = fun a => ∫ p, K a (h₁ p) * (K A₂ (h₂ p) * K A₃ (h₃ p) * K A₄ (h₄ p) * W p) ∂m from
      funext fun a => integral_congr_ae (Filter.Eventually.of_forall fun p => by ring), hd1.deriv]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
  have e2 : deriv (fun a => ∫ p, K A₁ (h₁ p) * K a (h₂ p) * K A₃ (h₃ p) * K A₄ (h₄ p) * W p ∂m) A₂ =
      ∫ p, K A₁ (h₁ p) * ΔK A₂ (h₂ p) * K A₃ (h₃ p) * K A₄ (h₄ p) * W p ∂m := by
    rw [show (fun a => ∫ p, K A₁ (h₁ p) * K a (h₂ p) * K A₃ (h₃ p) * K A₄ (h₄ p) * W p ∂m) = fun a => ∫ p, K a (h₂ p) * (K A₁ (h₁ p) * K A₃ (h₃ p) * K A₄ (h₄ p) * W p) ∂m from
      funext fun a => integral_congr_ae (Filter.Eventually.of_forall fun p => by ring), hd2.deriv]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
  have e3 : deriv (fun a => ∫ p, K A₁ (h₁ p) * K A₂ (h₂ p) * K a (h₃ p) * K A₄ (h₄ p) * W p ∂m) A₃ =
      ∫ p, K A₁ (h₁ p) * K A₂ (h₂ p) * ΔK A₃ (h₃ p) * K A₄ (h₄ p) * W p ∂m := by
    rw [show (fun a => ∫ p, K A₁ (h₁ p) * K A₂ (h₂ p) * K a (h₃ p) * K A₄ (h₄ p) * W p ∂m) = fun a => ∫ p, K a (h₃ p) * (K A₁ (h₁ p) * K A₂ (h₂ p) * K A₄ (h₄ p) * W p) ∂m from
      funext fun a => integral_congr_ae (Filter.Eventually.of_forall fun p => by ring), hd3.deriv]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
  have e4 : deriv (fun a => ∫ p, K A₁ (h₁ p) * K A₂ (h₂ p) * K A₃ (h₃ p) * K a (h₄ p) * W p ∂m) A₄ =
      ∫ p, K A₁ (h₁ p) * K A₂ (h₂ p) * K A₃ (h₃ p) * ΔK A₄ (h₄ p) * W p ∂m := by
    rw [show (fun a => ∫ p, K A₁ (h₁ p) * K A₂ (h₂ p) * K A₃ (h₃ p) * K a (h₄ p) * W p ∂m) = fun a => ∫ p, K a (h₄ p) * (K A₁ (h₁ p) * K A₂ (h₂ p) * K A₃ (h₃ p) * W p) ∂m from
      funext fun a => integral_congr_ae (Filter.Eventually.of_forall fun p => by ring), hd4.deriv]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
  have hi {f : ExtConfig G × EdgeConfig G → ℂ} (hf : Continuous f) : Integrable f m :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let f1 (p : ExtConfig G × EdgeConfig G) := ΔK A₁ (h₁ p) * K A₂ (h₂ p) * K A₃ (h₃ p) * K A₄ (h₄ p) * W p
  let f2 (p : ExtConfig G × EdgeConfig G) := K A₁ (h₁ p) * ΔK A₂ (h₂ p) * K A₃ (h₃ p) * K A₄ (h₄ p) * W p
  let f3 (p : ExtConfig G × EdgeConfig G) := K A₁ (h₁ p) * K A₂ (h₂ p) * ΔK A₃ (h₃ p) * K A₄ (h₄ p) * W p
  let f4 (p : ExtConfig G × EdgeConfig G) := K A₁ (h₁ p) * K A₂ (h₂ p) * K A₃ (h₃ p) * ΔK A₄ (h₄ p) * W p
  have cf1 : Continuous f1 := (((cD1.mul cK2).mul cK3).mul cK4).mul hcW
  have cf2 : Continuous f2 := (((cK1.mul cD2).mul cK3).mul cK4).mul hcW
  have cf3 : Continuous f3 := (((cK1.mul cK2).mul cD3).mul cK4).mul hcW
  have cf4 : Continuous f4 := (((cK1.mul cK2).mul cK3).mul cD4).mul hcW
  have cf12 : Continuous fun p => f1 p - f2 p := cf1.sub cf2
  have cf123 : Continuous fun p => f1 p - f2 p + f3 p := cf12.add cf3
  have cf1234 : Continuous fun p => f1 p - f2 p + f3 p - f4 p := cf123.sub cf4
  have cfS : Continuous fun p : ExtConfig G × EdgeConfig G => K A₁ (h₁ p) * K A₂ (h₂ p) * K A₃ (h₃ p) * K A₄ (h₄ p) * S p :=
    (((cK1.mul cK2).mul cK3).mul cK4).mul hcS
  rw [e1, e2, e3, e4]
  change (∫ p, f1 p ∂m) - (∫ p, f2 p ∂m) + (∫ p, f3 p ∂m) - (∫ p, f4 p ∂m) = _
  rw [← integral_sub (hi cf1) (hi cf2), ← integral_add (hi cf12) (hi cf3),
    ← integral_sub (hi cf123) (hi cf4),
    integral_prod _ (hi cf1234), integral_prod _ (hi cfS)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ext => ?_)
  exact (integral_congr_ae (Filter.Eventually.of_forall fun e => by dsimp only [f1, f2, f3, f4]; ring)).trans (hleib ext)
end
end EverythingIsALie.YangMills2D.GeneralMakeenkoMigdal
