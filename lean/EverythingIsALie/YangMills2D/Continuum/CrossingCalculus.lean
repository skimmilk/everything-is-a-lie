/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.LieGroupHeatEquation
import EverythingIsALie.YangMills2D.Continuum.UNHeatEquation

/-!
# Compact-Group Crossing Calculus and Haar-Invariant Flow Identities

Develops the 1D crossing calculus, compact-group parametric differentiation, four-edge Haar
invariance, gauge-flow vanishing identity (`crossing_flow2_zero`), and first-order crossing-shear
flow identity (`crossing_flow1_v_deriv`) around any simple four-valent crossing vertex.
-/

namespace EverythingIsALie.YangMills2D.GeneralMakeenkoMigdal
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open EverythingIsALie.Lie EverythingIsALie.CompactLie.LieGeneralHaar
open EverythingIsALie.YangMills2D.FierzIdentities
open EverythingIsALie.YangMills2D.CompactGroup EverythingIsALie.YangMills2D.SUN
open EverythingIsALie.YangMills2D.AbelianContinuum
open EverythingIsALie.YangMills2D.LieGroupHeatEquation
open EverythingIsALie.YangMills2D.UNHeatEquation

noncomputable section
/-- Six external holonomies `(R₁, R₂, R₃, R₄, P₁, P₂)` outside a 4-face simple crossing. -/
abbrev ExtConfig (G : Type*) := G × G × G × G × G × G

/-- Four edge holonomies `(e₁, e₂, e₃, e₄)` leaving a 4-valent simple crossing vertex. -/
abbrev EdgeConfig (G : Type*) := G × G × G × G

/-! ### 1. Exact 1D Crossing Calculus and Compact-Group 4-Face Leibniz–Fierz Identity -/

lemma crossing_1d_deriv_sum
    {k₁ k₂ k₃ k₄ k₁' k₂' k₃' k₄' : ℝ → ℂ} {k₁'' k₂'' k₃'' k₄'' : ℂ}
    (h1 : ∀ s, HasDerivAt k₁ (k₁' s) s) (h2 : ∀ s, HasDerivAt k₂ (k₂' s) s)
    (h3 : ∀ s, HasDerivAt k₃ (k₃' s) s) (h4 : ∀ s, HasDerivAt k₄ (k₄' s) s)
    (h1' : HasDerivAt k₁' k₁'' 0) (h2' : HasDerivAt k₂' k₂'' 0)
    (h3' : HasDerivAt k₃' k₃'' 0) (h4' : HasDerivAt k₄' k₄'' 0) :
    let P₁ (x : ℝ) := k₁ (-x) * k₃ x
    let P₁' (x : ℝ) := -k₁' (-x) * k₃ x + k₁ (-x) * k₃' x
    let P₂ (y : ℝ) := k₂ (-y) * k₄ y
    let P₂' (y : ℝ) := -k₂' (-y) * k₄ y + k₂ (-y) * k₄' y
    let Q₁ (s : ℝ) := k₁ s * k₃ s
    let Q₁' (s : ℝ) := k₁' s * k₃ s + k₁ s * k₃' s
    let Q₂ (s : ℝ) := k₂ (-s) * k₄ (-s)
    let Q₂' (s : ℝ) := -k₂' (-s) * k₄ (-s) - k₂ (-s) * k₄' (-s)
    let T₁ : ℂ := (k₁'' * k₃ 0 - 2 * k₁' 0 * k₃' 0 + k₁ 0 * k₃'') * (k₂ 0 * k₄ 0) -
      (k₁ 0 * k₃ 0) * (k₂'' * k₄ 0 - 2 * k₂' 0 * k₄' 0 + k₂ 0 * k₄'')
    let T₂ : ℂ := (k₁'' * k₃ 0 + 2 * k₁' 0 * k₃' 0 + k₁ 0 * k₃'') * (k₂ 0 * k₄ 0) -
      (k₁ 0 * k₃ 0) * (k₂'' * k₄ 0 + 2 * k₂' 0 * k₄' 0 + k₂ 0 * k₄'')
    (∀ u v, HasDerivAt (fun r => P₁ (u + r) * P₂ (u - r)) (P₁' (u + v) * P₂ (u - v) - P₁ (u + v) * P₂' (u - v)) v) ∧
    HasDerivAt (fun u => P₁' u * P₂ u - P₁ u * P₂' u) T₁ 0 ∧
    HasDerivAt (fun s => Q₁' s * Q₂ s - Q₁ s * Q₂' s) T₂ 0 ∧
    T₁ + T₂ = 2 * (k₁'' * k₂ 0 * k₃ 0 * k₄ 0 - k₁ 0 * k₂'' * k₃ 0 * k₄ 0 +
      k₁ 0 * k₂ 0 * k₃'' * k₄ 0 - k₁ 0 * k₂ 0 * k₃ 0 * k₄'') := by
  have hneg {f f' : ℝ → ℂ} (hf : ∀ s, HasDerivAt f (f' s) s) (x : ℝ) :
      HasDerivAt (fun r => f (-r)) (-f' (-x)) x :=
    (((hf (-x)).scomp x (hasDerivAt_id x).neg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)
  have hneg0 {f : ℝ → ℂ} {d : ℂ} (hf : HasDerivAt f d 0) :
      HasDerivAt (fun r => f (-r)) (-d) 0 :=
    (((show HasDerivAt f d (-0) by simpa using hf).scomp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)
  have hP1 (x : ℝ) : HasDerivAt (fun r => k₁ (-r) * k₃ r) (-k₁' (-x) * k₃ x + k₁ (-x) * k₃' x) x :=
    (hneg h1 x).mul (h3 x)
  have hP2 (y : ℝ) : HasDerivAt (fun r => k₂ (-r) * k₄ r) (-k₂' (-y) * k₄ y + k₂ (-y) * k₄' y) y :=
    (hneg h2 y).mul (h4 y)
  have hP1' : HasDerivAt (fun x => -k₁' (-x) * k₃ x + k₁ (-x) * k₃' x)
      (k₁'' * k₃ 0 - 2 * k₁' 0 * k₃' 0 + k₁ 0 * k₃'') 0 :=
    (((hneg0 h1').neg.mul (h3 0)).add ((hneg h1 0).mul h3')).congr_deriv (by simp only [Pi.neg_apply, neg_zero, neg_neg]; ring)
  have hP2' : HasDerivAt (fun y => -k₂' (-y) * k₄ y + k₂ (-y) * k₄' y)
      (k₂'' * k₄ 0 - 2 * k₂' 0 * k₄' 0 + k₂ 0 * k₄'') 0 :=
    (((hneg0 h2').neg.mul (h4 0)).add ((hneg h2 0).mul h4')).congr_deriv (by simp only [Pi.neg_apply, neg_zero, neg_neg]; ring)
  have hQ1 (s : ℝ) : HasDerivAt (fun r => k₁ r * k₃ r) (k₁' s * k₃ s + k₁ s * k₃' s) s := (h1 s).mul (h3 s)
  have hQ2 (s : ℝ) : HasDerivAt (fun r => k₂ (-r) * k₄ (-r)) (-k₂' (-s) * k₄ (-s) - k₂ (-s) * k₄' (-s)) s :=
    ((hneg h2 s).mul (hneg h4 s)).congr_deriv (by ring)
  have hQ1' : HasDerivAt (fun s => k₁' s * k₃ s + k₁ s * k₃' s)
      (k₁'' * k₃ 0 + 2 * k₁' 0 * k₃' 0 + k₁ 0 * k₃'') 0 :=
    ((h1'.mul (h3 0)).add ((h1 0).mul h3')).congr_deriv (by ring)
  have hQ2' : HasDerivAt (fun s => -k₂' (-s) * k₄ (-s) - k₂ (-s) * k₄' (-s))
      (k₂'' * k₄ 0 + 2 * k₂' 0 * k₄' 0 + k₂ 0 * k₄'') 0 :=
    (((hneg0 h2').neg.mul (hneg h4 0)).sub ((hneg h2 0).mul (hneg0 h4'))).congr_deriv (by simp only [Pi.neg_apply, neg_zero, neg_neg]; ring)
  refine ⟨fun u v => ?_, ?_, ?_, by ring⟩
  · have ha : HasDerivAt (fun r => k₁ (-(u + r)) * k₃ (u + r)) (-k₁' (-(u + v)) * k₃ (u + v) + k₁ (-(u + v)) * k₃' (u + v)) v :=
      (((hP1 (u + v)).scomp v ((hasDerivAt_const v u).add (hasDerivAt_id v))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)
    have hb : HasDerivAt (fun r => k₂ (-(u - r)) * k₄ (u - r)) (-(-k₂' (-(u - v)) * k₄ (u - v) + k₂ (-(u - v)) * k₄' (u - v))) v :=
      (((hP2 (u - v)).scomp v ((hasDerivAt_const v u).sub (hasDerivAt_id v))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by simp; ring)
    exact (ha.mul hb).congr_deriv (by ring)
  · exact ((hP1'.mul (hP2 0)).sub ((hP1 0).mul hP2')).congr_deriv (by simp only [neg_zero]; ring)
  · exact ((hQ1'.mul (hQ2 0)).sub ((hQ1 0).mul hQ2')).congr_deriv (by simp only [neg_zero]; ring)

lemma hasDerivAt_integral_compact_param {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {F F' : ℝ → X → ℂ} (hF : ∀ s, Continuous (F s)) (hF' : Continuous (Function.uncurry F'))
    (hd : ∀ x s, HasDerivAt (fun r => F r x) (F' s x) s) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, F s x ∂ν) (∫ x, F' t x ∂ν) t := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ : IsCompact (Set.Icc (t - 1) (t + 1) ×ˢ (Set.univ : Set X))).exists_bound_of_continuousOn hF'.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
    (Filter.Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s hs => hC (s, x) ⟨⟨by linarith [(abs_lt.mp (Metric.mem_ball.mp hs)).1],
      by linarith [(abs_lt.mp (Metric.mem_ball.mp hs)).2]⟩, Set.mem_univ x⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun x s _ => hd x s)).2

lemma hasDerivAt_oneParam_mat {N : ℕ} {γ : ℝ → Matrix.unitaryGroup (Fin N) ℂ} {T : Matrix (Fin N) (Fin N) ℂ}
    (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hd0 : ∀ r c, HasDerivAt (fun s => (γ s).1 r c) ((Complex.I • T) r c) 0) (c s : ℝ) (i j : Fin N) :
    HasDerivAt (fun r => (γ (c * r)).1 i j) (((γ (c * s)).1 * ((c : ℂ) • (Complex.I • T))) i j) s := by
  have hfun : (fun r : ℝ => (γ (c * r)).1 i j) = fun r => ∑ k : Fin N, (γ (c * s)).1 i k * (γ (c * (r - s))).1 k j := funext fun r => by
    have hmul : γ (c * r) = γ (c * s) * γ (c * (r - s)) := by rw [← hadd, show c * s + c * (r - s) = c * r by ring]
    rw [hmul]; rfl
  rw [hfun]
  have hterm (k : Fin N) : HasDerivAt (fun r => (γ (c * s)).1 i k * (γ (c * (r - s))).1 k j)
      ((γ (c * s)).1 i k * (((c : ℂ) • (Complex.I • T)) k j)) s := by
    have hlin : HasDerivAt (fun r : ℝ => c * (r - s)) c s := by simpa using ((hasDerivAt_id s).sub_const s).const_mul c
    have hcomp := (show HasDerivAt (fun u => (γ u).1 k j) ((Complex.I • T) k j) (c * (s - s)) by
      rw [sub_self, mul_zero]; exact hd0 k j).scomp s hlin
    exact (hcomp.const_mul _).congr_deriv (by simp only [Complex.real_smul, Matrix.smul_apply, smul_eq_mul])
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm k).congr_deriv (by simp [Matrix.mul_apply])

lemma hasDerivAt_trace_mul4 {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (A M B : Matrix (Fin N) (Fin N) ℂ) {s : ℝ} (hf : ∀ i j, HasDerivAt (fun r => f r i j) (M i j) s) :
    HasDerivAt (fun r => (A * f r * B).trace) ((A * M * B).trace) s := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hf k j).const_mul (A i k)).mul_const (B j i)

private lemma integral_quad_mul_left {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (g₁ g₂ g₃ g₄ : G) {f : EdgeConfig G → ℂ} (hf : Continuous f) :
    ∫ e, f (g₁ * e.1, g₂ * e.2.1, g₃ * e.2.2.1, g₄ * e.2.2.2) ∂(μ.prod (μ.prod (μ.prod μ))) =
      ∫ e, f e ∂(μ.prod (μ.prod (μ.prod μ))) := by
  have hi (h : EdgeConfig G → ℂ) (hh : Continuous h) : Integrable h (μ.prod (μ.prod (μ.prod μ))) :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi3 (h : G × G × G → ℂ) (hh : Continuous h) : Integrable h (μ.prod (μ.prod μ)) :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 (h : G × G → ℂ) (hh : Continuous h) : Integrable h (μ.prod μ) :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsh : Continuous fun e : EdgeConfig G => f (g₁ * e.1, g₂ * e.2.1, g₃ * e.2.2.1, g₄ * e.2.2.2) :=
    hf.comp ((continuous_const.mul continuous_fst).prodMk
      ((continuous_const.mul (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_const.mul (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
          (continuous_const.mul (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
  rw [integral_prod _ (hi _ hsh), integral_prod _ (hi _ hf)]
  rw [integral_mul_left_eq_self (fun e₁ => ∫ p : G × G × G, f (e₁, g₂ * p.1, g₃ * p.2.1, g₄ * p.2.2) ∂(μ.prod (μ.prod μ))) g₁]
  refine integral_congr_ae (Filter.Eventually.of_forall fun e₁ => ?_); dsimp only
  have h3a : Continuous fun p : G × G × G => f (e₁, g₂ * p.1, g₃ * p.2.1, g₄ * p.2.2) :=
    hf.comp (continuous_const.prodMk ((continuous_const.mul continuous_fst).prodMk
      ((continuous_const.mul (continuous_fst.comp continuous_snd)).prodMk (continuous_const.mul (continuous_snd.comp continuous_snd)))))
  have h3b : Continuous fun p : G × G × G => f (e₁, p.1, p.2.1, p.2.2) := hf.comp (continuous_const.prodMk continuous_id)
  rw [integral_prod _ (hi3 _ h3a), integral_prod _ (hi3 _ h3b)]
  rw [integral_mul_left_eq_self (fun e₂ => ∫ q : G × G, f (e₁, e₂, g₃ * q.1, g₄ * q.2) ∂(μ.prod μ)) g₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun e₂ => ?_); dsimp only
  have h2a : Continuous fun q : G × G => f (e₁, e₂, g₃ * q.1, g₄ * q.2) :=
    hf.comp (continuous_const.prodMk (continuous_const.prodMk ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd))))
  have h2b : Continuous fun q : G × G => f (e₁, e₂, q.1, q.2) := hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  rw [integral_prod _ (hi2 _ h2a), integral_prod _ (hi2 _ h2b)]
  rw [integral_mul_left_eq_self (fun e₃ => ∫ e₄ : G, f (e₁, e₂, e₃, g₄ * e₄) ∂μ) g₃]
  exact integral_congr_ae (Filter.Eventually.of_forall fun e₃ => integral_mul_left_eq_self (fun e₄ => f (e₁, e₂, e₃, e₄)) g₄)

private lemma conj_oneParam {G : Type*} [Group G] {γ : ℝ → G} (hγ0 : γ 0 = 1) (hγadd : ∀ s t, γ (s + t) = γ s * γ t)
    {K : G → ℂ} (hc : ∀ V W, K (V * W * V⁻¹) = K W) (h : G) (s t : ℝ) :
    K (γ s * h * γ t) = K (h * γ (s + t)) := by
  have hneg (r : ℝ) : γ (-r) = (γ r)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hγadd, neg_add_cancel, hγ0])
  have h1 := hc (γ s) (h * γ (s + t))
  have h2 : γ s * (h * γ (s + t)) * (γ s)⁻¹ = γ s * h * γ t := by
    rw [mul_assoc, mul_assoc, ← hneg s, ← hγadd, show s + t + -s = t by ring, ← mul_assoc]
  rwa [h2] at h1

private lemma conj_oneParam_deriv {G : Type*} [Group G] {γ : ℝ → G} (hγ0 : γ 0 = 1) (hγadd : ∀ s t, γ (s + t) = γ s * γ t)
    {K K' : G → ℂ} (hc : ∀ V W, K (V * W * V⁻¹) = K W)
    (hd : ∀ W s, HasDerivAt (fun t => K (W * γ t)) (K' (W * γ s)) s) (h : G) (s t : ℝ) :
    K' (γ s * h * γ t) = K' (h * γ (s + t)) := by
  have hfun : (fun r => K ((γ s * h * γ t) * γ r)) = fun r => K (h * γ (s + t + r)) := funext fun r => by
    rw [mul_assoc (γ s * h), ← hγadd, conj_oneParam hγ0 hγadd hc, show s + (t + r) = s + t + r by ring]
  have d1 : HasDerivAt (fun r => K ((γ s * h * γ t) * γ r)) (K' (γ s * h * γ t)) 0 := by
    simpa [hγ0, mul_one] using hd (γ s * h * γ t) 0
  have d2 : HasDerivAt (fun r => K (h * γ (s + t + r))) (K' (h * γ (s + t))) 0 :=
    (((show HasDerivAt (fun x => K (h * γ x)) (K' (h * γ (s + t))) ((fun r : ℝ => s + t + r) 0) by
      dsimp only; rw [add_zero]; exact hd h (s + t)).scomp (h := fun r : ℝ => s + t + r) (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (s + t)).add (hasDerivAt_id (0 : ℝ)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)
  rw [hfun] at d1; exact d1.unique d2

/-- Gauge-flow integral identity `∫ T₂ * Wtr dμ⁴ = 0` for a single generator `γ(s) = exp(i s T)`. -/
lemma crossing_flow2_zero {N : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (emb : G →* Matrix.unitaryGroup (Fin N) ℂ) (hemb : Continuous emb)
    (γ : ℝ → G) (hγ0 : γ 0 = 1) (hγadd : ∀ s t, γ (s + t) = γ s * γ t) (hγcont : Continuous γ)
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
    let Wtr (e : EdgeConfig G) : ℂ := ((emb (e.2.2.1 * P₁ * e.2.1⁻¹)).1 * (emb (e.2.2.2 * P₂ * e.1⁻¹)).1).trace
    ∫ e, ((K₁'' (h₁ e) * K₃ (h₃ e) + 2 * K₁' (h₁ e) * K₃' (h₃ e) + K₁ (h₁ e) * K₃'' (h₃ e)) * (K₂ (h₂ e) * K₄ (h₄ e)) -
      (K₁ (h₁ e) * K₃ (h₃ e)) * (K₂'' (h₂ e) * K₄ (h₄ e) + 2 * K₂' (h₂ e) * K₄' (h₄ e) + K₂ (h₂ e) * K₄'' (h₄ e))) * Wtr e ∂μ4 = 0 := by
  let μ4 := μ.prod (μ.prod (μ.prod μ))
  let h₁ (e : EdgeConfig G) := e.1 * R₁ * e.2.1⁻¹
  let h₂ (e : EdgeConfig G) := e.2.1 * R₂ * e.2.2.1⁻¹
  let h₃ (e : EdgeConfig G) := e.2.2.1 * R₃ * e.2.2.2⁻¹
  let h₄ (e : EdgeConfig G) := e.2.2.2 * R₄ * e.1⁻¹
  let Wtr (e : EdgeConfig G) : ℂ := ((emb (e.2.2.1 * P₁ * e.2.1⁻¹)).1 * (emb (e.2.2.2 * P₂ * e.1⁻¹)).1).trace
  have hγneg (s : ℝ) : γ (-s) = (γ s)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hγadd, neg_add_cancel, hγ0])
  have hc_h₁ : Continuous h₁ := (continuous_fst.mul continuous_const).mul (continuous_fst.comp continuous_snd).inv
  have hc_h₂ : Continuous h₂ := ((continuous_fst.comp continuous_snd).mul continuous_const).mul (continuous_fst.comp (continuous_snd.comp continuous_snd)).inv
  have hc_h₃ : Continuous h₃ := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul (continuous_snd.comp (continuous_snd.comp continuous_snd)).inv
  have hc_h₄ : Continuous h₄ := ((continuous_snd.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul continuous_fst.inv
  have hc_L₁ : Continuous fun e : EdgeConfig G => (emb (e.2.2.1 * P₁ * e.2.1⁻¹)).1 :=
    continuous_subtype_val.comp (hemb.comp (((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul (continuous_fst.comp continuous_snd).inv))
  have hc_L₂ : Continuous fun e : EdgeConfig G => (emb (e.2.2.2 * P₂ * e.1⁻¹)).1 :=
    continuous_subtype_val.comp (hemb.comp (((continuous_snd.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul continuous_fst.inv))
  have hc_Wtr : Continuous Wtr := continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp (hc_L₁.mul hc_L₂))
  have hc_sh {F : G → ℂ} (hF : Continuous F) {h : EdgeConfig G → G} (hh : Continuous h) {a : ℝ → ℝ} (ha : Continuous a) :
      Continuous fun p : ℝ × EdgeConfig G => F (h p.2 * γ (a p.1)) :=
    hF.comp ((hh.comp continuous_snd).mul (hγcont.comp (ha.comp continuous_fst)))
  let G2 (s : ℝ) (e : EdgeConfig G) : ℂ :=
    ((K₁' (h₁ e * γ s) * K₃ (h₃ e * γ s) + K₁ (h₁ e * γ s) * K₃' (h₃ e * γ s)) * (K₂ (h₂ e * γ (-s)) * K₄ (h₄ e * γ (-s))) -
     (K₁ (h₁ e * γ s) * K₃ (h₃ e * γ s)) * (-K₂' (h₂ e * γ (-s)) * K₄ (h₄ e * γ (-s)) - K₂ (h₂ e * γ (-s)) * K₄' (h₄ e * γ (-s)))) * Wtr e
  let G2' (s : ℝ) (e : EdgeConfig G) : ℂ :=
    ((K₁'' (h₁ e * γ s) * K₃ (h₃ e * γ s) + 2 * K₁' (h₁ e * γ s) * K₃' (h₃ e * γ s) + K₁ (h₁ e * γ s) * K₃'' (h₃ e * γ s)) * (K₂ (h₂ e * γ (-s)) * K₄ (h₄ e * γ (-s))) -
     (K₁ (h₁ e * γ s) * K₃ (h₃ e * γ s)) * (K₂'' (h₂ e * γ (-s)) * K₄ (h₄ e * γ (-s)) + 2 * K₂' (h₂ e * γ (-s)) * K₄' (h₄ e * γ (-s)) + K₂ (h₂ e * γ (-s)) * K₄'' (h₄ e * γ (-s)))) * Wtr e
  have hcG2 (s : ℝ) : Continuous (G2 s) :=
    (((((hK1'.comp (hc_h₁.mul continuous_const)).mul (hK3.comp (hc_h₃.mul continuous_const))).add
      ((hK1.comp (hc_h₁.mul continuous_const)).mul (hK3'.comp (hc_h₃.mul continuous_const)))).mul
      ((hK2.comp (hc_h₂.mul continuous_const)).mul (hK4.comp (hc_h₄.mul continuous_const)))).sub
      (((hK1.comp (hc_h₁.mul continuous_const)).mul (hK3.comp (hc_h₃.mul continuous_const))).mul
      (((hK2'.comp (hc_h₂.mul continuous_const)).neg.mul (hK4.comp (hc_h₄.mul continuous_const))).sub
      ((hK2.comp (hc_h₂.mul continuous_const)).mul (hK4'.comp (hc_h₄.mul continuous_const)))))).mul hc_Wtr
  have hconst (s : ℝ) : ∫ e, G2 s e ∂μ4 = ∫ e, G2 0 e ∂μ4 := by
    rw [← integral_quad_mul_left μ (γ s) 1 (γ s) 1 (hcG2 0)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
    have he1 : h₁ (γ s * e.1, 1 * e.2.1, γ s * e.2.2.1, 1 * e.2.2.2) = γ s * h₁ e * γ 0 := by simp [h₁, hγ0, mul_assoc]
    have he2 : h₂ (γ s * e.1, 1 * e.2.1, γ s * e.2.2.1, 1 * e.2.2.2) = γ 0 * h₂ e * γ (-s) := by simp [h₂, hγ0, hγneg, mul_assoc]
    have he3 : h₃ (γ s * e.1, 1 * e.2.1, γ s * e.2.2.1, 1 * e.2.2.2) = γ s * h₃ e * γ 0 := by simp [h₃, hγ0, mul_assoc]
    have he4 : h₄ (γ s * e.1, 1 * e.2.1, γ s * e.2.2.1, 1 * e.2.2.2) = γ 0 * h₄ e * γ (-s) := by simp [h₄, hγ0, hγneg, mul_assoc]
    have hW : Wtr (γ s * e.1, 1 * e.2.1, γ s * e.2.2.1, 1 * e.2.2.2) = Wtr e := by
      have hmul : (emb (γ s * e.2.2.1 * P₁ * (1 * e.2.1)⁻¹)).1 * (emb (1 * e.2.2.2 * P₂ * (γ s * e.1)⁻¹)).1 =
          (emb (γ s)).1 * ((emb (e.2.2.1 * P₁ * e.2.1⁻¹)).1 * (emb (e.2.2.2 * P₂ * e.1⁻¹)).1) * (emb (γ s))⁻¹.1 := by
        simp only [one_mul, mul_inv_rev, map_mul, map_inv, Submonoid.coe_mul, Matrix.mul_assoc]
      change ((emb (γ s * e.2.2.1 * P₁ * (1 * e.2.1)⁻¹)).1 * (emb (1 * e.2.2.2 * P₂ * (γ s * e.1)⁻¹)).1).trace = _
      rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        show (emb (γ s))⁻¹.1 * (emb (γ s)).1 = 1 from congrArg Subtype.val (inv_mul_cancel (emb (γ s))), Matrix.one_mul]
    have h1a : h₁ (γ s * e.1, 1 * e.2.1, γ s * e.2.2.1, 1 * e.2.2.2) * γ 0 = γ s * h₁ e * γ 0 := by rw [he1, hγ0, mul_one]
    have h2a : h₂ (γ s * e.1, 1 * e.2.1, γ s * e.2.2.1, 1 * e.2.2.2) * γ (-0) = γ 0 * h₂ e * γ (-s) := by rw [he2, neg_zero, hγ0, mul_one]
    have h3a : h₃ (γ s * e.1, 1 * e.2.1, γ s * e.2.2.1, 1 * e.2.2.2) * γ 0 = γ s * h₃ e * γ 0 := by rw [he3, hγ0, mul_one]
    have h4a : h₄ (γ s * e.1, 1 * e.2.1, γ s * e.2.2.1, 1 * e.2.2.2) * γ (-0) = γ 0 * h₄ e * γ (-s) := by rw [he4, neg_zero, hγ0, mul_one]
    dsimp only [G2]
    rw [h1a, h2a, h3a, h4a, hW,
      conj_oneParam hγ0 hγadd hc1, conj_oneParam hγ0 hγadd hc2, conj_oneParam hγ0 hγadd hc3, conj_oneParam hγ0 hγadd hc4,
      conj_oneParam_deriv hγ0 hγadd hc1 hd1, conj_oneParam_deriv hγ0 hγadd hc2 hd2,
      conj_oneParam_deriv hγ0 hγadd hc3 hd3, conj_oneParam_deriv hγ0 hγadd hc4 hd4, add_zero, zero_add]
  have hG2_d (e : EdgeConfig G) (s : ℝ) : HasDerivAt (fun r => G2 r e) (G2' s e) s := by
    have hq := (crossing_1d_deriv_sum
      (fun r => (hd1 (h₁ e * γ s) r).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl))
      (fun r => (hd2 (h₂ e * γ (-s)) r).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl))
      (fun r => (hd3 (h₃ e * γ s) r).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl))
      (fun r => (hd4 (h₄ e * γ (-s)) r).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl))
      (by simpa [hγ0, mul_one] using hd1' (h₁ e * γ s) 0) (by simpa [hγ0, mul_one] using hd2' (h₂ e * γ (-s)) 0)
      (by simpa [hγ0, mul_one] using hd3' (h₃ e * γ s) 0) (by simpa [hγ0, mul_one] using hd4' (h₄ e * γ (-s)) 0)).2.2.1
    have hsh := ((show HasDerivAt _ _ ((fun r : ℝ => r - s) s) by dsimp only; rw [sub_self]; exact hq).scomp
      (h := fun r : ℝ => r - s) s ((hasDerivAt_id s).sub_const s)).mul_const (Wtr e)
    refine (hsh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)).congr_deriv (by simp [G2', hγ0, mul_one])
    simp only [Function.comp_def, G2, mul_assoc, ← hγadd, add_sub_cancel, show -s + -(r - s) = -r by ring]
  have hres := hasDerivAt_integral_compact_param μ4 (F := G2) (F' := G2') hcG2 (by
    have c1 := hc_sh hK1 hc_h₁ continuous_id; have c1' := hc_sh hK1' hc_h₁ continuous_id; have c1'' := hc_sh hK1'' hc_h₁ continuous_id
    have c2 := hc_sh hK2 hc_h₂ continuous_neg; have c2' := hc_sh hK2' hc_h₂ continuous_neg; have c2'' := hc_sh hK2'' hc_h₂ continuous_neg
    have c3 := hc_sh hK3 hc_h₃ continuous_id; have c3' := hc_sh hK3' hc_h₃ continuous_id; have c3'' := hc_sh hK3'' hc_h₃ continuous_id
    have c4 := hc_sh hK4 hc_h₄ continuous_neg; have c4' := hc_sh hK4' hc_h₄ continuous_neg; have c4'' := hc_sh hK4'' hc_h₄ continuous_neg
    exact ((((c1''.mul c3).add ((continuous_const.mul c1').mul c3')).add (c1.mul c3'')).mul (c2.mul c4)).sub
      ((c1.mul c3).mul (((c2''.mul c4).add ((continuous_const.mul c2').mul c4')).add (c2.mul c4''))) |>.mul (hc_Wtr.comp continuous_snd))
    hG2_d 0
  have hc0 : HasDerivAt (fun s => ∫ e, G2 s e ∂μ4) 0 0 := by
    rw [show (fun s => ∫ e, G2 s e ∂μ4) = fun _ => ∫ e, G2 0 e ∂μ4 from funext hconst]; exact hasDerivAt_const (0 : ℝ) _
  simpa only [G2', hγ0, neg_zero, mul_one] using hres.unique hc0

/-- First-order `v`-derivative identity of the crossing-shear flow at fixed `u`. -/
lemma crossing_flow1_v_deriv {N : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (emb : G →* Matrix.unitaryGroup (Fin N) ℂ) (hemb : Continuous emb)
    (γ : ℝ → G) (hγ0 : γ 0 = 1) (hγadd : ∀ s t, γ (s + t) = γ s * γ t) (hγcont : Continuous γ)
    (T : Matrix (Fin N) (Fin N) ℂ) (hγd0 : ∀ r c, HasDerivAt (fun s => (emb (γ s)).1 r c) ((Complex.I • T) r c) 0)
    (K₁ K₂ K₃ K₄ K₁' K₂' K₃' K₄' K₁'' K₂'' K₃'' K₄'' : G → ℂ)
    (hK1 : Continuous K₁) (hK2 : Continuous K₂) (hK3 : Continuous K₃) (hK4 : Continuous K₄)
    (hK1' : Continuous K₁') (hK2' : Continuous K₂') (hK3' : Continuous K₃') (hK4' : Continuous K₄')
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
    (R₁ R₂ R₃ R₄ P₁ P₂ : G) (u : ℝ) :
    let μ4 := μ.prod (μ.prod (μ.prod μ))
    let h₁ (e : EdgeConfig G) := e.1 * R₁ * e.2.1⁻¹
    let h₂ (e : EdgeConfig G) := e.2.1 * R₂ * e.2.2.1⁻¹
    let h₃ (e : EdgeConfig G) := e.2.2.1 * R₃ * e.2.2.2⁻¹
    let h₄ (e : EdgeConfig G) := e.2.2.2 * R₄ * e.1⁻¹
    let L₁ (e : EdgeConfig G) := e.2.2.1 * P₁ * e.2.1⁻¹
    let L₂ (e : EdgeConfig G) := e.2.2.2 * P₂ * e.1⁻¹
    let A₁ (x : ℝ) (e : EdgeConfig G) := K₁ (h₁ e * γ (-x)) * K₃ (h₃ e * γ x)
    let A₁' (x : ℝ) (e : EdgeConfig G) := -K₁' (h₁ e * γ (-x)) * K₃ (h₃ e * γ x) + K₁ (h₁ e * γ (-x)) * K₃' (h₃ e * γ x)
    let A₂ (y : ℝ) (e : EdgeConfig G) := K₂ (h₂ e * γ (-y)) * K₄ (h₄ e * γ y)
    let A₂' (y : ℝ) (e : EdgeConfig G) := -K₂' (h₂ e * γ (-y)) * K₄ (h₄ e * γ y) + K₂ (h₂ e * γ (-y)) * K₄' (h₄ e * γ y)
    ∫ e, (A₁' u e * A₂ u e - A₁ u e * A₂' u e) * ((emb (L₁ e)).1 * (emb (L₂ e)).1).trace ∂μ4 =
      ∫ e, (K₁ (h₁ e) * K₂ (h₂ e) * K₃ (h₃ e) * K₄ (h₄ e)) *
        ((emb (γ (-2 * u))).1 * (emb (L₁ e)).1 * ((2 : ℂ) • (Complex.I • T)) * (emb (L₂ e)).1).trace ∂μ4 := by
  let μ4 := μ.prod (μ.prod (μ.prod μ))
  let h₁ (e : EdgeConfig G) := e.1 * R₁ * e.2.1⁻¹
  let h₂ (e : EdgeConfig G) := e.2.1 * R₂ * e.2.2.1⁻¹
  let h₃ (e : EdgeConfig G) := e.2.2.1 * R₃ * e.2.2.2⁻¹
  let h₄ (e : EdgeConfig G) := e.2.2.2 * R₄ * e.1⁻¹
  let L₁ (e : EdgeConfig G) := e.2.2.1 * P₁ * e.2.1⁻¹
  let L₂ (e : EdgeConfig G) := e.2.2.2 * P₂ * e.1⁻¹
  let Wtr (e : EdgeConfig G) : ℂ := ((emb (L₁ e)).1 * (emb (L₂ e)).1).trace
  let K0 (e : EdgeConfig G) : ℂ := K₁ (h₁ e) * K₂ (h₂ e) * K₃ (h₃ e) * K₄ (h₄ e)
  have hγneg (s : ℝ) : γ (-s) = (γ s)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hγadd, neg_add_cancel, hγ0])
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
  have hshear (v : ℝ) : ∫ e, (A₁ (u + v) e * A₂ (u - v) e) * Wtr e ∂μ4 =
      ∫ e, K0 e * ((emb (γ (-2 * u))).1 * (emb (L₁ e)).1 * (emb (γ (2 * v))).1 * (emb (L₂ e)).1).trace ∂μ4 := by
    have hc_in : Continuous fun e : EdgeConfig G => (A₁ (u + v) e * A₂ (u - v) e) * Wtr e :=
      (((hK1.comp (hc_h₁.mul continuous_const)).mul (hK3.comp (hc_h₃.mul continuous_const))).mul
        ((hK2.comp (hc_h₂.mul continuous_const)).mul (hK4.comp (hc_h₄.mul continuous_const)))).mul hc_Wtr
    rw [← integral_quad_mul_left μ (γ u) (γ (-v)) (γ (-u)) (γ v) hc_in]
    refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_); dsimp only
    have hK_eq : A₁ (u + v) (γ u * e.1, γ (-v) * e.2.1, γ (-u) * e.2.2.1, γ v * e.2.2.2) *
        A₂ (u - v) (γ u * e.1, γ (-v) * e.2.1, γ (-u) * e.2.2.1, γ v * e.2.2.2) = K0 e := by
      have s1 : K₁ (h₁ (γ u * e.1, γ (-v) * e.2.1, γ (-u) * e.2.2.1, γ v * e.2.2.2) * γ (-(u + v))) = K₁ (h₁ e) := by
        have hm : h₁ (γ u * e.1, γ (-v) * e.2.1, γ (-u) * e.2.2.1, γ v * e.2.2.2) * γ (-(u + v)) = γ u * h₁ e * γ (-u) := by
          simp only [h₁, mul_inv_rev, ← hγneg, neg_neg, mul_assoc, ← hγadd, show v + -(u + v) = -u by ring]
        rw [hm, conj_oneParam hγ0 hγadd hc1, add_neg_cancel, hγ0, mul_one]
      have s2 : K₂ (h₂ (γ u * e.1, γ (-v) * e.2.1, γ (-u) * e.2.2.1, γ v * e.2.2.2) * γ (-(u - v))) = K₂ (h₂ e) := by
        have hm : h₂ (γ u * e.1, γ (-v) * e.2.1, γ (-u) * e.2.2.1, γ v * e.2.2.2) * γ (-(u - v)) = γ (-v) * h₂ e * γ v := by
          simp only [h₂, mul_inv_rev, ← hγneg, neg_neg, mul_assoc, ← hγadd, show u + -(u - v) = v by ring]
        rw [hm, conj_oneParam hγ0 hγadd hc2, neg_add_cancel, hγ0, mul_one]
      have s3 : K₃ (h₃ (γ u * e.1, γ (-v) * e.2.1, γ (-u) * e.2.2.1, γ v * e.2.2.2) * γ (u + v)) = K₃ (h₃ e) := by
        have hm : h₃ (γ u * e.1, γ (-v) * e.2.1, γ (-u) * e.2.2.1, γ v * e.2.2.2) * γ (u + v) = γ (-u) * h₃ e * γ u := by
          simp only [h₃, mul_inv_rev, ← hγneg, mul_assoc, ← hγadd, show -v + (u + v) = u by ring]
        rw [hm, conj_oneParam hγ0 hγadd hc3, neg_add_cancel, hγ0, mul_one]
      have s4 : K₄ (h₄ (γ u * e.1, γ (-v) * e.2.1, γ (-u) * e.2.2.1, γ v * e.2.2.2) * γ (u - v)) = K₄ (h₄ e) := by
        have hm : h₄ (γ u * e.1, γ (-v) * e.2.1, γ (-u) * e.2.2.1, γ v * e.2.2.2) * γ (u - v) = γ v * h₄ e * γ (-v) := by
          simp only [h₄, mul_inv_rev, ← hγneg, mul_assoc, ← hγadd, show -u + (u - v) = -v by ring]
        rw [hm, conj_oneParam hγ0 hγadd hc4, add_neg_cancel, hγ0, mul_one]
      simp only [A₁, A₂, K0, s1, s2, s3, s4]; ring
    have hW_eq : Wtr (γ u * e.1, γ (-v) * e.2.1, γ (-u) * e.2.2.1, γ v * e.2.2.2) =
        ((emb (γ (-2 * u))).1 * (emb (L₁ e)).1 * (emb (γ (2 * v))).1 * (emb (L₂ e)).1).trace := by
      have hm1 : γ (-u) * e.2.2.1 * P₁ * (γ (-v) * e.2.1)⁻¹ = γ (-u) * L₁ e * γ v := by
        simp only [L₁, mul_inv_rev, ← hγneg, neg_neg, mul_assoc]
      have hm2 : γ v * e.2.2.2 * P₂ * (γ u * e.1)⁻¹ = γ v * L₂ e * γ (-u) := by
        simp only [L₂, mul_inv_rev, ← hγneg, mul_assoc]
      have h2u : (emb (γ (-u))).1 * (emb (γ (-u))).1 = (emb (γ (-2 * u))).1 := by
        rw [← Submonoid.coe_mul, ← map_mul, ← hγadd, show -u + -u = -2 * u by ring]
      have h2v : (emb (γ v)).1 * (emb (γ v)).1 = (emb (γ (2 * v))).1 := by
        rw [← Submonoid.coe_mul, ← map_mul, ← hγadd, show v + v = 2 * v by ring]
      have hL1m : (emb (γ (-u) * L₁ e * γ v)).1 = (emb (γ (-u))).1 * (emb (L₁ e)).1 * (emb (γ v)).1 := by
        simp only [map_mul, Submonoid.coe_mul]
      have hL2m : (emb (γ v * L₂ e * γ (-u))).1 = (emb (γ v)).1 * (emb (L₂ e)).1 * (emb (γ (-u))).1 := by
        simp only [map_mul, Submonoid.coe_mul]
      change ((emb (γ (-u) * e.2.2.1 * P₁ * (γ (-v) * e.2.1)⁻¹)).1 * (emb (γ v * e.2.2.2 * P₂ * (γ u * e.1)⁻¹)).1).trace = _
      rw [hm1, hm2, hL1m, hL2m, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ (emb (γ (-u))).1]
      simp only [← Matrix.mul_assoc, h2u]; simp only [Matrix.mul_assoc, h2v]
    rw [hK_eq, hW_eq]
  have hdv_L : HasDerivAt (fun v => ∫ e, (A₁ (u + v) e * A₂ (u - v) e) * Wtr e ∂μ4)
      (∫ e, (A₁' u e * A₂ u e - A₁ u e * A₂' u e) * Wtr e ∂μ4) 0 := by
    have hres := hasDerivAt_integral_compact_param μ4
      (F := fun v e => (A₁ (u + v) e * A₂ (u - v) e) * Wtr e)
      (F' := fun v e => (A₁' (u + v) e * A₂ (u - v) e - A₁ (u + v) e * A₂' (u - v) e) * Wtr e)
      (fun v => (((hK1.comp (hc_h₁.mul continuous_const)).mul (hK3.comp (hc_h₃.mul continuous_const))).mul
        ((hK2.comp (hc_h₂.mul continuous_const)).mul (hK4.comp (hc_h₄.mul continuous_const)))).mul hc_Wtr)
      (by
        have a1 : Continuous fun v : ℝ => -(u + v) := (continuous_const.add continuous_id).neg
        have a2 : Continuous fun v : ℝ => u + v := continuous_const.add continuous_id
        have a3 : Continuous fun v : ℝ => -(u - v) := (continuous_const.sub continuous_id).neg
        have a4 : Continuous fun v : ℝ => u - v := continuous_const.sub continuous_id
        exact (((((hc_sh hK1' hc_h₁ a1).neg.mul (hc_sh hK3 hc_h₃ a2)).add ((hc_sh hK1 hc_h₁ a1).mul (hc_sh hK3' hc_h₃ a2))).mul
          ((hc_sh hK2 hc_h₂ a3).mul (hc_sh hK4 hc_h₄ a4))).sub
          (((hc_sh hK1 hc_h₁ a1).mul (hc_sh hK3 hc_h₃ a2)).mul
          (((hc_sh hK2' hc_h₂ a3).neg.mul (hc_sh hK4 hc_h₄ a4)).add ((hc_sh hK2 hc_h₂ a3).mul (hc_sh hK4' hc_h₄ a4))))).mul (hc_Wtr.comp continuous_snd))
      (fun e v => ((crossing_1d_deriv_sum (hd1 (h₁ e)) (hd2 (h₂ e)) (hd3 (h₃ e)) (hd4 (h₄ e))
        (by simpa [hγ0, mul_one] using hd1' (h₁ e) 0) (by simpa [hγ0, mul_one] using hd2' (h₂ e) 0)
        (by simpa [hγ0, mul_one] using hd3' (h₃ e) 0) (by simpa [hγ0, mul_one] using hd4' (h₄ e) 0)).1 u v).mul_const (Wtr e)) 0
    simpa only [add_zero, sub_zero] using hres
  have hdv_R : HasDerivAt (fun v => ∫ e, K0 e * ((emb (γ (-2 * u))).1 * (emb (L₁ e)).1 * (emb (γ (2 * v))).1 * (emb (L₂ e)).1).trace ∂μ4)
      (∫ e, K0 e * ((emb (γ (-2 * u))).1 * (emb (L₁ e)).1 * ((2 : ℂ) • (Complex.I • T)) * (emb (L₂ e)).1).trace ∂μ4) 0 := by
    have hmat_d (v : ℝ) (i j : Fin N) := hasDerivAt_oneParam_mat (γ := fun s => emb (γ s)) (fun s t => by rw [← map_mul, ← hγadd]) hγd0 2 v i j
    have hres := hasDerivAt_integral_compact_param μ4
      (F := fun v e => K0 e * ((emb (γ (-2 * u))).1 * (emb (L₁ e)).1 * (emb (γ (2 * v))).1 * (emb (L₂ e)).1).trace)
      (F' := fun v e => K0 e * ((emb (γ (-2 * u))).1 * (emb (L₁ e)).1 * ((emb (γ (2 * v))).1 * (((2 : ℝ) : ℂ) • (Complex.I • T))) * (emb (L₂ e)).1).trace)
      (fun v => hcK0.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp
        (((continuous_const.mul hc_L₁).mul continuous_const).mul hc_L₂))))
      (by
        have hgm : Continuous fun p : ℝ × EdgeConfig G => (emb (γ (2 * p.1))).1 :=
          hvalU.comp (hemb.comp (hγcont.comp (continuous_const.mul continuous_fst)))
        have hM : Continuous fun p : ℝ × EdgeConfig G =>
            (emb (γ (-2 * u))).1 * (emb (L₁ p.2)).1 * ((emb (γ (2 * p.1))).1 * (((2 : ℝ) : ℂ) • (Complex.I • T))) * (emb (L₂ p.2)).1 :=
          (((continuous_const.mul (hc_L₁.comp continuous_snd)).mul (hgm.mul continuous_const)).mul (hc_L₂.comp continuous_snd))
        exact (hcK0.comp continuous_snd).mul (continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hM)))
      (fun e v => (hasDerivAt_trace_mul4 (f := fun r => (emb (γ (2 * r))).1)
        ((emb (γ (-2 * u))).1 * (emb (L₁ e)).1) ((emb (γ (2 * v))).1 * (((2 : ℝ) : ℂ) • (Complex.I • T))) (emb (L₂ e)).1
        (hmat_d v)).const_mul (K0 e)) 0
    simpa only [mul_zero, hγ0, map_one, OneMemClass.coe_one, Matrix.one_mul, Complex.ofReal_ofNat] using hres
  rw [show (fun v => ∫ e, (A₁ (u + v) e * A₂ (u - v) e) * Wtr e ∂μ4) = _ from funext hshear] at hdv_L
  exact hdv_L.unique hdv_R
end
end EverythingIsALie.YangMills2D.GeneralMakeenkoMigdal
