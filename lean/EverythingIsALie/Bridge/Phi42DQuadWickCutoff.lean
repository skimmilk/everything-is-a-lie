/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DQuadWickUV

/-!
# Generalized Mode-by-Mode UV-Cutoff Stein Identity for Wick Powers

Computes the exact coordinate derivatives `∂/∂ω_j wickSmeared m N n f` for `n ∈ {2, 3}` and
establishes the generalized mode-by-mode UV-cutoff Stein identity
`wickAction_four_cutoff_stein_wick_mul_pow` for `F = exp(-lam V_N) * W_N(n, f) * W_N(1, h)^p`
at every coupling `lam ≥ 0`, cutoff `N : ℕ`, mode `j ∈ box2D N`, `n ∈ {2, 3}`, and `p : ℕ`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

private lemma gffCutoff_update_box2D (N : ℕ) {j : ℤ × ℤ} (hj : j ∈ box2D N) (ω : GFFSample) (s : ℝ) (y : ℝ × ℝ) :
    gffCutoff N (Function.update ω j s) y =
      (∑ k ∈ (box2D N).erase j, ω k * fourierBasis2D k y) + s * fourierBasis2D j y := by
  unfold gffCutoff; rw [← Finset.add_sum_erase _ _ hj, Function.update_self, add_comm]
  congr 1; exact Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem integrableOn_unitSquare_cont_mul {q f : ℝ × ℝ → ℝ} (hq : Continuous q)
    (hf_m : Measurable f) {M : ℝ} (_hM : 0 ≤ M) (hf_bd : ∀ y ∈ unitSquare, |f y| ≤ M) :
    IntegrableOn (fun y => q y * f y) unitSquare volume := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hq.continuousOn
  exact (integrableOn_const (C := max C 0 * M) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
    (hq.measurable.mul hf_m).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hC y hy : |_| ≤ C).trans (le_max_left _ _))
        (hf_bd y hy) (abs_nonneg _) (le_max_right _ _))

/-- Coordinate derivative `∂/∂ω_j wickSmeared m N 2 f = 2 * wickSmeared m N 1 (f * e_j)`. -/
theorem hasDerivAt_wickSmeared_two (m : ℝ) (N : ℕ) {j : ℤ × ℤ} (hj : j ∈ box2D N)
    {f : ℝ × ℝ → ℝ} (hf_m : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ y ∈ unitSquare, |f y| ≤ M) (ω : GFFSample) (t : ℝ) :
    HasDerivAt (fun s => wickSmeared m N 2 f (Function.update ω j s))
      (2 * wickSmeared m N 1 (fun y => f y * fourierBasis2D j y) (Function.update ω j t)) t := by
  let A : ℝ × ℝ → ℝ := fun y => ∑ k ∈ (box2D N).erase j, ω k * fourierBasis2D k y
  let e : ℝ × ℝ → ℝ := fourierBasis2D j
  let v : ℝ := gffVar m N
  have hA : Continuous A := continuous_finsetSum _ fun k _ => (continuous_const (y := ω k)).mul (continuous_fourierBasis2D k)
  have he : Continuous e := continuous_fourierBasis2D j
  have hi0 := integrableOn_unitSquare_cont_mul (q := fun y => A y ^ 2 - v) (by fun_prop) hf_m hM hf_bd
  have hi1 := integrableOn_unitSquare_cont_mul (q := fun y => 2 * A y * e y) (by fun_prop) hf_m hM hf_bd
  have hi2 := integrableOn_unitSquare_cont_mul (q := fun y => e y ^ 2) (by fun_prop) hf_m hM hf_bd
  have hpoly : ∀ s : ℝ, wickSmeared m N 2 f (Function.update ω j s) =
      (∫ y in unitSquare, (A y ^ 2 - v) * f y) + s * (∫ y in unitSquare, (2 * A y * e y) * f y) +
      s ^ 2 * (∫ y in unitSquare, (e y ^ 2) * f y) := fun s => by
    unfold wickSmeared
    have hpt : (fun y => wickPoly 2 v (gffCutoff N (Function.update ω j s) y) * f y) =
        fun y => ((A y ^ 2 - v) * f y + s * ((2 * A y * e y) * f y)) + s ^ 2 * ((e y ^ 2) * f y) := funext fun y => by
      rw [wickPoly_two, gffCutoff_update_box2D N hj]; dsimp only [A, e]; ring
    have ha1 := integral_add hi0 (hi1.const_mul s)
    have ha2 := integral_add (hi0.add (hi1.const_mul s)) (hi2.const_mul (s ^ 2))
    simp only [Pi.add_apply, integral_const_mul] at ha1 ha2
    rw [hpt, ha2, ha1]
  have hder : 2 * wickSmeared m N 1 (fun y => f y * e y) (Function.update ω j t) =
      (∫ y in unitSquare, (2 * A y * e y) * f y) + 2 * t * (∫ y in unitSquare, (e y ^ 2) * f y) := by
    unfold wickSmeared; rw [← integral_const_mul]
    have hpt : (fun y => 2 * (wickPoly 1 v (gffCutoff N (Function.update ω j t) y) * (f y * e y))) =
        fun y => (2 * A y * e y) * f y + (2 * t) * ((e y ^ 2) * f y) := funext fun y => by
      rw [wickPoly_one, gffCutoff_update_box2D N hj]; dsimp only [A, e]; ring
    have ha := integral_add hi1 (hi2.const_mul (2 * t))
    simp only [integral_const_mul] at ha
    rw [hpt, ha]
  rw [show (fun s => wickSmeared m N 2 f (Function.update ω j s)) = _ from funext hpoly, hder]
  exact (((hasDerivAt_const t _).add ((hasDerivAt_id t).mul_const _)).add ((hasDerivAt_pow 2 t).mul_const _)).congr_deriv (by
    simp only [Nat.cast_ofNat]; ring)

/-- Coordinate derivative `∂/∂ω_j wickSmeared m N 3 f = 3 * wickSmeared m N 2 (f * e_j)`. -/
theorem hasDerivAt_wickSmeared_three (m : ℝ) (N : ℕ) {j : ℤ × ℤ} (hj : j ∈ box2D N)
    {f : ℝ × ℝ → ℝ} (hf_m : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ y ∈ unitSquare, |f y| ≤ M) (ω : GFFSample) (t : ℝ) :
    HasDerivAt (fun s => wickSmeared m N 3 f (Function.update ω j s))
      (3 * wickSmeared m N 2 (fun y => f y * fourierBasis2D j y) (Function.update ω j t)) t := by
  let A : ℝ × ℝ → ℝ := fun y => ∑ k ∈ (box2D N).erase j, ω k * fourierBasis2D k y
  let e : ℝ × ℝ → ℝ := fourierBasis2D j
  let v : ℝ := gffVar m N
  have hA : Continuous A := continuous_finsetSum _ fun k _ => (continuous_const (y := ω k)).mul (continuous_fourierBasis2D k)
  have he : Continuous e := continuous_fourierBasis2D j
  have hi0 := integrableOn_unitSquare_cont_mul (q := fun y => A y ^ 3 - 3 * v * A y) (by fun_prop) hf_m hM hf_bd
  have hi1 := integrableOn_unitSquare_cont_mul (q := fun y => 3 * (A y ^ 2 - v) * e y) (by fun_prop) hf_m hM hf_bd
  have hi2 := integrableOn_unitSquare_cont_mul (q := fun y => 3 * A y * e y ^ 2) (by fun_prop) hf_m hM hf_bd
  have hi3 := integrableOn_unitSquare_cont_mul (q := fun y => e y ^ 3) (by fun_prop) hf_m hM hf_bd
  have hpoly : ∀ s : ℝ, wickSmeared m N 3 f (Function.update ω j s) =
      (∫ y in unitSquare, (A y ^ 3 - 3 * v * A y) * f y) +
      s * (∫ y in unitSquare, (3 * (A y ^ 2 - v) * e y) * f y) +
      s ^ 2 * (∫ y in unitSquare, (3 * A y * e y ^ 2) * f y) +
      s ^ 3 * (∫ y in unitSquare, (e y ^ 3) * f y) := fun s => by
    unfold wickSmeared
    have hpt : (fun y => wickPoly 3 v (gffCutoff N (Function.update ω j s) y) * f y) =
        fun y => (((A y ^ 3 - 3 * v * A y) * f y + s * ((3 * (A y ^ 2 - v) * e y) * f y)) +
          s ^ 2 * ((3 * A y * e y ^ 2) * f y)) + s ^ 3 * ((e y ^ 3) * f y) := funext fun y => by
      rw [wickPoly_three, gffCutoff_update_box2D N hj]; dsimp only [A, e]; ring
    have ha1 := integral_add hi0 (hi1.const_mul s)
    have ha2 := integral_add (hi0.add (hi1.const_mul s)) (hi2.const_mul (s ^ 2))
    have ha3 := integral_add ((hi0.add (hi1.const_mul s)).add (hi2.const_mul (s ^ 2))) (hi3.const_mul (s ^ 3))
    simp only [Pi.add_apply, integral_const_mul] at ha1 ha2 ha3
    rw [hpt, ha3, ha2, ha1]
  have hder : 3 * wickSmeared m N 2 (fun y => f y * e y) (Function.update ω j t) =
      (∫ y in unitSquare, (3 * (A y ^ 2 - v) * e y) * f y) +
      2 * t * (∫ y in unitSquare, (3 * A y * e y ^ 2) * f y) +
      3 * t ^ 2 * (∫ y in unitSquare, (e y ^ 3) * f y) := by
    unfold wickSmeared; rw [← integral_const_mul]
    have hpt : (fun y => 3 * (wickPoly 2 v (gffCutoff N (Function.update ω j t) y) * (f y * e y))) =
        fun y => ((3 * (A y ^ 2 - v) * e y) * f y + (2 * t) * ((3 * A y * e y ^ 2) * f y)) +
          (3 * t ^ 2) * ((e y ^ 3) * f y) := funext fun y => by
      rw [wickPoly_two, gffCutoff_update_box2D N hj]; dsimp only [A, e]; ring
    have ha1 := integral_add hi1 (hi2.const_mul (2 * t))
    have ha2 := integral_add (hi1.add (hi2.const_mul (2 * t))) (hi3.const_mul (3 * t ^ 2))
    simp only [Pi.add_apply, integral_const_mul] at ha1 ha2
    rw [hpt, ha2, ha1]
  rw [show (fun s => wickSmeared m N 3 f (Function.update ω j s)) = _ from funext hpoly, hder]
  exact ((((hasDerivAt_const t _).add ((hasDerivAt_id t).mul_const _)).add ((hasDerivAt_pow 2 t).mul_const _)).add
    ((hasDerivAt_pow 3 t).mul_const _)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)

private lemma poly_bound_wickSmeared_update (m : ℝ) (N n : ℕ) (j : ℤ × ℤ) {f : ℝ × ℝ → ℝ}
    (hf_m : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ y ∈ unitSquare, |f y| ≤ M) (ω : GFFSample) :
    Continuous (fun s => wickSmeared m N n f (Function.update ω j s)) ∧
    ∃ K ≥ 0, ∃ d : ℕ, ∀ t : ℝ, |wickSmeared m N n f (Function.update ω j t)| ≤ K * (1 + |t|) ^ d := by
  obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared m N n hf_m hM hf_bd
  have hrew : (fun s => wickSmeared m N n f (Function.update ω j s)) =
      fun s => ∑ α ∈ I, c α * ∏ k : box2D N, (Function.update ω j s k.1) ^ (α k) := funext fun s => he _
  refine ⟨?_, ∑ α ∈ I, |c α| * ∏ k : box2D N, (1 + |ω k.1|) ^ (α k),
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity),
      I.sup fun α => ∑ k : box2D N, α k, fun t => ?_⟩
  · rw [hrew]
    refine continuous_finsetSum I fun α _ => continuous_const.mul (continuous_finsetProd _ fun k _ => ?_)
    by_cases hkj : k.1 = j
    · simp only [hkj, Function.update_self]; fun_prop
    · simp only [Function.update_of_ne hkj]; exact continuous_const
  · rw [he (Function.update ω j t), Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα => ?_)
    rw [abs_mul, Finset.abs_prod, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hprod : ∏ k : box2D N, |Function.update ω j t k.1 ^ α k| ≤
        ∏ k : box2D N, ((1 + |ω k.1|) ^ (α k) * (1 + |t|) ^ (α k)) := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => by
      rw [abs_pow]
      have h2 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
      by_cases hkj : k.1 = j
      · simp only [hkj, Function.update_self]
        calc |t| ^ α k ≤ (1 + |t|) ^ α k := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
          _ ≤ (1 + |ω j|) ^ α k * (1 + |t|) ^ α k := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [abs_nonneg (ω j)]))
      · simp only [Function.update_of_ne hkj]
        calc |ω k.1| ^ α k ≤ (1 + |ω k.1|) ^ α k := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
          _ ≤ (1 + |ω k.1|) ^ α k * (1 + |t|) ^ α k := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h2)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
    exact hprod.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [abs_nonneg t])
      (Finset.le_sup (f := fun β => ∑ k : box2D N, β k) hα)) (Finset.prod_nonneg fun _ _ => by positivity))

/-- **Generalized Mode-by-Mode UV-Cutoff Stein Identity:** for `n ∈ {2, 3}`, any `p : ℕ`, `j ∈ box2D N`,
`m > 0`, `lam ≥ 0`, and bounded measurable `f, h` on `unitSquare`:
`gffEig m j * ∫ E_N ω_j W_N(n, f) W_N(1, h)^p + 4 lam ∫ E_N W_N(3, e_j) W_N(n, f) W_N(1, h)^p`
`= n ∫ E_N W_N(n - 1, f e_j) W_N(1, h)^p + p c_j(h) ∫ E_N W_N(n, f) W_N(1, h)^{p - 1}`. -/
theorem wickAction_four_cutoff_stein_wick_mul_pow (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (N : ℕ) {j : ℤ × ℤ} (hj : j ∈ box2D N) {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≤ 3) (p : ℕ)
    {f h : ℝ × ℝ → ℝ} (hf_m : Measurable f) (hh_m : Measurable h)
    {Mf Mh : ℝ} (hMf : 0 ≤ Mf) (hMh : 0 ≤ Mh)
    (hf_bd : ∀ y ∈ unitSquare, |f y| ≤ Mf) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ Mh) :
    gffEig m j * ∫ ω, Real.exp (-lam * wickAction m N 4 ω) * ω j * wickSmeared m N n f ω *
        (wickSmeared m N 1 h ω) ^ p ∂gffMeasure m hm +
      4 * lam * ∫ ω, Real.exp (-lam * wickAction m N 4 ω) * wickSmeared m N 3 (fourierBasis2D j) ω *
        wickSmeared m N n f ω * (wickSmeared m N 1 h ω) ^ p ∂gffMeasure m hm =
    (n : ℝ) * ∫ ω, Real.exp (-lam * wickAction m N 4 ω) *
        wickSmeared m N (n - 1) (fun y => f y * fourierBasis2D j y) ω * (wickSmeared m N 1 h ω) ^ p ∂gffMeasure m hm +
      (p : ℝ) * fourierCoeff2D h j * ∫ ω, Real.exp (-lam * wickAction m N 4 ω) *
        wickSmeared m N n f ω * (wickSmeared m N 1 h ω) ^ (p - 1) ∂gffMeasure m hm := by
  let E : GFFSample → ℝ := fun ω => Real.exp (-lam * wickAction m N 4 ω)
  let Wn : GFFSample → ℝ := wickSmeared m N n f
  let Wnm : GFFSample → ℝ := wickSmeared m N (n - 1) (fun y => f y * fourierBasis2D j y)
  let W1 : GFFSample → ℝ := wickSmeared m N 1 h
  let W3 : GFFSample → ℝ := wickSmeared m N 3 (fourierBasis2D j)
  let F : GFFSample → ℝ := fun ω => E ω * Wn ω * (W1 ω) ^ p
  let F' : GFFSample → ℝ := fun ω =>
    (-4 * lam * W3 ω) * E ω * Wn ω * (W1 ω) ^ p +
    E ω * ((n : ℝ) * Wnm ω) * (W1 ω) ^ p +
    E ω * Wn ω * ((p : ℝ) * (W1 ω) ^ (p - 1) * fourierCoeff2D h j)
  have hfe_m : Measurable (fun y => f y * fourierBasis2D j y) := hf_m.mul (continuous_fourierBasis2D j).measurable
  have hfe_bd : ∀ y ∈ unitSquare, |f y * fourierBasis2D j y| ≤ Mf * Real.sqrt 2 := fun y hy => by
    rw [abs_mul]; exact mul_le_mul (hf_bd y hy) (abs_fourierBasis2D_le j y) (abs_nonneg _) hMf
  have hE_bd : ∀ ω, 0 < E ω ∧ E ω ≤ Real.exp (6 * lam * (gffVar m N) ^ 2) := fun ω =>
    ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by nlinarith [wickAction_four_ge m N ω])⟩
  have hE_m : Measurable E := Real.continuous_exp.measurable.comp
    ((measurable_wickSmeared_box2D m N 4 measurable_const zero_le_one (fun _ _ => by simp)).const_mul (-lam))
  have hWn_m : Measurable Wn := measurable_wickSmeared_box2D m N n hf_m hMf hf_bd
  have hWnm_m : Measurable Wnm := measurable_wickSmeared_box2D m N (n - 1) hfe_m (mul_nonneg hMf (Real.sqrt_nonneg 2)) hfe_bd
  have hW1_m : Measurable W1 := measurable_wickSmeared_box2D m N 1 hh_m hMh hh_bd
  have hW3_m : Measurable W3 := measurable_wickSmeared_box2D m N 3 (continuous_fourierBasis2D j).measurable
    (Real.sqrt_nonneg 2) (fun y _ => abs_fourierBasis2D_le j y)
  have hE_mem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp E q (gffMeasure m hm) := fun q _ =>
    MemLp.of_bound hE_m.aestronglyMeasurable (Real.exp (6 * lam * (gffVar m N) ^ 2))
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_pos (hE_bd ω).1]; exact (hE_bd ω).2)
  have hWn_mem := memLp_wickSmeared m hm N n hf_m hMf hf_bd
  have hWnm_mem := memLp_wickSmeared m hm N (n - 1) hfe_m (mul_nonneg hMf (Real.sqrt_nonneg 2)) hfe_bd
  have hW1_mem : ∀ r : ℕ, ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun ω => (W1 ω) ^ r) q (gffMeasure m hm) := fun r =>
    memLp_pow_of_memLp_all (memLp_wickSmeared m hm N 1 hh_m hMh hh_bd) r
  have hW3_mem := memLp_wickSmeared m hm N 3 (continuous_fourierBasis2D j).measurable
    (Real.sqrt_nonneg 2) (fun y _ => abs_fourierBasis2D_le j y)
  have hi_W3 : Integrable (fun ω => E ω * W3 ω * Wn ω * (W1 ω) ^ p) (gffMeasure m hm) :=
    memLp_one_iff_integrable.mp (memLp_mul_of_all (fun q hq => memLp_mul_of_all
      (fun r hr => memLp_mul_of_all hE_mem hW3_mem r hr) hWn_mem q hq) (hW1_mem p) 1 (by simp))
  have hi_Wnm : Integrable (fun ω => E ω * Wnm ω * (W1 ω) ^ p) (gffMeasure m hm) :=
    memLp_one_iff_integrable.mp (memLp_mul_of_all (fun q hq => memLp_mul_of_all hE_mem hWnm_mem q hq) (hW1_mem p) 1 (by simp))
  have hi_W1pm : Integrable (fun ω => E ω * Wn ω * (W1 ω) ^ (p - 1)) (gffMeasure m hm) :=
    memLp_one_iff_integrable.mp (memLp_mul_of_all (fun q hq => memLp_mul_of_all hE_mem hWn_mem q hq) (hW1_mem (p - 1)) 1 (by simp))
  have hi_jF : Integrable (fun ω => ω j * F ω) (gffMeasure m hm) :=
    memLp_one_iff_integrable.mp (memLp_mul_of_all (memLp_gff_eval m hm j)
      (fun q hq => memLp_mul_of_all (fun r hr => memLp_mul_of_all hE_mem hWn_mem r hr) (hW1_mem p) q hq) 1 (by simp))
  have hi_F' : Integrable F' (gffMeasure m hm) :=
    (((hi_W3.const_mul (-4 * lam)).add (hi_Wnm.const_mul (n : ℝ))).add (hi_W1pm.const_mul ((p : ℝ) * fourierCoeff2D h j))).congr
      (Eventually.of_forall fun ω => by simp only [Pi.add_apply, F']; ring)
  have hdep : ∀ (k : ℕ) (u : ℝ × ℝ → ℝ) {ω₁ ω₂ : GFFSample}, (∀ i ∈ box2D N, ω₁ i = ω₂ i) →
      wickSmeared m N k u ω₁ = wickSmeared m N k u ω₂ := fun k u _ _ he => by
    unfold wickSmeared gffCutoff; congr 1; ext y; congr 2; exact Finset.sum_congr rfl fun i hi => by rw [he i hi]
  have hdWn : ∀ ω t, HasDerivAt (fun s => Wn (Function.update ω j s)) ((n : ℝ) * Wnm (Function.update ω j t)) t := fun ω t => by
    obtain rfl | rfl : n = 2 ∨ n = 3 := by omega
    · simpa only [Nat.cast_ofNat, Wn, Wnm] using hasDerivAt_wickSmeared_two m N hj hf_m hMf hf_bd ω t
    · simpa only [Nat.cast_ofNat, Wn, Wnm] using hasDerivAt_wickSmeared_three m N hj hf_m hMf hf_bd ω t
  have hderiv : ∀ ω t, HasDerivAt (fun s => F (Function.update ω j s)) (F' (Function.update ω j t)) t := fun ω t => by
    have hdE : HasDerivAt (fun s => E (Function.update ω j s))
        ((-4 * lam * W3 (Function.update ω j t)) * E (Function.update ω j t)) t :=
      (((hasDerivAt_wickAction_four m N hj ω t).const_mul (-lam)).exp).congr_deriv (by ring)
    have hdW1p : HasDerivAt (fun s => (W1 (Function.update ω j s)) ^ p)
        ((p : ℝ) * (W1 (Function.update ω j t)) ^ (p - 1) * fourierCoeff2D h j) t :=
      (hasDerivAt_pow p (W1 (Function.update ω j t))).comp t (hasDerivAt_wickSmeared_one m N hj hh_m hMh hh_bd ω t)
    exact ((hdE.mul (hdWn ω t)).mul hdW1p).congr_deriv (by simp only [F', Pi.mul_apply]; ring)
  have hcont' : ∀ ω, Continuous (fun s => F' (Function.update ω j s)) := fun ω => by
    have hEc : Continuous (fun s => E (Function.update ω j s)) := Real.continuous_exp.comp
      ((continuous_const (y := -lam)).mul (poly_bound_wickSmeared_update m N 4 j measurable_const zero_le_one (fun _ _ => by simp) ω).1)
    have hWnc := (poly_bound_wickSmeared_update m N n j hf_m hMf hf_bd ω).1
    have hWnmc := (poly_bound_wickSmeared_update m N (n - 1) j hfe_m (mul_nonneg hMf (Real.sqrt_nonneg 2)) hfe_bd ω).1
    have hW1c := (poly_bound_wickSmeared_update m N 1 j hh_m hMh hh_bd ω).1
    have hW3c := (poly_bound_wickSmeared_update m N 3 j (continuous_fourierBasis2D j).measurable (Real.sqrt_nonneg 2) (fun y _ => abs_fourierBasis2D_le j y) ω).1
    exact (((((continuous_const (y := -4 * lam)).mul hW3c).mul hEc).mul hWnc).mul (hW1c.pow p)).add
      ((hEc.mul (continuous_const.mul hWnmc)).mul (hW1c.pow p)) |>.add
      ((hEc.mul hWnc).mul ((continuous_const.mul (hW1c.pow (p - 1))).mul continuous_const))
  have hpoly : ∀ ω, ∃ C ≥ 0, ∃ d : ℕ, ∀ t,
      |F (Function.update ω j t)| ≤ C * (1 + |t|) ^ d ∧ |F' (Function.update ω j t)| ≤ C * (1 + |t|) ^ d := fun ω => by
    obtain ⟨_, Kn, hKn, dn, hbn⟩ := poly_bound_wickSmeared_update m N n j hf_m hMf hf_bd ω
    obtain ⟨_, Knm, hKnm, dnm, hbnm⟩ := poly_bound_wickSmeared_update m N (n - 1) j hfe_m (mul_nonneg hMf (Real.sqrt_nonneg 2)) hfe_bd ω
    obtain ⟨_, K1, hK1, d1, hb1⟩ := poly_bound_wickSmeared_update m N 1 j hh_m hMh hh_bd ω
    obtain ⟨_, K3, hK3, d3, hb3⟩ := poly_bound_wickSmeared_update m N 3 j (continuous_fourierBasis2D j).measurable (Real.sqrt_nonneg 2) (fun y _ => abs_fourierBasis2D_le j y) ω
    let B : ℝ := Real.exp (6 * lam * (gffVar m N) ^ 2)
    have hB : 0 ≤ B := (Real.exp_pos _).le
    let d : ℕ := max (d3 + dn + p * d1) (max (dnm + p * d1) (dn + (p - 1) * d1))
    let C : ℝ := B * Kn * K1 ^ p + 4 * lam * K3 * B * Kn * K1 ^ p + B * (n : ℝ) * Knm * K1 ^ p + B * Kn * ((p : ℝ) * K1 ^ (p - 1) * |fourierCoeff2D h j|)
    refine ⟨C, by positivity, d, fun t => ?_⟩
    have h1t : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hpw : ∀ a : ℕ, a ≤ d → (1 + |t|) ^ a ≤ (1 + |t|) ^ d := fun a ha => pow_le_pow_right₀ h1t ha
    have hw1 : ∀ r : ℕ, |W1 (Function.update ω j t)| ^ r ≤ K1 ^ r * (1 + |t|) ^ (r * d1) := fun r => by
      have := pow_le_pow_left₀ (abs_nonneg _) (hb1 t) r; rwa [mul_pow, ← pow_mul, mul_comm d1 r] at this
    have hF_t : |F (Function.update ω j t)| ≤ B * Kn * K1 ^ p * (1 + |t|) ^ d := by
      simp only [F]; rw [abs_mul, abs_mul, abs_of_pos (hE_bd _).1, abs_pow]
      calc E (Function.update ω j t) * |Wn (Function.update ω j t)| * |W1 (Function.update ω j t)| ^ p
          ≤ B * (Kn * (1 + |t|) ^ dn) * (K1 ^ p * (1 + |t|) ^ (p * d1)) :=
            mul_le_mul (mul_le_mul (hE_bd _).2 (hbn t) (abs_nonneg _) hB) (hw1 p) (by positivity) (by positivity)
        _ = B * Kn * K1 ^ p * (1 + |t|) ^ (dn + p * d1) := by rw [pow_add]; ring
        _ ≤ B * Kn * K1 ^ p * (1 + |t|) ^ d := mul_le_mul_of_nonneg_left (hpw _ (le_trans (by omega : dn + p * d1 ≤ d3 + dn + p * d1) (le_max_left _ _))) (by positivity)
    have hF'_t : |F' (Function.update ω j t)| ≤
        (4 * lam * K3 * B * Kn * K1 ^ p + B * (n : ℝ) * Knm * K1 ^ p + B * Kn * ((p : ℝ) * K1 ^ (p - 1) * |fourierCoeff2D h j|)) * (1 + |t|) ^ d := by
      have ht1 : |(-4 * lam * W3 (Function.update ω j t)) * E (Function.update ω j t) * Wn (Function.update ω j t) * (W1 (Function.update ω j t)) ^ p| ≤
          4 * lam * K3 * B * Kn * K1 ^ p * (1 + |t|) ^ d := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
          abs_of_nonneg hlam, abs_of_pos (hE_bd _).1, abs_pow]
        calc 4 * lam * |W3 (Function.update ω j t)| * E (Function.update ω j t) * |Wn (Function.update ω j t)| * |W1 (Function.update ω j t)| ^ p
            ≤ 4 * lam * (K3 * (1 + |t|) ^ d3) * B * (Kn * (1 + |t|) ^ dn) * (K1 ^ p * (1 + |t|) ^ (p * d1)) :=
              mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hb3 t) (by positivity)) (hE_bd _).2 (hE_bd _).1.le (by positivity))
                (hbn t) (abs_nonneg _) (by positivity)) (hw1 p) (by positivity) (by positivity)
          _ = 4 * lam * K3 * B * Kn * K1 ^ p * (1 + |t|) ^ (d3 + dn + p * d1) := by rw [pow_add, pow_add]; ring
          _ ≤ 4 * lam * K3 * B * Kn * K1 ^ p * (1 + |t|) ^ d := mul_le_mul_of_nonneg_left (hpw _ (le_max_left _ _)) (by positivity)
      have ht2 : |E (Function.update ω j t) * ((n : ℝ) * Wnm (Function.update ω j t)) * (W1 (Function.update ω j t)) ^ p| ≤
          B * (n : ℝ) * Knm * K1 ^ p * (1 + |t|) ^ d := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hE_bd _).1, abs_of_nonneg (Nat.cast_nonneg n), abs_pow]
        calc E (Function.update ω j t) * ((n : ℝ) * |Wnm (Function.update ω j t)|) * |W1 (Function.update ω j t)| ^ p
            ≤ B * ((n : ℝ) * (Knm * (1 + |t|) ^ dnm)) * (K1 ^ p * (1 + |t|) ^ (p * d1)) :=
              mul_le_mul (mul_le_mul (hE_bd _).2 (mul_le_mul_of_nonneg_left (hbnm t) (Nat.cast_nonneg n)) (by positivity) hB)
                (hw1 p) (by positivity) (by positivity)
          _ = B * (n : ℝ) * Knm * K1 ^ p * (1 + |t|) ^ (dnm + p * d1) := by rw [pow_add]; ring
          _ ≤ B * (n : ℝ) * Knm * K1 ^ p * (1 + |t|) ^ d := mul_le_mul_of_nonneg_left (hpw _ (le_trans (le_max_left _ _) (le_max_right _ _))) (by positivity)
      have ht3 : |E (Function.update ω j t) * Wn (Function.update ω j t) * ((p : ℝ) * (W1 (Function.update ω j t)) ^ (p - 1) * fourierCoeff2D h j)| ≤
          B * Kn * ((p : ℝ) * K1 ^ (p - 1) * |fourierCoeff2D h j|) * (1 + |t|) ^ d := by
        simp only [abs_mul, abs_pow, abs_of_pos (hE_bd _).1, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
        calc E (Function.update ω j t) * |Wn (Function.update ω j t)| * ((p : ℝ) * |W1 (Function.update ω j t)| ^ (p - 1) * |fourierCoeff2D h j|)
            ≤ B * (Kn * (1 + |t|) ^ dn) * ((p : ℝ) * (K1 ^ (p - 1) * (1 + |t|) ^ ((p - 1) * d1)) * |fourierCoeff2D h j|) :=
              mul_le_mul (mul_le_mul (hE_bd _).2 (hbn t) (abs_nonneg _) hB)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw1 (p - 1)) (Nat.cast_nonneg p)) (abs_nonneg _)) (by positivity) (by positivity)
          _ = B * Kn * ((p : ℝ) * K1 ^ (p - 1) * |fourierCoeff2D h j|) * (1 + |t|) ^ (dn + (p - 1) * d1) := by rw [pow_add]; ring
          _ ≤ B * Kn * ((p : ℝ) * K1 ^ (p - 1) * |fourierCoeff2D h j|) * (1 + |t|) ^ d :=
              mul_le_mul_of_nonneg_left (hpw _ (le_trans (le_max_right _ _) (le_max_right _ _))) (by positivity)
      simp only [F']
      have ha1 := abs_add_le
        ((-4 * lam * W3 (Function.update ω j t)) * E (Function.update ω j t) * Wn (Function.update ω j t) * (W1 (Function.update ω j t)) ^ p +
          E (Function.update ω j t) * ((n : ℝ) * Wnm (Function.update ω j t)) * (W1 (Function.update ω j t)) ^ p)
        (E (Function.update ω j t) * Wn (Function.update ω j t) * ((p : ℝ) * (W1 (Function.update ω j t)) ^ (p - 1) * fourierCoeff2D h j))
      have ha2 := abs_add_le
        ((-4 * lam * W3 (Function.update ω j t)) * E (Function.update ω j t) * Wn (Function.update ω j t) * (W1 (Function.update ω j t)) ^ p)
        (E (Function.update ω j t) * ((n : ℝ) * Wnm (Function.update ω j t)) * (W1 (Function.update ω j t)) ^ p)
      linarith
    exact ⟨hF_t.trans (mul_le_mul_of_nonneg_right (by simp only [C]; linarith [show 0 ≤ 4 * lam * K3 * B * Kn * K1 ^ p + B * (n : ℝ) * Knm * K1 ^ p + B * Kn * ((p : ℝ) * K1 ^ (p - 1) * |fourierCoeff2D h j|) by positivity]) (by positivity)),
      hF'_t.trans (mul_le_mul_of_nonneg_right (by simp only [C]; linarith [show 0 ≤ B * Kn * K1 ^ p by positivity]) (by positivity))⟩
  have hstein := gffMeasure_stein_ibp_box2D m hm N hj (F := F) (F' := F')
    ((hE_m.mul hWn_m).mul (hW1_m.pow_const p))
    (((((hW3_m.const_mul (-4 * lam)).mul hE_m).mul hWn_m).mul (hW1_m.pow_const p)).add
      ((hE_m.mul (hWnm_m.const_mul (n : ℝ))).mul (hW1_m.pow_const p)) |>.add
      ((hE_m.mul hWn_m).mul (((hW1_m.pow_const (p - 1)).const_mul (p : ℝ)).mul_const (fourierCoeff2D h j))))
    (fun ω₁ ω₂ he => by simp only [F, E, Wn, W1, wickAction]; rw [hdep 4 _ he, hdep n _ he, hdep 1 _ he])
    (fun ω₁ ω₂ he => by simp only [F', E, Wn, Wnm, W1, W3, wickAction]; rw [hdep 4 _ he, hdep n _ he, hdep (n - 1) _ he, hdep 1 _ he, hdep 3 _ he])
    hderiv hcont' hpoly hi_jF hi_F'
  have hF'_eq : ∫ ω, F' ω ∂gffMeasure m hm =
      (-4 * lam) * (∫ ω, E ω * W3 ω * Wn ω * (W1 ω) ^ p ∂gffMeasure m hm) +
      (n : ℝ) * (∫ ω, E ω * Wnm ω * (W1 ω) ^ p ∂gffMeasure m hm) +
      ((p : ℝ) * fourierCoeff2D h j) * (∫ ω, E ω * Wn ω * (W1 ω) ^ (p - 1) ∂gffMeasure m hm) := by
    have hrew : F' = fun ω => ((-4 * lam) * (E ω * W3 ω * Wn ω * (W1 ω) ^ p) + (n : ℝ) * (E ω * Wnm ω * (W1 ω) ^ p)) +
        ((p : ℝ) * fourierCoeff2D h j) * (E ω * Wn ω * (W1 ω) ^ (p - 1)) := funext fun ω => by simp only [F']; ring
    have ha1 := integral_add (hi_W3.const_mul (-4 * lam)) (hi_Wnm.const_mul (n : ℝ))
    have ha2 := integral_add ((hi_W3.const_mul (-4 * lam)).add (hi_Wnm.const_mul (n : ℝ))) (hi_W1pm.const_mul ((p : ℝ) * fourierCoeff2D h j))
    simp only [Pi.add_apply, integral_const_mul] at ha1 ha2
    rw [hrew, ha2, ha1]
  have hLHS_eq : ∫ ω, ω j * F ω ∂gffMeasure m hm = ∫ ω, E ω * ω j * Wn ω * (W1 ω) ^ p ∂gffMeasure m hm :=
    integral_congr_ae (Eventually.of_forall fun ω => by simp only [F]; ring)
  rw [hLHS_eq, hF'_eq] at hstein
  have hmul := congrArg (gffEig m j * ·) hstein
  simp only [← mul_assoc, mul_inv_cancel₀ (gffEig_pos hm j).ne', one_mul] at hmul; linarith

/-- **Torus-Summed UV-Cutoff Boltzmann-Weighted Stein Identity:** sums
`wickAction_four_cutoff_stein_wick_mul_pow` against `L² * c_j(torusEmbed L g)` over `j ∈ box2D N`
on `T²_{2^k}` (`2 * R + 2 ≤ 2 ^ k`) for `n ∈ {2, 3}` and any `p : ℕ`. -/
theorem torus_stein_wick_mul_pow_cutoff {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (f g : TestFnR2) (hg : g.SupportedIn R)
    {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≤ 3) (p N : ℕ) :
    let L : ℕ := 2 ^ k
    let mL : ℝ := torusMass L m
    let lamL : ℝ := torusCoupling L lam
    let cL : ℝ := (L : ℝ) ^ 2
    let u := torusEmbed L g.toFun
    let v := torusEmbed L f.toFun
    let Lu := torusEmbed L (g.massiveLap m).toFun
    let LLu := fun y => cL * Lu y
    ∫ ω, (Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 LLu ω) ^ (p + 1)) *
        (cL * wickSmeared mL N n v ω) ∂gffMeasure mL (torusMass_pos (pow2_ge_one k) hm) +
      4 * lam * ∫ ω, ((Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 LLu ω) ^ p) *
        (cL * wickSmeared mL N n v ω)) * (cL * wickSmeared mL N 3 (fourierPartialSum N u) ω)
          ∂gffMeasure mL (torusMass_pos (pow2_ge_one k) hm) =
    (n : ℝ) * ∫ ω, (Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 LLu ω) ^ p) *
        (cL * wickSmeared mL N (n - 1) (fun y => v y * fourierPartialSum N u y) ω)
          ∂gffMeasure mL (torusMass_pos (pow2_ge_one k) hm) +
      (p : ℝ) * (cL * ∑ j ∈ box2D N, fourierCoeff2D u j * fourierCoeff2D Lu j) *
        ∫ ω, (Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 LLu ω) ^ (p - 1)) *
          (cL * wickSmeared mL N n v ω) ∂gffMeasure mL (torusMass_pos (pow2_ge_one k) hm) := by
  intro L mL lamL cL u v Lu LLu
  have hmL : 0 < mL := torusMass_pos (pow2_ge_one k) hm
  have hlamL : 0 ≤ lamL := torusCoupling_nonneg L hlam
  have hcL : 0 ≤ cL := sq_nonneg _
  have hv_m : Measurable v := measurable_torusEmbed L f.measurable
  have hLLu_m : Measurable LLu := (measurable_torusEmbed L (g.massiveLap m).measurable).const_mul cL
  have hv_bd : ∀ y ∈ unitSquare, |v y| ≤ f.supNorm := fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y
  have hLLu_bd : ∀ y ∈ unitSquare, |LLu y| ≤ cL * (g.massiveLap m).supNorm := fun y _ => by
    dsimp only [LLu]; rw [abs_mul, abs_of_nonneg hcL]
    exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L (g.massiveLap m).abs_le_supNorm y) hcL
  let E_N : GFFSample → ℝ := fun ω => Real.exp (-lamL * wickAction mL N 4 ω)
  let Wn : GFFSample → ℝ := wickSmeared mL N n v
  let W1 : GFFSample → ℝ := wickSmeared mL N 1 LLu
  have hE_bd : ∀ ω, 0 < E_N ω ∧ E_N ω ≤ Real.exp (6 * lamL * (gffVar mL N) ^ 2) := fun ω =>
    ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by nlinarith [wickAction_four_ge mL N ω])⟩
  have hE_mem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp E_N q (gffMeasure mL hmL) := fun q _ =>
    MemLp.of_bound (Real.continuous_exp.measurable.comp ((measurable_wickSmeared_box2D mL N 4 measurable_const zero_le_one (fun _ _ => by simp)).const_mul (-lamL))).aestronglyMeasurable
      (Real.exp (6 * lamL * (gffVar mL N) ^ 2))
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_pos (hE_bd ω).1]; exact (hE_bd ω).2)
  have hWn_mem := memLp_wickSmeared mL hmL N n hv_m f.supNorm_nonneg hv_bd
  have hW1_mem : ∀ r : ℕ, ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun ω => (W1 ω) ^ r) q (gffMeasure mL hmL) := fun r =>
    memLp_pow_of_memLp_all (memLp_wickSmeared mL hmL N 1 hLLu_m (mul_nonneg hcL (g.massiveLap m).supNorm_nonneg) hLLu_bd) r
  have hsum := Finset.sum_congr rfl fun j (hj : j ∈ box2D N) => congrArg ((cL * fourierCoeff2D u j) * ·)
    (wickAction_four_cutoff_stein_wick_mul_pow mL hmL hlamL N hj hn2 hn3 p hv_m hLLu_m
      f.supNorm_nonneg (mul_nonneg hcL (g.massiveLap m).supNorm_nonneg) hv_bd hLLu_bd)
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum
  have h1 : ∑ j ∈ box2D N, cL * fourierCoeff2D u j * (gffEig mL j * ∫ ω, E_N ω * ω j * Wn ω * (W1 ω) ^ p ∂gffMeasure mL hmL) =
      ∫ ω, (E_N ω * (W1 ω) ^ (p + 1)) * (cL * Wn ω) ∂gffMeasure mL hmL := by
    have ha : ∀ j ∈ box2D N, cL * fourierCoeff2D u j * (gffEig mL j * ∫ ω, E_N ω * ω j * Wn ω * (W1 ω) ^ p ∂gffMeasure mL hmL) =
        ∫ ω, (E_N ω * (W1 ω) ^ p * (cL * Wn ω)) * (ω j * fourierCoeff2D LLu j) ∂gffMeasure mL hmL := fun j _ => by
      rw [← integral_const_mul, ← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      have hibp := fourierCoeff2D_torusEmbed_massiveLap L R hk m g hg j
      have hcLLu : fourierCoeff2D LLu j = cL * fourierCoeff2D Lu j := by
        unfold fourierCoeff2D LLu; rw [← integral_const_mul]; congr 1; ext y; ring
      have hmul : fourierCoeff2D u j * gffEig mL j = fourierCoeff2D LLu j := by rw [hcLLu]; dsimp only [mL, cL, u, Lu] at *; linarith
      calc cL * fourierCoeff2D u j * (gffEig mL j * (E_N ω * ω j * Wn ω * (W1 ω) ^ p))
          = (E_N ω * (W1 ω) ^ p * (cL * Wn ω)) * (ω j * (fourierCoeff2D u j * gffEig mL j)) := by ring
        _ = _ := by rw [hmul]
    rw [Finset.sum_congr rfl ha, ← integral_finsetSum (box2D N)
      (f := fun j ω => (E_N ω * (W1 ω) ^ p * (cL * Wn ω)) * (ω j * fourierCoeff2D LLu j)) fun j _ =>
        memLp_one_iff_integrable.mp (memLp_mul_of_all (fun q hq => memLp_mul_of_all (fun r hr => memLp_mul_of_all hE_mem (hW1_mem p) r hr)
          (fun r hr => (hWn_mem r hr).const_mul cL) q hq) (fun q hq => (memLp_gff_eval mL hmL j q hq).mul_const _) 1 (by simp))]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only; rw [← Finset.mul_sum, ← wickSmeared_one_eq_sum mL N hLLu_m (mul_nonneg hcL (g.massiveLap m).supNorm_nonneg) hLLu_bd]; dsimp only [W1]; rw [pow_succ]; ring
  have h2 : ∑ j ∈ box2D N, cL * fourierCoeff2D u j * (4 * lamL * ∫ ω, E_N ω * wickSmeared mL N 3 (fourierBasis2D j) ω * Wn ω * (W1 ω) ^ p ∂gffMeasure mL hmL) =
      4 * lam * ∫ ω, ((E_N ω * (W1 ω) ^ p) * (cL * Wn ω)) * (cL * wickSmeared mL N 3 (fourierPartialSum N u) ω) ∂gffMeasure mL hmL := by
    have ha : ∀ j ∈ box2D N, cL * fourierCoeff2D u j * (4 * lamL * ∫ ω, E_N ω * wickSmeared mL N 3 (fourierBasis2D j) ω * Wn ω * (W1 ω) ^ p ∂gffMeasure mL hmL) =
        4 * lam * ∫ ω, ((E_N ω * (W1 ω) ^ p) * (cL * Wn ω)) * (cL * (fourierCoeff2D u j * wickSmeared mL N 3 (fourierBasis2D j) ω)) ∂gffMeasure mL hmL := fun j _ => by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only [lamL, torusCoupling, cL]; ring)
    rw [Finset.sum_congr rfl ha, ← Finset.mul_sum, ← integral_finsetSum (box2D N)
      (f := fun j ω => ((E_N ω * (W1 ω) ^ p) * (cL * Wn ω)) * (cL * (fourierCoeff2D u j * wickSmeared mL N 3 (fourierBasis2D j) ω))) fun j _ =>
        memLp_one_iff_integrable.mp (memLp_mul_of_all (fun q hq => memLp_mul_of_all (fun r hr => memLp_mul_of_all hE_mem (hW1_mem p) r hr)
          (fun r hr => (hWn_mem r hr).const_mul cL) q hq)
          (fun q hq => ((memLp_wickSmeared mL hmL N 3 (continuous_fourierBasis2D j).measurable (Real.sqrt_nonneg 2)
            (fun y _ => abs_fourierBasis2D_le j y) q hq).const_mul _).const_mul cL) 1 (by simp))]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only; rw [← Finset.mul_sum, ← Finset.mul_sum]; congr 2; unfold wickSmeared fourierPartialSum
    have hwc : Continuous (fun y => wickPoly 3 (gffVar mL N) (gffCutoff N ω y)) :=
      (continuous_wickPoly 3 _).comp (continuous_finsetSum (box2D N) fun k _ => (continuous_const (y := ω k)).mul (continuous_fourierBasis2D k))
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum (μ := volume.restrict unitSquare) (box2D N)
      (f := fun j y => wickPoly 3 (gffVar mL N) (gffCutoff N ω y) * (fourierCoeff2D u j * fourierBasis2D j y)) fun j _ =>
        (hwc.mul ((continuous_const (y := fourierCoeff2D u j)).mul (continuous_fourierBasis2D j))).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)]
    exact Finset.sum_congr rfl fun j _ => by rw [← integral_const_mul]; congr 1; ext y; ring
  have h3 : ∑ j ∈ box2D N, cL * fourierCoeff2D u j * ((n : ℝ) * ∫ ω, E_N ω * wickSmeared mL N (n - 1) (fun y => v y * fourierBasis2D j y) ω * (W1 ω) ^ p ∂gffMeasure mL hmL) =
      (n : ℝ) * ∫ ω, (E_N ω * (W1 ω) ^ p) * (cL * wickSmeared mL N (n - 1) (fun y => v y * fourierPartialSum N u y) ω) ∂gffMeasure mL hmL := by
    have ha : ∀ j ∈ box2D N, cL * fourierCoeff2D u j * ((n : ℝ) * ∫ ω, E_N ω * wickSmeared mL N (n - 1) (fun y => v y * fourierBasis2D j y) ω * (W1 ω) ^ p ∂gffMeasure mL hmL) =
        (n : ℝ) * ∫ ω, (E_N ω * (W1 ω) ^ p) * (cL * (fourierCoeff2D u j * wickSmeared mL N (n - 1) (fun y => v y * fourierBasis2D j y) ω)) ∂gffMeasure mL hmL := fun j _ => by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
    rw [Finset.sum_congr rfl ha, ← Finset.mul_sum, ← integral_finsetSum (box2D N)
      (f := fun j ω => (E_N ω * (W1 ω) ^ p) * (cL * (fourierCoeff2D u j * wickSmeared mL N (n - 1) (fun y => v y * fourierBasis2D j y) ω))) fun j _ =>
        memLp_one_iff_integrable.mp (memLp_mul_of_all (fun q hq => memLp_mul_of_all hE_mem (hW1_mem p) q hq)
          (fun q hq => ((memLp_wickSmeared mL hmL N (n - 1) (show Measurable (fun y => v y * fourierBasis2D j y) from hv_m.mul (continuous_fourierBasis2D j).measurable)
            (mul_nonneg f.supNorm_nonneg (Real.sqrt_nonneg 2))
            (fun y hy => by rw [abs_mul]; exact mul_le_mul (hv_bd y hy) (abs_fourierBasis2D_le j y) (abs_nonneg _) f.supNorm_nonneg) q hq).const_mul _).const_mul cL) 1 (by simp))]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only; rw [← Finset.mul_sum, ← Finset.mul_sum]; congr 2; unfold wickSmeared fourierPartialSum
    have hwc : Continuous (fun y => wickPoly (n - 1) (gffVar mL N) (gffCutoff N ω y)) :=
      (continuous_wickPoly (n - 1) _).comp (continuous_finsetSum (box2D N) fun k _ => (continuous_const (y := ω k)).mul (continuous_fourierBasis2D k))
    have hpt : (fun y => wickPoly (n - 1) (gffVar mL N) (gffCutoff N ω y) * (v y * ∑ j ∈ box2D N, fourierCoeff2D u j * fourierBasis2D j y)) =
        fun y => ∑ j ∈ box2D N, wickPoly (n - 1) (gffVar mL N) (gffCutoff N ω y) * (v y * (fourierCoeff2D u j * fourierBasis2D j y)) :=
      funext fun y => by rw [Finset.mul_sum, Finset.mul_sum]
    rw [hpt, integral_finsetSum (μ := volume.restrict unitSquare) (box2D N)
      (f := fun j y => wickPoly (n - 1) (gffVar mL N) (gffCutoff N ω y) * (v y * (fourierCoeff2D u j * fourierBasis2D j y))) fun j _ =>
        (integrableOn_unitSquare_cont_mul (q := fun y => wickPoly (n - 1) (gffVar mL N) (gffCutoff N ω y) * (fourierCoeff2D u j * fourierBasis2D j y))
          (hwc.mul ((continuous_const (y := fourierCoeff2D u j)).mul (continuous_fourierBasis2D j))) hv_m f.supNorm_nonneg hv_bd).congr_fun
          (fun y _ => by ring) measurableSet_unitSquare]
    exact Finset.sum_congr rfl fun j _ => by rw [← integral_const_mul]; congr 1; ext y; ring
  have h4 : ∑ j ∈ box2D N, cL * fourierCoeff2D u j * ((p : ℝ) * fourierCoeff2D LLu j * ∫ ω, E_N ω * Wn ω * (W1 ω) ^ (p - 1) ∂gffMeasure mL hmL) =
      (p : ℝ) * (cL * ∑ j ∈ box2D N, fourierCoeff2D u j * fourierCoeff2D Lu j) *
        ∫ ω, (E_N ω * (W1 ω) ^ (p - 1)) * (cL * Wn ω) ∂gffMeasure mL hmL := by
    have hcLLu : ∀ j, fourierCoeff2D LLu j = cL * fourierCoeff2D Lu j := fun j => by
      unfold fourierCoeff2D LLu; rw [← integral_const_mul]; congr 1; ext y; ring
    have hint_eq : ∫ ω, (E_N ω * (W1 ω) ^ (p - 1)) * (cL * Wn ω) ∂gffMeasure mL hmL =
        cL * ∫ ω, E_N ω * Wn ω * (W1 ω) ^ (p - 1) ∂gffMeasure mL hmL := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
    rw [hint_eq]; simp_rw [hcLLu, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3, h4] at hsum; exact hsum

end

end EverythingIsALie.Bridge.Phi42D
