/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DLinearUVLimit

/-!
# Continuum Torus Schwinger–Dyson Identities for Interacting `φ⁴₂` and Free GFF

Passes the mode-by-mode UV-cutoff Stein identity (`wickAction_four_cutoff_stein`) to the
continuum UV limit `N → ∞` on every dyadic torus `T²_{2^k}` (`2 * R + 2 ≤ 2 ^ k`) for all
`m > 0`, `lam ≥ 0`, and smooth test functions `f, g : TestFnR2` supported in `R`:

1. **Unified continuum torus Schwinger–Dyson theorem (`torus_schwinger_dyson_gff`):** proves
   for every `lam ≥ 0` and `p ∈ {1, 3}` the exact continuum GFF Boltzmann-weighted identity.
2. **Normalized interacting and free Schwinger–Dyson identities:**
   - `torus_schwinger_dyson_2pt`: `S^{(2)}(Lf, g) + 4 lam ⟨:φ³:(f) φ(g)⟩ = ⟨f, g⟩_{L²}`
   - `torus_schwinger_dyson_4pt`: `S^{(4)}(Lf, g, g, g) + 4 lam ⟨:φ³:(f) φ(g)³⟩ = 3 ⟨f, g⟩_{L²} S^{(2)}(g, g)`
   - `freeTorus_schwinger_dyson_2pt` and `freeTorus_schwinger_dyson_4pt` (`lam = 0`).
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

private lemma measurable_wickAction_box (m : ℝ) (N : ℕ) : Measurable (wickAction m N 4) := by
  obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared m N 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp)
  rw [show wickAction m N 4 = fun ω => ∑ α ∈ I, c α * ∏ k : box2D N, (ω k.1) ^ (α k) from funext he]
  exact Finset.measurable_sum I fun β _ =>
    measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const (β k))

private lemma measurable_wickSmeared_box (m : ℝ) (N n : ℕ) {h : ℝ × ℝ → ℝ}
    (hh_m : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M) :
    Measurable (wickSmeared m N n h) := by
  obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared m N n hh_m hM hh_bd
  rw [show wickSmeared m N n h = fun ω => ∑ α ∈ I, c α * ∏ k : box2D N, (ω k.1) ^ (α k) from funext he]
  exact Finset.measurable_sum I fun β _ =>
    measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const (β k))

/-- **Unified Continuum Torus Schwinger–Dyson Identity (`lam ≥ 0`, `1 ≤ p ≤ 3`):**
exact Boltzmann-weighted continuum GFF Schwinger–Dyson identity on `T²_{2^k}` for every `m > 0`,
`lam ≥ 0`, `1 ≤ p ≤ 3`, and `f, g : TestFnR2` supported in `R` (`2 * R + 2 ≤ 2 ^ k`). -/
theorem torus_schwinger_dyson_gff {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (f g : TestFnR2)
    (hf : f.SupportedIn R) (hg : g.SupportedIn R) (p : ℕ) (hp1 : 1 ≤ p) (hp3 : p ≤ 3) :
    ∫ ω, Real.exp (-torusCoupling (2 ^ k) lam * wickActionLimitRep (torusMass (2 ^ k) m)
          (torusMass_pos (pow2_ge_one k) hm) ω) *
        (phiTorusFn k hm (f.massiveLap m) ω * (phiTorusFn k hm g ω) ^ p)
      ∂gffMeasure (torusMass (2 ^ k) m) (torusMass_pos (pow2_ge_one k) hm) +
    4 * lam * ∫ ω, Real.exp (-torusCoupling (2 ^ k) lam * wickActionLimitRep (torusMass (2 ^ k) m)
          (torusMass_pos (pow2_ge_one k) hm) ω) *
        (cubicTorusFn k hm f ω * (phiTorusFn k hm g ω) ^ p)
      ∂gffMeasure (torusMass (2 ^ k) m) (torusMass_pos (pow2_ge_one k) hm) =
    (p : ℝ) * TestFnR2.l2Inner f g *
      ∫ ω, Real.exp (-torusCoupling (2 ^ k) lam * wickActionLimitRep (torusMass (2 ^ k) m)
            (torusMass_pos (pow2_ge_one k) hm) ω) *
          (phiTorusFn k hm g ω) ^ (p - 1)
        ∂gffMeasure (torusMass (2 ^ k) m) (torusMass_pos (pow2_ge_one k) hm) := by
  let L : ℕ := 2 ^ k
  let mL : ℝ := torusMass L m
  have hmL : 0 < mL := torusMass_pos (pow2_ge_one k) hm
  let lamL : ℝ := torusCoupling L lam
  let cL : ℝ := (L : ℝ) ^ 2
  have hcL : 0 ≤ cL := sq_nonneg _
  have hlamL : 0 ≤ lamL := mul_nonneg (sq_nonneg _) hlam
  let u := torusEmbed L f.toFun
  let v := torusEmbed L g.toFun
  let Lv := fun y => cL * v y
  let Lu := torusEmbed L (f.massiveLap m).toFun
  let LLu := fun y => cL * Lu y
  have hu_m : Measurable u := measurable_torusEmbed L f.measurable
  have hv_m : Measurable v := measurable_torusEmbed L g.measurable
  have hLu_m : Measurable Lu := measurable_torusEmbed L (f.massiveLap m).measurable
  have hLv_m : Measurable Lv := hv_m.const_mul cL
  have hLLu_m : Measurable LLu := hLu_m.const_mul cL
  have hLv_bd : ∀ y ∈ unitSquare, |Lv y| ≤ cL * g.supNorm := fun y _ => by
    dsimp only [Lv]; rw [abs_mul, abs_of_nonneg hcL]
    exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L g.abs_le_supNorm y) hcL
  have hLLu_bd : ∀ y ∈ unitSquare, |LLu y| ≤ cL * (f.massiveLap m).supNorm := fun y _ => by
    dsimp only [LLu]; rw [abs_mul, abs_of_nonneg hcL]
    exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L (f.massiveLap m).abs_le_supNorm y) hcL
  -- Step 1: Exact finite-cutoff identity for every N : ℕ
  have hcut : ∀ N : ℕ,
      ∫ ω, (Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 Lv ω) ^ p) *
          wickSmeared mL N 1 LLu ω ∂gffMeasure mL hmL +
        4 * lam * ∫ ω, (Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 Lv ω) ^ p) *
          (cL * wickSmeared mL N 3 (fourierPartialSum N u) ω) ∂gffMeasure mL hmL =
      (p : ℝ) * (cL * ∑ j ∈ box2D N, fourierCoeff2D u j * fourierCoeff2D v j) *
        ∫ ω, Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 Lv ω) ^ (p - 1) ∂gffMeasure mL hmL := fun N => by
    let E_N : GFFSample → ℝ := fun ω => Real.exp (-lamL * wickAction mL N 4 ω)
    let W1v : GFFSample → ℝ := wickSmeared mL N 1 Lv
    have hE_bd : ∀ ω, 0 < E_N ω ∧ E_N ω ≤ Real.exp (6 * lamL * (gffVar mL N) ^ 2) := fun ω =>
      ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by nlinarith [wickAction_four_ge mL N ω])⟩
    have hE_mem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp E_N q (gffMeasure mL hmL) := fun q _ =>
      MemLp.of_bound (Real.continuous_exp.measurable.comp ((measurable_wickAction_box mL N).const_mul (-lamL))).aestronglyMeasurable
        (Real.exp (6 * lamL * (gffVar mL N) ^ 2))
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_pos (hE_bd ω).1]; exact (hE_bd ω).2)
    have hW1v_mem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun ω => (W1v ω) ^ p) q (gffMeasure mL hmL) :=
      memLp_pow_of_memLp_all (memLp_wickSmeared mL hmL N 1 hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd) p
    have hsum_stein : ∑ j ∈ box2D N, fourierCoeff2D u j *
        (gffEig mL j * ∫ ω, E_N ω * ω j * (W1v ω) ^ p ∂gffMeasure mL hmL +
          4 * lamL * ∫ ω, E_N ω * wickSmeared mL N 3 (fourierBasis2D j) ω * (W1v ω) ^ p ∂gffMeasure mL hmL) =
        ∑ j ∈ box2D N, fourierCoeff2D u j *
          ((p : ℝ) * fourierCoeff2D Lv j * ∫ ω, E_N ω * (W1v ω) ^ (p - 1) ∂gffMeasure mL hmL) :=
      Finset.sum_congr rfl fun j hj => congrArg (fourierCoeff2D u j * ·)
        (wickAction_four_cutoff_stein mL hmL hlamL N hj hp1 hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd)
    have hterm1 : ∑ j ∈ box2D N, fourierCoeff2D u j * (gffEig mL j * ∫ ω, E_N ω * ω j * (W1v ω) ^ p ∂gffMeasure mL hmL) =
        ∫ ω, (E_N ω * (W1v ω) ^ p) * wickSmeared mL N 1 LLu ω ∂gffMeasure mL hmL := by
      have h1 : ∀ j ∈ box2D N, fourierCoeff2D u j * (gffEig mL j * ∫ ω, E_N ω * ω j * (W1v ω) ^ p ∂gffMeasure mL hmL) =
          ∫ ω, (E_N ω * (W1v ω) ^ p) * (ω j * fourierCoeff2D LLu j) ∂gffMeasure mL hmL := fun j _ => by
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        have hibp := fourierCoeff2D_torusEmbed_massiveLap L R hk m f hf j
        have hcLLu : fourierCoeff2D LLu j = cL * fourierCoeff2D Lu j := by
          unfold fourierCoeff2D LLu; rw [← integral_const_mul]; congr 1; ext y; ring
        have hmul : fourierCoeff2D u j * gffEig mL j = fourierCoeff2D LLu j := by
          rw [hcLLu]; dsimp only [mL, cL, u, Lu] at *; linarith
        calc fourierCoeff2D u j * (gffEig mL j * (E_N ω * ω j * (W1v ω) ^ p))
            = (E_N ω * (W1v ω) ^ p) * (ω j * (fourierCoeff2D u j * gffEig mL j)) := by ring
          _ = (E_N ω * (W1v ω) ^ p) * (ω j * fourierCoeff2D LLu j) := by rw [hmul]
      rw [Finset.sum_congr rfl h1, ← integral_finsetSum (box2D N)
        (f := fun j ω => (E_N ω * (W1v ω) ^ p) * (ω j * fourierCoeff2D LLu j)) fun j _ =>
          memLp_one_iff_integrable.mp (memLp_mul_of_all (fun q hq => memLp_mul_of_all hE_mem hW1v_mem q hq)
            (fun q hq => (memLp_gff_eval mL hmL j q hq).mul_const _) 1 (by simp))]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [← Finset.mul_sum, wickSmeared_one_eq_sum mL N hLLu_m (mul_nonneg hcL (f.massiveLap m).supNorm_nonneg) hLLu_bd]
    have hterm2 : ∑ j ∈ box2D N, fourierCoeff2D u j * (4 * lamL * ∫ ω, E_N ω * wickSmeared mL N 3 (fourierBasis2D j) ω * (W1v ω) ^ p ∂gffMeasure mL hmL) =
        4 * lam * ∫ ω, (E_N ω * (W1v ω) ^ p) * (cL * wickSmeared mL N 3 (fourierPartialSum N u) ω) ∂gffMeasure mL hmL := by
      have h1 : ∀ j ∈ box2D N, fourierCoeff2D u j * (4 * lamL * ∫ ω, E_N ω * wickSmeared mL N 3 (fourierBasis2D j) ω * (W1v ω) ^ p ∂gffMeasure mL hmL) =
          4 * lam * ∫ ω, (E_N ω * (W1v ω) ^ p) * (cL * (fourierCoeff2D u j * wickSmeared mL N 3 (fourierBasis2D j) ω)) ∂gffMeasure mL hmL := fun j _ => by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        dsimp only [lamL, torusCoupling, cL]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← integral_finsetSum (box2D N)
        (f := fun j ω => (E_N ω * (W1v ω) ^ p) * (cL * (fourierCoeff2D u j * wickSmeared mL N 3 (fourierBasis2D j) ω))) fun j _ =>
          memLp_one_iff_integrable.mp (memLp_mul_of_all (fun q hq => memLp_mul_of_all hE_mem hW1v_mem q hq)
            (fun q hq => ((memLp_wickSmeared mL hmL N 3 (continuous_fourierBasis2D j).measurable (Real.sqrt_nonneg 2)
              (fun y _ => abs_fourierBasis2D_le j y) q hq).const_mul _).const_mul cL) 1 (by simp))]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 2; unfold wickSmeared fourierPartialSum
      have hwc : Continuous (fun y => wickPoly 3 (gffVar mL N) (gffCutoff N ω y)) :=
        (continuous_wickPoly 3 _).comp (continuous_finsetSum (box2D N) fun k _ => (continuous_const (y := ω k)).mul (continuous_fourierBasis2D k))
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum (μ := volume.restrict unitSquare) (box2D N)
        (f := fun j y => wickPoly 3 (gffVar mL N) (gffCutoff N ω y) * (fourierCoeff2D u j * fourierBasis2D j y))
        fun j _ => (hwc.mul ((continuous_const (y := fourierCoeff2D u j)).mul (continuous_fourierBasis2D j))).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← integral_const_mul]; congr 1; ext y; ring
    have hrhs : ∑ j ∈ box2D N, fourierCoeff2D u j * ((p : ℝ) * fourierCoeff2D Lv j * ∫ ω, E_N ω * (W1v ω) ^ (p - 1) ∂gffMeasure mL hmL) =
        (p : ℝ) * (cL * ∑ j ∈ box2D N, fourierCoeff2D u j * fourierCoeff2D v j) *
          ∫ ω, E_N ω * (W1v ω) ^ (p - 1) ∂gffMeasure mL hmL := by
      have hcLv : ∀ j, fourierCoeff2D Lv j = cL * fourierCoeff2D v j := fun j => by
        unfold fourierCoeff2D Lv; rw [← integral_const_mul]; congr 1; ext y; ring
      simp_rw [hcLv, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [mul_add] at hsum_stein
    rw [Finset.sum_add_distrib, hterm1, hterm2, hrhs] at hsum_stein
    exact hsum_stein
  -- Step 2: Pass N → ∞
  have hE_L4 : Tendsto (fun N => ∫ ω, (Real.exp (-lamL * wickAction mL N 4 ω) -
      Real.exp (-lamL * wickActionLimitRep mL hmL ω)) ^ 4 ∂gffMeasure mL hmL) atTop (nhds 0) :=
    (tendsto_integral_abs_exp_sub_pow mL hmL hlamL 4 (by omega)).congr fun N =>
      integral_congr_ae (Eventually.of_forall fun ω => by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])
  have hexp_pow : ∀ (r : ℕ) (x : ℝ), Real.exp (-(r * lamL) * x) = (Real.exp (-lamL * x)) ^ r := fun r x => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hE_int4 : ∀ N, Integrable (fun ω => (Real.exp (-lamL * wickAction mL N 4 ω)) ^ 4) (gffMeasure mL hmL) := fun N =>
    (integrable_exp_neg_wickAction_uniform mL hmL N (α := 4 * lamL) (by positivity)).1.congr
      (Eventually.of_forall fun ω => by simpa [Nat.cast_ofNat] using hexp_pow 4 (wickAction mL N 4 ω))
  have hE0_int4 : Integrable (fun ω => (Real.exp (-lamL * wickActionLimitRep mL hmL ω)) ^ 4) (gffMeasure mL hmL) :=
    (integrable_exp_neg_wickActionLimit mL hmL (α := 4 * lamL) (by positivity)).1.congr
      (Eventually.of_forall fun ω => by simpa [Nat.cast_ofNat] using hexp_pow 4 (wickActionLimitRep mL hmL ω))
  have hE_m : ∀ N, Measurable (fun ω => Real.exp (-lamL * wickAction mL N 4 ω)) := fun N =>
    Real.continuous_exp.measurable.comp ((measurable_wickAction_box mL N).const_mul (-lamL))
  have hE0_m : Measurable (fun ω => Real.exp (-lamL * wickActionLimitRep mL hmL ω)) :=
    Real.continuous_exp.measurable.comp ((measurable_wickActionLimitRep mL hmL).const_mul (-lamL))
  have hW1p_L4 := tendsto_wickSmeared_one_pow_L4 mL hmL hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd p hp3
  have hW1pm1_L4 := tendsto_wickSmeared_one_pow_L4 mL hmL hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd (p - 1) (by omega)
  have hEW1p_L2 : Tendsto (fun N => ∫ ω, (Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 Lv ω) ^ p -
      Real.exp (-lamL * wickActionLimitRep mL hmL ω) * (phiTorusFn k hm g ω) ^ p) ^ 2 ∂gffMeasure mL hmL) atTop (nhds 0) :=
    tendsto_L2_mul_of_L4 hE_m hE0_m
      (fun N => (measurable_wickSmeared_box mL N 1 hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd).pow_const p)
      ((measurable_phiTorusFn k hm g).pow_const p) hE_int4 hE0_int4
      (fun N => memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all
        (memLp_pow_of_memLp_all (memLp_wickSmeared mL hmL N 1 hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd) p) 4 1 (by simp)))
      hW1p_L4.1 hE_L4 hW1p_L4.2
  have hEW1p_sq : ∀ N, Integrable (fun ω => (Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 Lv ω) ^ p) ^ 2) (gffMeasure mL hmL) := fun N => by
    have h1 := integrable_mul_of_sq' ((hE_m N).pow_const 2)
      (((measurable_wickSmeared_box mL N 1 hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd).pow_const p).pow_const 2)
      ((hE_int4 N).congr (Eventually.of_forall fun _ => by ring))
      ((memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all
        (memLp_wickSmeared mL hmL N 1 hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd) (p * 4) 1 (by simp))).congr
        (Eventually.of_forall fun _ => by dsimp only; ring))
    exact h1.congr (Eventually.of_forall fun _ => by ring)
  have hEW1p0_sq : Integrable (fun ω => (Real.exp (-lamL * wickActionLimitRep mL hmL ω) * (phiTorusFn k hm g ω) ^ p) ^ 2) (gffMeasure mL hmL) := by
    have h1 := integrable_mul_of_sq' (hE0_m.pow_const 2) (((measurable_phiTorusFn k hm g).pow_const p).pow_const 2)
      (hE0_int4.congr (Eventually.of_forall fun _ => by ring))
      (hW1p_L4.1.congr (Eventually.of_forall fun _ => by unfold phiTorusFn phiTorus; dsimp only [mL, L, cL, Lv, v]; ring))
    exact h1.congr (Eventually.of_forall fun _ => by ring)
  have hLu_L2 := tendsto_wickSmeared_one_pow2q mL hmL 1 (by omega) hLLu_m (mul_nonneg hcL (f.massiveLap m).supNorm_nonneg) hLLu_bd
  have hlim1 : Tendsto (fun N => ∫ ω, (Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 Lv ω) ^ p) *
      wickSmeared mL N 1 LLu ω ∂gffMeasure mL hmL) atTop
      (nhds (∫ ω, (Real.exp (-lamL * wickActionLimitRep mL hmL ω) * (phiTorusFn k hm g ω) ^ p) *
        phiTorusFn k hm (f.massiveLap m) ω ∂gffMeasure mL hmL)) :=
    tendsto_integral_mul_of_L2
      (fun N => (hE_m N).mul ((measurable_wickSmeared_box mL N 1 hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd).pow_const p))
      (hE0_m.mul ((measurable_phiTorusFn k hm g).pow_const p))
      (fun N => measurable_wickSmeared_box mL N 1 hLLu_m (mul_nonneg hcL (f.massiveLap m).supNorm_nonneg) hLLu_bd)
      (measurable_phiTorusFn k hm (f.massiveLap m))
      hEW1p_sq hEW1p0_sq
      (fun N => (memLp_wickSmeared mL hmL N 1 hLLu_m (mul_nonneg hcL (f.massiveLap m).supNorm_nonneg) hLLu_bd 2 (by simp)).integrable_sq)
      hLu_L2.1 hEW1p_L2 hLu_L2.2
  have hW3_L2 := tendsto_wickSmeared_three_fourierPartialSum_L2 L R hk mL hmL f hf
  have hW3_m : ∀ N, Measurable (fun ω => cL * wickSmeared mL N 3 (fourierPartialSum N u) ω) := fun N => by
    have hP_cont : Continuous (fourierPartialSum N u) :=
      continuous_finsetSum (box2D N) fun j _ => (continuous_const (y := fourierCoeff2D u j)).mul (continuous_fourierBasis2D j)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hP_cont.continuousOn
    exact (measurable_wickSmeared_box mL N 3 hP_cont.measurable (le_max_right C 0)
      (fun y hy => (by simpa [Real.norm_eq_abs] using hC y hy : |_| ≤ C).trans (le_max_left _ _))).const_mul cL
  have hW3_sq : ∀ N, Integrable (fun ω => (cL * wickSmeared mL N 3 (fourierPartialSum N u) ω) ^ 2) (gffMeasure mL hmL) := fun N => by
    have hP_cont : Continuous (fourierPartialSum N u) :=
      continuous_finsetSum (box2D N) fun j _ => (continuous_const (y := fourierCoeff2D u j)).mul (continuous_fourierBasis2D j)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hP_cont.continuousOn
    exact ((memLp_wickSmeared mL hmL N 3 hP_cont.measurable (le_max_right C 0)
      (fun y hy => (by simpa [Real.norm_eq_abs] using hC y hy : |_| ≤ C).trans (le_max_left _ _)) 2 (by simp)).integrable_sq.const_mul (cL ^ 2)).congr
      (Eventually.of_forall fun _ => by ring)
  have hW30_sq : Integrable (fun ω => (cubicTorusFn k hm f ω) ^ 2) (gffMeasure mL hmL) := by
    have hbase : Integrable (fun ω => (wickSmeared3LimitRep mL hmL hu_m f.supNorm_nonneg
        (fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y) ω) ^ 2) (gffMeasure mL hmL) :=
      (Lp.memLp (wickSmearedLimit mL hmL (by omega : 1 ≤ 3) hu_m f.supNorm_nonneg
        (fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y))).integrable_sq.congr
        ((wickSmeared3LimitRep_ae_eq mL hmL hu_m f.supNorm_nonneg
          (fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y)).symm.mono fun ω hω => by simp only [hω])
    exact (hbase.const_mul (cL ^ 2)).congr (Eventually.of_forall fun ω => by unfold cubicTorusFn cubicTorus; dsimp only [cL, L]; ring)
  have hW3_L2_scaled : Tendsto (fun N => ∫ ω, (cL * wickSmeared mL N 3 (fourierPartialSum N u) ω -
      cubicTorusFn k hm f ω) ^ 2 ∂gffMeasure mL hmL) atTop (nhds 0) := by
    have hrew : ∀ N, ∫ ω, (cL * wickSmeared mL N 3 (fourierPartialSum N u) ω - cubicTorusFn k hm f ω) ^ 2 ∂gffMeasure mL hmL =
        cL ^ 2 * ∫ ω, (wickSmeared mL N 3 (fourierPartialSum N u) ω -
          wickSmeared3LimitRep mL hmL hu_m f.supNorm_nonneg (fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y) ω) ^ 2 ∂gffMeasure mL hmL := fun N => by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      unfold cubicTorusFn cubicTorus; dsimp only [cL, L, u]; ring
    simp_rw [hrew]; simpa [mul_zero] using hW3_L2.const_mul (cL ^ 2)
  have hlim2 : Tendsto (fun N => ∫ ω, (Real.exp (-lamL * wickAction mL N 4 ω) * (wickSmeared mL N 1 Lv ω) ^ p) *
      (cL * wickSmeared mL N 3 (fourierPartialSum N u) ω) ∂gffMeasure mL hmL) atTop
      (nhds (∫ ω, (Real.exp (-lamL * wickActionLimitRep mL hmL ω) * (phiTorusFn k hm g ω) ^ p) *
        cubicTorusFn k hm f ω ∂gffMeasure mL hmL)) :=
    tendsto_integral_mul_of_L2
      (fun N => (hE_m N).mul ((measurable_wickSmeared_box mL N 1 hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd).pow_const p))
      (hE0_m.mul ((measurable_phiTorusFn k hm g).pow_const p))
      hW3_m (measurable_cubicTorusFn k hm f) hEW1p_sq hEW1p0_sq hW3_sq hW30_sq hEW1p_L2 hW3_L2_scaled
  have hE_L2 : Tendsto (fun N => ∫ ω, (Real.exp (-lamL * wickAction mL N 4 ω) -
      Real.exp (-lamL * wickActionLimitRep mL hmL ω)) ^ 2 ∂gffMeasure mL hmL) atTop (nhds 0) :=
    (tendsto_integral_abs_exp_sub_pow mL hmL hlamL 2 (by omega)).congr fun N =>
      integral_congr_ae (Eventually.of_forall fun ω => sq_abs _)
  have hW1pm1_L2 : Tendsto (fun N => ∫ ω, ((wickSmeared mL N 1 Lv ω) ^ (p - 1) -
      (phiTorusFn k hm g ω) ^ (p - 1)) ^ 2 ∂gffMeasure mL hmL) atTop (nhds 0) := by
    have hbd : ∀ N, ∫ ω, ((wickSmeared mL N 1 Lv ω) ^ (p - 1) - (phiTorusFn k hm g ω) ^ (p - 1)) ^ 2 ∂gffMeasure mL hmL ≤
        Real.sqrt (∫ ω, ((wickSmeared mL N 1 Lv ω) ^ (p - 1) - (phiTorusFn k hm g ω) ^ (p - 1)) ^ 4 ∂gffMeasure mL hmL) := fun N => by
      have hdiff_m : Measurable (fun ω => ((wickSmeared mL N 1 Lv ω) ^ (p - 1) - (phiTorusFn k hm g ω) ^ (p - 1)) ^ 2) :=
        (((measurable_wickSmeared_box mL N 1 hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd).pow_const (p - 1)).sub
          ((measurable_phiTorusFn k hm g).pow_const (p - 1))).pow_const 2
      have h4i : Integrable (fun ω => (((wickSmeared mL N 1 Lv ω) ^ (p - 1) - (phiTorusFn k hm g ω) ^ (p - 1)) ^ 2) ^ 2) (gffMeasure mL hmL) :=
        (integrable_sub_pow_even 2
          ((measurable_wickSmeared_box mL N 1 hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd).pow_const (p - 1))
          ((measurable_phiTorusFn k hm g).pow_const (p - 1))
          (memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all
            (memLp_pow_of_memLp_all (memLp_wickSmeared mL hmL N 1 hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd) (p - 1)) 4 1 (by simp)))
          hW1pm1_L4.1).congr (Eventually.of_forall fun _ => by ring)
      have hcs := integral_mul_cauchy_schwarz (Y := fun _ => (1 : ℝ)) hdiff_m measurable_const h4i (integrable_const _)
      simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
      rw [← Real.sqrt_sq (integral_nonneg fun _ => sq_nonneg _)]
      exact (Real.sqrt_le_sqrt hcs).trans_eq (by congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => by ring))
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hbd ?_
    unfold phiTorusFn phiTorus
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hW1pm1_L4.2
  have hlim_rhs_int : Tendsto (fun N => ∫ ω, Real.exp (-lamL * wickAction mL N 4 ω) *
      (wickSmeared mL N 1 Lv ω) ^ (p - 1) ∂gffMeasure mL hmL) atTop
      (nhds (∫ ω, Real.exp (-lamL * wickActionLimitRep mL hmL ω) * (phiTorusFn k hm g ω) ^ (p - 1) ∂gffMeasure mL hmL)) :=
    tendsto_integral_mul_of_L2 hE_m hE0_m
      (fun N => (measurable_wickSmeared_box mL N 1 hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd).pow_const (p - 1))
      ((measurable_phiTorusFn k hm g).pow_const (p - 1))
      (fun N => (integrable_exp_neg_wickAction_uniform mL hmL N (α := 2 * lamL) (by positivity)).1.congr
        (Eventually.of_forall fun ω => by simpa [Nat.cast_ofNat] using hexp_pow 2 (wickAction mL N 4 ω)))
      ((integrable_exp_neg_wickActionLimit mL hmL (α := 2 * lamL) (by positivity)).1.congr
        (Eventually.of_forall fun ω => by simpa [Nat.cast_ofNat] using hexp_pow 2 (wickActionLimitRep mL hmL ω)))
      (fun N => memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all
        (memLp_pow_of_memLp_all (memLp_wickSmeared mL hmL N 1 hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd) (p - 1)) 2 1 (by simp)))
      ((hW1pm1_L4.1.add (integrable_const (1 : ℝ))).mono'
        (((measurable_phiTorusFn k hm g).pow_const (p - 1)).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
          unfold phiTorusFn phiTorus; dsimp only [mL, L, cL, Lv, v]
          have h4 : (((phiSmeared mL hmL hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd ω) ^ (p - 1)) ^ 2) ^ 2 =
              ((phiSmeared mL hmL hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd ω) ^ (p - 1)) ^ 4 := by ring
          nlinarith [sq_nonneg (((phiSmeared mL hmL hLv_m (mul_nonneg hcL g.supNorm_nonneg) hLv_bd ω) ^ (p - 1)) ^ 2 - 1), h4]))
      hE_L2 hW1pm1_L2
  have heq_lim := tendsto_nhds_unique ((hlim1.add (hlim2.const_mul (4 * lam))).congr hcut)
    (((tendsto_sum_fourierCoeff2D_mul L R hk f g hf hg).const_mul (p : ℝ)).mul hlim_rhs_int)
  have hrew1 : ∫ ω, (Real.exp (-lamL * wickActionLimitRep mL hmL ω) * (phiTorusFn k hm g ω) ^ p) *
      phiTorusFn k hm (f.massiveLap m) ω ∂gffMeasure mL hmL =
      ∫ ω, Real.exp (-lamL * wickActionLimitRep mL hmL ω) *
        (phiTorusFn k hm (f.massiveLap m) ω * (phiTorusFn k hm g ω) ^ p) ∂gffMeasure mL hmL :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have hrew2 : ∫ ω, (Real.exp (-lamL * wickActionLimitRep mL hmL ω) * (phiTorusFn k hm g ω) ^ p) *
      cubicTorusFn k hm f ω ∂gffMeasure mL hmL =
      ∫ ω, Real.exp (-lamL * wickActionLimitRep mL hmL ω) *
        (cubicTorusFn k hm f ω * (phiTorusFn k hm g ω) ^ p) ∂gffMeasure mL hmL :=
    integral_congr_ae (Eventually.of_forall fun _ => by ring)
  rw [hrew1, hrew2] at heq_lim
  exact heq_lim

/-! ### 2. Normalized Interacting and Free Torus Schwinger–Dyson Identities -/

/-- **Exact Interacting 2-Point Torus Schwinger–Dyson Identity:**
`S^{(2)}_{T²_{2^k}}(Lf, g) + 4 lam ⟨:φ³:(f) φ(g)⟩_{T²_{2^k}} = ⟨f, g⟩_{L²(ℝ²)}`. -/
theorem torus_schwinger_dyson_2pt {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (f g : TestFnR2) (hf : f.SupportedIn R) (hg : g.SupportedIn R) :
    torusSchwinger k hm hlam 2 ![f.massiveLap m, g] + 4 * lam * torusCubic1 k hm hlam f g =
      TestFnR2.l2Inner f g := by
  have hsd := torus_schwinger_dyson_gff hk hm hlam.le f g hf hg 1 le_rfl (by omega)
  have hmL := torusMass_pos (pow2_ge_one k) hm
  have hlamL : 0 ≤ torusCoupling (2 ^ k) lam := mul_nonneg (sq_nonneg _) hlam.le
  have hZ : 0 < phi4Partition (torusMass (2 ^ k) m) hmL (torusCoupling (2 ^ k) lam) :=
    phi4Partition_pos _ hmL hlamL
  have hmul := congrArg ((phi4Partition (torusMass (2 ^ k) m) hmL (torusCoupling (2 ^ k) lam))⁻¹ * ·) hsd
  simp only [Nat.cast_one, one_mul, Nat.sub_self, pow_one, pow_zero, mul_one] at hmul
  rw [mul_add, ← mul_assoc, mul_comm _ (4 * lam), mul_assoc,
    ← mul_assoc _ (TestFnR2.l2Inner f g), mul_comm _ (TestFnR2.l2Inner f g), mul_assoc,
    show ∫ ω, Real.exp (-torusCoupling (2 ^ k) lam * wickActionLimitRep (torusMass (2 ^ k) m) hmL ω)
      ∂gffMeasure (torusMass (2 ^ k) m) hmL = phi4Partition (torusMass (2 ^ k) m) hmL (torusCoupling (2 ^ k) lam) from rfl,
    mul_assoc, inv_mul_cancel₀ hZ.ne', mul_one] at hmul
  unfold torusSchwinger torusCubic1 torusMeasure
  rw [integral_phi4Measure_eq, integral_phi4Measure_eq]
  have hprod : ∀ ω, ∏ i : Fin 2, phiTorusFn k hm (![f.massiveLap m, g] i) ω =
      phiTorusFn k hm (f.massiveLap m) ω * phiTorusFn k hm g ω := fun ω => by simp [Fin.prod_univ_two]
  simp_rw [hprod]; linarith

/-- **Exact Interacting 4-Point Torus Schwinger–Dyson Identity:**
`S^{(4)}_{T²_{2^k}}(Lf, g, g, g) + 4 lam ⟨:φ³:(f) φ(g)³⟩_{T²_{2^k}} = 3 ⟨f, g⟩_{L²} S^{(2)}_{T²_{2^k}}(g, g)`. -/
theorem torus_schwinger_dyson_4pt {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (f g : TestFnR2) (hf : f.SupportedIn R) (hg : g.SupportedIn R) :
    torusSchwinger k hm hlam 4 ![f.massiveLap m, g, g, g] + 4 * lam * torusCubic3 k hm hlam f g =
      3 * TestFnR2.l2Inner f g * torusSchwinger k hm hlam 2 ![g, g] := by
  have hsd := torus_schwinger_dyson_gff hk hm hlam.le f g hf hg 3 (by omega) le_rfl
  have hmL := torusMass_pos (pow2_ge_one k) hm
  have hmul := congrArg ((phi4Partition (torusMass (2 ^ k) m) hmL (torusCoupling (2 ^ k) lam))⁻¹ * ·) hsd
  simp only [Nat.cast_ofNat, show (3 - 1 : ℕ) = 2 by rfl] at hmul
  rw [mul_add, ← mul_assoc, mul_comm _ (4 * lam), mul_assoc,
    ← mul_assoc _ (3 * TestFnR2.l2Inner f g), mul_comm _ (3 * TestFnR2.l2Inner f g), mul_assoc] at hmul
  unfold torusSchwinger torusCubic3 torusMeasure
  rw [integral_phi4Measure_eq, integral_phi4Measure_eq, integral_phi4Measure_eq]
  have hprod4 : ∀ ω, ∏ i : Fin 4, phiTorusFn k hm (![f.massiveLap m, g, g, g] i) ω =
      phiTorusFn k hm (f.massiveLap m) ω * (phiTorusFn k hm g ω) ^ 3 := fun ω => by
    simp [Fin.prod_univ_four]; ring
  have hprod2 : ∀ ω, ∏ i : Fin 2, phiTorusFn k hm (![g, g] i) ω =
      (phiTorusFn k hm g ω) ^ 2 := fun ω => by simp [Fin.prod_univ_two, sq]
  simp_rw [hprod4, hprod2]; linarith

/-- **Free Torus GFF 2-Point Schwinger–Dyson Identity (`lam = 0`).** -/
theorem freeTorus_schwinger_dyson_2pt {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) (f g : TestFnR2) (hf : f.SupportedIn R) (hg : g.SupportedIn R) :
    ∫ ω, phiTorusFn k hm (f.massiveLap m) ω * phiTorusFn k hm g ω
        ∂torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm = TestFnR2.l2Inner f g := by
  have hsd := torus_schwinger_dyson_gff hk hm (le_refl (0 : ℝ)) f g hf hg 1 le_rfl (by omega)
  simpa [torusGFFMeasure, torusCoupling] using hsd

/-- **Free Torus GFF 4-Point Schwinger–Dyson Identity (`lam = 0`).** -/
theorem freeTorus_schwinger_dyson_4pt {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) (f g : TestFnR2) (hf : f.SupportedIn R) (hg : g.SupportedIn R) :
    ∫ ω, phiTorusFn k hm (f.massiveLap m) ω * (phiTorusFn k hm g ω) ^ 3
        ∂torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm =
      3 * TestFnR2.l2Inner f g *
        ∫ ω, (phiTorusFn k hm g ω) ^ 2 ∂torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm := by
  have hsd := torus_schwinger_dyson_gff hk hm (le_refl (0 : ℝ)) f g hf hg 3 (by omega) le_rfl
  simpa [torusGFFMeasure, torusCoupling] using hsd

end

end EverythingIsALie.Bridge.Phi42D
