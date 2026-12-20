/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DTestFnR2

/-!
# Volume-Uniform Moments and Torus Schwinger Functions on `T²_{2^k}`

Defines `phiTorusFn`, `cubicTorusFn`, and the finite-volume Schwinger correlations
`torusSchwinger`, `torusCubic1`, `torusCubic3`, and `torusCubicSq` for smooth compactly supported
test functions `TestFnR2`. Proves exact `k`-independent homogeneous moment bounds
`phiTorusFn_moment_le` and `cubicTorusFn_moment_le`, `torusSchwinger_abs_le`, and the general
`L²` Cauchy–Schwarz inequality `integral_mul_cauchy_schwarz`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

theorem pow2_ge_one (k : ℕ) : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)

/-! ### 1. Smeared Fields for `TestFnR2` and Linearity -/

/-- Smeared field `φ_{T²_{2^k}}(f)` for `f : TestFnR2`. -/
def phiTorusFn (k : ℕ) {m : ℝ} (hm : 0 < m) (f : TestFnR2) : GFFSample → ℝ :=
  phiTorus k hm f.measurable f.supNorm_nonneg f.abs_le_supNorm

/-- Smeared cubic Wick power `:φ³:_{T²_{2^k}}(g)` for `g : TestFnR2`. -/
def cubicTorusFn (k : ℕ) {m : ℝ} (hm : 0 < m) (g : TestFnR2) : GFFSample → ℝ :=
  cubicTorus k hm g.measurable g.supNorm_nonneg g.abs_le_supNorm

theorem measurable_phiTorusFn (k : ℕ) {m : ℝ} (hm : 0 < m) (f : TestFnR2) :
    Measurable (phiTorusFn k hm f) :=
  measurable_phiTorus k hm f.measurable f.supNorm_nonneg f.abs_le_supNorm

theorem measurable_cubicTorusFn (k : ℕ) {m : ℝ} (hm : 0 < m) (g : TestFnR2) :
    Measurable (cubicTorusFn k hm g) :=
  measurable_cubicTorus k hm g.measurable g.supNorm_nonneg g.abs_le_supNorm

theorem phiTorusFn_smul_ae (k : ℕ) {m : ℝ} (hm : 0 < m) (c : ℝ) (f : TestFnR2) :
    phiTorusFn k hm (c • f) =ᵐ[torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm]
      fun ω => c * phiTorusFn k hm f ω := by
  have hLm : 0 < torusMass (2 ^ k) m := by unfold torusMass; positivity
  let cL : ℝ := ((2 ^ k : ℕ) : ℝ) ^ 2
  have hcL : 0 ≤ cL := sq_nonneg _
  have hLp : wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 1)
      ((measurable_torusEmbed (2 ^ k) (c • f).measurable).const_mul cL) (mul_nonneg hcL (c • f).supNorm_nonneg)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (c • f).abs_le_supNorm y) hcL) =
      c • wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 1)
        ((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL) (mul_nonneg hcL f.supNorm_nonneg)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ f.abs_le_supNorm y) hcL) := by
    rw [← wickSmearedLimit_const_mul hLm (by omega : 1 ≤ 1) c
      ((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL) (mul_nonneg hcL f.supNorm_nonneg)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ f.abs_le_supNorm y) hcL)]
    exact wickSmearedLimit_ae_eq_of_ae_test hLm (by omega : 1 ≤ 1) _ _ _ _ _ _
      (Eventually.of_forall fun y => by unfold torusEmbed; simp only [TestFnR2.smul_toFun]; ring)
  filter_upwards [phiSmeared_ae_eq (torusMass (2 ^ k) m) hLm ((measurable_torusEmbed (2 ^ k) (c • f).measurable).const_mul cL) _ _,
    Lp.coeFn_smul c (wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 1)
      ((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL) (mul_nonneg hcL f.supNorm_nonneg)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ f.abs_le_supNorm y) hcL)),
    phiSmeared_ae_eq (torusMass (2 ^ k) m) hLm ((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL) _ _] with ω h1 h2 h3
  unfold phiTorusFn phiTorus; rw [h1, hLp, h2, Pi.smul_apply, smul_eq_mul, h3]

theorem phiTorusFn_add_ae (k : ℕ) {m : ℝ} (hm : 0 < m) (f g : TestFnR2) :
    phiTorusFn k hm (f + g) =ᵐ[torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm]
      fun ω => phiTorusFn k hm f ω + phiTorusFn k hm g ω := by
  have hLm : 0 < torusMass (2 ^ k) m := by unfold torusMass; positivity
  let cL : ℝ := ((2 ^ k : ℕ) : ℝ) ^ 2
  have hcL : 0 ≤ cL := sq_nonneg _
  have hadd := wickSmearedLimit_add_ae hLm (by omega : 1 ≤ 1)
    ((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL)
    ((measurable_torusEmbed (2 ^ k) g.measurable).const_mul cL)
    (mul_nonneg hcL f.supNorm_nonneg) (mul_nonneg hcL g.supNorm_nonneg)
    (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ f.abs_le_supNorm y) hcL)
    (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ g.abs_le_supNorm y) hcL)
  have heq := wickSmearedLimit_ae_eq_of_ae_test hLm (by omega : 1 ≤ 1)
    ((measurable_torusEmbed (2 ^ k) (f + g).measurable).const_mul cL)
    (((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL).add ((measurable_torusEmbed (2 ^ k) g.measurable).const_mul cL))
    (mul_nonneg hcL (f + g).supNorm_nonneg) (add_nonneg (mul_nonneg hcL f.supNorm_nonneg) (mul_nonneg hcL g.supNorm_nonneg))
    (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f + g).abs_le_supNorm y) hcL)
    (fun y _ => (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ f.abs_le_supNorm y) hcL)
      (by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ g.abs_le_supNorm y) hcL)))
    (Eventually.of_forall fun y => by unfold torusEmbed; simp only [TestFnR2.add_toFun, Pi.add_apply]; ring)
  filter_upwards [phiSmeared_ae_eq (torusMass (2 ^ k) m) hLm ((measurable_torusEmbed (2 ^ k) (f + g).measurable).const_mul cL) _ _,
    hadd, phiSmeared_ae_eq (torusMass (2 ^ k) m) hLm ((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL) _ _,
    phiSmeared_ae_eq (torusMass (2 ^ k) m) hLm ((measurable_torusEmbed (2 ^ k) g.measurable).const_mul cL) _ _] with ω h1 h2 h3 h4
  unfold phiTorusFn phiTorus; rw [h1, heq, h2, h3, h4]

theorem phiTorusFn_sub_ae (k : ℕ) {m : ℝ} (hm : 0 < m) (f g : TestFnR2) :
    phiTorusFn k hm (f - g) =ᵐ[torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm]
      fun ω => phiTorusFn k hm f ω - phiTorusFn k hm g ω := by
  have hfg : f - g = f + (-1 : ℝ) • g := by ext x; simp [sub_eq_add_neg]
  rw [hfg]
  filter_upwards [phiTorusFn_add_ae k hm f ((-1 : ℝ) • g), phiTorusFn_smul_ae k hm (-1) g] with ω h1 h2
  rw [h1, h2]; ring

theorem cubicTorusFn_smul_ae (k : ℕ) {m : ℝ} (hm : 0 < m) (c : ℝ) (g : TestFnR2) :
    cubicTorusFn k hm (c • g) =ᵐ[torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm]
      fun ω => c * cubicTorusFn k hm g ω := by
  have hLm : 0 < torusMass (2 ^ k) m := by unfold torusMass; positivity
  have hLp : wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 3)
      (measurable_torusEmbed (2 ^ k) (c • g).measurable) (c • g).supNorm_nonneg (fun y _ => abs_torusEmbed_le _ (c • g).abs_le_supNorm y) =
      c • wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 3)
        (measurable_torusEmbed (2 ^ k) g.measurable) g.supNorm_nonneg (fun y _ => abs_torusEmbed_le _ g.abs_le_supNorm y) := by
    rw [← wickSmearedLimit_const_mul hLm (by omega : 1 ≤ 3) c
      (measurable_torusEmbed (2 ^ k) g.measurable) g.supNorm_nonneg (fun y _ => abs_torusEmbed_le _ g.abs_le_supNorm y)]
    exact wickSmearedLimit_ae_eq_of_ae_test hLm (by omega : 1 ≤ 3) _ _ _ _ _ _
      (Eventually.of_forall fun y => by unfold torusEmbed; simp only [TestFnR2.smul_toFun])
  filter_upwards [wickSmeared3LimitRep_ae_eq (torusMass (2 ^ k) m) hLm (measurable_torusEmbed (2 ^ k) (c • g).measurable) _ _,
    Lp.coeFn_smul c (wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 3)
      (measurable_torusEmbed (2 ^ k) g.measurable) g.supNorm_nonneg (fun y _ => abs_torusEmbed_le _ g.abs_le_supNorm y)),
    wickSmeared3LimitRep_ae_eq (torusMass (2 ^ k) m) hLm (measurable_torusEmbed (2 ^ k) g.measurable) _ _] with ω h1 h2 h3
  unfold cubicTorusFn cubicTorus; rw [h1, hLp, h2, Pi.smul_apply, smul_eq_mul, h3]; ring

theorem cubicTorusFn_add_ae (k : ℕ) {m : ℝ} (hm : 0 < m) (f g : TestFnR2) :
    cubicTorusFn k hm (f + g) =ᵐ[torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm]
      fun ω => cubicTorusFn k hm f ω + cubicTorusFn k hm g ω := by
  have hLm : 0 < torusMass (2 ^ k) m := by unfold torusMass; positivity
  have hadd := wickSmearedLimit_add_ae hLm (by omega : 1 ≤ 3)
    (measurable_torusEmbed (2 ^ k) f.measurable) (measurable_torusEmbed (2 ^ k) g.measurable)
    f.supNorm_nonneg g.supNorm_nonneg
    (fun y _ => abs_torusEmbed_le _ f.abs_le_supNorm y) (fun y _ => abs_torusEmbed_le _ g.abs_le_supNorm y)
  have heq := wickSmearedLimit_ae_eq_of_ae_test hLm (by omega : 1 ≤ 3)
    (measurable_torusEmbed (2 ^ k) (f + g).measurable)
    ((measurable_torusEmbed (2 ^ k) f.measurable).add (measurable_torusEmbed (2 ^ k) g.measurable))
    (f + g).supNorm_nonneg (add_nonneg f.supNorm_nonneg g.supNorm_nonneg)
    (fun y _ => abs_torusEmbed_le _ (f + g).abs_le_supNorm y)
    (fun y _ => (abs_add_le _ _).trans (add_le_add (abs_torusEmbed_le _ f.abs_le_supNorm y) (abs_torusEmbed_le _ g.abs_le_supNorm y)))
    (Eventually.of_forall fun y => by unfold torusEmbed; simp only [TestFnR2.add_toFun, Pi.add_apply])
  filter_upwards [wickSmeared3LimitRep_ae_eq (torusMass (2 ^ k) m) hLm (measurable_torusEmbed (2 ^ k) (f + g).measurable) _ _,
    hadd, wickSmeared3LimitRep_ae_eq (torusMass (2 ^ k) m) hLm (measurable_torusEmbed (2 ^ k) f.measurable) _ _,
    wickSmeared3LimitRep_ae_eq (torusMass (2 ^ k) m) hLm (measurable_torusEmbed (2 ^ k) g.measurable) _ _] with ω h1 h2 h3 h4
  unfold cubicTorusFn cubicTorus; rw [h1, heq, h2, h3, h4]; ring

theorem cubicTorusFn_sub_ae (k : ℕ) {m : ℝ} (hm : 0 < m) (f g : TestFnR2) :
    cubicTorusFn k hm (f - g) =ᵐ[torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm]
      fun ω => cubicTorusFn k hm f ω - cubicTorusFn k hm g ω := by
  have hfg : f - g = f + (-1 : ℝ) • g := by ext x; simp [sub_eq_add_neg]
  rw [hfg]
  filter_upwards [cubicTorusFn_add_ae k hm f ((-1 : ℝ) • g), cubicTorusFn_smul_ae k hm (-1) g] with ω h1 h2
  rw [h1, h2]; ring

/-! ### 2. Homogeneous Volume-Uniform Moment Bounds for `φ` and `:φ³:` -/

/-- Explicit `k`-independent moment constant for `|φ(f)|^n` on `[-R, R]²`. -/
def phiMomentConst (m lam : ℝ) (R n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (2 * (Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((((2 * R) ^ 2 : ℝ) / m) ^ 2)))

/-- Explicit `k`-independent moment constant for `|:φ³:(g)|^n` on `[-R, R]²`. -/
def cubicMomentConst (m lam : ℝ) (R n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (neuExpBound m lam (((2 * R) ^ 2 : ℝ)) + neuExpBound m lam (-(((2 * R) ^ 2 : ℝ))))

theorem phiMomentConst_nonneg (m lam : ℝ) (R n : ℕ) : 0 ≤ phiMomentConst m lam R n := by
  unfold phiMomentConst; positivity

theorem cubicMomentConst_nonneg (m lam : ℝ) (R n : ℕ) : 0 ≤ cubicMomentConst m lam R n := by
  unfold cubicMomentConst
  exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (neuExpBound_pos _ _ _).le (neuExpBound_pos _ _ _).le)

private lemma abs_pow_le_factorial_mul_exp (n : ℕ) (x : ℝ) :
    |x| ^ n ≤ (n.factorial : ℝ) * (Real.exp x + Real.exp (-x)) := by
  have h1 : |x| ^ n / (n.factorial : ℝ) ≤ Real.exp |x| := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n
  have h2 : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact (div_le_iff₀ hfac).mp (h1.trans h2) |>.trans_eq (mul_comm _ _)

private lemma abs_prod_le_sum_pow {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    |∏ i : Fin n, a i| ≤ ∑ i : Fin n, |a i| ^ n := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => |a i|) hne
  rw [Finset.abs_prod]
  calc ∏ i : Fin n, |a i| ≤ ∏ _i : Fin n, |a j| := Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i hi => hj i hi)
    _ = |a j| ^ n := by simp
    _ ≤ ∑ i : Fin n, |a i| ^ n :=
        Finset.single_le_sum (f := fun i : Fin n => |a i| ^ n) (fun i _ => pow_nonneg (abs_nonneg _) n) (Finset.mem_univ j)

theorem phiTorusFn_moment_le {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (f : TestFnR2) (hf : f.SupportedIn R) (n : ℕ) :
    Integrable (fun ω => |phiTorusFn k hm f ω| ^ n) (torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le) ∧
      ∫ ω, |phiTorusFn k hm f ω| ^ n ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le ≤
        phiMomentConst m lam R n * f.supNorm ^ n := by
  let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le
  rcases eq_or_lt_of_le f.supNorm_nonneg with hM0 | hMpos
  · have hf0 : ∀ x, f.toFun x = 0 := (TestFnR2.supNorm_eq_zero_iff f).mp hM0.symm
    have hzero : phiTorusFn k hm f =ᵐ[μ] fun _ => (0 : ℝ) := by
      have hsm := phiTorusFn_smul_ae k hm 0 f
      rw [show (0 : ℝ) • f = f by ext x; rw [TestFnR2.smul_toFun, zero_mul, hf0 x]] at hsm
      exact ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le (hsm.mono fun ω hω => by dsimp only at hω; linarith)
    have hae : (fun ω => |phiTorusFn k hm f ω| ^ n) =ᵐ[μ] fun _ => (0 : ℝ) ^ n :=
      hzero.mono fun ω hω => by simp [hω]
    refine ⟨(integrable_const ((0 : ℝ) ^ n)).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul, ← hM0]
    cases n with
    | zero =>
      simp only [pow_zero, mul_one]; unfold phiMomentConst; simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
      have h1 : 1 ≤ neuExpBound m (2 * lam) 0 := by
        unfold neuExpBound nelsonExpBound
        exact le_add_of_le_of_nonneg (Real.one_le_exp (by have := neuLogConst_pos hm (by positivity : 0 < 2 * lam) 0; positivity))
          (tsum_nonneg fun _ => by positivity)
      have hsq : 1 ≤ Real.sqrt (neuExpBound m (2 * lam) 0) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
      have hex : 1 ≤ Real.exp ((((2 * R) ^ 2 : ℝ) / m) ^ 2) := Real.one_le_exp (sq_nonneg _)
      nlinarith
    | succ d => simp
  · let f₁ : TestFnR2 := f.supNorm⁻¹ • f
    have hf₁_supp : f₁.SupportedIn R := TestFnR2.supportedIn_smul _ hf
    have hf₁_bd : ∀ x, |f₁.toFun x| ≤ 1 := fun x => by
      dsimp only [f₁]; rw [TestFnR2.smul_toFun, abs_mul, abs_of_pos (inv_pos.mpr hMpos)]
      exact (mul_le_mul_of_nonneg_left (f.abs_le_supNorm x) (inv_pos.mpr hMpos).le).trans (by rw [inv_mul_cancel₀ hMpos.ne'])
    have hf₁_sn : f₁.supNorm ≤ 1 := f₁.supNorm_le hf₁_bd
    have hpos_exp := torus_exp_phi_uniform_le hR hk hm hlam f₁.measurable f₁.supNorm_nonneg f₁.abs_le_supNorm hf₁_supp
    have hneg_exp := torus_exp_phi_uniform_le hR hk hm hlam (-f₁).measurable (-f₁).supNorm_nonneg (-f₁).abs_le_supNorm
      (fun x hx => by simp [hf₁_supp x hx])
    have hneg_ae : phiTorusFn k hm (-f₁) =ᵐ[μ] fun ω => -phiTorusFn k hm f₁ ω := by
      have : -f₁ = (-1 : ℝ) • f₁ := by ext x; simp
      rw [this]; exact ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le ((phiTorusFn_smul_ae k hm (-1) f₁).mono fun ω hω => by linarith)
    have hsc_ae : phiTorusFn k hm f =ᵐ[μ] fun ω => f.supNorm * phiTorusFn k hm f₁ ω := by
      have : f = f.supNorm • f₁ := by ext x; dsimp [f₁]; rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
      conv_lhs => rw [this]
      exact ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le (phiTorusFn_smul_ae k hm f.supNorm f₁)
    have hpos_int : Integrable (fun ω => Real.exp (phiTorusFn k hm f₁ ω)) μ := hpos_exp.1
    have hneg_int : Integrable (fun ω => Real.exp (-phiTorusFn k hm f₁ ω)) μ :=
      hneg_exp.1.congr (hneg_ae.mono fun ω hω => by dsimp only [phiTorusFn] at hω ⊢; rw [hω])
    have hdom_int : Integrable (fun ω => f.supNorm ^ n * ((n.factorial : ℝ) * (Real.exp (phiTorusFn k hm f₁ ω) + Real.exp (-phiTorusFn k hm f₁ ω)))) μ :=
      ((hpos_int.add hneg_int).const_mul (n.factorial : ℝ)).const_mul (f.supNorm ^ n)
    have hpt : ∀ᵐ ω ∂μ, ‖|phiTorusFn k hm f ω| ^ n‖ ≤ f.supNorm ^ n * ((n.factorial : ℝ) * (Real.exp (phiTorusFn k hm f₁ ω) + Real.exp (-phiTorusFn k hm f₁ ω))) := by
      filter_upwards [hsc_ae] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) n), hω, abs_mul, abs_of_pos hMpos, mul_pow]
      exact mul_le_mul_of_nonneg_left (abs_pow_le_factorial_mul_exp n _) (pow_nonneg hMpos.le n)
    have hint : Integrable (fun ω => |phiTorusFn k hm f ω| ^ n) μ :=
      hdom_int.mono' ((measurable_phiTorusFn k hm f).abs.pow_const n).aestronglyMeasurable hpt
    refine ⟨hint, ?_⟩
    have hsn_neg : (-f₁).supNorm = f₁.supNorm := by
      have : -f₁ = (-1 : ℝ) • f₁ := by ext x; simp
      rw [this, TestFnR2.supNorm_smul]; simp
    have hmono_exp : ∀ (M' : ℝ), 0 ≤ M' → M' ≤ 1 →
        Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((((2 * R) ^ 2 : ℝ) * M' / m) ^ 2) ≤
        Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((((2 * R) ^ 2 : ℝ) / m) ^ 2) := fun M' hM'0 hM'1 =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hM'1) hm.le) 2)) (Real.sqrt_nonneg _)
    have hbd_pos : ∫ ω, Real.exp (phiTorusFn k hm f₁ ω) ∂μ ≤
        Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((((2 * R) ^ 2 : ℝ) / m) ^ 2) :=
      hpos_exp.2.trans (hmono_exp _ f₁.supNorm_nonneg hf₁_sn)
    have hbd_neg : ∫ ω, Real.exp (-phiTorusFn k hm f₁ ω) ∂μ ≤
        Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((((2 * R) ^ 2 : ℝ) / m) ^ 2) := by
      have hneg_eq : ∫ ω, Real.exp (phiTorusFn k hm (-f₁) ω) ∂μ = ∫ ω, Real.exp (-phiTorusFn k hm f₁ ω) ∂μ :=
        integral_congr_ae (hneg_ae.mono fun ω hω => by dsimp only at hω ⊢; rw [hω])
      rw [← hneg_eq]; exact hneg_exp.2.trans (by rw [hsn_neg]; exact hmono_exp _ f₁.supNorm_nonneg hf₁_sn)
    calc ∫ ω, |phiTorusFn k hm f ω| ^ n ∂μ
        ≤ ∫ ω, f.supNorm ^ n * ((n.factorial : ℝ) * (Real.exp (phiTorusFn k hm f₁ ω) + Real.exp (-phiTorusFn k hm f₁ ω))) ∂μ :=
          integral_mono_ae hint hdom_int (hpt.mono fun ω hω => by rwa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) n)] at hω)
      _ = f.supNorm ^ n * ((n.factorial : ℝ) * (∫ ω, Real.exp (phiTorusFn k hm f₁ ω) ∂μ + ∫ ω, Real.exp (-phiTorusFn k hm f₁ ω) ∂μ)) := by
          rw [integral_const_mul, integral_const_mul, integral_add hpos_int hneg_int]
      _ ≤ f.supNorm ^ n * ((n.factorial : ℝ) * (2 * (Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((((2 * R) ^ 2 : ℝ) / m) ^ 2)))) := by
          gcongr; linarith
      _ = phiMomentConst m lam R n * f.supNorm ^ n := by unfold phiMomentConst; ring

theorem cubicTorusFn_moment_le {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (g : TestFnR2) (hg : g.SupportedIn R) (n : ℕ) :
    Integrable (fun ω => |cubicTorusFn k hm g ω| ^ n) (torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le) ∧
      ∫ ω, |cubicTorusFn k hm g ω| ^ n ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le ≤
        cubicMomentConst m lam R n * g.supNorm ^ n := by
  let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le
  rcases eq_or_lt_of_le g.supNorm_nonneg with hM0 | hMpos
  · have hg0 : ∀ x, g.toFun x = 0 := (TestFnR2.supNorm_eq_zero_iff g).mp hM0.symm
    have hzero : cubicTorusFn k hm g =ᵐ[μ] fun _ => (0 : ℝ) := by
      have hsm := cubicTorusFn_smul_ae k hm 0 g
      rw [show (0 : ℝ) • g = g by ext x; rw [TestFnR2.smul_toFun, zero_mul, hg0 x]] at hsm
      exact ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le (hsm.mono fun ω hω => by dsimp only at hω; linarith)
    have hae : (fun ω => |cubicTorusFn k hm g ω| ^ n) =ᵐ[μ] fun _ => (0 : ℝ) ^ n :=
      hzero.mono fun ω hω => by simp [hω]
    refine ⟨(integrable_const ((0 : ℝ) ^ n)).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul, ← hM0]
    cases n with
    | zero =>
      simp only [pow_zero, mul_one]; unfold cubicMomentConst; simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
      have h1 : 1 ≤ neuExpBound m lam (((2 * R) ^ 2 : ℝ)) := by
        unfold neuExpBound nelsonExpBound
        exact le_add_of_le_of_nonneg (Real.one_le_exp (by have := neuLogConst_pos hm hlam (((2 * R) ^ 2 : ℝ)); positivity))
          (tsum_nonneg fun _ => by positivity)
      linarith [neuExpBound_pos m lam (-(((2 * R) ^ 2 : ℝ)))]
    | succ d => simp
  · have hpos := torus_exp_cubic_uniform_le hR hk hm hlam g.supNorm⁻¹ g.measurable g.supNorm_nonneg g.abs_le_supNorm hg
    have hneg := torus_exp_cubic_uniform_le hR hk hm hlam (-g.supNorm⁻¹) g.measurable g.supNorm_nonneg g.abs_le_supNorm hg
    have hpos_int : Integrable (fun ω => Real.exp (g.supNorm⁻¹ * cubicTorusFn k hm g ω)) μ := hpos.1
    have hneg_int : Integrable (fun ω => Real.exp (-g.supNorm⁻¹ * cubicTorusFn k hm g ω)) μ := hneg.1
    have hdom_int : Integrable (fun ω => g.supNorm ^ n * ((n.factorial : ℝ) *
        (Real.exp (g.supNorm⁻¹ * cubicTorusFn k hm g ω) + Real.exp (-g.supNorm⁻¹ * cubicTorusFn k hm g ω)))) μ :=
      ((hpos_int.add hneg_int).const_mul (n.factorial : ℝ)).const_mul (g.supNorm ^ n)
    have hpt : ∀ ω, |cubicTorusFn k hm g ω| ^ n ≤ g.supNorm ^ n * ((n.factorial : ℝ) *
        (Real.exp (g.supNorm⁻¹ * cubicTorusFn k hm g ω) + Real.exp (-g.supNorm⁻¹ * cubicTorusFn k hm g ω))) := fun ω => by
      have hmul : |cubicTorusFn k hm g ω| ^ n = g.supNorm ^ n * |g.supNorm⁻¹ * cubicTorusFn k hm g ω| ^ n := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hMpos), mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hMpos.ne', one_pow, one_mul]
      rw [hmul]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hMpos.le n)
      simpa only [neg_mul] using abs_pow_le_factorial_mul_exp n (g.supNorm⁻¹ * cubicTorusFn k hm g ω)
    have hint : Integrable (fun ω => |cubicTorusFn k hm g ω| ^ n) μ :=
      hdom_int.mono' ((measurable_cubicTorusFn k hm g).abs.pow_const n).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) n)]; exact hpt ω)
    refine ⟨hint, ?_⟩
    have hc1 : g.supNorm⁻¹ * ((2 * R) ^ 2 : ℝ) * g.supNorm = ((2 * R) ^ 2 : ℝ) := by field_simp [hMpos.ne']
    have hc2 : -g.supNorm⁻¹ * ((2 * R) ^ 2 : ℝ) * g.supNorm = -(((2 * R) ^ 2 : ℝ)) := by field_simp [hMpos.ne']
    calc ∫ ω, |cubicTorusFn k hm g ω| ^ n ∂μ
        ≤ ∫ ω, g.supNorm ^ n * ((n.factorial : ℝ) *
            (Real.exp (g.supNorm⁻¹ * cubicTorusFn k hm g ω) + Real.exp (-g.supNorm⁻¹ * cubicTorusFn k hm g ω))) ∂μ :=
          integral_mono hint hdom_int hpt
      _ = g.supNorm ^ n * ((n.factorial : ℝ) *
            (∫ ω, Real.exp (g.supNorm⁻¹ * cubicTorusFn k hm g ω) ∂μ + ∫ ω, Real.exp (-g.supNorm⁻¹ * cubicTorusFn k hm g ω) ∂μ)) := by
          rw [integral_const_mul, integral_const_mul, integral_add hpos_int hneg_int]
      _ ≤ g.supNorm ^ n * ((n.factorial : ℝ) *
            (neuExpBound m lam (((2 * R) ^ 2 : ℝ)) + neuExpBound m lam (-(((2 * R) ^ 2 : ℝ))))) := by
          gcongr; · exact hpos.2.trans_eq (by rw [hc1])
          · exact hneg.2.trans_eq (by rw [hc2])
      _ = cubicMomentConst m lam R n * g.supNorm ^ n := by unfold cubicMomentConst; ring

/-! ### 3. Torus Schwinger Definitions, Uniform Bounds, and General `L²` Cauchy–Schwarz -/

/-- `n`-point Schwinger function `S^{(n)}_{T²_{2^k}}(f_0, ..., f_{n-1})`. -/
def torusSchwinger (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) (f : Fin n → TestFnR2) : ℝ :=
  ∫ ω, (∏ i : Fin n, phiTorusFn k hm (f i) ω) ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le

/-- Cubic-linear Schwinger correlation `⟨:φ³:(f) φ(g)⟩_{T²_{2^k}}`. -/
def torusCubic1 (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (f g : TestFnR2) : ℝ :=
  ∫ ω, cubicTorusFn k hm f ω * phiTorusFn k hm g ω ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le

/-- Cubic-triple-linear Schwinger correlation `⟨:φ³:(f) φ(g)³⟩_{T²_{2^k}}`. -/
def torusCubic3 (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (f g : TestFnR2) : ℝ :=
  ∫ ω, cubicTorusFn k hm f ω * (phiTorusFn k hm g ω) ^ 3 ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le

/-- Cubic-squared Schwinger correlation `⟨:φ³:(f)²⟩_{T²_{2^k}}`. -/
def torusCubicSq (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (f : TestFnR2) : ℝ :=
  ∫ ω, (cubicTorusFn k hm f ω) ^ 2 ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le

theorem integrable_prod_phiTorusFn {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (f : Fin n → TestFnR2)
    (hf : ∀ i, (f i).SupportedIn R) :
    Integrable (fun ω => ∏ i : Fin n, phiTorusFn k hm (f i) ω)
      (torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le) := by
  cases n with
  | zero => simp
  | succ d =>
    refine (integrable_finsetSum Finset.univ fun i _ =>
      (phiTorusFn_moment_le hR hk hm hlam (f i) (hf i) (d + 1)).1).mono'
      (Finset.measurable_prod Finset.univ fun i _ => measurable_phiTorusFn k hm (f i)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_prod_le_sum_pow (Nat.succ_pos d) fun i => phiTorusFn k hm (f i) ω)

theorem torusSchwinger_abs_le {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (f : Fin n → TestFnR2)
    (hf : ∀ i, (f i).SupportedIn R) :
    |torusSchwinger k hm hlam n f| ≤
      if n = 0 then 1 else phiMomentConst m lam R n * ∑ i : Fin n, (f i).supNorm ^ n := by
  cases n with
  | zero => simp [torusSchwinger, probReal_univ]
  | succ d =>
    rw [if_neg (Nat.succ_ne_zero d)]
    let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le
    have hint := integrable_prod_phiTorusFn hR hk hm hlam f hf
    have hdom := integrable_finsetSum Finset.univ fun i : Fin (d + 1) => fun _ =>
      (phiTorusFn_moment_le hR hk hm hlam (f i) (hf i) (d + 1)).1
    calc |∫ ω, (∏ i : Fin (d + 1), phiTorusFn k hm (f i) ω) ∂μ|
        ≤ ∫ ω, |∏ i : Fin (d + 1), phiTorusFn k hm (f i) ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, ∑ i : Fin (d + 1), |phiTorusFn k hm (f i) ω| ^ (d + 1) ∂μ :=
          integral_mono hint.abs hdom fun ω => abs_prod_le_sum_pow (Nat.succ_pos d) _
      _ = ∑ i : Fin (d + 1), ∫ ω, |phiTorusFn k hm (f i) ω| ^ (d + 1) ∂μ :=
          integral_finsetSum Finset.univ fun i _ => (phiTorusFn_moment_le hR hk hm hlam (f i) (hf i) (d + 1)).1
      _ ≤ ∑ i : Fin (d + 1), phiMomentConst m lam R (d + 1) * (f i).supNorm ^ (d + 1) :=
          Finset.sum_le_sum fun i _ => (phiTorusFn_moment_le hR hk hm hlam (f i) (hf i) (d + 1)).2
      _ = phiMomentConst m lam R (d + 1) * ∑ i : Fin (d + 1), (f i).supNorm ^ (d + 1) := by rw [Finset.mul_sum]

theorem integrable_mul_abs_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {p q : ℕ} (hX_m : Measurable X) (hY_m : Measurable Y)
    (hX : Integrable (fun ω => |X ω| ^ (p + q)) μ) (hY : Integrable (fun ω => |Y ω| ^ (p + q)) μ) :
    Integrable (fun ω => |X ω| ^ p * |Y ω| ^ q) μ := by
  refine (hX.add hY).mono' ((hX_m.abs.pow_const p).mul (hY_m.abs.pow_const q)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) p) (pow_nonneg (abs_nonneg _) q))]
  rcases le_total |X ω| |Y ω| with hle | hle
  · calc |X ω| ^ p * |Y ω| ^ q ≤ |Y ω| ^ p * |Y ω| ^ q :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle p) (pow_nonneg (abs_nonneg _) q)
      _ = |Y ω| ^ (p + q) := (pow_add _ p q).symm
      _ ≤ |X ω| ^ (p + q) + |Y ω| ^ (p + q) := le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
  · calc |X ω| ^ p * |Y ω| ^ q ≤ |X ω| ^ p * |X ω| ^ q :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hle q) (pow_nonneg (abs_nonneg _) p)
      _ = |X ω| ^ (p + q) := (pow_add _ p q).symm
      _ ≤ |X ω| ^ (p + q) + |Y ω| ^ (p + q) := le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)

theorem integrable_mul_of_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX_m : Measurable X) (hY_m : Measurable Y)
    (hX : Integrable (fun ω => |X ω| ^ 2) μ) (hY : Integrable (fun ω => |Y ω| ^ 2) μ) :
    Integrable (fun ω => X ω * Y ω) μ := by
  have h1 := integrable_mul_abs_pow (p := 1) (q := 1) hX_m hY_m hX hY
  exact h1.mono' (hX_m.mul hY_m).aestronglyMeasurable (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_mul]; simp only [pow_one, le_refl])

theorem integral_mul_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX_m : Measurable X) (hY_m : Measurable Y)
    (hX : Integrable (fun ω => X ω ^ 2) μ) (hY : Integrable (fun ω => Y ω ^ 2) μ) :
    (∫ ω, X ω * Y ω ∂μ) ^ 2 ≤ (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ) := by
  have hX' : Integrable (fun ω => |X ω| ^ 2) μ := by simpa only [sq_abs] using hX
  have hY' : Integrable (fun ω => |Y ω| ^ 2) μ := by simpa only [sq_abs] using hY
  have hXY : Integrable (fun ω => X ω * Y ω) μ := integrable_mul_of_sq hX_m hY_m hX' hY'
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ ω, X ω ^ 2 ∂μ) + 2 * t * (∫ ω, X ω * Y ω ∂μ) + (∫ ω, Y ω ^ 2 ∂μ) := fun t => by
    have hnn : 0 ≤ ∫ ω, (t * X ω + Y ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun ω => (t * X ω + Y ω) ^ 2) = fun ω => (t ^ 2 * X ω ^ 2 + (2 * t) * (X ω * Y ω)) + Y ω ^ 2 :=
      funext fun ω => by ring
    have h12 : Integrable (fun ω => t ^ 2 * X ω ^ 2 + (2 * t) * (X ω * Y ω)) μ :=
      (hX.const_mul (t ^ 2)).add (hXY.const_mul (2 * t))
    rw [hexp, integral_add h12 hY, integral_add (hX.const_mul (t ^ 2)) (hXY.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hA : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * (∫ ω, X ω * Y ω ∂μ) + (∫ ω, Y ω ^ 2 ∂μ) := fun t => by
      have := hquad t; rw [← hA0, mul_zero, zero_add] at this; exact this
    have hb0 : ∫ ω, X ω * Y ω ∂μ = 0 := by
      by_contra hne
      have := hlin (-(∫ ω, Y ω ^ 2 ∂μ + 1) / (2 * ∫ ω, X ω * Y ω ∂μ))
      have hcancel : 2 * (-(∫ ω, Y ω ^ 2 ∂μ + 1) / (2 * ∫ ω, X ω * Y ω ∂μ)) * ∫ ω, X ω * Y ω ∂μ =
          -(∫ ω, Y ω ^ 2 ∂μ + 1) := by field_simp [hne]
      linarith
    rw [hb0, zero_pow (by norm_num), ← hA0, zero_mul]
  · have hmin := hquad (-(∫ ω, X ω * Y ω ∂μ) / (∫ ω, X ω ^ 2 ∂μ))
    have hrew : (-(∫ ω, X ω * Y ω ∂μ) / (∫ ω, X ω ^ 2 ∂μ)) ^ 2 * (∫ ω, X ω ^ 2 ∂μ) +
        2 * (-(∫ ω, X ω * Y ω ∂μ) / (∫ ω, X ω ^ 2 ∂μ)) * (∫ ω, X ω * Y ω ∂μ) + (∫ ω, Y ω ^ 2 ∂μ) =
        ((∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ) - (∫ ω, X ω * Y ω ∂μ) ^ 2) / (∫ ω, X ω ^ 2 ∂μ) := by
      field_simp [hApos.ne']; ring
    rw [hrew] at hmin
    have := (div_nonneg_iff.mp hmin).resolve_right (fun h => not_le_of_gt hApos h.2)
    linarith [this.1]

end

end EverythingIsALie.Bridge.Phi42D
