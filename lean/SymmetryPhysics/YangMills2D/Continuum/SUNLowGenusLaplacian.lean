/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.Continuum.SUNGenusContinuumLimit

/-!
# Uniform Plaquette Character Bounds for All-`N` (`N ≥ 2`), Low-Genus (`g = 0, 1`) 2D `SU(N)` Limits

Establishes the representation-side analytic estimates needed to extend the all-`N` (`N ≥ 2`)
Wilson-to-continuum partition function limit from `g ≥ 2` (`SUNGenusContinuumLimit`) down to the
sphere (`g = 0`) and torus (`g = 1`):

1. **Large-Casimir Laplacian integration-by-parts bound (`abs_suNPlaqCharRatioReal_le_casimir_div`):**
   combining `integral_suNGroupLaplacian_mul`, `suNGroupLaplacian_suN_char`, and the exact all-`N`
   Schwinger–Dyson identity `suN_plaq_schwinger_dyson`, proves
   `|suNPlaqCharRatioReal N hN lam (N * κ)| ≤ (N² - 1) * κ / suNCasimir N lam.val`
   for every `N ≥ 2`, `κ > 0`, and nontrivial `lam ≠ 0`.
2. **Uniform-in-`λ` near-identity character two-sided bound (`suN_char_re_uniform_band`):**
   refines the third-order torus Taylor expansion of `SUNCharQuadraticApprox` with explicit `λ`-free
   constants so that on a uniform neighborhood `D(U) ≤ suNUniformBandRadius N / κ`, every
   representation with `suNCasimir N lam.val ≤ 2 * (N² - 1) * κ` satisfies
   `(C₂(λ) / (N² - 1)) * D(U) ≤ 1 - Re χ_λ(U) / d_λ ≤ 1 / 2`.
-/

namespace SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie

open scoped BigOperators Matrix Real ENNReal
open MeasureTheory Filter Topology LieAlgebra LieModule
open SymmetryPhysics.Lie SymmetryPhysics.Lie.SUNRepBridge
open SymmetryPhysics.LatticeGauge.SUND4 SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.YangMills2D.FierzIdentities
open SymmetryPhysics.YangMills2D.LieGroupHeatEquation
open SymmetryPhysics.YangMills2D.GrossWittenWadia

noncomputable section

/-! ### 1. Large-Casimir Laplacian Integration-by-Parts Bound -/

private lemma hasDerivAt_suNExp_entry_at {N : ℕ} (a : SUNGenIdx N) (s : ℝ) (i j : Fin N) :
    HasDerivAt (fun t : ℝ => (suNExp N a t).1 i j)
      (((suNExp N a s).1 * (Complex.I • suNGen N a)) i j) s := by
  have hshift (t : ℝ) : (suNExp N a t).1 i j =
      ∑ k : Fin N, (suNExp N a s).1 i k * (suNExp N a (t - s)).1 k j := by
    have hmul : suNExp N a t = suNExp N a s * suNExp N a (t - s) := by
      rw [← suNExp_add N a, add_sub_cancel]
    rw [hmul]; rfl
  simp_rw [hshift]
  have h0 (k : Fin N) : HasDerivAt (fun t : ℝ => (suNExp N a (t - s)).1 k j)
      ((Complex.I • suNGen N a) k j) s := by
    have hsub : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
    have h := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t - s) s
      (show HasDerivAt (fun u : ℝ => (suNExp N a u).1 k j)
        ((Complex.I • suNGen N a) k j) ((fun t : ℝ => t - s) s) by simpa using hasDerivAt_suNExp_zero N a k j).hasFDerivAt
      hsub
    exact h.congr_deriv (by simp)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (h0 k).const_mul ((suNExp N a s).1 i k)
  exact hsum.congr_deriv (by simp [Matrix.mul_apply])

private lemma hasDerivAt_suNReTr_exp {N : ℕ} (a : SUNGenIdx N) (U : CompactSU N) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ((U * suNExp N a t).1.trace).re)
      (-((suNGen N a * (U * suNExp N a s).1).trace).im) s := by
  have hent (i j : Fin N) : HasDerivAt (fun t : ℝ => (U * suNExp N a t).1 i j)
      (((U * suNExp N a s).1 * (Complex.I • suNGen N a)) i j) s := by
    change HasDerivAt (fun t : ℝ => ∑ k : Fin N, U.1 i k * (suNExp N a t).1 k j) _ s
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (hasDerivAt_suNExp_entry_at a s k j).const_mul (U.1 i k)
    refine hsum.congr_deriv ?_
    change ∑ k : Fin N, U.1 i k * ((suNExp N a s).1 * (Complex.I • suNGen N a)) k j =
      ((U.1 * (suNExp N a s).1) * (Complex.I • suNGen N a)) i j
    rw [Matrix.mul_assoc]; simp only [Matrix.mul_apply]
  have htr : HasDerivAt (fun t : ℝ => (U * suNExp N a t).1.trace)
      (((U * suNExp N a s).1 * (Complex.I • suNGen N a)).trace) s :=
    HasDerivAt.fun_sum fun i _ => hent i i
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s htr
  refine hre.congr_deriv ?_
  change (((U * suNExp N a s).1 * (Complex.I • suNGen N a)).trace).re = _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
  simp [Complex.mul_re]

private lemma hasDerivAt_suNImTr_exp {N : ℕ} (a : SUNGenIdx N) (U : CompactSU N) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ((suNGen N a * (U * suNExp N a t).1).trace).im)
      (((suNGen N a * suNGen N a * (U * suNExp N a s).1).trace).re) s := by
  have hent (i j : Fin N) : HasDerivAt (fun t : ℝ => (suNGen N a * (U * suNExp N a t).1) i j)
      ((suNGen N a * (U * suNExp N a s).1 * (Complex.I • suNGen N a)) i j) s := by
    have hmul (t : ℝ) : (suNGen N a * (U * suNExp N a t).1) i j =
        ∑ k : Fin N, (suNGen N a * U.1) i k * (suNExp N a t).1 k j := by
      rw [show (U * suNExp N a t).1 = U.1 * (suNExp N a t).1 from rfl, ← Matrix.mul_assoc]
      simp [Matrix.mul_apply]
    simp_rw [hmul]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (hasDerivAt_suNExp_entry_at a s k j).const_mul ((suNGen N a * U.1) i k)
    refine hsum.congr_deriv ?_
    change ((suNGen N a * U.1) * ((suNExp N a s).1 * (Complex.I • suNGen N a))) i j =
      (suNGen N a * (U.1 * (suNExp N a s).1) * (Complex.I • suNGen N a)) i j
    simp only [Matrix.mul_assoc]
  have htr : HasDerivAt (fun t : ℝ => (suNGen N a * (U * suNExp N a t).1).trace)
      ((suNGen N a * (U * suNExp N a s).1 * (Complex.I • suNGen N a)).trace) s :=
    HasDerivAt.fun_sum fun i _ => hent i i
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s htr
  refine him.congr_deriv ?_
  change ((suNGen N a * (U * suNExp N a s).1 * (Complex.I • suNGen N a)).trace).im = _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [Complex.mul_im]

private lemma suNGroupLaplacian_boltzmann {N : ℕ} (hN : 1 ≤ N) (κ : ℝ) (U : CompactSU N) :
    suNGroupLaplacian N (fun W : CompactSU N => (Real.exp (κ * (W.1.trace).re) : ℂ)) U =
      ((Real.exp (κ * (U.1.trace).re) *
        (κ ^ 2 * (∑ a : SUNGenIdx N, ((suNGen N a * U.1).trace).im ^ 2) -
          κ * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * (U.1.trace).re) : ℝ) : ℂ) := by
  let f : CompactSU N → ℂ := fun W => (Real.exp (κ * (W.1.trace).re) : ℂ)
  let f1 (a : SUNGenIdx N) (W : CompactSU N) : ℂ :=
    ((-(κ * Real.exp (κ * (W.1.trace).re) * ((suNGen N a * W.1).trace).im) : ℝ) : ℂ)
  let f2 (a : SUNGenIdx N) (W : CompactSU N) : ℂ :=
    ((Real.exp (κ * (W.1.trace).re) *
      (κ ^ 2 * ((suNGen N a * W.1).trace).im ^ 2 -
        κ * ((suNGen N a * suNGen N a * W.1).trace).re) : ℝ) : ℂ)
  have hd1 (a : SUNGenIdx N) (W : CompactSU N) (s : ℝ) :
      HasDerivAt (fun t => f (W * suNExp N a t)) (f1 a (W * suNExp N a s)) s := by
    have hr : HasDerivAt (fun t : ℝ => Real.exp (κ * ((W * suNExp N a t).1.trace).re))
        (-(κ * Real.exp (κ * ((W * suNExp N a s).1.trace).re) *
          ((suNGen N a * (W * suNExp N a s).1).trace).im)) s :=
      (((hasDerivAt_suNReTr_exp a W s).const_mul κ).exp).congr_deriv (by ring)
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hr
  have hd2 (a : SUNGenIdx N) (W : CompactSU N) (s : ℝ) :
      HasDerivAt (fun t => f1 a (W * suNExp N a t)) (f2 a (W * suNExp N a s)) s := by
    have he : HasDerivAt (fun t : ℝ => Real.exp (κ * ((W * suNExp N a t).1.trace).re))
        (-(κ * Real.exp (κ * ((W * suNExp N a s).1.trace).re) *
          ((suNGen N a * (W * suNExp N a s).1).trace).im)) s :=
      (((hasDerivAt_suNReTr_exp a W s).const_mul κ).exp).congr_deriv (by ring)
    have hr : HasDerivAt (fun t : ℝ => -(κ * Real.exp (κ * ((W * suNExp N a t).1.trace).re) *
        ((suNGen N a * (W * suNExp N a t).1).trace).im))
        (Real.exp (κ * ((W * suNExp N a s).1.trace).re) *
          (κ ^ 2 * ((suNGen N a * (W * suNExp N a s).1).trace).im ^ 2 -
            κ * ((suNGen N a * suNGen N a * (W * suNExp N a s).1).trace).re)) s :=
      (((he.const_mul κ).mul (hasDerivAt_suNImTr_exp a W s)).neg).congr_deriv (by ring)
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hr
  have hL1 (a : SUNGenIdx N) : suNLeftDeriv N a f = f1 a :=
    funext fun W => by simpa [suNLeftDeriv, suNExp_zero] using (hd1 a W 0).deriv
  have hL2 (a : SUNGenIdx N) : suNLeftDeriv N a (suNLeftDeriv N a f) U = f2 a U := by
    rw [hL1 a]; simpa [suNLeftDeriv, suNExp_zero] using (hd2 a U 0).deriv
  change ∑ a : SUNGenIdx N, suNLeftDeriv N a (suNLeftDeriv N a f) U = _
  simp_rw [hL2, f2, ← Complex.ofReal_sum]
  congr 1
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcas : ∑ a : SUNGenIdx N, ((suNGen N a * suNGen N a * U.1).trace).re =
      (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) * (U.1.trace).re := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, suN_fund_casimir hN,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have hcoeff : ((((N : ℂ) ^ 2 - 1) / (2 * (N : ℂ))) : ℂ) =
        (((((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcoeff, Complex.re_ofReal_mul]
  rw [hcas]; ring

/-- **Large-Casimir Laplacian Integration-by-Parts Bound (All `N ≥ 2`, `κ > 0`, `lam ≠ 0`):**
integrating `suNGroupLaplacian` by parts against `exp(κ Re Tr U)` and applying the exact all-`N`
Schwinger–Dyson identity yields
`|suNPlaqCharRatioReal N hN lam (N * κ)| ≤ ((N² - 1) * κ) / suNCasimir N lam.val`. -/
theorem abs_suNPlaqCharRatioReal_le_casimir_div {N : ℕ} (hN : 2 ≤ N) {lam : SUNDomPart N}
    (hne : lam ≠ 0) {κ : ℝ} (hκ : 0 < κ) :
    |suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ)| ≤
      (((N : ℝ) ^ 2 - 1) * κ) / suNCasimir N lam.val := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC_pos : 0 < suNCasimir N lam.val := suNCasimir_pos_of_ne_zero hN hne
  have hd_pos : 0 < suNWeylDimReal N lam.val := suNWeylDimReal_pos lam.antitone
  have hZ_pos : 0 < linkPartition N ((N : ℝ) * κ) := linkPartition_pos N ((N : ℝ) * κ)
  set Z := linkPartition N ((N : ℝ) * κ)
  set d := suNWeylDimReal N lam.val
  let f : CompactSU N → ℂ := fun W => (Real.exp (κ * (W.1.trace).re) : ℂ)
  let g : CompactSU N → ℂ := (suNYM2DSystem N hN).char lam
  let f1 (a : SUNGenIdx N) (W : CompactSU N) : ℂ :=
    ((-(κ * Real.exp (κ * (W.1.trace).re) * ((suNGen N a * W.1).trace).im) : ℝ) : ℂ)
  let f2 (a : SUNGenIdx N) (W : CompactSU N) : ℂ :=
    ((Real.exp (κ * (W.1.trace).re) *
      (κ ^ 2 * ((suNGen N a * W.1).trace).im ^ 2 -
        κ * ((suNGen N a * suNGen N a * W.1).trace).re) : ℝ) : ℂ)
  let g1 (a : SUNGenIdx N) (W : CompactSU N) : ℂ :=
    LinearMap.trace ℂ (SUNIrrepSpace N lam.val)
      (suNGroupIrrep N hN lam.val (lam.dom hN) W *
        LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a))
  let g2 (a : SUNGenIdx N) (W : CompactSU N) : ℂ :=
    LinearMap.trace ℂ (SUNIrrepSpace N lam.val)
      (suNGroupIrrep N hN lam.val (lam.dom hN) W *
        (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a) *
          LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a)))
  have hcont_mat_tr (M : Matrix (Fin N) (Fin N) ℂ) :
      Continuous (fun W : CompactSU N => (M * W.1).trace) := by
    rw [show (fun W : CompactSU N => (M * W.1).trace) =
        fun W => ∑ i : Fin N, ∑ k : Fin N, M i k * W.1 k i from
      funext fun W => by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_suN_entry N k i)
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N)))
  have hf1_cont (a : SUNGenIdx N) : Continuous (f1 a) :=
    Complex.continuous_ofReal.comp ((((Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))).const_mul κ).mul
      (Complex.continuous_im.comp (hcont_mat_tr (suNGen N a)))).neg)
  have hf2_cont (a : SUNGenIdx N) : Continuous (f2 a) :=
    Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))).mul
      ((((Complex.continuous_im.comp (hcont_mat_tr (suNGen N a))).pow 2).const_mul (κ ^ 2)).sub
        ((Complex.continuous_re.comp (hcont_mat_tr (suNGen N a * suNGen N a))).const_mul κ)))
  have hcont_tr_mul (T : Module.End ℂ (SUNIrrepSpace N lam.val)) :
      Continuous (fun W : CompactSU N =>
        LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) W * T)) := by
    let trT : (SUNIrrepSpace N lam.val →L[ℂ] SUNIrrepSpace N lam.val) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun L => LinearMap.trace ℂ _ (L.toLinearMap * T)
          map_add' := fun L₁ L₂ => by
            change LinearMap.trace ℂ _ ((L₁.toLinearMap + L₂.toLinearMap) * T) = _; rw [add_mul, map_add]
          map_smul' := fun c L => by
            change LinearMap.trace ℂ _ ((c • L.toLinearMap) * T) = _; rw [Algebra.smul_mul_assoc, map_smul]; rfl }
    exact trT.continuous.comp (continuous_suNGroupIrrep_clm N hN lam.val (lam.dom hN))
  have hibp := integral_suNGroupLaplacian_mul hf_cont ((suNYM2DSystem N hN).char_cont lam)
    f1 f2 g1 g2 hf1_cont hf2_cont (fun a => hcont_tr_mul _) (fun a => hcont_tr_mul _)
    (fun a W s => by
      have hr : HasDerivAt (fun t : ℝ => Real.exp (κ * ((W * suNExp N a t).1.trace).re))
          (-(κ * Real.exp (κ * ((W * suNExp N a s).1.trace).re) *
            ((suNGen N a * (W * suNExp N a s).1).trace).im)) s :=
        (((hasDerivAt_suNReTr_exp a W s).const_mul κ).exp).congr_deriv (by ring)
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hr)
    (fun a W s => by
      have he : HasDerivAt (fun t : ℝ => Real.exp (κ * ((W * suNExp N a t).1.trace).re))
          (-(κ * Real.exp (κ * ((W * suNExp N a s).1.trace).re) *
            ((suNGen N a * (W * suNExp N a s).1).trace).im)) s :=
        (((hasDerivAt_suNReTr_exp a W s).const_mul κ).exp).congr_deriv (by ring)
      have hr : HasDerivAt (fun t : ℝ => -(κ * Real.exp (κ * ((W * suNExp N a t).1.trace).re) *
          ((suNGen N a * (W * suNExp N a t).1).trace).im))
          (Real.exp (κ * ((W * suNExp N a s).1.trace).re) *
            (κ ^ 2 * ((suNGen N a * (W * suNExp N a s).1).trace).im ^ 2 -
              κ * ((suNGen N a * suNGen N a * (W * suNExp N a s).1).trace).re)) s :=
        (((he.const_mul κ).mul (hasDerivAt_suNImTr_exp a W s)).neg).congr_deriv (by ring)
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hr)
    (fun a W s => hasDerivAt_suN_char_oneParam hN lam (suNExp_zero N a) (suNExp_add N a)
      (hasDerivAt_suNExp_zero N a) W s)
    (fun a W s => hasDerivAt_suN_char_oneParam_second hN lam (suNExp_zero N a) (suNExp_add N a)
      (hasDerivAt_suNExp_zero N a) W s)
  have hrhs_eq : ∫ U : CompactSU N, f U * suNGroupLaplacian N g U ∂(suNHaarMeasure N) =
      -((suNCasimir N lam.val : ℝ) : ℂ) * ((d * Z : ℝ) : ℂ) * (suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ) : ℂ) := by
    simp_rw [show ∀ U, f U * suNGroupLaplacian N g U =
        -((suNCasimir N lam.val : ℝ) : ℂ) * (f U * g U) from fun U => by
      rw [suNGroupLaplacian_suN_char hN lam U]; ring, integral_const_mul]
    have hchr : ∫ U : CompactSU N, f U * g U ∂(suNHaarMeasure N) =
        ((d * Z : ℝ) : ℂ) * (suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ) : ℂ) := by
      have hr := suNPlaqCharRatio_eq_ofReal hN lam ((N : ℝ) * κ)
      rw [suNPlaqCharRatio, show (N : ℝ) * κ / (N : ℝ) = κ by field_simp [hN0]] at hr
      have hmp : MeasurePreserving (MeasurableEquiv.inv (CompactSU N)) (suNHaarMeasure N) (suNHaarMeasure N) :=
        measurePreserving_inv_suN N
      have hstar : ∫ U : CompactSU N, (Real.exp (κ * (U.1.trace).re) : ℂ) * star (g U) ∂(suNHaarMeasure N) =
          ∫ U : CompactSU N, f U * g U ∂(suNHaarMeasure N) := by
        rw [← hmp.integral_comp' (g := fun U : CompactSU N => f U * g U)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        have htr : (U⁻¹.1.trace).re = (U.1.trace).re := by
          have h := linkWeight_inv N 1 U; unfold linkWeight suNReTr at h
          exact mul_left_cancel₀ (one_div_ne_zero hN0) (Real.exp_injective h)
        simp only [MeasurableEquiv.inv_apply, f, g, htr, (suNYM2DSystem N hN).char_inv]
      rw [hstar] at hr
      have hdZ : ((d * Z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hd_pos.ne' hZ_pos.ne')
      rw [Complex.ofReal_mul] at hdZ ⊢
      calc ∫ U : CompactSU N, f U * g U ∂(suNHaarMeasure N)
          = ((d : ℂ) * (Z : ℂ)) * ((1 / ((d : ℂ) * (Z : ℂ))) * ∫ U : CompactSU N, f U * g U ∂(suNHaarMeasure N)) := by
              rw [← mul_assoc, mul_one_div_cancel hdZ, one_mul]
        _ = ((d : ℂ) * (Z : ℂ)) * (suNPlaqCharRatioReal N hN lam ((N : ℝ) * κ) : ℂ) := by rw [hr]
    rw [hchr]; ring
  have hnorm_lhs : ‖∫ U : CompactSU N, suNGroupLaplacian N f U * g U ∂(suNHaarMeasure N)‖ ≤
      d * (((N : ℝ) ^ 2 - 1) * κ * Z) := by
    let S_im (U : CompactSU N) : ℝ := ∑ a : SUNGenIdx N, ((suNGen N a * U.1).trace).im ^ 2
    let c₀ : ℝ := ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))
    have hcont_w : Continuous (fun U : CompactSU N => Real.exp (κ * (U.1.trace).re)) :=
      Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))
    have hcont_Sim : Continuous S_im :=
      continuous_finsetSum _ fun a _ => (Complex.continuous_im.comp (hcont_mat_tr (suNGen N a))).pow 2
    have hint_im : Integrable (fun U : CompactSU N => Real.exp (κ * (U.1.trace).re) * S_im U) (suNHaarMeasure N) :=
      (hcont_w.mul hcont_Sim).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_w : Integrable (fun U : CompactSU N => Real.exp (κ * (U.1.trace).re)) (suNHaarMeasure N) :=
      hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_lap : Integrable (fun U : CompactSU N => suNGroupLaplacian N f U * g U) (suNHaarMeasure N) := by
      have hcont_lap : Continuous (suNGroupLaplacian N f) := by
        rw [show suNGroupLaplacian N f = fun U => ((Real.exp (κ * (U.1.trace).re) *
            (κ ^ 2 * S_im U - κ * c₀ * (U.1.trace).re) : ℝ) : ℂ) from
          funext fun U => suNGroupLaplacian_boltzmann hN1 κ U]
        exact Complex.continuous_ofReal.comp (hcont_w.mul ((hcont_Sim.const_mul _).sub
          ((suNReTr_continuous N).const_mul _)))
      exact (hcont_lap.mul ((suNYM2DSystem N hN).char_cont lam)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hZ_eq : ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) ∂(suNHaarMeasure N) = Z := by
      change ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) ∂(suNHaarMeasure N) =
        ∫ U : CompactSU N, Real.exp (((N : ℝ) * κ / (N : ℝ)) * (U.1.trace).re) ∂(suNHaarMeasure N)
      rw [mul_div_cancel_left₀ _ hN0]
    have hsd : κ * ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) * S_im U ∂(suNHaarMeasure N) ≤
        c₀ * (N : ℝ) * Z := by
      have h := (suN_plaq_schwinger_dyson hN1 κ).symm
      change κ * ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) * S_im U ∂(suNHaarMeasure N) =
        c₀ * ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) * (U.1.trace).re ∂(suNHaarMeasure N) at h
      rw [h]
      have hc0_nn : 0 ≤ c₀ := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        exact div_nonneg (by nlinarith) (by positivity)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc0_nn
      calc ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) * (U.1.trace).re ∂(suNHaarMeasure N)
          ≤ ∫ U : CompactSU N, (N : ℝ) * Real.exp (κ * (U.1.trace).re) ∂(suNHaarMeasure N) :=
            integral_mono ((hcont_w.mul (suNReTr_continuous N)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) (hint_w.const_mul _) fun U => by
              have hle : (U.1.trace).re ≤ (N : ℝ) := (abs_le.mp (abs_suNReTr_le N U)).2
              exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq (mul_comm _ _)
        _ = (N : ℝ) * Z := by rw [integral_const_mul, hZ_eq]
    calc ‖∫ U : CompactSU N, suNGroupLaplacian N f U * g U ∂(suNHaarMeasure N)‖
        ≤ ∫ U : CompactSU N, ‖suNGroupLaplacian N f U * g U‖ ∂(suNHaarMeasure N) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ U : CompactSU N, d * (κ ^ 2 * (Real.exp (κ * (U.1.trace).re) * S_im U) +
            (κ * c₀ * (N : ℝ)) * Real.exp (κ * (U.1.trace).re)) ∂(suNHaarMeasure N) := by
          refine integral_mono hint_lap.norm
            (((hint_im.const_mul _).add (hint_w.const_mul _)).const_mul d) fun U => ?_
          rw [norm_mul, suNGroupLaplacian_boltzmann hN1 κ U, Complex.norm_real, Real.norm_eq_abs,
            abs_mul, abs_of_pos (Real.exp_pos _)]
          have hch : ‖g U‖ ≤ d := by
            change ‖(suNYM2DSystem N hN).char lam U‖ ≤ suNWeylDimReal N lam.val
            rw [← suNYM2DSystem_dim_cast hN lam]; exact (suNYM2DSystem N hN).char_norm_le lam U
          have hSim_nn : 0 ≤ S_im U := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hc0_nn : 0 ≤ c₀ := by
            have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            exact div_nonneg (by nlinarith) (by positivity)
          have habs : |κ ^ 2 * S_im U - κ * c₀ * (U.1.trace).re| ≤ κ ^ 2 * S_im U + κ * c₀ * (N : ℝ) := by
            calc |κ ^ 2 * S_im U - κ * c₀ * (U.1.trace).re|
                ≤ |κ ^ 2 * S_im U| + |κ * c₀ * (U.1.trace).re| := abs_sub _ _
              _ = κ ^ 2 * S_im U + κ * c₀ * |(U.1.trace).re| := by
                  rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (by positivity)]
              _ ≤ κ ^ 2 * S_im U + κ * c₀ * (N : ℝ) := by
                  gcongr; exact abs_suNReTr_le N U
          calc Real.exp (κ * (U.1.trace).re) * |κ ^ 2 * S_im U - κ * c₀ * (U.1.trace).re| * ‖g U‖
              ≤ Real.exp (κ * (U.1.trace).re) * (κ ^ 2 * S_im U + κ * c₀ * (N : ℝ)) * d := by
                have hpos_mid : 0 ≤ Real.exp (κ * (U.1.trace).re) * (κ ^ 2 * S_im U + κ * c₀ * (N : ℝ)) := by positivity
                exact mul_le_mul (mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le) hch (norm_nonneg _) hpos_mid
            _ = d * (κ ^ 2 * (Real.exp (κ * (U.1.trace).re) * S_im U) +
                  (κ * c₀ * (N : ℝ)) * Real.exp (κ * (U.1.trace).re)) := by ring
      _ = d * (κ * (κ * ∫ U : CompactSU N, Real.exp (κ * (U.1.trace).re) * S_im U ∂(suNHaarMeasure N)) +
            (κ * c₀ * (N : ℝ)) * Z) := by
          rw [integral_const_mul, integral_add (hint_im.const_mul _) (hint_w.const_mul _),
            integral_const_mul, integral_const_mul, hZ_eq]; ring
      _ ≤ d * (κ * (c₀ * (N : ℝ) * Z) + (κ * c₀ * (N : ℝ)) * Z) := by gcongr
      _ = d * (((N : ℝ) ^ 2 - 1) * κ * Z) := by
          dsimp only [c₀]; field_simp [hN0]; ring
  rw [hibp, hrhs_eq, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hC_pos, abs_of_pos (mul_pos hd_pos hZ_pos)] at hnorm_lhs
  rw [le_div_iff₀ hC_pos]
  have hdZ_pos : 0 < d * Z := mul_pos hd_pos hZ_pos
  nlinarith


end
end SymmetryPhysics.YangMills2D.SUN
