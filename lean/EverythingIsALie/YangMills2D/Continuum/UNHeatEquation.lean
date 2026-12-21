/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.UNLaplacian

/-!
# Exact All-`N` (`N ≥ 1`) `U(N)` Continuum Heat Equation PDE on `CompactU N`

Builds on `YangMills2DUNLaplacian` to prove smooth directional derivatives
`uN_heatKernel_smooth_derivs` along all `uNExp` generators, the exact all-`N` (`N ≥ 1`) continuum
heat equation PDE `hasDerivAt_uN_heatKernel_eq_laplacian`
(`∂_t uNHeatKernel N t W = uNGroupLaplacian N (uNHeatKernel N t) W`), and uniform time-derivative
bounds `uN_heatKernel_laplacian_norm_le`.
-/

namespace EverythingIsALie.YangMills2D.UNHeatEquation
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology LieAlgebra LieModule
open EverythingIsALie.CompactLie EverythingIsALie.Lie EverythingIsALie.CompactLie.LieGeneralHaar
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.SUNRepBridge
open EverythingIsALie.YangMills2D.FierzIdentities
open EverythingIsALie.YangMills2D.CompactGroup EverythingIsALie.YangMills2D.SUN
open EverythingIsALie.YangMills2D.AbelianContinuum
open EverythingIsALie.YangMills2D.LieGroupHeatEquation

noncomputable section
private lemma suN_diagProj_heatKernel_derivs {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) (r : Fin N) (U : CompactSU N) (s : ℝ) :
    let S := suNYM2DSystem N hN
    let D1 : CompactSU N → ℂ := fun V => ∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
      LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) V * LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r))
    let D2 : CompactSU N → ℂ := fun V => ∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
      LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) V *
        (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r) * LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r)))
    HasDerivAt (fun x => heatKernelG S t (U * suNDiagProjExp r x)) (D1 (U * suNDiagProjExp r s)) s ∧
    HasDerivAt (fun x => D1 (U * suNDiagProjExp r x)) (D2 (U * suNDiagProjExp r s)) s := by
  let S := suNYM2DSystem N hN
  have h0 : suNDiagProjExp r 0 = 1 := by
    have : (fun k : Fin (N - 1) => (0 : ℝ) * (if (⟨k.1, by omega⟩ : Fin N) = r then (1 / Real.sqrt 2 : ℝ) else 0) - 0 / ((N : ℝ) * Real.sqrt 2)) = 0 := funext fun _ => by simp
    unfold suNDiagProjExp; rw [this]; exact suNTorus_zero N
  have hadd (x y : ℝ) : suNDiagProjExp r (x + y) = suNDiagProjExp r x * suNDiagProjExp r y := by
    simp only [suNDiagProjExp, ← suNTorus_add]; congr 1; funext k; simp only [Pi.add_apply]; ring
  have hd0 := hasDerivAt_suNDiagProjExp_zero hN r
  have hs1 := (summable_suN_heat_one_add_casimir hN ht).mul_left (N : ℝ)
  have hs2 := (summable_suN_heat_casimir hN ht).mul_left ((N : ℝ) ^ 2)
  refine ⟨hasDerivAt_tsum hs1 (fun lam x => (hasDerivAt_suN_char_oneParam hN lam h0 hadd hd0 U x).const_mul _)
      (fun lam x => by
        change ‖(S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) * _‖ ≤ _
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_mul_of_nonneg_left (suN_diagProj_trace_bounds hN lam r _).1 (by positivity)).trans_eq (by ring))
      (y₀ := (0 : ℝ)) (hasSum_heatKernelG S ht (U * suNDiagProjExp r 0)).summable s,
    hasDerivAt_tsum hs2 (fun lam x => (hasDerivAt_suN_char_oneParam_second hN lam h0 hadd hd0 U x).const_mul _)
      (fun lam x => by
        change ‖(S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) * _‖ ≤ _
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_mul_of_nonneg_left (suN_diagProj_trace_bounds hN lam r _).2 (by positivity)).trans_eq (by ring))
      (y₀ := (0 : ℝ)) (Summable.of_norm_bounded hs1 fun lam => by
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_mul_of_nonneg_left (suN_diagProj_trace_bounds hN lam r _).1 (by positivity)).trans_eq (by ring)) s⟩

private lemma uN_heatKernel_diag_derivs {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) (r : Fin N) (z : Circle) (U : CompactSU N) :
    let S := suNYM2DSystem N hN
    let c0 : ℝ := 1 / ((N : ℝ) * Real.sqrt 2)
    let ζc (k : Fin N) : Circle := Circle.exp (2 * Real.pi * (k.1 : ℝ) / (N : ℝ))
    let ζs (k : Fin N) : CompactSU N := ((suNCenterZeta N)⁻¹) ^ k.1
    let g1 (k : Fin N) (w : Circle) : ℂ := ∑' m : ℤ, ((m : ℂ) * Complex.I * (c0 : ℂ)) * (Real.exp (-(t / (N : ℝ)) * (m : ℝ) ^ 2 / 2) : ℂ) * ((w * ζc k : Circle) : ℂ) ^ m
    let g2 (k : Fin N) (w : Circle) : ℂ := ∑' m : ℤ, (-((m : ℂ) ^ 2 * (c0 : ℂ) ^ 2)) * (Real.exp (-(t / (N : ℝ)) * (m : ℝ) ^ 2 / 2) : ℂ) * ((w * ζc k : Circle) : ℂ) ^ m
    let D1 (V : CompactSU N) : ℂ := ∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
      LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) V * LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r))
    let D2 (V : CompactSU N) : ℂ := ∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
      LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) V *
        (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r) * LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r)))
    HasDerivAt (fun s => uNHeatKernel N t (u1MulSUN N (z, U) * uNExp N (Sum.inl r) s))
      (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N, (g1 k z * heatKernelG S t (ζs k * U) + heatKernelG u1YM2DSystem (t / (N : ℝ)) (z * ζc k) * D1 (ζs k * U))) 0 ∧
    HasDerivAt (fun s => uNLeftDeriv N (Sum.inl r) (uNHeatKernel N t) (u1MulSUN N (z, U) * uNExp N (Sum.inl r) s))
      (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N, (g2 k z * heatKernelG S t (ζs k * U) + 2 * g1 k z * D1 (ζs k * U) +
        heatKernelG u1YM2DSystem (t / (N : ℝ)) (z * ζc k) * D2 (ζs k * U))) 0 := by
  let S := suNYM2DSystem N hN; let c0 : ℝ := 1 / ((N : ℝ) * Real.sqrt 2)
  let ζc (k : Fin N) : Circle := Circle.exp (2 * Real.pi * (k.1 : ℝ) / (N : ℝ))
  let ζs (k : Fin N) : CompactSU N := ((suNCenterZeta N)⁻¹) ^ k.1
  have hdiv : 0 < t / (N : ℝ) := div_pos ht (by positivity)
  have hdp0 : suNDiagProjExp r 0 = 1 := by
    have : (fun k : Fin (N - 1) => (0 : ℝ) * (if (⟨k.1, by omega⟩ : Fin N) = r then (1 / Real.sqrt 2 : ℝ) else 0) - 0 / ((N : ℝ) * Real.sqrt 2)) = 0 := funext fun _ => by simp
    unfold suNDiagProjExp; rw [this]; exact suNTorus_zero N
  have h1 (w : Circle) (V : CompactSU N) :
      HasDerivAt (fun s => uNHeatKernel N t (u1MulSUN N (w, V) * uNExp N (Sum.inl r) s))
        (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N,
          ((∑' m : ℤ, ((m : ℂ) * Complex.I * (c0 : ℂ)) * (Real.exp (-(t / (N : ℝ)) * (m : ℝ) ^ 2 / 2) : ℂ) * ((w * ζc k : Circle) : ℂ) ^ m) * heatKernelG S t (ζs k * V) +
           heatKernelG u1YM2DSystem (t / (N : ℝ)) (w * ζc k) * (∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
             LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) (ζs k * V) * LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r))))) 0 := by
    have hfun : (fun s => uNHeatKernel N t (u1MulSUN N (w, V) * uNExp N (Sum.inl r) s)) =
        fun s => ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N, heatKernelG u1YM2DSystem (t / (N : ℝ)) ((w * ζc k) * Circle.exp (c0 * s)) * heatKernelG S t ((ζs k * V) * suNDiagProjExp r s) := funext fun s => by
      rw [uNExp_diag_eq_u1MulSUN hN r s, ← map_mul, Prod.mk_mul_mk, uNHeatKernel_u1MulSUN hN]
      refine congrArg (((1 / (N : ℝ) : ℝ) : ℂ) * ·) (Finset.sum_congr rfl fun k _ => congrArg₂ (· * ·) ?_ ?_)
      · congr 1; rw [mul_right_comm w (Circle.exp _), show c0 * s = s / ((N : ℝ) * Real.sqrt 2) by simp only [c0]; ring, mul_assoc]
      · exact congrArg (heatKernelG S t) (mul_assoc _ _ _).symm
    rw [hfun]
    have hd := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hasDerivAt_u1_heatKernel_rot hdiv c0 (w * ζc k) 0).mul (suN_diagProj_heatKernel_derivs hN ht r (ζs k * V) 0).1).const_mul ((1 / (N : ℝ) : ℝ) : ℂ)
    simpa [hdp0] using hd
  refine ⟨h1 z U, ?_⟩
  have hfun2 : (fun s => uNLeftDeriv N (Sum.inl r) (uNHeatKernel N t) (u1MulSUN N (z, U) * uNExp N (Sum.inl r) s)) =
      fun s => ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N,
        ((∑' m : ℤ, ((m : ℂ) * Complex.I * (c0 : ℂ)) * (Real.exp (-(t / (N : ℝ)) * (m : ℝ) ^ 2 / 2) : ℂ) * (((z * ζc k) * Circle.exp (c0 * s) : Circle) : ℂ) ^ m) * heatKernelG S t ((ζs k * U) * suNDiagProjExp r s) +
         heatKernelG u1YM2DSystem (t / (N : ℝ)) ((z * ζc k) * Circle.exp (c0 * s)) * (∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
           LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) ((ζs k * U) * suNDiagProjExp r s) * LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r)))) := funext fun s => by
    rw [uNExp_diag_eq_u1MulSUN hN r s, ← map_mul, Prod.mk_mul_mk, uNLeftDeriv, (h1 _ _).deriv]
    refine congrArg (((1 / (N : ℝ) : ℝ) : ℂ) * ·) (Finset.sum_congr rfl fun k _ => ?_)
    have hs : c0 * s = s / ((N : ℝ) * Real.sqrt 2) := by simp only [c0]; ring
    simp only [mul_right_comm z (Circle.exp _), hs, mul_assoc]
  rw [hfun2]
  have hd := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    ((hasDerivAt_u1_heatKernel_rot2 hdiv c0 (z * ζc k) 0).mul (suN_diagProj_heatKernel_derivs hN ht r (ζs k * U) 0).1).add
    ((hasDerivAt_u1_heatKernel_rot hdiv c0 (z * ζc k) 0).mul (suN_diagProj_heatKernel_derivs hN ht r (ζs k * U) 0).2)).const_mul ((1 / (N : ℝ) : ℝ) : ℂ)
  refine hd.congr_deriv ?_
  dsimp only [c0, ζc, ζs, S]
  simp only [mul_zero, Circle.exp_zero, mul_one, hdp0]
  exact congrArg (((1 / (N : ℝ) : ℝ) : ℂ) * ·) (Finset.sum_congr rfl fun k _ => by ring)

private lemma uN_heatKernel_offdiag_derivs {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t)
    (a : UNGenIdx N) (asu : SUNGenIdx N) (hexp : ∀ s, uNExp N a s = u1MulSUN N (1, suNExp N asu s)) (z : Circle) (U : CompactSU N) :
    let S := suNYM2DSystem N hN
    let ζc (k : Fin N) : Circle := Circle.exp (2 * Real.pi * (k.1 : ℝ) / (N : ℝ))
    let ζs (k : Fin N) : CompactSU N := ((suNCenterZeta N)⁻¹) ^ k.1
    HasDerivAt (fun s => uNHeatKernel N t (u1MulSUN N (z, U) * uNExp N a s))
      (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N, heatKernelG u1YM2DSystem (t / (N : ℝ)) (z * ζc k) * suNLeftDeriv N asu (heatKernelG S t) (ζs k * U)) 0 ∧
    HasDerivAt (fun s => uNLeftDeriv N a (uNHeatKernel N t) (u1MulSUN N (z, U) * uNExp N a s))
      (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N, heatKernelG u1YM2DSystem (t / (N : ℝ)) (z * ζc k) *
        suNLeftDeriv N asu (suNLeftDeriv N asu (heatKernelG S t)) (ζs k * U)) 0 := by
  let S := suNYM2DSystem N hN
  let ζc (k : Fin N) : Circle := Circle.exp (2 * Real.pi * (k.1 : ℝ) / (N : ℝ))
  let ζs (k : Fin N) : CompactSU N := ((suNCenterZeta N)⁻¹) ^ k.1
  have h1 (w : Circle) (V : CompactSU N) : HasDerivAt (fun s => uNHeatKernel N t (u1MulSUN N (w, V) * uNExp N a s))
      (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N, heatKernelG u1YM2DSystem (t / (N : ℝ)) (w * ζc k) * suNLeftDeriv N asu (heatKernelG S t) (ζs k * V)) 0 := by
    rw [show (fun s => uNHeatKernel N t (u1MulSUN N (w, V) * uNExp N a s)) =
        fun s => ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N, heatKernelG u1YM2DSystem (t / (N : ℝ)) (w * ζc k) * heatKernelG S t ((ζs k * V) * suNExp N asu s) from
      funext fun s => by
        rw [hexp s, ← map_mul, Prod.mk_mul_mk, mul_one, uNHeatKernel_u1MulSUN hN]
        exact congrArg (((1 / (N : ℝ) : ℝ) : ℂ) * ·) (Finset.sum_congr rfl fun k _ => congrArg (heatKernelG u1YM2DSystem _ _ * ·) (congrArg (heatKernelG S t) (mul_assoc _ _ _).symm))]
    exact ((HasDerivAt.fun_sum fun k _ => (hasDerivAt_suN_heatKernel_leftDeriv hN ht asu (ζs k * V) 0).const_mul _).const_mul _).congr_deriv
      (congrArg (((1 / (N : ℝ) : ℝ) : ℂ) * ·) (Finset.sum_congr rfl fun k _ => congrArg _ (hasDerivAt_suN_heatKernel_leftDeriv hN ht asu (ζs k * V) 0).deriv.symm))
  refine ⟨h1 z U, ?_⟩
  rw [show (fun s => uNLeftDeriv N a (uNHeatKernel N t) (u1MulSUN N (z, U) * uNExp N a s)) =
      fun s => ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N, heatKernelG u1YM2DSystem (t / (N : ℝ)) (z * ζc k) *
        suNLeftDeriv N asu (heatKernelG S t) ((ζs k * U) * suNExp N asu s) from
    funext fun s => by rw [hexp s, ← map_mul, Prod.mk_mul_mk, mul_one, uNLeftDeriv, (h1 _ _).deriv]; simp only [mul_assoc]]
  exact ((HasDerivAt.fun_sum fun k _ => (hasDerivAt_suN_heatKernel_leftDeriv_second hN ht asu (ζs k * U) 0).const_mul _).const_mul _).congr_deriv
    (congrArg (((1 / (N : ℝ) : ℝ) : ℂ) * ·) (Finset.sum_congr rfl fun k _ => congrArg _ (hasDerivAt_suN_heatKernel_leftDeriv_second hN ht asu (ζs k * U) 0).deriv.symm))

private lemma continuous_suN_trace_tsum {N : ℕ} (hN : 2 ≤ N) (t : ℝ)
    (E : (lam : SUNDomPart N) → Module.End ℂ (SUNIrrepSpace N lam.val)) {u : SUNDomPart N → ℝ} (hu : Summable u)
    (hb : ∀ lam V, ‖((suNYM2DSystem N hN).dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
      LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) V * E lam)‖ ≤ u lam) :
    Continuous fun V : CompactSU N => ∑' lam : SUNDomPart N, ((suNYM2DSystem N hN).dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
      LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) V * E lam) :=
  continuous_tsum (fun lam => continuous_const.mul ((LinearMap.toContinuousLinearMap
    { toFun := fun f : SUNIrrepSpace N lam.val →L[ℂ] SUNIrrepSpace N lam.val => LinearMap.trace ℂ _ (f.toLinearMap * E lam)
      map_add' := fun f g => by change LinearMap.trace ℂ _ ((f.toLinearMap + g.toLinearMap) * _) = _; rw [add_mul, map_add]
      map_smul' := fun (c : ℂ) f => by change LinearMap.trace ℂ _ ((c • f.toLinearMap) * _) = _; rw [Algebra.smul_mul_assoc, map_smul]; rfl }).continuous.comp
    (continuous_suNGroupIrrep_clm N hN lam.val (lam.dom hN)))) hu hb

/-- Exact first and second directional derivatives of `uNHeatKernel N t` along every `uNExp N a` (`N ≥ 1`). -/
theorem uN_heatKernel_smooth_derivs {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) (a : UNGenIdx N) :
    Continuous (uNLeftDeriv N a (uNHeatKernel N t)) ∧
    Continuous (uNLeftDeriv N a (uNLeftDeriv N a (uNHeatKernel N t))) ∧
    (∀ W s, HasDerivAt (fun r => uNHeatKernel N t (W * uNExp N a r)) (uNLeftDeriv N a (uNHeatKernel N t) (W * uNExp N a s)) s) ∧
    (∀ W s, HasDerivAt (fun r => uNLeftDeriv N a (uNHeatKernel N t) (W * uNExp N a r))
      (uNLeftDeriv N a (uNLeftDeriv N a (uNHeatKernel N t)) (W * uNExp N a s)) s) := by
  suffices h0 : Continuous (uNLeftDeriv N a (uNHeatKernel N t)) ∧
      Continuous (uNLeftDeriv N a (uNLeftDeriv N a (uNHeatKernel N t))) ∧
      (∀ W, HasDerivAt (fun r => uNHeatKernel N t (W * uNExp N a r)) (uNLeftDeriv N a (uNHeatKernel N t) W) 0) ∧
      (∀ W, HasDerivAt (fun r => uNLeftDeriv N a (uNHeatKernel N t) (W * uNExp N a r)) (uNLeftDeriv N a (uNLeftDeriv N a (uNHeatKernel N t)) W) 0) by
    exact ⟨h0.1, h0.2.1, hasDerivAt_shift_of_zero (uNExp_add N a) h0.2.2.1, hasDerivAt_shift_of_zero (uNExp_add N a) h0.2.2.2⟩
  by_cases h2 : 2 ≤ N
  · let S := suNYM2DSystem N h2; have hdiv : 0 < t / (N : ℝ) := div_pos ht (by positivity)
    let ζc (k : Fin N) : Circle := Circle.exp (2 * Real.pi * (k.1 : ℝ) / (N : ℝ))
    let ζs (k : Fin N) : CompactSU N := ((suNCenterZeta N)⁻¹) ^ k.1
    rcases a with r | pq | pq
    · let c0 : ℝ := 1 / ((N : ℝ) * Real.sqrt 2)
      have hd1 (W : CompactU N) : HasDerivAt (fun s => uNHeatKernel N t (W * uNExp N (Sum.inl r) s)) (uNLeftDeriv N (Sum.inl r) (uNHeatKernel N t) W) 0 := by
        obtain ⟨⟨z, U⟩, rfl⟩ := u1MulSUN_surjective hN W; have h := (uN_heatKernel_diag_derivs h2 ht r z U).1; exact h.congr_deriv h.deriv.symm
      have hd2 (W : CompactU N) : HasDerivAt (fun s => uNLeftDeriv N (Sum.inl r) (uNHeatKernel N t) (W * uNExp N (Sum.inl r) s))
          (uNLeftDeriv N (Sum.inl r) (uNLeftDeriv N (Sum.inl r) (uNHeatKernel N t)) W) 0 := by
        obtain ⟨⟨z, U⟩, rfl⟩ := u1MulSUN_surjective hN W; have h := (uN_heatKernel_diag_derivs h2 ht r z U).2; exact h.congr_deriv h.deriv.symm
      have hcont_g1 (k : Fin N) : Continuous fun w : Circle => ∑' m : ℤ, ((m : ℂ) * Complex.I * (c0 : ℂ)) * (Real.exp (-(t / (N : ℝ)) * (m : ℝ) ^ 2 / 2) : ℂ) * ((w * ζc k : Circle) : ℂ) ^ m :=
        continuous_tsum (fun m => continuous_const.mul ((continuous_circle_coe_zpow m).comp (continuous_id.mul continuous_const)))
          ((summable_u1_heat_pow 1 hdiv).mul_left |c0|) fun m w => by
            rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              norm_zpow, Circle.norm_coe, one_zpow, mul_one, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, pow_one]; exact le_of_eq (by ring)
      have hcont_g2 (k : Fin N) : Continuous fun w : Circle => ∑' m : ℤ, (-((m : ℂ) ^ 2 * (c0 : ℂ) ^ 2)) * (Real.exp (-(t / (N : ℝ)) * (m : ℝ) ^ 2 / 2) : ℂ) * ((w * ζc k : Circle) : ℂ) ^ m :=
        continuous_tsum (fun m => continuous_const.mul ((continuous_circle_coe_zpow m).comp (continuous_id.mul continuous_const)))
          ((summable_u1_heat_pow 2 hdiv).mul_left (c0 ^ 2)) fun m w => by
            rw [norm_mul, norm_mul, norm_neg, norm_mul, norm_pow, norm_pow, Complex.norm_intCast, Complex.norm_real, Complex.norm_real,
              norm_zpow, Circle.norm_coe, one_zpow, mul_one, Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, sq_abs]; exact le_of_eq (by ring)
      have hcont_D1 := continuous_suN_trace_tsum h2 t (fun lam => LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL hN r))
        ((summable_suN_heat_one_add_casimir h2 ht).mul_left (N : ℝ)) fun lam V => by
          rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact (mul_le_mul_of_nonneg_left (suN_diagProj_trace_bounds h2 lam r V).1 (by positivity)).trans_eq (by ring)
      have hcont_D2 := continuous_suN_trace_tsum h2 t (fun lam => LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL hN r) *
          LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL hN r))
        ((summable_suN_heat_casimir h2 ht).mul_left ((N : ℝ) ^ 2)) fun lam V => by
          rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact (mul_le_mul_of_nonneg_left (suN_diagProj_trace_bounds h2 lam r V).2 (by positivity)).trans_eq (by ring)
      refine ⟨continuous_of_comp_compact_surj (continuous_u1MulSUN N) (u1MulSUN_surjective hN) ?_,
        continuous_of_comp_compact_surj (continuous_u1MulSUN N) (u1MulSUN_surjective hN) ?_, hd1, hd2⟩
      · rw [show uNLeftDeriv N (Sum.inl r) (uNHeatKernel N t) ∘ u1MulSUN N = fun p : Circle × CompactSU N => _ from funext fun p => (uN_heatKernel_diag_derivs h2 ht r p.1 p.2).1.deriv]
        exact continuous_const.mul (continuous_finsetSum _ fun k _ =>
          (((hcont_g1 k).comp continuous_fst).mul ((continuous_heatKernelG S ht).comp (continuous_const.mul continuous_snd))).add
          (((continuous_heatKernelG u1YM2DSystem hdiv).comp (continuous_fst.mul continuous_const)).mul (hcont_D1.comp (continuous_const.mul continuous_snd))))
      · rw [show uNLeftDeriv N (Sum.inl r) (uNLeftDeriv N (Sum.inl r) (uNHeatKernel N t)) ∘ u1MulSUN N = fun p : Circle × CompactSU N => _ from funext fun p => (uN_heatKernel_diag_derivs h2 ht r p.1 p.2).2.deriv]
        exact continuous_const.mul (continuous_finsetSum _ fun k _ =>
          ((((hcont_g2 k).comp continuous_fst).mul ((continuous_heatKernelG S ht).comp (continuous_const.mul continuous_snd))).add
          ((continuous_const.mul ((hcont_g1 k).comp continuous_fst)).mul (hcont_D1.comp (continuous_const.mul continuous_snd)))).add
          (((continuous_heatKernelG u1YM2DSystem hdiv).comp (continuous_fst.mul continuous_const)).mul (hcont_D2.comp (continuous_const.mul continuous_snd))))
    · have hoff (z : Circle) (U : CompactSU N) := uN_heatKernel_offdiag_derivs h2 ht (Sum.inr (Sum.inl pq)) (Sum.inr (Sum.inl pq)) (fun _ => rfl) z U
      refine ⟨continuous_of_comp_compact_surj (continuous_u1MulSUN N) (u1MulSUN_surjective hN) ?_,
        continuous_of_comp_compact_surj (continuous_u1MulSUN N) (u1MulSUN_surjective hN) ?_,
        fun W => by obtain ⟨⟨z, U⟩, rfl⟩ := u1MulSUN_surjective hN W; exact (hoff z U).1.congr_deriv (hoff z U).1.deriv.symm,
        fun W => by obtain ⟨⟨z, U⟩, rfl⟩ := u1MulSUN_surjective hN W; exact (hoff z U).2.congr_deriv (hoff z U).2.deriv.symm⟩
      · rw [show uNLeftDeriv N (Sum.inr (Sum.inl pq)) (uNHeatKernel N t) ∘ u1MulSUN N = fun p : Circle × CompactSU N => _ from funext fun p => (hoff p.1 p.2).1.deriv]
        exact continuous_const.mul (continuous_finsetSum _ fun k _ => ((continuous_heatKernelG u1YM2DSystem hdiv).comp (continuous_fst.mul continuous_const)).mul
          ((continuous_suNLeftDeriv_heatKernel h2 ht (Sum.inr (Sum.inl pq))).comp (continuous_const.mul continuous_snd)))
      · rw [show uNLeftDeriv N (Sum.inr (Sum.inl pq)) (uNLeftDeriv N (Sum.inr (Sum.inl pq)) (uNHeatKernel N t)) ∘ u1MulSUN N = fun p : Circle × CompactSU N => _ from funext fun p => (hoff p.1 p.2).2.deriv]
        exact continuous_const.mul (continuous_finsetSum _ fun k _ => ((continuous_heatKernelG u1YM2DSystem hdiv).comp (continuous_fst.mul continuous_const)).mul
          ((continuous_suNLeftDeriv2_heatKernel h2 ht (Sum.inr (Sum.inl pq))).comp (continuous_const.mul continuous_snd)))
    · have hoff (z : Circle) (U : CompactSU N) := uN_heatKernel_offdiag_derivs h2 ht (Sum.inr (Sum.inr pq)) (Sum.inr (Sum.inr pq)) (fun _ => rfl) z U
      refine ⟨continuous_of_comp_compact_surj (continuous_u1MulSUN N) (u1MulSUN_surjective hN) ?_,
        continuous_of_comp_compact_surj (continuous_u1MulSUN N) (u1MulSUN_surjective hN) ?_,
        fun W => by obtain ⟨⟨z, U⟩, rfl⟩ := u1MulSUN_surjective hN W; exact (hoff z U).1.congr_deriv (hoff z U).1.deriv.symm,
        fun W => by obtain ⟨⟨z, U⟩, rfl⟩ := u1MulSUN_surjective hN W; exact (hoff z U).2.congr_deriv (hoff z U).2.deriv.symm⟩
      · rw [show uNLeftDeriv N (Sum.inr (Sum.inr pq)) (uNHeatKernel N t) ∘ u1MulSUN N = fun p : Circle × CompactSU N => _ from funext fun p => (hoff p.1 p.2).1.deriv]
        exact continuous_const.mul (continuous_finsetSum _ fun k _ => ((continuous_heatKernelG u1YM2DSystem hdiv).comp (continuous_fst.mul continuous_const)).mul
          ((continuous_suNLeftDeriv_heatKernel h2 ht (Sum.inr (Sum.inr pq))).comp (continuous_const.mul continuous_snd)))
      · rw [show uNLeftDeriv N (Sum.inr (Sum.inr pq)) (uNLeftDeriv N (Sum.inr (Sum.inr pq)) (uNHeatKernel N t)) ∘ u1MulSUN N = fun p : Circle × CompactSU N => _ from funext fun p => (hoff p.1 p.2).2.deriv]
        exact continuous_const.mul (continuous_finsetSum _ fun k _ => ((continuous_heatKernelG u1YM2DSystem hdiv).comp (continuous_fst.mul continuous_const)).mul
          ((continuous_suNLeftDeriv2_heatKernel h2 ht (Sum.inr (Sum.inr pq))).comp (continuous_const.mul continuous_snd)))
  · have h1 : N = 1 := by omega
    subst h1
    rcases a with r | pq | pq
    · have hr0 : r = 0 := Subsingleton.elim r 0; subst hr0
      have hEq (V : CompactU 1) : uNHeatKernel 1 t V = heatKernelG u1YM2DSystem t ⟨V.1 0 0, u1Entry_mem_circle V⟩ := by simp [uNHeatKernel]
      have hd1 (V : CompactU 1) : HasDerivAt (fun s => uNHeatKernel 1 t (V * uNExp 1 (Sum.inl 0) s))
          (∑' m : ℤ, ((m : ℂ) * Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (Real.exp (-t * (m : ℝ) ^ 2 / 2) : ℂ) * (V.1 0 0) ^ m) 0 := by
        rw [show (fun s => uNHeatKernel 1 t (V * uNExp 1 (Sum.inl 0) s)) = fun s => heatKernelG u1YM2DSystem t (⟨V.1 0 0, u1Entry_mem_circle V⟩ * Circle.exp ((1 / Real.sqrt 2) * s)) from funext fun s => by
          rw [hEq]; congr 1; apply Subtype.ext; change (V.1 * (uNSymTorus 1 _).1) 0 0 = V.1 0 0 * (Circle.exp ((1 / Real.sqrt 2) * s) : ℂ)
          simp only [uNSymTorus, Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply_eq, ↓reduceIte, Circle.coe_exp]; congr 2; push_cast; ring]
        let zV : Circle := ⟨V.1 0 0, u1Entry_mem_circle V⟩
        have hz1 : ((zV * Circle.exp ((1 / Real.sqrt 2) * 0) : Circle) : ℂ) = V.1 0 0 :=
          congrArg (fun z : Circle => (z : ℂ)) (show zV * Circle.exp ((1 / Real.sqrt 2) * 0) = zV by rw [mul_zero, Circle.exp_zero, mul_one])
        exact (hasDerivAt_u1_heatKernel_rot ht (1 / Real.sqrt 2) zV 0).congr_deriv (tsum_congr fun m => by rw [hz1])
      have hd2 (V : CompactU 1) : HasDerivAt (fun s => uNLeftDeriv 1 (Sum.inl 0) (uNHeatKernel 1 t) (V * uNExp 1 (Sum.inl 0) s))
          (∑' m : ℤ, (-((m : ℂ) ^ 2 * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2)) * (Real.exp (-t * (m : ℝ) ^ 2 / 2) : ℂ) * (V.1 0 0) ^ m) 0 := by
        rw [show (fun s => uNLeftDeriv 1 (Sum.inl 0) (uNHeatKernel 1 t) (V * uNExp 1 (Sum.inl 0) s)) =
            fun s => ∑' m : ℤ, ((m : ℂ) * Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (Real.exp (-t * (m : ℝ) ^ 2 / 2) : ℂ) * ((⟨V.1 0 0, u1Entry_mem_circle V⟩ * Circle.exp ((1 / Real.sqrt 2) * s) : Circle) : ℂ) ^ m from funext fun s => by
          rw [uNLeftDeriv, (hd1 _).deriv]; refine tsum_congr fun m => by
            congr 2; change (V.1 * (uNSymTorus 1 _).1) 0 0 = V.1 0 0 * (Circle.exp ((1 / Real.sqrt 2) * s) : ℂ)
            simp only [uNSymTorus, Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply_eq, ↓reduceIte, Circle.coe_exp]; congr 2; push_cast; ring]
        let zV : Circle := ⟨V.1 0 0, u1Entry_mem_circle V⟩
        have hz1 : ((zV * Circle.exp ((1 / Real.sqrt 2) * 0) : Circle) : ℂ) = V.1 0 0 :=
          congrArg (fun z : Circle => (z : ℂ)) (show zV * Circle.exp ((1 / Real.sqrt 2) * 0) = zV by rw [mul_zero, Circle.exp_zero, mul_one])
        exact (hasDerivAt_u1_heatKernel_rot2 ht (1 / Real.sqrt 2) zV 0).congr_deriv (tsum_congr fun m => by rw [hz1])
      have hval1 : Continuous fun V : CompactU 1 => V.1 := continuous_subtype_val
      have hcont_c : Continuous fun V : CompactU 1 => (⟨V.1 0 0, u1Entry_mem_circle V⟩ : Circle) :=
        Continuous.subtype_mk ((continuous_apply (0 : Fin 1)).comp ((continuous_apply (0 : Fin 1)).comp hval1)) _
      refine ⟨?_, ?_, fun V => (hd1 V).congr_deriv (hd1 V).deriv.symm, fun V => (hd2 V).congr_deriv (hd2 V).deriv.symm⟩
      · rw [show uNLeftDeriv 1 (Sum.inl 0) (uNHeatKernel 1 t) = fun V => _ from funext fun V => (hd1 V).deriv]
        exact continuous_tsum (fun m => continuous_const.mul ((continuous_circle_coe_zpow m).comp hcont_c))
          ((summable_u1_heat_pow 1 ht).mul_left |1 / Real.sqrt 2|) fun m V => by
            rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              norm_zpow, show ‖V.1 0 0‖ = 1 from mem_sphere_zero_iff_norm.mp (u1Entry_mem_circle V), one_zpow, mul_one, Real.norm_eq_abs,
              Real.norm_of_nonneg (Real.exp_pos _).le, pow_one]; exact le_of_eq (by ring)
      · rw [show uNLeftDeriv 1 (Sum.inl 0) (uNLeftDeriv 1 (Sum.inl 0) (uNHeatKernel 1 t)) = fun V => _ from funext fun V => (hd2 V).deriv]
        exact continuous_tsum (fun m => continuous_const.mul ((continuous_circle_coe_zpow m).comp hcont_c))
          ((summable_u1_heat_pow 2 ht).mul_left ((1 / Real.sqrt 2) ^ 2)) fun m V => by
            rw [norm_mul, norm_mul, norm_neg, norm_mul, norm_pow, norm_pow, Complex.norm_intCast, Complex.norm_real, Complex.norm_real,
              norm_zpow, show ‖V.1 0 0‖ = 1 from mem_sphere_zero_iff_norm.mp (u1Entry_mem_circle V), one_zpow, mul_one, Real.norm_eq_abs,
              sq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, sq_abs]; exact le_of_eq (by ring)
    · exfalso; have := pq.2; have := pq.1.1.isLt; have := pq.1.2.isLt; omega
    · exfalso; have := pq.2; have := pq.1.1.isLt; have := pq.1.2.isLt; omega

private lemma hasDerivAt_uN_heatKernel_time_ge2 {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) (z : Circle) (U : CompactSU N) :
    let S := suNYM2DSystem N hN
    let ζc (k : Fin N) : Circle := Circle.exp (2 * Real.pi * (k.1 : ℝ) / (N : ℝ))
    let ζs (k : Fin N) : CompactSU N := ((suNCenterZeta N)⁻¹) ^ k.1
    HasDerivAt (fun s => uNHeatKernel N s (u1MulSUN N (z, U)))
      (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N,
        ((∑' m : ℤ, -(((m : ℝ) ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ) * (Real.exp (-(t / (N : ℝ)) * (m : ℝ) ^ 2 / 2) : ℂ) * ((z * ζc k : Circle) : ℂ) ^ m) * heatKernelG S t (ζs k * U) +
         heatKernelG u1YM2DSystem (t / (N : ℝ)) (z * ζc k) * suNGroupLaplacian N (heatKernelG S t) (ζs k * U))) t := by
  let S := suNYM2DSystem N hN; have hdiv : 0 < t / (N : ℝ) := div_pos ht (by positivity)
  let ζc (k : Fin N) : Circle := Circle.exp (2 * Real.pi * (k.1 : ℝ) / (N : ℝ))
  let ζs (k : Fin N) : CompactSU N := ((suNCenterZeta N)⁻¹) ^ k.1
  simp_rw [uNHeatKernel_u1MulSUN hN]
  refine (HasDerivAt.fun_sum fun k _ => ?_).const_mul _
  have hg_t : HasDerivAt (fun s => heatKernelG u1YM2DSystem (s / (N : ℝ)) (z * ζc k))
      (∑' m : ℤ, -(((m : ℝ) ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ) * (Real.exp (-(t / (N : ℝ)) * (m : ℝ) ^ 2 / 2) : ℂ) * ((z * ζc k : Circle) : ℂ) ^ m) t := by
    refine ((hasDerivAt_u1_heatKernel_time hdiv (z * ζc k)).scomp t ((hasDerivAt_id t).div_const (N : ℝ))).congr_deriv ?_
    change ((1 / (N : ℝ) : ℝ) : ℂ) * ∑' m : ℤ, _ = _
    rw [← tsum_mul_left]; exact tsum_congr fun m => by push_cast; ring
  exact hg_t.mul (hasDerivAt_suN_heatKernel_eq_laplacian hN ht (ζs k * U))

private lemma sum_ortho_sq_eq {R : Type*} [Ring R] [Algebra ℂ R] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (c : ι → κ → ℂ) (E : κ → R) (hortho : ∀ m₁ m₂, ∑ r : ι, c r m₁ * c r m₂ = if m₁ = m₂ then 1 else 0) :
    ∑ r : ι, (∑ m : κ, c r m • E m) * (∑ m : κ, c r m • E m) = ∑ m : κ, E m * E m := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul, hortho]
  rw [Finset.sum_eq_single m₁ (fun m₂ _ hm => by rw [if_neg hm.symm, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, one_smul]

private lemma suN_diagProj_op_sum_eq {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) :
    ∑ r : Fin N, (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r) *
      LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r)) =
    ∑ m : Fin (N - 1), (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N (Sum.inl m)) *
      LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N (Sum.inl m))) := by
  have hortho (m₁ m₂ : Fin (N - 1)) : ∑ r : Fin N, (Real.sqrt 2 * (suNCartanGen m₁ r r).re : ℂ) * (Real.sqrt 2 * (suNCartanGen m₂ r r).re : ℂ) = if m₁ = m₂ then (1 : ℂ) else 0 := by
    have h := suNGen_orthonormal N (Sum.inl m₁) (Sum.inl m₂)
    simp only [suNGen, Matrix.trace, Matrix.diag, Matrix.mul_apply, Sum.inl.injEq] at h
    have hdm (r : Fin N) : ∑ j : Fin N, suNCartanGen m₁ r j * suNCartanGen m₂ j r = suNCartanGen m₁ r r * suNCartanGen m₂ r r :=
      Finset.sum_eq_single r (fun j _ hjr => by rw [suNCartanGen_offdiag m₁ (Ne.symm hjr), zero_mul]) (fun h => absurd (Finset.mem_univ _) h)
    simp_rw [hdm] at h; have h2eq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast Real.mul_self_sqrt zero_le_two
    calc ∑ r : Fin N, (Real.sqrt 2 * (suNCartanGen m₁ r r).re : ℂ) * (Real.sqrt 2 * (suNCartanGen m₂ r r).re : ℂ)
        = 2 * ∑ r : Fin N, suNCartanGen m₁ r r * suNCartanGen m₂ r r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [← suNCartanGen_diag_ofReal m₁ r, ← suNCartanGen_diag_ofReal m₂ r]
          linear_combination (suNCartanGen m₁ r r).re * (suNCartanGen m₂ r r).re * h2eq
      _ = if m₁ = m₂ then 1 else 0 := by rw [h]; split_ifs <;> norm_num
  have hdp (r : Fin N) : LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r) =
      ∑ m : Fin (N - 1), (Real.sqrt 2 * (suNCartanGen m r r).re : ℂ) • LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N (Sum.inl m)) := by
    rw [diagProjSL_eq_sum_cartan hN r, map_sum]; exact Finset.sum_congr rfl fun m _ => map_smul _ _ _
  have hcongr : ∑ r : Fin N, (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r) *
        LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r)) =
      ∑ r : Fin N, (∑ m : Fin (N - 1), (Real.sqrt 2 * (suNCartanGen m r r).re : ℂ) • LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N (Sum.inl m))) *
        (∑ m : Fin (N - 1), (Real.sqrt 2 * (suNCartanGen m r r).re : ℂ) • LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N (Sum.inl m))) :=
    Finset.sum_congr rfl fun r _ => congrArg₂ (· * ·) (hdp r) (hdp r)
  exact hcongr.trans (sum_ortho_sq_eq (fun r m => (Real.sqrt 2 * (suNCartanGen m r r).re : ℂ))
    (fun m => LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N (Sum.inl m))) hortho)

private lemma sum_mul_linear_mul {R : Type*} [Ring R] [Algebra ℂ R] {ι : Type*} [Fintype ι]
    (L : R →ₗ[ℂ] ℂ) (c : ℂ) (A : R) (G : ι → R) :
    ∑ i : ι, c * L (A * G i) = c * L (A * ∑ i : ι, G i) := by
  rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum]

private lemma suN_diagProj_sum_eq_cartan_laplacian {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) (V : CompactSU N) :
    ∑ r : Fin N, (∑' lam : SUNDomPart N, ((suNYM2DSystem N hN).dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
        LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) V *
          (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r) *
           LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r)))) =
      ∑ m : Fin (N - 1), suNLeftDeriv N (Sum.inl m) (suNLeftDeriv N (Sum.inl m) (heatKernelG (suNYM2DSystem N hN) t)) V := by
  have hterm_m (m : Fin (N - 1)) :
      suNLeftDeriv N (Sum.inl m) (suNLeftDeriv N (Sum.inl m) (heatKernelG (suNYM2DSystem N hN) t)) V =
        ∑' lam : SUNDomPart N, ((suNYM2DSystem N hN).dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
          LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) V *
            (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N (Sum.inl m)) *
             LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N (Sum.inl m)))) := by
    have h := (hasDerivAt_suN_heatKernel_leftDeriv_second hN ht (Sum.inl m) V 0).deriv
    rw [suNExp_zero, mul_one] at h; exact h
  have hs1 (r : Fin N) : Summable fun lam : SUNDomPart N => ((suNYM2DSystem N hN).dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
      LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) V *
        (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r) *
         LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r))) :=
    Summable.of_norm_bounded ((summable_suN_heat_casimir hN ht).mul_left ((N : ℝ) ^ 2)) fun lam => by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left (suN_diagProj_trace_bounds hN lam r V).2 (by positivity)).trans_eq (by ring)
  have hs2 (m : Fin (N - 1)) : Summable fun lam : SUNDomPart N => ((suNYM2DSystem N hN).dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
      LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) V *
        (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N (Sum.inl m)) *
         LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N (Sum.inl m)))) :=
    Summable.of_norm_bounded (summable_suN_heat_casimir hN ht) fun lam => by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left (suN_char_deriv_norm_le hN lam (Sum.inl m) V).2 (by positivity)).trans_eq (by ring)
  have hL := (Summable.tsum_finsetSum (s := Finset.univ) fun r _ => hs1 r).symm
  have hR := (Summable.tsum_finsetSum (s := Finset.univ) fun m _ => hs2 m).symm
  refine hL.trans ((tsum_congr fun lam => ?_).trans (hR.symm.trans (Finset.sum_congr rfl fun m _ => (hterm_m m).symm)))
  have h1 := sum_mul_linear_mul (LinearMap.trace ℂ (SUNIrrepSpace N lam.val))
    (((suNYM2DSystem N hN).dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ))
    (suNGroupIrrep N hN lam.val (lam.dom hN) V)
    (fun r : Fin N => LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r) *
      LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL (by omega) r))
  have h2 := sum_mul_linear_mul (LinearMap.trace ℂ (SUNIrrepSpace N lam.val))
    (((suNYM2DSystem N hN).dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ))
    (suNGroupIrrep N hN lam.val (lam.dom hN) V)
    (fun m : Fin (N - 1) => LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N (Sum.inl m)) *
      LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N (Sum.inl m)))
  exact h1.trans ((congrArg (fun X => ((suNYM2DSystem N hN).dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
      LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) V * X)) (suN_diagProj_op_sum_eq hN lam)).trans h2.symm)

/-- **Exact All-`N` Continuum Heat Equation PDE on `CompactU N` (`N ≥ 1`):**
`∂_t uNHeatKernel N t W = uNGroupLaplacian N (uNHeatKernel N t) W` for all `N ≥ 1`, `t > 0`, `W ∈ U(N)`. -/
theorem hasDerivAt_uN_heatKernel_eq_laplacian {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) (W : CompactU N) :
    HasDerivAt (fun s : ℝ => uNHeatKernel N s W) (uNGroupLaplacian N (uNHeatKernel N t) W) t := by
  by_cases h2 : 2 ≤ N
  · obtain ⟨⟨z, U⟩, rfl⟩ := u1MulSUN_surjective hN W
    let S := suNYM2DSystem N h2; let c0 : ℝ := 1 / ((N : ℝ) * Real.sqrt 2)
    let ζc (k : Fin N) : Circle := Circle.exp (2 * Real.pi * (k.1 : ℝ) / (N : ℝ))
    let ζs (k : Fin N) : CompactSU N := ((suNCenterZeta N)⁻¹) ^ k.1
    have hdt := hasDerivAt_uN_heatKernel_time_ge2 h2 ht z U
    suffices hlap : uNGroupLaplacian N (uNHeatKernel N t) (u1MulSUN N (z, U)) = _ by rwa [hlap]
    have hdiag (r : Fin N) : uNLeftDeriv N (Sum.inl r) (uNLeftDeriv N (Sum.inl r) (uNHeatKernel N t)) (u1MulSUN N (z, U)) =
        ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N,
          ((∑' m : ℤ, (-((m : ℂ) ^ 2 * (c0 : ℂ) ^ 2)) * (Real.exp (-(t / (N : ℝ)) * (m : ℝ) ^ 2 / 2) : ℂ) * ((z * ζc k : Circle) : ℂ) ^ m) * heatKernelG S t (ζs k * U) +
           2 * (∑' m : ℤ, ((m : ℂ) * Complex.I * (c0 : ℂ)) * (Real.exp (-(t / (N : ℝ)) * (m : ℝ) ^ 2 / 2) : ℂ) * ((z * ζc k : Circle) : ℂ) ^ m) *
             (∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
               LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N h2 lam.val (lam.dom h2) (ζs k * U) * LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL hN r))) +
           heatKernelG u1YM2DSystem (t / (N : ℝ)) (z * ζc k) *
             (∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
               LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N h2 lam.val (lam.dom h2) (ζs k * U) *
                 (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL hN r) * LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL hN r))))) :=
      (uN_heatKernel_diag_derivs h2 ht r z U).2.deriv
    have hoff_sym (pq : OffDiagPair N) : uNLeftDeriv N (Sum.inr (Sum.inl pq)) (uNLeftDeriv N (Sum.inr (Sum.inl pq)) (uNHeatKernel N t)) (u1MulSUN N (z, U)) =
        ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N, heatKernelG u1YM2DSystem (t / (N : ℝ)) (z * ζc k) *
          suNLeftDeriv N (Sum.inr (Sum.inl pq)) (suNLeftDeriv N (Sum.inr (Sum.inl pq)) (heatKernelG S t)) (ζs k * U) :=
      (uN_heatKernel_offdiag_derivs h2 ht (Sum.inr (Sum.inl pq)) (Sum.inr (Sum.inl pq)) (fun _ => rfl) z U).2.deriv
    have hoff_anti (pq : OffDiagPair N) : uNLeftDeriv N (Sum.inr (Sum.inr pq)) (uNLeftDeriv N (Sum.inr (Sum.inr pq)) (uNHeatKernel N t)) (u1MulSUN N (z, U)) =
        ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k : Fin N, heatKernelG u1YM2DSystem (t / (N : ℝ)) (z * ζc k) *
          suNLeftDeriv N (Sum.inr (Sum.inr pq)) (suNLeftDeriv N (Sum.inr (Sum.inr pq)) (heatKernelG S t)) (ζs k * U) :=
      (uN_heatKernel_offdiag_derivs h2 ht (Sum.inr (Sum.inr pq)) (Sum.inr (Sum.inr pq)) (fun _ => rfl) z U).2.deriv
    rw [uNGroupLaplacian, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp_rw [hdiag, hoff_sym, hoff_anti, ← Finset.mul_sum, ← mul_add]; congr 1
    conv_lhs => arg 1; rw [Finset.sum_comm]
    conv_lhs => arg 2; arg 1; rw [Finset.sum_comm]
    conv_lhs => arg 2; arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_; simp_rw [Finset.sum_add_distrib]
    have hc0_sum : ∑ _r : Fin N, (∑' m : ℤ, (-((m : ℂ) ^ 2 * (c0 : ℂ) ^ 2)) * (Real.exp (-(t / (N : ℝ)) * (m : ℝ) ^ 2 / 2) : ℂ) * ((z * ζc k : Circle) : ℂ) ^ m) * heatKernelG S t (ζs k * U) =
        (∑' m : ℤ, -(((m : ℝ) ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ) * (Real.exp (-(t / (N : ℝ)) * (m : ℝ) ^ 2 / 2) : ℂ) * ((z * ζc k : Circle) : ℂ) ^ m) * heatKernelG S t (ζs k * U) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← tsum_mul_left]; congr 1; refine tsum_congr fun m => ?_
      have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [c0, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_pow, Complex.ofReal_intCast, Complex.ofReal_ofNat, div_pow, mul_pow, hsq]; field_simp [hN0]
    have hsum_dp : ∑ r : Fin N, diagProjSL hN r = 0 := by
      apply Subtype.ext; ext i j
      have hv : ∀ s : Finset (Fin N), (∑ r ∈ s, diagProjSL hN r).1 = ∑ r ∈ s, (diagProjSL hN r).1 := fun s => by
        classical induction s using Finset.induction with | empty => rfl | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg ((diagProjSL hN a).1 + ·) ih
      rw [hv Finset.univ]; change (∑ r : Fin N, (diagProjSL hN r).1) i j = 0
      rw [Matrix.sum_apply]; simp only [diagProjSL, uNDiagGen, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
      by_cases hij : i = j
      · subst hij; simp only [and_self, Matrix.one_apply_eq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hN0]; ring
      · simp [show ∀ r : Fin N, ¬(i = r ∧ j = r) from fun r ⟨h1, h2⟩ => hij (h1.trans h2.symm), hij]
    have hcross_zero : ∑ r : Fin N, 2 * (∑' m : ℤ, ((m : ℂ) * Complex.I * (c0 : ℂ)) * (Real.exp (-(t / (N : ℝ)) * (m : ℝ) ^ 2 / 2) : ℂ) * ((z * ζc k : Circle) : ℂ) ^ m) *
        (∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
          LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N h2 lam.val (lam.dom h2) (ζs k * U) * LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL hN r))) = 0 := by
      rw [← Finset.mul_sum]
      let F0 (r : Fin N) (lam : SUNDomPart N) : ℂ := (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
        LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N h2 lam.val (lam.dom h2) (ζs k * U) * LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL hN r))
      suffices h0 : ∑ r : Fin N, ∑' lam : SUNDomPart N, F0 r lam = 0 by exact (congrArg _ h0).trans (mul_zero _)
      rw [← Summable.tsum_finsetSum (f := F0) fun r _ => Summable.of_norm_bounded ((summable_suN_heat_one_add_casimir h2 ht).mul_left (N : ℝ)) fun lam => by
        dsimp only [F0]; rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_mul_of_nonneg_left (suN_diagProj_trace_bounds h2 lam r (ζs k * U)).1 (by positivity)).trans_eq (by ring)]
      rw [tsum_congr fun lam => show ∑ r : Fin N, F0 r lam = 0 by
        dsimp only [F0]; rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum, ← map_sum, hsum_dp, map_zero, mul_zero, map_zero, mul_zero]]
      exact tsum_zero
    have hcart_eq : ∑ r : Fin N, heatKernelG u1YM2DSystem (t / (N : ℝ)) (z * ζc k) *
          (∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
            LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N h2 lam.val (lam.dom h2) (ζs k * U) *
              (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL hN r) * LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (diagProjSL hN r)))) =
        heatKernelG u1YM2DSystem (t / (N : ℝ)) (z * ζc k) * ∑ m : Fin (N - 1),
          suNLeftDeriv N (Sum.inl m) (suNLeftDeriv N (Sum.inl m) (heatKernelG S t)) (ζs k * U) := by
      rw [← Finset.mul_sum, suN_diagProj_sum_eq_cartan_laplacian h2 ht (ζs k * U)]
    rw [hc0_sum, hcross_zero, add_zero, hcart_eq, suNGroupLaplacian, Fintype.sum_sum_type, Fintype.sum_sum_type, mul_add, mul_add, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  · have h1 : N = 1 := by omega
    subst h1; let z : Circle := ⟨W.1 0 0, u1Entry_mem_circle W⟩
    have hEq (s : ℝ) (V : CompactU 1) : uNHeatKernel 1 s V = heatKernelG u1YM2DSystem s ⟨V.1 0 0, u1Entry_mem_circle V⟩ := by simp [uNHeatKernel]
    have hL2 : uNGroupLaplacian 1 (uNHeatKernel 1 t) W = ∑' m : ℤ, -(((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * (Real.exp (-t * (m : ℝ) ^ 2 / 2) : ℂ) * (z : ℂ) ^ m := by
      rw [uNGroupLaplacian, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one]
      have hemp : ∀ pq : OffDiagPair 1, False := fun pq => by have := pq.2; have := pq.1.1.isLt; have := pq.1.2.isLt; omega
      rw [Finset.sum_eq_zero (fun pq _ => (hemp pq).elim), Finset.sum_eq_zero (fun pq _ => (hemp pq).elim), add_zero, add_zero]
      have hd1 (V : CompactU 1) : uNLeftDeriv 1 (Sum.inl 0) (uNHeatKernel 1 t) V =
          ∑' m : ℤ, ((m : ℂ) * Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (Real.exp (-t * (m : ℝ) ^ 2 / 2) : ℂ) * (V.1 0 0) ^ m := by
        unfold uNLeftDeriv
        rw [show (fun s => uNHeatKernel 1 t (V * uNExp 1 (Sum.inl 0) s)) = fun s => heatKernelG u1YM2DSystem t (⟨V.1 0 0, u1Entry_mem_circle V⟩ * Circle.exp ((1 / Real.sqrt 2) * s)) from funext fun s => by
          rw [hEq]; congr 1; apply Subtype.ext; change (V.1 * (uNSymTorus 1 _).1) 0 0 = V.1 0 0 * (Circle.exp ((1 / Real.sqrt 2) * s) : ℂ)
          simp only [uNSymTorus, Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply_eq, ↓reduceIte, Circle.coe_exp]; congr 2; push_cast; ring]
        let zV : Circle := ⟨V.1 0 0, u1Entry_mem_circle V⟩
        have hz1 : ((zV * Circle.exp ((1 / Real.sqrt 2) * 0) : Circle) : ℂ) = V.1 0 0 :=
          congrArg (fun z : Circle => (z : ℂ)) (show zV * Circle.exp ((1 / Real.sqrt 2) * 0) = zV by rw [mul_zero, Circle.exp_zero, mul_one])
        exact ((hasDerivAt_u1_heatKernel_rot ht (1 / Real.sqrt 2) zV 0).congr_deriv (tsum_congr fun m => by rw [hz1])).deriv
      change deriv (fun s => uNLeftDeriv 1 (Sum.inl 0) (uNHeatKernel 1 t) (W * uNExp 1 (Sum.inl 0) s)) 0 = _
      rw [show (fun s => uNLeftDeriv 1 (Sum.inl 0) (uNHeatKernel 1 t) (W * uNExp 1 (Sum.inl 0) s)) =
          fun s => ∑' m : ℤ, ((m : ℂ) * Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (Real.exp (-t * (m : ℝ) ^ 2 / 2) : ℂ) * ((z * Circle.exp ((1 / Real.sqrt 2) * s) : Circle) : ℂ) ^ m from funext fun s => by
        rw [hd1]; refine tsum_congr fun m => by congr 2; change (W.1 * (uNSymTorus 1 _).1) 0 0 = (z : ℂ) * (Circle.exp ((1 / Real.sqrt 2) * s) : ℂ)
                                                simp only [uNSymTorus, Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply_eq, ↓reduceIte, Circle.coe_exp, z]; congr 2; push_cast; ring]
      rw [(hasDerivAt_u1_heatKernel_rot2 ht (1 / Real.sqrt 2) z 0).deriv]; refine tsum_congr fun m => ?_
      have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by rw [← Complex.ofReal_pow, one_div, inv_pow, Real.sq_sqrt zero_le_two, ← one_div]; push_cast; rfl
      rw [mul_zero, Circle.exp_zero, mul_one, hsq]
      simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_intCast, Complex.ofReal_ofNat]; ring
    rw [hL2, show (fun s => uNHeatKernel 1 s W) = fun s => heatKernelG u1YM2DSystem s z from funext fun s => hEq s W]
    exact hasDerivAt_u1_heatKernel_time ht z

/-- Uniform constant bound on `‖Δ_{U(N)} K_s^{U(N)}(W)‖` for all `s ≥ t₀ > 0` and all `W ∈ U(N)`. -/
lemma uN_heatKernel_laplacian_norm_le {N : ℕ} (hN : 1 ≤ N) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ M : ℝ, ∀ s : ℝ, t₀ ≤ s → ∀ W : CompactU N, ‖uNGroupLaplacian N (uNHeatKernel N s) W‖ ≤ M := by
  by_cases h2 : 2 ≤ N
  · let S := suNYM2DSystem N h2; have hdiv : 0 < t₀ / (N : ℝ) := div_pos ht₀ (by positivity)
    let M1 := ∑' m : ℤ, (1 / (2 * (N : ℝ))) * (|(m : ℝ)| ^ 2 * Real.exp (-(t₀ / (N : ℝ)) * (m : ℝ) ^ 2 / 2))
    let M2 := ∑' lam : SUNDomPart N, (S.dim lam : ℝ) ^ 2 * Real.exp (-t₀ * suNCasimir N lam.val)
    let M3 := ∑' m : ℤ, Real.exp (-(t₀ / (N : ℝ)) * (m : ℝ) ^ 2 / 2)
    let M4 := ∑' lam : SUNDomPart N, suNCasimir N lam.val * (S.dim lam : ℝ) ^ 2 * Real.exp (-t₀ * suNCasimir N lam.val)
    refine ⟨M1 * M2 + M3 * M4, fun s hs W => ?_⟩
    have hs0 : 0 < s := lt_of_lt_of_le ht₀ hs
    obtain ⟨⟨z, U⟩, rfl⟩ := u1MulSUN_surjective hN W
    let ζc (k : Fin N) : Circle := Circle.exp (2 * Real.pi * (k.1 : ℝ) / (N : ℝ))
    let ζs (k : Fin N) : CompactSU N := ((suNCenterZeta N)⁻¹) ^ k.1
    rw [(hasDerivAt_uN_heatKernel_eq_laplacian hN hs0 _).unique (hasDerivAt_uN_heatKernel_time_ge2 h2 hs0 z U),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hterm (k : Fin N) : ‖(∑' m : ℤ, -(((m : ℝ) ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ) * (Real.exp (-(s / (N : ℝ)) * (m : ℝ) ^ 2 / 2) : ℂ) * ((z * ζc k : Circle) : ℂ) ^ m) * heatKernelG S s (ζs k * U) +
        heatKernelG u1YM2DSystem (s / (N : ℝ)) (z * ζc k) * suNGroupLaplacian N (heatKernelG S s) (ζs k * U)‖ ≤ M1 * M2 + M3 * M4 := by
      have hb1 : ‖∑' m : ℤ, -(((m : ℝ) ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ) * (Real.exp (-(s / (N : ℝ)) * (m : ℝ) ^ 2 / 2) : ℂ) * ((z * ζc k : Circle) : ℂ) ^ m‖ ≤ M1 := by
        have hpt (m : ℤ) : ‖-(((m : ℝ) ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ) * (Real.exp (-(s / (N : ℝ)) * (m : ℝ) ^ 2 / 2) : ℂ) * ((z * ζc k : Circle) : ℂ) ^ m‖ ≤
            (1 / (2 * (N : ℝ))) * (|(m : ℝ)| ^ 2 * Real.exp (-(t₀ / (N : ℝ)) * (m : ℝ) ^ 2 / 2)) := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, norm_zpow, Circle.norm_coe, one_zpow, mul_one,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, sq_abs]
          have hexp : Real.exp (-(s / (N : ℝ)) * (m : ℝ) ^ 2 / 2) ≤ Real.exp (-(t₀ / (N : ℝ)) * (m : ℝ) ^ 2 / 2) :=
            Real.exp_le_exp.mpr (by have : t₀ / (N : ℝ) ≤ s / (N : ℝ) := div_le_div_of_nonneg_right hs (by positivity); nlinarith [sq_nonneg (m : ℝ)])
          calc (m : ℝ) ^ 2 / (2 * (N : ℝ)) * Real.exp (-(s / (N : ℝ)) * (m : ℝ) ^ 2 / 2) ≤ (m : ℝ) ^ 2 / (2 * (N : ℝ)) * Real.exp (-(t₀ / (N : ℝ)) * (m : ℝ) ^ 2 / 2) := by gcongr
            _ = 1 / (2 * (N : ℝ)) * ((m : ℝ) ^ 2 * Real.exp (-(t₀ / (N : ℝ)) * (m : ℝ) ^ 2 / 2)) := by ring
        have hdom := (summable_u1_heat_pow 2 hdiv).mul_left (1 / (2 * (N : ℝ)))
        have hsm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hdom
        exact (norm_tsum_le_tsum_norm hsm).trans (hsm.tsum_le_tsum hpt hdom)
      have hb2 : ‖heatKernelG S s (ζs k * U)‖ ≤ M2 := by
        have hpt (lam : SUNDomPart N) : ‖(S.dim lam : ℂ) * (Real.exp (-s * S.casimir lam) : ℂ) * S.char lam (ζs k * U)‖ ≤ (S.dim lam : ℝ) ^ 2 * Real.exp (-t₀ * suNCasimir N lam.val) := by
          rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hexp : Real.exp (-s * S.casimir lam) ≤ Real.exp (-t₀ * suNCasimir N lam.val) := Real.exp_le_exp.mpr (by change -s * suNCasimir N lam.val ≤ _; nlinarith [suNCasimir_nonneg h2 lam])
          have h3 := S.char_norm_le lam (ζs k * U)
          calc (S.dim lam : ℝ) * Real.exp (-s * S.casimir lam) * ‖S.char lam (ζs k * U)‖ ≤ (S.dim lam : ℝ) * Real.exp (-t₀ * suNCasimir N lam.val) * (S.dim lam : ℝ) := by gcongr
            _ = (S.dim lam : ℝ) ^ 2 * Real.exp (-t₀ * suNCasimir N lam.val) := by ring
        have hdom : Summable fun lam : SUNDomPart N => (S.dim lam : ℝ) ^ 2 * Real.exp (-t₀ * suNCasimir N lam.val) := S.heat_summable t₀ ht₀
        have hsm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hdom
        exact (norm_tsum_le_tsum_norm hsm).trans (hsm.tsum_le_tsum hpt hdom)
      have hb3 : ‖heatKernelG u1YM2DSystem (s / (N : ℝ)) (z * ζc k)‖ ≤ M3 := by
        have hpt (m : ℤ) : ‖(u1YM2DSystem.dim m : ℂ) * (Real.exp (-(s / (N : ℝ)) * u1YM2DSystem.casimir m) : ℂ) * u1YM2DSystem.char m (z * ζc k)‖ ≤ Real.exp (-(t₀ / (N : ℝ)) * (m : ℝ) ^ 2 / 2) := by
          simp only [u1YM2DSystem, Nat.cast_one, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_zpow, Circle.norm_coe, one_zpow, mul_one]
          exact Real.exp_le_exp.mpr (by have : t₀ / (N : ℝ) ≤ s / (N : ℝ) := div_le_div_of_nonneg_right hs (by positivity); nlinarith [sq_nonneg (m : ℝ)])
        have hdom : Summable fun m : ℤ => Real.exp (-(t₀ / (N : ℝ)) * (m : ℝ) ^ 2 / 2) := by
          simpa [u1YM2DSystem, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using u1YM2DSystem.heat_summable (t₀ / (N : ℝ)) hdiv
        have hsm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hdom
        exact (norm_tsum_le_tsum_norm hsm).trans (hsm.tsum_le_tsum hpt hdom)
      have hb4 := suN_heatKernel_laplacian_norm_le h2 ht₀ hs (ζs k * U)
      have hM1 : 0 ≤ M1 := tsum_nonneg fun _ => by positivity
      have hM2 : 0 ≤ M2 := tsum_nonneg fun _ => by positivity
      have hM3 : 0 ≤ M3 := tsum_nonneg fun _ => by positivity
      have hM4 : 0 ≤ M4 := tsum_nonneg fun lam => mul_nonneg (mul_nonneg (suNCasimir_nonneg h2 lam) (sq_nonneg _)) (Real.exp_pos _).le
      exact (norm_add_le _ _).trans (add_le_add ((norm_mul _ _).le.trans (mul_le_mul hb1 hb2 (norm_nonneg _) hM1))
        ((norm_mul _ _).le.trans (mul_le_mul hb3 hb4 (norm_nonneg _) hM3)))
    calc (1 / (N : ℝ)) * ‖∑ k : Fin N, _‖ ≤ (1 / (N : ℝ)) * ∑ k : Fin N, ‖_‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (N : ℝ)) * ∑ _k : Fin N, (M1 * M2 + M3 * M4) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) (by positivity)
      _ = M1 * M2 + M3 * M4 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [(by positivity : (N : ℝ) ≠ 0)]
  · have h1 : N = 1 := by omega
    subst h1
    refine ⟨∑' m : ℤ, (1 / 2 : ℝ) * (|(m : ℝ)| ^ 2 * Real.exp (-t₀ * (m : ℝ) ^ 2 / 2)), fun s hs W => ?_⟩
    have hs0 : 0 < s := lt_of_lt_of_le ht₀ hs; let z : Circle := ⟨W.1 0 0, u1Entry_mem_circle W⟩
    have hEq := (hasDerivAt_uN_heatKernel_eq_laplacian (by omega) hs0 W).unique (by
      rw [show (fun r => uNHeatKernel 1 r W) = fun r => heatKernelG u1YM2DSystem r z from funext fun r => by simp [uNHeatKernel, z]]
      exact hasDerivAt_u1_heatKernel_time hs0 z)
    rw [hEq]
    have hpt (m : ℤ) : ‖-(((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * (Real.exp (-s * (m : ℝ) ^ 2 / 2) : ℂ) * (z : ℂ) ^ m‖ ≤ (1 / 2 : ℝ) * (|(m : ℝ)| ^ 2 * Real.exp (-t₀ * (m : ℝ) ^ 2 / 2)) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, norm_zpow, Circle.norm_coe, one_zpow, mul_one,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, sq_abs]
      have hexp : Real.exp (-s * (m : ℝ) ^ 2 / 2) ≤ Real.exp (-t₀ * (m : ℝ) ^ 2 / 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (m : ℝ)])
      calc (m : ℝ) ^ 2 / 2 * Real.exp (-s * (m : ℝ) ^ 2 / 2) ≤ (m : ℝ) ^ 2 / 2 * Real.exp (-t₀ * (m : ℝ) ^ 2 / 2) := by gcongr
        _ = 1 / 2 * ((m : ℝ) ^ 2 * Real.exp (-t₀ * (m : ℝ) ^ 2 / 2)) := by ring
    have hdom := (summable_u1_heat_pow 2 ht₀).mul_left (1 / 2)
    have hsm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hdom
    exact (norm_tsum_le_tsum_norm hsm).trans (hsm.tsum_le_tsum hpt hdom)
end
end EverythingIsALie.YangMills2D.UNHeatEquation
