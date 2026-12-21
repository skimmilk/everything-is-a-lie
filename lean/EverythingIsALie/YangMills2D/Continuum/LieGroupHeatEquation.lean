/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.LieGroupLaplacian

/-!
# Exact All-`N` (`N ≥ 2`) `SU(N)` Continuum Heat Equation PDE on `CompactSU N`

Builds on `YangMills2DLieGroupLaplacian` to differentiate `suNGroupIrrep` along `suNExp`, prove
the exact character eigenvalue `suNGroupLaplacian_suN_char`, establish operator-norm and
heat-series bounds, and prove the exact all-`N` continuum heat equation PDE
`hasDerivAt_suN_heatKernel_eq_laplacian` (`∂_t K_t^{SU(N)} = Δ_{SU(N)} K_t^{SU(N)}`) with
uniform time-derivative bounds `suN_heatKernel_laplacian_norm_le`.
-/

namespace EverythingIsALie.YangMills2D.LieGroupHeatEquation
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter Topology LieAlgebra LieModule RootPairing
open EverythingIsALie.CompactLie EverythingIsALie.Lie EverythingIsALie.CompactLie.LieGeneralHaar
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.SUNRepBridge
open EverythingIsALie.Lie.ComplexWeylCharacterTheorem
open EverythingIsALie.Lie.UniversalSUNCubicAnomalyBridge
open EverythingIsALie.YangMills2D.FierzIdentities
open EverythingIsALie.YangMills2D.CompactGroup EverythingIsALie.YangMills2D.SUN

noncomputable section
/-! ### 3. Differentiating `suNGroupIrrep`, Operator Bounds, and All-`N` `SU(N)` Heat Equation PDE -/

private lemma hasDerivAt_suNGroupIrrep_zero {N : ℕ} (hN : 2 ≤ N) {lam : Fin N → ℕ}
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0)
    {γ : ℝ → CompactSU N} {X : SL N} (h0 : γ 0 = 1)
    (hderiv : ∀ i j, HasDerivAt (fun t => (γ t).1 i j) (X.1 i j) 0) :
    HasDerivAt (fun t : ℝ => LinearMap.toContinuousLinearMap (suNGroupIrrep N hN lam hlam (γ t)))
      (LinearMap.toContinuousLinearMap (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) X)) 0 := by
  let V := suNIrrepSubmodule N lam; let ks := suNFundFactors N lam
  let toEndV : (TensorIdx N ks → TensorIdx N ks → ℂ) →ₗ[ℂ] (SUNIrrepSpace N lam →ₗ[ℂ] SUNIrrepSpace N lam) :=
    { toFun := fun M => V.toSubmodule.orthogonalProjectionOnto.toLinearMap.comp ((Matrix.toEuclideanLin (Matrix.of M)).comp V.toSubmodule.subtype)
      map_add' := fun M₁ M₂ => LinearMap.ext fun v => by
        change V.toSubmodule.orthogonalProjectionOnto (Matrix.toEuclideanLin (Matrix.of M₁ + Matrix.of M₂) v.1) = _; rw [map_add, LinearMap.add_apply, map_add]; rfl
      map_smul' := fun c M => LinearMap.ext fun v => by
        change V.toSubmodule.orthogonalProjectionOnto (Matrix.toEuclideanLin (c • Matrix.of M) v.1) = _; rw [map_smul, LinearMap.smul_apply, map_smul]; rfl }
  let Lc : (TensorIdx N ks → TensorIdx N ks → ℂ) →ₗ[ℂ] (SUNIrrepSpace N lam →L[ℂ] SUNIrrepSpace N lam) :=
    { toFun := fun M => LinearMap.toContinuousLinearMap (toEndV M)
      map_add' := fun _ _ => ContinuousLinearMap.ext fun v => by simp [map_add]
      map_smul' := fun (c : ℂ) M => ContinuousLinearMap.ext fun v => by simp [map_smul] }
  let L := (LinearMap.toContinuousLinearMap Lc).restrictScalars ℝ
  have hL : HasDerivAt (fun t : ℝ => L (fun α β => tensorGroupMat ks (γ t).1 α β)) (L (fun α β => tensorLieMat ks X.1 α β)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun α => hasDerivAt_pi.mpr fun β => hasDerivAt_tensorGroupMat ks (by rw [h0]; rfl) hderiv α β)
  exact (hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ContinuousLinearMap.ext fun v =>
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (suNGroupIrrep N hN lam hlam (γ t) v)).symm)).congr_deriv
    (ContinuousLinearMap.ext fun v => Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) X v))

lemma hasDerivAt_suNGroupIrrep_oneParam {N : ℕ} (hN : 2 ≤ N) {lam : Fin N → ℕ}
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0)
    {γ : ℝ → CompactSU N} {X : SL N} (h0 : γ 0 = 1) (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hderiv : ∀ i j, HasDerivAt (fun t => (γ t).1 i j) (X.1 i j) 0) (U : CompactSU N) (s : ℝ) :
    HasDerivAt (fun t : ℝ => LinearMap.toContinuousLinearMap (suNGroupIrrep N hN lam hlam (U * γ t)))
      (LinearMap.toContinuousLinearMap (suNGroupIrrep N hN lam hlam (U * γ s) * LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) X)) s := by
  have hAt0 := hasDerivAt_suNGroupIrrep_zero hN hlam h0 hderiv
  let mulLc : (SUNIrrepSpace N lam →L[ℂ] SUNIrrepSpace N lam) →ₗ[ℂ] (SUNIrrepSpace N lam →L[ℂ] SUNIrrepSpace N lam) :=
    { toFun := fun f => LinearMap.toContinuousLinearMap (suNGroupIrrep N hN lam hlam (U * γ s) * f.toLinearMap)
      map_add' := fun f g => ContinuousLinearMap.ext fun v => by
        change (suNGroupIrrep N hN lam hlam (U * γ s)) (f v + g v) = _; exact map_add _ _ _
      map_smul' := fun (c : ℂ) f => ContinuousLinearMap.ext fun v => by
        change (suNGroupIrrep N hN lam hlam (U * γ s)) (c • f v) = _; exact map_smul _ _ _ }
  let mulL := (LinearMap.toContinuousLinearMap mulLc).restrictScalars ℝ
  have h0' : HasDerivAt (fun h : ℝ => mulL (LinearMap.toContinuousLinearMap (suNGroupIrrep N hN lam hlam (γ h))))
      (mulL (LinearMap.toContinuousLinearMap (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) X))) ((fun t : ℝ => t - s) s) := by
    dsimp only; rw [sub_self]; exact mulL.hasFDerivAt.comp_hasDerivAt 0 hAt0
  have hsh := (h0'.scomp (h := fun t : ℝ => t - s) s ((hasDerivAt_id s).sub_const s)).congr_deriv (one_smul ℝ _)
  exact (hsh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ContinuousLinearMap.ext fun v => by
      change (suNGroupIrrep N hN lam hlam (U * γ t)) v =
        (suNGroupIrrep N hN lam hlam (U * γ s) * suNGroupIrrep N hN lam hlam (γ (t - s))) v
      rw [← map_mul, mul_assoc, ← hadd, add_sub_cancel])).congr_deriv (ContinuousLinearMap.ext fun _ => rfl)

private def traceRightCLM {N : ℕ} (lam : Fin N → ℕ) (T : Module.End ℂ (SUNIrrepSpace N lam)) :
    (SUNIrrepSpace N lam →L[ℂ] SUNIrrepSpace N lam) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => LinearMap.trace ℂ (SUNIrrepSpace N lam) (f.toLinearMap * T)
      map_add' := fun f g => by change LinearMap.trace ℂ _ ((f.toLinearMap + g.toLinearMap) * T) = _; rw [add_mul, map_add]
      map_smul' := fun (c : ℂ) f => by change LinearMap.trace ℂ _ ((c • f.toLinearMap) * T) = _; rw [Algebra.smul_mul_assoc, map_smul]; rfl }

lemma hasDerivAt_suN_char_oneParam {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N)
    {γ : ℝ → CompactSU N} {X : SL N} (h0 : γ 0 = 1) (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hderiv : ∀ i j, HasDerivAt (fun t => (γ t).1 i j) (X.1 i j) 0) (U : CompactSU N) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (suNYM2DSystem N hN).char lam (U * γ t))
      (LinearMap.trace ℂ (SUNIrrepSpace N lam.val)
        (suNGroupIrrep N hN lam.val (lam.dom hN) (U * γ s) * LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) X)) s := by
  have h := ((traceRightCLM lam.val 1).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_suNGroupIrrep_oneParam hN (lam.dom hN) h0 hadd hderiv U s)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [traceRightCLM, suNYM2DSystem]) |>.congr_deriv (by simp [traceRightCLM])

lemma hasDerivAt_suN_char_oneParam_second {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N)
    {γ : ℝ → CompactSU N} {X : SL N} (h0 : γ 0 = 1) (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hderiv : ∀ i j, HasDerivAt (fun t => (γ t).1 i j) (X.1 i j) 0) (U : CompactSU N) (s : ℝ) :
    HasDerivAt (fun t : ℝ => LinearMap.trace ℂ (SUNIrrepSpace N lam.val)
        (suNGroupIrrep N hN lam.val (lam.dom hN) (U * γ t) * LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) X))
      (LinearMap.trace ℂ (SUNIrrepSpace N lam.val)
        (suNGroupIrrep N hN lam.val (lam.dom hN) (U * γ s) *
          (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) X * LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) X))) s := by
  have h := ((traceRightCLM lam.val (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) X)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_suNGroupIrrep_oneParam hN (lam.dom hN) h0 hadd hderiv U s)
  exact h.congr_deriv (by change LinearMap.trace ℂ _ (_ * _ * _) = _; rw [mul_assoc])

private lemma trace_mul_I_sq {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (U : CompactSU N) (a : SUNGenIdx N) :
    LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) U *
      (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a) *
       LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a))) =
    -LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) U *
      (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (suNGenSL N a) *
       LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (suNGenSL N a))) := by
  rw [map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
    smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]

private lemma sum_trace_casimir {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (U : CompactSU N) :
    ∑ a : SUNGenIdx N, LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) U *
      (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a) *
       LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a))) =
    -((suNCasimir N lam.val : ℝ) : ℂ) * (suNYM2DSystem N hN).char lam U := by
  simp_rw [trace_mul_I_sq hN lam U]; rw [Finset.sum_neg_distrib, ← map_sum, ← Finset.mul_sum]
  change -LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) U * suNCasimirEnd N lam.val) = _
  rw [suNCasimirEnd_eq_smul hN (lam.dom hN), Algebra.mul_smul_comm, map_smul, smul_eq_mul, neg_mul]; rfl

/-- **Exact Casimir–Laplacian Eigenfunction Equation for Every Irreducible `SU(N)` Character.** -/
theorem suNGroupLaplacian_suN_char {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (U : CompactSU N) :
    suNGroupLaplacian N ((suNYM2DSystem N hN).char lam) U = -((suNCasimir N lam.val : ℝ) : ℂ) * (suNYM2DSystem N hN).char lam U := by
  have hL2 (a : SUNGenIdx N) : suNLeftDeriv N a (suNLeftDeriv N a ((suNYM2DSystem N hN).char lam)) U =
      LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) U *
        (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a) *
         LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a))) := by
    have hd0 : ∀ i j, HasDerivAt (fun t => (suNExp N a t).1 i j) ((Complex.I • suNGenSL N a).1 i j) 0 := hasDerivAt_suNExp_zero N a
    have hL1 : suNLeftDeriv N a ((suNYM2DSystem N hN).char lam) = fun V =>
        LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) V *
          LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a)) :=
      funext fun V => by simpa [suNLeftDeriv, suNExp_zero] using (hasDerivAt_suN_char_oneParam hN lam (suNExp_zero N a) (suNExp_add N a) hd0 V 0).deriv
    rw [hL1, suNLeftDeriv]; simpa [suNExp_zero] using (hasDerivAt_suN_char_oneParam_second hN lam (suNExp_zero N a) (suNExp_add N a) hd0 U 0).deriv
  simp_rw [suNGroupLaplacian, hL2]; exact sum_trace_casimir hN lam U

private lemma re_inner_self_eq_norm_sq {ι : Type*} [Fintype ι] (w : EuclideanSpace ℂ ι) :
    (inner ℂ w w).re = ‖w‖ ^ 2 :=
  (congrFun RCLike.re_eq_complex_re _).symm.trans (inner_self_eq_norm_sq (𝕜 := ℂ) w)

private lemma suN_dρ_hermitian {N : ℕ} (lam : Fin N → ℕ) (b : SUNGenIdx N) (v : SUNIrrepSpace N lam) :
    (inner ℂ v.1 ((LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) (suNGenSL N b) *
      LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) (suNGenSL N b)) v).1).re =
    ‖(LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) (suNGenSL N b) v).1‖ ^ 2 := by
  let w := LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) (suNGenSL N b) v
  have h1 : inner ℂ v.1 (Matrix.toEuclideanLin (tensorLieMat (suNFundFactors N lam) (suNGen N b)) w.1) =
      inner ℂ w.1 w.1 := by
    rw [← inner_conj_symm, inner_toEuclideanLin_adjoint, tensorLieMat_conjTranspose, suNGen_isHermitian N b, inner_conj_symm]
    rfl
  exact (congrArg Complex.re h1).trans (re_inner_self_eq_norm_sq w.1)

private lemma suNCasimirEnd_val_eq_sum {N : ℕ} (lam : Fin N → ℕ) (v : SUNIrrepSpace N lam) :
    (suNCasimirEnd N lam v).1 =
      ∑ b : SUNGenIdx N, ((LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) (suNGenSL N b) *
        LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) (suNGenSL N b)) v).1 := by
  unfold suNCasimirEnd
  rw [LinearMap.sum_apply]
  exact AddSubmonoidClass.coe_finsetSum _ _

lemma suN_dρ_norm_le {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (a : SUNGenIdx N) (v : SUNIrrepSpace N lam.val) :
    ‖(LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (suNGenSL N a) v).1‖ ^ 2 ≤ suNCasimir N lam.val * ‖v.1‖ ^ 2 := by
  have hcas_v : (suNCasimirEnd N lam.val v).1 = ((suNCasimir N lam.val : ℝ) : ℂ) • v.1 := by
    have h := LinearMap.congr_fun (suNCasimirEnd_eq_smul hN (lam.dom hN)) v
    rw [LinearMap.smul_apply, LinearMap.id_apply] at h
    exact (congrArg Subtype.val h).trans (SetLike.val_smul _ _ v)
  have hsum : ∑ b : SUNGenIdx N, ‖(LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (suNGenSL N b) v).1‖ ^ 2 =
      suNCasimir N lam.val * ‖v.1‖ ^ 2 := by
    calc ∑ b : SUNGenIdx N, ‖(LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (suNGenSL N b) v).1‖ ^ 2
        = ∑ b : SUNGenIdx N, (inner ℂ v.1 ((LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (suNGenSL N b) *
            LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (suNGenSL N b)) v).1).re :=
          Finset.sum_congr rfl fun b _ => (suN_dρ_hermitian lam.val b v).symm
      _ = (inner ℂ v.1 (suNCasimirEnd N lam.val v).1).re := by rw [suNCasimirEnd_val_eq_sum, inner_sum, Complex.re_sum]
      _ = (inner ℂ v.1 (((suNCasimir N lam.val : ℝ) : ℂ) • v.1)).re := by rw [hcas_v]
      _ = suNCasimir N lam.val * ‖v.1‖ ^ 2 := by
          rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, re_inner_self_eq_norm_sq]
  rw [← hsum]
  exact Finset.single_le_sum (f := fun b : SUNGenIdx N => ‖(LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (suNGenSL N b) v).1‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

lemma suN_trace_mul_norm_le {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (U : CompactSU N)
    (T : Module.End ℂ (SUNIrrepSpace N lam.val)) {C : ℝ}
    (hT : ∀ v : SUNIrrepSpace N lam.val, ‖(T v).1‖ ≤ C * ‖v.1‖) :
    ‖LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) U * T)‖ ≤
      ((suNYM2DSystem N hN).dim lam : ℝ) * C := by
  let V := (suNIrrepSubmodule N lam.val).toSubmodule; let b := stdOrthonormalBasis ℂ V
  let ρ := suNGroupIrrep N hN lam.val (lam.dom hN)
  change ‖LinearMap.trace ℂ V (ρ U * T)‖ ≤ _
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
  change ‖∑ i, LinearMap.toMatrix b.toBasis b.toBasis (ρ U * T) i i‖ ≤ _
  calc ‖∑ i, LinearMap.toMatrix b.toBasis b.toBasis (ρ U * T) i i‖
      ≤ ∑ i, ‖LinearMap.toMatrix b.toBasis b.toBasis (ρ U * T) i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℂ V), C := Finset.sum_le_sum fun i _ => by
        rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
        have h1 := norm_inner_le_norm (𝕜 := ℂ) (b i) ((ρ U * T) (b i))
        have hnormU : ‖((ρ U) (T (b i))).1‖ = ‖(T (b i)).1‖ := by
          have hsq := congrArg Complex.re (suNGroupIrrep_unitary hN lam.val (lam.dom hN) U (T (b i)) (T (b i)))
          rw [re_inner_self_eq_norm_sq, re_inner_self_eq_norm_sq] at hsq
          nlinarith [norm_nonneg ((ρ U) (T (b i))).1, norm_nonneg (T (b i)).1]
        have hbi : ‖(b i).1‖ = 1 := b.orthonormal.1 i
        calc ‖inner ℂ (b i) ((ρ U * T) (b i))‖ ≤ ‖b i‖ * ‖(ρ U * T) (b i)‖ := h1
          _ = 1 * ‖(T (b i)).1‖ := by rw [b.orthonormal.1 i]; exact congrArg (1 * ·) hnormU
          _ ≤ C * ‖(b i).1‖ := by rw [one_mul]; exact hT (b i)
          _ = C := by rw [hbi, mul_one]
    _ = ((suNYM2DSystem N hN).dim lam : ℝ) * C := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

lemma suN_char_deriv_norm_le {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (a : SUNGenIdx N) (U : CompactSU N) :
    let dρ := LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val)
    let ρ := suNGroupIrrep N hN lam.val (lam.dom hN)
    ‖LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (ρ U * dρ (Complex.I • suNGenSL N a))‖ ≤ ((suNYM2DSystem N hN).dim lam : ℝ) * (1 + suNCasimir N lam.val) ∧
    ‖LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (ρ U * (dρ (Complex.I • suNGenSL N a) * dρ (Complex.I • suNGenSL N a)))‖ ≤ ((suNYM2DSystem N hN).dim lam : ℝ) * suNCasimir N lam.val := by
  let dρ := LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val)
  have hcas_nn : 0 ≤ suNCasimir N lam.val := suNCasimir_nonneg hN lam
  have hT1 (v : SUNIrrepSpace N lam.val) : ‖(dρ (suNGenSL N a) v).1‖ ≤ Real.sqrt (suNCasimir N lam.val) * ‖v.1‖ := by
    have hsq := suN_dρ_norm_le hN lam a v
    have hr : (Real.sqrt (suNCasimir N lam.val) * ‖v.1‖) ^ 2 = suNCasimir N lam.val * ‖v.1‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hcas_nn]
    nlinarith [norm_nonneg (dρ (suNGenSL N a) v).1, mul_nonneg (Real.sqrt_nonneg (suNCasimir N lam.val)) (norm_nonneg v.1)]
  refine ⟨suN_trace_mul_norm_le hN lam U _ (C := 1 + suNCasimir N lam.val) fun v => ?_,
    suN_trace_mul_norm_le hN lam U _ (C := suNCasimir N lam.val) fun v => ?_⟩
  · rw [map_smul, LinearMap.smul_apply, SetLike.val_smul, norm_smul, Complex.norm_I, one_mul]
    exact (hT1 v).trans (mul_le_mul_of_nonneg_right (by nlinarith [Real.sq_sqrt hcas_nn, Real.sqrt_nonneg (suNCasimir N lam.val)]) (norm_nonneg _))
  · rw [map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, LinearMap.neg_apply,
      show (-(dρ (suNGenSL N a) * dρ (suNGenSL N a)) v).1 = -((dρ (suNGenSL N a) * dρ (suNGenSL N a)) v).1 from rfl, norm_neg, Module.End.mul_apply]
    calc ‖(dρ (suNGenSL N a) (dρ (suNGenSL N a) v)).1‖ ≤ Real.sqrt (suNCasimir N lam.val) * (Real.sqrt (suNCasimir N lam.val) * ‖v.1‖) :=
          (hT1 _).trans (mul_le_mul_of_nonneg_left (hT1 v) (Real.sqrt_nonneg _))
      _ = suNCasimir N lam.val * ‖v.1‖ := by rw [← mul_assoc, Real.mul_self_sqrt hcas_nn]

private lemma mul_exp_neg_le {t x : ℝ} (ht : 0 < t) : x * Real.exp (-t * x) ≤ (2 / t) * Real.exp (-(t / 2) * x) := by
  have h1 : (t / 2) * x ≤ Real.exp ((t / 2) * x) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp ((t / 2) * x))
  have h2 : Real.exp (-t * x) = Real.exp (-(t / 2) * x) * (Real.exp ((t / 2) * x))⁻¹ := by rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have h3 : x ≤ (2 / t) * Real.exp ((t / 2) * x) := by
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / t by positivity)
    have hmul : (2 / t) * ((t / 2) * x) = x := by field_simp [ht.ne']
    linarith
  rw [h2, ← mul_assoc]
  calc x * Real.exp (-(t / 2) * x) * (Real.exp ((t / 2) * x))⁻¹
      ≤ ((2 / t) * Real.exp ((t / 2) * x)) * Real.exp (-(t / 2) * x) * (Real.exp ((t / 2) * x))⁻¹ := by gcongr
    _ = (2 / t) * Real.exp (-(t / 2) * x) := by rw [mul_right_comm _ (Real.exp (-(t / 2) * x)), mul_assoc (2 / t), mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]

/-- Summability of `C₂(lam) d_lam² exp(-t C₂(lam))` for all `N ≥ 2` and `t > 0`. -/
lemma summable_suN_heat_casimir {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) :
    Summable fun lam : SUNDomPart N => suNCasimir N lam.val * ((suNYM2DSystem N hN).dim lam : ℝ) ^ 2 * Real.exp (-t * suNCasimir N lam.val) :=
  Summable.of_nonneg_of_le (fun lam => mul_nonneg (mul_nonneg (suNCasimir_nonneg hN lam) (sq_nonneg _)) (Real.exp_pos _).le)
    (fun lam => by
      calc suNCasimir N lam.val * ((suNYM2DSystem N hN).dim lam : ℝ) ^ 2 * Real.exp (-t * suNCasimir N lam.val)
          = ((suNYM2DSystem N hN).dim lam : ℝ) ^ 2 * (suNCasimir N lam.val * Real.exp (-t * suNCasimir N lam.val)) := by ring
        _ ≤ ((suNYM2DSystem N hN).dim lam : ℝ) ^ 2 * ((2 / t) * Real.exp (-(t / 2) * suNCasimir N lam.val)) :=
            mul_le_mul_of_nonneg_left (mul_exp_neg_le ht) (sq_nonneg _)
        _ = (2 / t) * (((suNYM2DSystem N hN).dim lam : ℝ) ^ 2 * Real.exp (-(t / 2) * suNCasimir N lam.val)) := by ring)
    (((suNYM2DSystem N hN).heat_summable (t / 2) (half_pos ht)).mul_left (2 / t))

lemma summable_suN_heat_one_add_casimir {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) :
    Summable fun lam : SUNDomPart N => ((suNYM2DSystem N hN).dim lam : ℝ) ^ 2 * (1 + suNCasimir N lam.val) * Real.exp (-t * suNCasimir N lam.val) :=
  (((suNYM2DSystem N hN).heat_summable t ht).add (summable_suN_heat_casimir hN ht)).congr fun lam => by
    change ((suNYM2DSystem N hN).dim lam : ℝ) ^ 2 * Real.exp (-t * suNCasimir N lam.val) + _ = _; ring

/-- Exact term-by-term time derivative of the all-`N` `SU(N)` heat kernel for `t > 0`. -/
theorem hasDerivAt_suN_heatKernel_time {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) (U : CompactSU N) :
    HasDerivAt (fun s : ℝ => heatKernelG (suNYM2DSystem N hN) s U)
      (∑' lam : SUNDomPart N, -((suNCasimir N lam.val : ℝ) : ℂ) * ((suNYM2DSystem N hN).dim lam : ℂ) *
        (Real.exp (-t * suNCasimir N lam.val) : ℂ) * (suNYM2DSystem N hN).char lam U) t := by
  let S := suNYM2DSystem N hN; let a := t / 2; have ha : 0 < a := half_pos ht
  let g : SUNDomPart N → ℝ → ℂ := fun lam s => (S.dim lam : ℂ) * (Real.exp (-s * suNCasimir N lam.val) : ℂ) * S.char lam U
  let g' : SUNDomPart N → ℝ → ℂ := fun lam s => -((suNCasimir N lam.val : ℝ) : ℂ) * (S.dim lam : ℂ) * (Real.exp (-s * suNCasimir N lam.val) : ℂ) * S.char lam U
  exact hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g')
    (u := fun lam : SUNDomPart N => suNCasimir N lam.val * (S.dim lam : ℝ) ^ 2 * Real.exp (-a * suNCasimir N lam.val))
    (summable_suN_heat_casimir hN ha) isOpen_Ioi isPreconnected_Ioi
    (fun lam s _ => by
      have hlin : HasDerivAt (fun r : ℝ => -r * suNCasimir N lam.val) (-suNCasimir N lam.val) s := by simpa using (hasDerivAt_id s).neg.mul_const (suNCasimir N lam.val)
      exact (((hlin.exp.ofReal_comp).const_mul (S.dim lam : ℂ)).mul_const (S.char lam U)).congr_deriv (by dsimp only [g']; push_cast; ring))
    (fun lam s hs => by
      dsimp only [g']
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg (suNCasimir_nonneg hN lam), Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-s * suNCasimir N lam.val) ≤ Real.exp (-a * suNCasimir N lam.val) :=
        Real.exp_le_exp.mpr (by nlinarith [show a < s from hs, suNCasimir_nonneg hN lam])
      have h1 := suNCasimir_nonneg hN lam; have h3 := S.char_norm_le lam U
      calc suNCasimir N lam.val * (S.dim lam : ℝ) * Real.exp (-s * suNCasimir N lam.val) * ‖S.char lam U‖
          ≤ suNCasimir N lam.val * (S.dim lam : ℝ) * Real.exp (-a * suNCasimir N lam.val) * (S.dim lam : ℝ) := by gcongr
        _ = suNCasimir N lam.val * (S.dim lam : ℝ) ^ 2 * Real.exp (-a * suNCasimir N lam.val) := by ring)
    (Set.mem_Ioi.mpr (half_lt_self ht)) (hasSum_heatKernelG S ht U).summable (Set.mem_Ioi.mpr (half_lt_self ht))

theorem hasDerivAt_suN_heatKernel_leftDeriv {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t)
    (a : SUNGenIdx N) (U : CompactSU N) (s : ℝ) :
    HasDerivAt (fun r : ℝ => heatKernelG (suNYM2DSystem N hN) t (U * suNExp N a r))
      (∑' lam : SUNDomPart N, ((suNYM2DSystem N hN).dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
        LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) (U * suNExp N a s) *
          LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a))) s := by
  let S := suNYM2DSystem N hN
  have hd0 : ∀ i j, HasDerivAt (fun r => (suNExp N a r).1 i j) ((Complex.I • suNGenSL N a).1 i j) 0 := hasDerivAt_suNExp_zero N a
  refine hasDerivAt_tsum (summable_suN_heat_one_add_casimir hN ht)
    (fun lam r => (hasDerivAt_suN_char_oneParam hN lam (suNExp_zero N a) (suNExp_add N a) hd0 U r).const_mul _)
    (fun lam r => by
      change ‖(S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) * _‖ ≤ _
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left (suN_char_deriv_norm_le hN lam a _).1 (by positivity)).trans_eq (by ring))
    (y₀ := (0 : ℝ)) (hasSum_heatKernelG S ht (U * suNExp N a 0)).summable s

theorem hasDerivAt_suN_heatKernel_leftDeriv_second {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t)
    (a : SUNGenIdx N) (U : CompactSU N) (s : ℝ) :
    HasDerivAt (fun r : ℝ => suNLeftDeriv N a (heatKernelG (suNYM2DSystem N hN) t) (U * suNExp N a r))
      (∑' lam : SUNDomPart N, ((suNYM2DSystem N hN).dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
        LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) (U * suNExp N a s) *
          (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a) *
           LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a)))) s := by
  let S := suNYM2DSystem N hN
  have hd0 : ∀ i j, HasDerivAt (fun r => (suNExp N a r).1 i j) ((Complex.I • suNGenSL N a).1 i j) 0 := hasDerivAt_suNExp_zero N a
  have hL1 (V : CompactSU N) : suNLeftDeriv N a (heatKernelG S t) V =
      ∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
        LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) V *
          LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a)) := by
    simpa [suNLeftDeriv, suNExp_zero] using (hasDerivAt_suN_heatKernel_leftDeriv hN ht a V 0).deriv
  change HasDerivAt (fun r => suNLeftDeriv N a (heatKernelG S t) (U * suNExp N a r)) _ s
  simp_rw [hL1]
  have hs0 : Summable fun lam : SUNDomPart N => (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
      LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) (U * suNExp N a 0) *
        LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a)) :=
    Summable.of_norm_bounded (summable_suN_heat_one_add_casimir hN ht) fun lam => by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left (suN_char_deriv_norm_le hN lam a _).1 (by positivity)).trans_eq (by ring)
  refine hasDerivAt_tsum (summable_suN_heat_casimir hN ht)
    (fun lam r => (hasDerivAt_suN_char_oneParam_second hN lam (suNExp_zero N a) (suNExp_add N a) hd0 U r).const_mul _)
    (fun lam r => by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left (suN_char_deriv_norm_le hN lam a _).2 (by positivity)).trans_eq (by ring))
    (y₀ := (0 : ℝ)) hs0 s

lemma continuous_suNLeftDeriv_heatKernel {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) (a : SUNGenIdx N) :
    Continuous (suNLeftDeriv N a (heatKernelG (suNYM2DSystem N hN) t)) := by
  let S := suNYM2DSystem N hN
  rw [show suNLeftDeriv N a (heatKernelG S t) = fun V => ∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
      traceRightCLM lam.val (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a))
        (LinearMap.toContinuousLinearMap (suNGroupIrrep N hN lam.val (lam.dom hN) V)) from funext fun V => by
    simpa [suNLeftDeriv, suNExp_zero, traceRightCLM] using (hasDerivAt_suN_heatKernel_leftDeriv hN ht a V 0).deriv]
  exact continuous_tsum (fun lam => continuous_const.mul ((traceRightCLM lam.val _).continuous.comp (continuous_suNGroupIrrep_clm N hN lam.val (lam.dom hN))))
    (summable_suN_heat_one_add_casimir hN ht) fun lam V => by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left (suN_char_deriv_norm_le hN lam a V).1 (by positivity)).trans_eq (by ring)

lemma continuous_suNLeftDeriv2_heatKernel {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) (a : SUNGenIdx N) :
    Continuous (suNLeftDeriv N a (suNLeftDeriv N a (heatKernelG (suNYM2DSystem N hN) t))) := by
  let S := suNYM2DSystem N hN
  rw [show suNLeftDeriv N a (suNLeftDeriv N a (heatKernelG S t)) = fun V => ∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
      traceRightCLM lam.val (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a) *
        LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a))
        (LinearMap.toContinuousLinearMap (suNGroupIrrep N hN lam.val (lam.dom hN) V)) from funext fun V => by
    simpa [suNLeftDeriv, suNExp_zero, traceRightCLM] using (hasDerivAt_suN_heatKernel_leftDeriv_second hN ht a V 0).deriv]
  exact continuous_tsum (fun lam => continuous_const.mul ((traceRightCLM lam.val _).continuous.comp (continuous_suNGroupIrrep_clm N hN lam.val (lam.dom hN))))
    (summable_suN_heat_casimir hN ht) fun lam V => by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left (suN_char_deriv_norm_le hN lam a V).2 (by positivity)).trans_eq (by ring)

/-- **Exact All-`N` Continuum Heat Equation PDE on `CompactSU N` (`N ≥ 2`):**
`∂_t K_t^{SU(N)}(U) = suNGroupLaplacian N (K_t^{SU(N)}) U` for all `t > 0` and `U ∈ CompactSU N`. -/
theorem hasDerivAt_suN_heatKernel_eq_laplacian {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) (U : CompactSU N) :
    HasDerivAt (fun s : ℝ => heatKernelG (suNYM2DSystem N hN) s U)
      (suNGroupLaplacian N (heatKernelG (suNYM2DSystem N hN) t) U) t := by
  let S := suNYM2DSystem N hN
  have hterm (a : SUNGenIdx N) : suNLeftDeriv N a (suNLeftDeriv N a (heatKernelG S t)) U =
      ∑' lam : SUNDomPart N, (S.dim lam : ℂ) * (Real.exp (-t * suNCasimir N lam.val) : ℂ) *
        LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) U *
          (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a) *
           LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val) (Complex.I • suNGenSL N a))) := by
    simpa [suNLeftDeriv, suNExp_zero] using (hasDerivAt_suN_heatKernel_leftDeriv_second hN ht a U 0).deriv
  have hlap : suNGroupLaplacian N (heatKernelG S t) U =
      ∑' lam : SUNDomPart N, -((suNCasimir N lam.val : ℝ) : ℂ) * (S.dim lam : ℂ) *
        (Real.exp (-t * suNCasimir N lam.val) : ℂ) * S.char lam U := by
    simp_rw [suNGroupLaplacian, hterm]
    rw [← Summable.tsum_finsetSum fun a _ => Summable.of_norm_bounded (summable_suN_heat_casimir hN ht) fun lam => by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left (suN_char_deriv_norm_le hN lam a U).2 (by positivity)).trans_eq (by ring)]
    refine tsum_congr fun lam => by rw [← Finset.mul_sum, sum_trace_casimir hN lam U]; ring
  rw [hlap]; exact hasDerivAt_suN_heatKernel_time hN ht U

/-- Uniform bound on `‖Δ K_s^{SU(N)}(U)‖` for all `s ≥ t₀ > 0` and all `U ∈ CompactSU N`. -/
lemma suN_heatKernel_laplacian_norm_le {N : ℕ} (hN : 2 ≤ N) {t₀ s : ℝ} (ht₀ : 0 < t₀) (hs : t₀ ≤ s) (U : CompactSU N) :
    ‖suNGroupLaplacian N (heatKernelG (suNYM2DSystem N hN) s) U‖ ≤
      ∑' lam : SUNDomPart N, suNCasimir N lam.val * ((suNYM2DSystem N hN).dim lam : ℝ) ^ 2 * Real.exp (-t₀ * suNCasimir N lam.val) := by
  let S := suNYM2DSystem N hN; have hs0 : 0 < s := lt_of_lt_of_le ht₀ hs
  have hEq := (hasDerivAt_suN_heatKernel_eq_laplacian hN hs0 U).unique (hasDerivAt_suN_heatKernel_time hN hs0 U)
  have hpt (lam : SUNDomPart N) : ‖-((suNCasimir N lam.val : ℝ) : ℂ) * (S.dim lam : ℂ) * (Real.exp (-s * suNCasimir N lam.val) : ℂ) * S.char lam U‖ ≤
      suNCasimir N lam.val * (S.dim lam : ℝ) ^ 2 * Real.exp (-t₀ * suNCasimir N lam.val) := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (suNCasimir_nonneg hN lam), Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp : Real.exp (-s * suNCasimir N lam.val) ≤ Real.exp (-t₀ * suNCasimir N lam.val) :=
      Real.exp_le_exp.mpr (by nlinarith [suNCasimir_nonneg hN lam])
    have h1 := suNCasimir_nonneg hN lam; have h3 := S.char_norm_le lam U
    calc suNCasimir N lam.val * (S.dim lam : ℝ) * Real.exp (-s * suNCasimir N lam.val) * ‖S.char lam U‖
        ≤ suNCasimir N lam.val * (S.dim lam : ℝ) * Real.exp (-t₀ * suNCasimir N lam.val) * (S.dim lam : ℝ) := by gcongr
      _ = suNCasimir N lam.val * (S.dim lam : ℝ) ^ 2 * Real.exp (-t₀ * suNCasimir N lam.val) := by ring
  have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt (summable_suN_heat_casimir hN ht₀)
  rw [hEq]; exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hpt (summable_suN_heat_casimir hN ht₀))
end
end EverythingIsALie.YangMills2D.LieGroupHeatEquation
