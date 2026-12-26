/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralOrientedManifolds
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralHomologyMV
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothComplexProj

/-!
# Integral Orientation of `ℂℙ^n` and Degree-2 Integral Cohomology of `ℂℙ²`

1. **Canonical complex orientation (`complexProjIntOrientation n`):** every `ℂ`-linear isomorphism
   has positive real determinant (`glComplex_realMatrix_det_pos`), so the affine charts
   `cpAffineChart n i` (adjusted by `(-1)^(n*(n-1)/2)` to match `(Re z₀, Im z₀, …, Re z_{n-1}, Im z_{n-1})`)
   induce `IntManifoldOrientation (2 * n) (ComplexProjManifold n)`.
2. **Integral cohomology `H²(ℂℙ²; ℤ) ≃ₗ[ℤ] ℤ` (`cp2_intCohomology_two_equiv_int`).**
-/

noncomputable section

open Topology
namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial Mod2CapProduct PoincareDuality LocalEuclideanHomology ThomCohomology Generators ComplexProj
open scoped BigOperators

/-! ### 1. Positive Real Determinant of `ℂ`-Linear Equivalences and `ℂℙ^n` Orientation -/

private lemma intChartLocalHomologyEquiv_excision_apply {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {x : M} (hx : x ∈ e.source) (k : ℕ)
    (hExcM : e.sourceᶜ ⊆ interior ({x}ᶜ : Set M))
    (z : IntTopRelHomology ↥e.source (Subtype.val ⁻¹' ({x}ᶜ : Set M)) k) :
    intChartLocalHomologyEquiv e hx k (intTopRelHomology_excision_open e.open_source hExcM k z) =
      intTopRelHomologyMap (A := Subtype.val ⁻¹' ({x}ᶜ : Set M)) (B := puncturedEuclid d)
        ⟨fun u => e u.1 - e x, (e.continuousOn.comp_continuous continuous_subtype_val fun u => u.2).sub continuous_const⟩
        (fun u hu h0 => hu (e.injOn u.2 hx (sub_eq_zero.mp h0))) k z := by
  dsimp only [intChartLocalHomologyEquiv, LinearEquiv.trans_apply]; rw [LinearEquiv.symm_apply_apply]
  refine Quotient.inductionOn' z fun c => congrArg (intRelHomologyMk _ _ k) (Subtype.ext ?_)
  change intChainMap _ k (intChainMap _ k c.1) = intChainMap _ k c.1; rw [← intChainMap_comp]; rfl

private lemma complexLinearEquiv_realDet_pos {n : ℕ}
    (L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n)) :
    0 < (LinearMap.toMatrix' ((EuclideanSpace.equiv (Fin (2 * n)) ℝ).toLinearEquiv.toLinearMap.comp
      (((complexToRealEquiv n).toLinearEquiv.toLinearMap.comp ((L.toLinearMap.restrictScalars ℝ).comp
        (complexToRealEquiv n).symm.toLinearEquiv.toLinearMap)).comp
        (EuclideanSpace.equiv (Fin (2 * n)) ℝ).symm.toLinearEquiv.toLinearMap))).det := by
  let eC : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] (Fin n → ℂ) := (EuclideanSpace.equiv (Fin n) ℂ).toLinearEquiv
  let fC : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := eC.toLinearMap.comp (L.toLinearMap.comp eC.symm.toLinearMap)
  let M : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' fC
  have hMdet : M.det ≠ 0 := fun h0 => zero_ne_one <| by
    have hmul : M * LinearMap.toMatrix' (eC.toLinearMap.comp (L.symm.toLinearMap.comp eC.symm.toLinearMap)) = 1 := by
      rw [← LinearMap.toMatrix'_comp, show fC.comp _ = LinearMap.id from LinearMap.ext fun v => by simp [fC, eC]; rfl, LinearMap.toMatrix'_id]
    have := congrArg Matrix.det hmul; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact this
  let P_lin : (Fin (2 * n) → ℝ) ≃ₗ[ℝ] (Fin (2 * n) → ℝ) := (complexEquivReal2 n).symm.trans
    ((eC.symm.restrictScalars ℝ).trans ((complexToRealEquiv n).toLinearEquiv.trans (EuclideanSpace.equiv (Fin (2 * n)) ℝ).toLinearEquiv))
  let P := LinearMap.toMatrix' P_lin.toLinearMap; let Pinv := LinearMap.toMatrix' P_lin.symm.toLinearMap
  have hPdet : P.det * Pinv.det = 1 := by
    rw [← Matrix.det_mul, ← LinearMap.toMatrix'_comp, show P_lin.toLinearMap.comp P_lin.symm.toLinearMap = LinearMap.id from LinearMap.ext fun _ => by simp,
      LinearMap.toMatrix'_id, Matrix.det_one]
  have hconj : LinearMap.toMatrix' ((EuclideanSpace.equiv (Fin (2 * n)) ℝ).toLinearEquiv.toLinearMap.comp
      (((complexToRealEquiv n).toLinearEquiv.toLinearMap.comp ((L.toLinearMap.restrictScalars ℝ).comp
        (complexToRealEquiv n).symm.toLinearEquiv.toLinearMap)).comp
        (EuclideanSpace.equiv (Fin (2 * n)) ℝ).symm.toLinearEquiv.toLinearMap)) = P * realMatrixOfComplex M * Pinv := by
    simp only [P, Pinv, realMatrixOfComplex, ← LinearMap.toMatrix'_comp]; congr 1; refine LinearMap.ext fun v => ?_
    have hMv : ∀ w : Fin n → ℂ, M.mulVecLin w = fC w := fun w => congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix' fC)) w
    change (EuclideanSpace.equiv (Fin (2 * n)) ℝ) (complexToRealEquiv n (L ((complexToRealEquiv n).symm ((EuclideanSpace.equiv (Fin (2 * n)) ℝ).symm v)))) =
      P_lin (complexEquivReal2 n (M.mulVecLin ((complexEquivReal2 n).symm (P_lin.symm v))))
    rw [hMv, show (complexEquivReal2 n).symm (P_lin.symm v) = eC ((complexToRealEquiv n).symm ((EuclideanSpace.equiv (Fin (2 * n)) ℝ).symm v)) by simp [P_lin]]; simp [P_lin, fC]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hPdet, one_mul]; exact glComplex_realMatrix_det_pos M hMdet

lemma cpChartTransition_compat (n : ℕ) (i j : Fin (n + 1)) (p : ComplexProjManifold n)
    (hi : p ∈ (cpAffineChart n i).source) (hj : p ∈ (cpAffineChart n j).source) :
    (intChartLocalHomologyEquiv (cpAffineChart n i) hi (2 * n)).symm (intEuclidStdGen (2 * n)) =
    (intChartLocalHomologyEquiv (cpAffineChart n j) hj (2 * n)).symm (intEuclidStdGen (2 * n)) := by
  let ei := cpAffineChart n i; let ej := cpAffineChart n j
  let y₀ := ei p; let z₀ := ej p
  let w₀ := (complexToRealEquiv n).symm y₀; let v₀ := (complexToRealEquiv n).symm z₀
  let U : Set (EuclideanSpace ℝ (Fin (2 * n))) := (fun u => ei.symm (y₀ + u)) ⁻¹' ej.source
  have hU : IsOpen U := ej.open_source.preimage (ei.continuousOn_symm.comp_continuous (continuous_const.add continuous_id) fun _ => Set.mem_univ _)
  have h0U : (0 : EuclideanSpace ℝ (Fin (2 * n))) ∈ U := by change ei.symm (y₀ + 0) ∈ ej.source; rw [add_zero, ei.left_inv hi]; exact hj
  let f : EuclideanSpace ℝ (Fin (2 * n)) → EuclideanSpace ℝ (Fin (2 * n)) := fun u => ej (ei.symm (y₀ + u)) - z₀
  have hfCont : ContinuousOn f U :=
    (ej.continuousOn.comp (ei.continuousOn_symm.comp (continuous_const.add continuous_id).continuousOn fun _ _ => Set.mem_univ _)
      (fun _ hu => hu)).sub continuousOn_const
  have hf0 : f 0 = 0 := by simp [f, y₀, z₀, ei.left_inv hi]
  have hfnz : ∀ u ∈ U, u ≠ 0 → f u ≠ 0 := fun u hu hne h0 => hne (by
    have h2 : ei.symm (y₀ + u) = p := ej.injOn hu hj (sub_eq_zero.mp h0)
    have h3 := congrArg ei h2; rw [ei.right_inv (Set.mem_univ _)] at h3
    exact add_left_cancel (a := y₀) (h3.trans (add_zero y₀).symm))
  let F (a b : Fin (n + 1)) (wBase vBase : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
    fun w => WithLp.toLp 2 (fun k : Fin n => cpLiftVec n a (wBase + w) (b.succAbove k) / cpLiftVec n a (wBase + w) b) - vBase
  have hF_diff : ∀ (a b : Fin (n + 1)) (wBase vBase : EuclideanSpace ℂ (Fin n)),
      cpLiftVec n a wBase b ≠ 0 → DifferentiableAt ℂ (F a b wBase vBase) 0 := fun a b wBase vBase hne => by
    let toE : (Fin n → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      LinearMap.toContinuousLinearMap { toFun := WithLp.toLp 2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hcoord : ∀ c : Fin (n + 1), DifferentiableAt ℂ (fun w : EuclideanSpace ℂ (Fin n) => cpLiftVec n a (wBase + w) c) 0 := fun c =>
      a.succAboveCases (by simp only [cpLiftVec_apply_self]; exact differentiableAt_const (1 : ℂ))
        (fun m => by
          have h1 : (fun w : EuclideanSpace ℂ (Fin n) => cpLiftVec n a (wBase + w) (a.succAbove m)) =
              (fun w => (EuclideanSpace.proj (𝕜 := ℂ) m) (wBase + w)) := funext fun w => cpLiftVec_apply_succAbove n a (wBase + w) m
          rw [h1]; exact (EuclideanSpace.proj (𝕜 := ℂ) m).differentiableAt.comp 0 (differentiableAt_id.const_add wBase)) c
    have hq : DifferentiableAt ℂ (fun w (k : Fin n) => cpLiftVec n a (wBase + w) (b.succAbove k) / cpLiftVec n a (wBase + w) b) 0 :=
      differentiableAt_pi.mpr fun k => by
        simp only [div_eq_mul_inv]
        exact (hcoord (b.succAbove k)).mul ((hcoord b).inv (by dsimp; rw [add_zero]; exact hne))
    exact (toE.differentiableAt.comp 0 hq).sub (differentiableAt_const vBase)
  have hne_ij : cpLiftVec n i w₀ j ≠ 0 := by
    have h1 : ei.symm y₀ ∈ ej.source := by rw [ei.left_inv hi]; exact hj
    exact right_ne_zero_of_mul (show ((‖cpLiftVec n i w₀‖⁻¹ : ℝ) : ℂ) * cpLiftVec n i w₀ j ≠ 0 from h1)
  have hne_ji : cpLiftVec n j v₀ i ≠ 0 := by
    have h1 : ej.symm z₀ ∈ ei.source := by rw [ej.left_inv hj]; exact hi
    exact right_ne_zero_of_mul (show ((‖cpLiftVec n j v₀‖⁻¹ : ℝ) : ℂ) * cpLiftVec n j v₀ i ≠ 0 from h1)
  have hLiftDiv : ∀ (a b : Fin (n + 1)) (yBase zBase u : EuclideanSpace ℝ (Fin (2 * n))),
      cpAffineChart n b ((cpAffineChart n a).symm (yBase + u)) - zBase =
      complexToRealEquiv n (F a b ((complexToRealEquiv n).symm yBase) ((complexToRealEquiv n).symm zBase) ((complexToRealEquiv n).symm u)) := fun a b yBase zBase u => by
    dsimp only [F]; rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
    congr 1; change complexToRealEquiv n (WithLp.toLp 2 fun k : Fin n =>
      (cpNormLift n a ((complexToRealEquiv n).symm (yBase + u))).1 (b.succAbove k) /
      (cpNormLift n a ((complexToRealEquiv n).symm (yBase + u))).1 b) = _
    congr 1; apply PiLp.ext; intro k; rw [map_add]
    have hne : ((‖cpLiftVec n a ((complexToRealEquiv n).symm yBase + (complexToRealEquiv n).symm u)‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (cpLiftVec_ne_zero n a _)))
    exact mul_div_mul_left _ _ hne
  have hF_eq_f : ∀ u ∈ U, f u = complexToRealEquiv n (F i j w₀ v₀ ((complexToRealEquiv n).symm u)) := fun u _ => hLiftDiv i j y₀ z₀ u
  have hF_0 : F i j w₀ v₀ 0 = 0 := (complexToRealEquiv n).injective (by rw [map_zero, ← map_zero (complexToRealEquiv n).symm, ← hF_eq_f 0 h0U, hf0])
  let U' : Set (EuclideanSpace ℝ (Fin (2 * n))) := (fun u => ej.symm (z₀ + u)) ⁻¹' ei.source
  have hU' : IsOpen U' := ei.open_source.preimage (ej.continuousOn_symm.comp_continuous (continuous_const.add continuous_id) fun _ => Set.mem_univ _)
  have h0U' : (0 : EuclideanSpace ℝ (Fin (2 * n))) ∈ U' := by change ej.symm (z₀ + 0) ∈ ei.source; rw [add_zero, ej.left_inv hj]; exact hi
  let g : EuclideanSpace ℝ (Fin (2 * n)) → EuclideanSpace ℝ (Fin (2 * n)) := fun u => ei (ej.symm (z₀ + u)) - y₀
  have hgCont : ContinuousOn g U' :=
    (ei.continuousOn.comp (ej.continuousOn_symm.comp (continuous_const.add continuous_id).continuousOn fun _ _ => Set.mem_univ _)
      (fun _ hu => hu)).sub continuousOn_const
  have hg0 : g 0 = 0 := by simp [g, y₀, z₀, ej.left_inv hj]
  have hG_eq : ∀ u ∈ U', g u = complexToRealEquiv n (F j i v₀ w₀ ((complexToRealEquiv n).symm u)) := fun u _ => hLiftDiv j i z₀ y₀ u
  have hG_0 : F j i v₀ w₀ 0 = 0 := (complexToRealEquiv n).injective (by rw [map_zero, ← map_zero (complexToRealEquiv n).symm, ← hG_eq 0 h0U', hg0])
  have hGF : (F j i v₀ w₀ ∘ F i j w₀ v₀) =ᶠ[nhds 0] id := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨(complexToRealEquiv n) ⁻¹' (U ∩ f ⁻¹' U'),
      ((hfCont.isOpen_inter_preimage hU hU').preimage (complexToRealEquiv n).continuous).mem_nhds
        ⟨by rw [map_zero]; exact h0U, by show f (complexToRealEquiv n 0) ∈ U'; rw [map_zero, hf0]; exact h0U'⟩,
      fun w hw => (complexToRealEquiv n).injective ?_⟩
    have h1 : F i j w₀ v₀ w = (complexToRealEquiv n).symm (f (complexToRealEquiv n w)) :=
      (complexToRealEquiv n).injective (by rw [LinearIsometryEquiv.apply_symm_apply, hF_eq_f _ hw.1, LinearIsometryEquiv.symm_apply_apply])
    change complexToRealEquiv n (F j i v₀ w₀ (F i j w₀ v₀ w)) = complexToRealEquiv n w
    rw [h1, ← hG_eq _ hw.2]; dsimp only [f, g]; rw [add_sub_cancel, ej.left_inv hw.1, ei.right_inv (Set.mem_univ _), add_sub_cancel_left]
  have hFG : (F i j w₀ v₀ ∘ F j i v₀ w₀) =ᶠ[nhds 0] id := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨(complexToRealEquiv n) ⁻¹' (U' ∩ g ⁻¹' U),
      ((hgCont.isOpen_inter_preimage hU' hU).preimage (complexToRealEquiv n).continuous).mem_nhds
        ⟨by rw [map_zero]; exact h0U', by show g (complexToRealEquiv n 0) ∈ U; rw [map_zero, hg0]; exact h0U⟩,
      fun w hw => (complexToRealEquiv n).injective ?_⟩
    have h1 : F j i v₀ w₀ w = (complexToRealEquiv n).symm (g (complexToRealEquiv n w)) :=
      (complexToRealEquiv n).injective (by rw [LinearIsometryEquiv.apply_symm_apply, hG_eq _ hw.1, LinearIsometryEquiv.symm_apply_apply])
    change complexToRealEquiv n (F i j w₀ v₀ (F j i v₀ w₀ w)) = complexToRealEquiv n w
    rw [h1, ← hF_eq_f _ hw.2]; dsimp only [f, g]; rw [add_sub_cancel, ei.left_inv hw.1, ej.right_inv (Set.mem_univ _), add_sub_cancel_left]
  have hL1 := (hF_diff i j w₀ v₀ hne_ij).hasFDerivAt; have hL2 := (hF_diff j i v₀ w₀ hne_ji).hasFDerivAt
  have hcomp1 : (fderiv ℂ (F j i v₀ w₀) 0).comp (fderiv ℂ (F i j w₀ v₀) 0) = ContinuousLinearMap.id ℂ _ := by
    have hL2' : HasFDerivAt (F j i v₀ w₀) (fderiv ℂ (F j i v₀ w₀) 0) (F i j w₀ v₀ 0) := hF_0.symm ▸ hL2
    exact (hL2'.comp 0 hL1).unique ((hasFDerivAt_id (0 : EuclideanSpace ℂ (Fin n))).congr_of_eventuallyEq hGF)
  have hcomp2 : (fderiv ℂ (F i j w₀ v₀) 0).comp (fderiv ℂ (F j i v₀ w₀) 0) = ContinuousLinearMap.id ℂ _ := by
    have hL1' : HasFDerivAt (F i j w₀ v₀) (fderiv ℂ (F i j w₀ v₀) 0) (F j i v₀ w₀ 0) := hG_0.symm ▸ hL1
    exact (hL1'.comp 0 hL2).unique ((hasFDerivAt_id (0 : EuclideanSpace ℂ (Fin n))).congr_of_eventuallyEq hFG)
  let L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    ContinuousLinearEquiv.equivOfInverse (fderiv ℂ (F i j w₀ v₀) 0) (fderiv ℂ (F j i v₀ w₀) 0)
      (fun w => congrArg (fun φ : _ →L[ℂ] _ => φ w) hcomp1) (fun w => congrArg (fun φ : _ →L[ℂ] _ => φ w) hcomp2)
  let A : EuclideanSpace ℝ (Fin (2 * n)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
    (complexToRealEquiv n).symm.toContinuousLinearEquiv.trans ((L.restrictScalars ℝ).trans (complexToRealEquiv n).toContinuousLinearEquiv)
  have hfDeriv : HasFDerivAt f A.toContinuousLinearMap 0 := by
    have h1 : HasFDerivAt (F i j w₀ v₀ ∘ (complexToRealEquiv n).symm)
        (((fderiv ℂ (F i j w₀ v₀) 0).restrictScalars ℝ).comp (complexToRealEquiv n).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0 :=
      ((show (complexToRealEquiv n).symm 0 = 0 from map_zero _) ▸ hL1.restrictScalars ℝ).comp 0
        (complexToRealEquiv n).symm.toContinuousLinearEquiv.hasFDerivAt
    exact ((complexToRealEquiv n).toContinuousLinearEquiv.hasFDerivAt.comp 0 h1).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds h0U, hF_eq_f⟩)
  let W : Set (ComplexProjManifold n) := ei.source ∩ ej.source
  have hExcEi : ei.sourceᶜ ⊆ interior ({p}ᶜ : Set (ComplexProjManifold n)) := by rw [isOpen_compl_singleton.interior_eq]; intro q hq hEq; exact hq (Set.mem_singleton_iff.mp hEq ▸ hi)
  have hExcEj : ej.sourceᶜ ⊆ interior ({p}ᶜ : Set (ComplexProjManifold n)) := by rw [isOpen_compl_singleton.interior_eq]; intro q hq hEq; exact hq (Set.mem_singleton_iff.mp hEq ▸ hj)
  let ψ : ↥U ≃ₜ ↥W :=
    { toFun := fun u => ⟨ei.symm (y₀ + u.1), ei.map_target (Set.mem_univ _), u.2⟩
      invFun := fun q => ⟨ei q.1 - y₀, by change ei.symm (y₀ + (ei q.1 - y₀)) ∈ ej.source; rw [add_sub_cancel, ei.left_inv q.2.1]; exact q.2.2⟩
      left_inv := fun u => Subtype.ext (by change ei (ei.symm (y₀ + u.1)) - y₀ = u.1; rw [ei.right_inv (Set.mem_univ _), add_sub_cancel_left])
      right_inv := fun q => Subtype.ext (by change ei.symm (y₀ + (ei q.1 - y₀)) = q.1; rw [add_sub_cancel, ei.left_inv q.2.1])
      continuous_toFun := (ei.continuousOn_symm.comp_continuous (continuous_const.add continuous_subtype_val) fun _ => Set.mem_univ _).subtype_mk fun u => ⟨ei.map_target (Set.mem_univ _), u.2⟩
      continuous_invFun := ((ei.continuousOn.comp_continuous continuous_subtype_val fun q => q.2.1).sub continuous_const).subtype_mk
        fun q => by change ei.symm (y₀ + (ei q.1 - y₀)) ∈ ej.source; rw [add_sub_cancel, ei.left_inv q.2.1]; exact q.2.2 }
  have hψ_nz : ∀ u : ↥U, u ∈ Subtype.val ⁻¹' puncturedEuclid (2 * n) ↔ ψ u ∈ Subtype.val ⁻¹' ({p}ᶜ : Set (ComplexProjManifold n)) := fun u =>
    not_congr ⟨fun h => by change ei.symm (y₀ + u.1) = p; rw [Set.mem_singleton_iff.mp h, add_zero, ei.left_inv hi], fun h => by
      have h1 : ei (ei.symm (y₀ + u.1)) = y₀ := congrArg ei (Set.mem_singleton_iff.mp h)
      rw [ei.right_inv (Set.mem_univ _)] at h1; exact add_left_cancel (a := y₀) (h1.trans (add_zero y₀).symm)⟩
  obtain ⟨zU, hzU⟩ := (intTopRelHomology_excision_open hU (puncturedEuclid_excision h0U) (2 * n)).surjective (intEuclidStdGen (2 * n))
  have hzU' : intTopRelHomologyMap (A := Subtype.val ⁻¹' puncturedEuclid (2 * n)) (B := puncturedEuclid (2 * n))
      ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) (2 * n) zU = intEuclidStdGen (2 * n) := hzU
  have hfix := localDiffeo_posDet_fixes_localGen hU h0U f hfCont hf0 hfnz A hfDeriv (complexLinearEquiv_realDet_pos L) zU hzU'
  let zW := intTopRelHomologyMap (A := Subtype.val ⁻¹' puncturedEuclid (2 * n)) (B := Subtype.val ⁻¹' ({p}ᶜ : Set _))
    ⟨ψ, ψ.continuous⟩ (fun u hu => (hψ_nz u).mp hu) (2 * n) zU
  let μ := intTopRelHomologyMap (A := Subtype.val ⁻¹' ({p}ᶜ : Set _)) (B := ({p}ᶜ : Set _))
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, ComplexProjManifold n)) (fun _ h => h) (2 * n) zW
  have hChartEval : ∀ (e : OpenPartialHomeomorph (ComplexProjManifold n) (EuclideanSpace ℝ (Fin (2 * n))))
      (hp : p ∈ e.source) (hWsub : W ⊆ e.source) (hExc : e.sourceᶜ ⊆ interior ({p}ᶜ : Set _)),
      intChartLocalHomologyEquiv e hp (2 * n) μ =
        intTopRelHomologyMap (A := Subtype.val ⁻¹' puncturedEuclid (2 * n)) (B := puncturedEuclid (2 * n))
          ⟨fun u : ↥U => e (ψ u).1 - e p, (e.continuousOn.comp_continuous (continuous_subtype_val.comp ψ.continuous) fun u => hWsub (ψ u).2).sub continuous_const⟩
          (fun u hu h0 => (hψ_nz u).mp hu (e.injOn (hWsub (ψ u).2) hp (sub_eq_zero.mp h0))) (2 * n) zU := fun e hp hWsub hExc => by
    have h1 : μ = intTopRelHomology_excision_open e.open_source hExc (2 * n)
        (intTopRelHomologyMap (A := Subtype.val ⁻¹' ({p}ᶜ : Set _)) (B := Subtype.val ⁻¹' ({p}ᶜ : Set _))
          (openIncl hWsub) (fun _ h => h) (2 * n) zW) :=
      (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' ({p}ᶜ : Set _)) (B := Subtype.val ⁻¹' ({p}ᶜ : Set _))
        (C := ({p}ᶜ : Set _)) (f := openIncl hWsub) (g := ⟨Subtype.val, continuous_subtype_val⟩)
        (h := ⟨Subtype.val, continuous_subtype_val⟩) (hf := fun _ h => h) (hg := fun _ h => h) (hh := fun _ h => h)
        (fun _ => rfl) (2 * n) zW).symm
    rw [h1, intChartLocalHomologyEquiv_excision_apply e hp (2 * n) hExc,
      intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' puncturedEuclid (2 * n))
        (B := Subtype.val ⁻¹' ({p}ᶜ : Set _)) (C := Subtype.val ⁻¹' ({p}ᶜ : Set _))
        (f := ⟨ψ, ψ.continuous⟩) (g := openIncl hWsub) (h := (openIncl hWsub).comp ⟨ψ, ψ.continuous⟩)
        (hf := fun u hu => (hψ_nz u).mp hu) (hg := fun _ h => h) (hh := fun u hu => (hψ_nz u).mp hu) (fun _ => rfl) (2 * n) zU,
      intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' puncturedEuclid (2 * n)) (B := Subtype.val ⁻¹' ({p}ᶜ : Set _))
        (C := puncturedEuclid (2 * n)) (f := (openIncl hWsub).comp ⟨ψ, ψ.continuous⟩)
        (g := ⟨fun u => e u.1 - e p, (e.continuousOn.comp_continuous continuous_subtype_val fun u => u.2).sub continuous_const⟩)
        (h := ⟨fun u : ↥U => e (ψ u).1 - e p, (e.continuousOn.comp_continuous (continuous_subtype_val.comp ψ.continuous) fun u => hWsub (ψ u).2).sub continuous_const⟩)
        (hf := fun u hu => (hψ_nz u).mp hu) (hg := fun u hu h0 => hu (e.injOn u.2 hp (sub_eq_zero.mp h0)))
        (hh := fun u hu h0 => (hψ_nz u).mp hu (e.injOn (hWsub (ψ u).2) hp (sub_eq_zero.mp h0))) (fun _ => rfl) (2 * n) zU]
  have hμi : intChartLocalHomologyEquiv ei hi (2 * n) μ = intEuclidStdGen (2 * n) := by
    rw [hChartEval ei hi Set.inter_subset_left hExcEi]
    have hEq := intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' puncturedEuclid (2 * n))
      (B := Subtype.val ⁻¹' puncturedEuclid (2 * n)) (C := puncturedEuclid (2 * n)) (f := ContinuousMap.id ↥U)
      (g := ⟨fun u : ↥U => ei (ψ u).1 - ei p, (ei.continuousOn.comp_continuous (continuous_subtype_val.comp ψ.continuous) fun u => (ψ u).2.1).sub continuous_const⟩)
      (h := ⟨Subtype.val, continuous_subtype_val⟩) (hf := fun _ h => h)
      (hg := fun u hu h0 => (hψ_nz u).mp hu (ei.injOn (ψ u).2.1 hi (sub_eq_zero.mp h0))) (hh := fun _ h => h)
      (fun u => by change ei (ei.symm (y₀ + u.1)) - y₀ = u.1; rw [ei.right_inv (Set.mem_univ _), add_sub_cancel_left]) (2 * n) zU
    rw [intTopRelHomologyMap_id_apply] at hEq; exact hEq.trans hzU'
  have hμj : intChartLocalHomologyEquiv ej hj (2 * n) μ = intEuclidStdGen (2 * n) :=
    (hChartEval ej hj Set.inter_subset_right hExcEj).trans hfix
  have hsi := congrArg (intChartLocalHomologyEquiv ei hi (2 * n)).symm hμi
  have hsj := congrArg (intChartLocalHomologyEquiv ej hj (2 * n)).symm hμj
  rw [LinearEquiv.symm_apply_apply] at hsi hsj; exact hsi.symm.trans hsj

private def complexProjChartIntOrientation (n : ℕ) : IntManifoldOrientation (2 * n) (ComplexProjManifold n) := by
  let idx (p : ComplexProjManifold n) : Fin (n + 1) := Classical.choose (cpAffineChart_exists_mem n p)
  have hidx (p : ComplexProjManifold n) : p ∈ (cpAffineChart n (idx p)).source := Classical.choose_spec (cpAffineChart_exists_mem n p)
  let gen (p : ComplexProjManifold n) : IntTopRelHomology (ComplexProjManifold n) ({p}ᶜ : Set _) (2 * n) :=
    (intChartLocalHomologyEquiv (cpAffineChart n (idx p)) (hidx p) (2 * n)).symm (intEuclidStdGen (2 * n))
  refine ⟨gen, fun p => ?_, fun p => ?_⟩
  · let e := (intChartLocalHomologyEquiv (cpAffineChart n (idx p)) (hidx p) (2 * n)).symm
    have hfac : (LinearMap.toSpanSingleton ℤ _ (gen p) : ℤ → _) = e ∘ LinearMap.toSpanSingleton ℤ _ (intEuclidStdGen (2 * n)) :=
      funext fun c => by change c • e (intEuclidStdGen (2 * n)) = e (c • intEuclidStdGen (2 * n)); rw [map_zsmul]
    rw [hfac]; exact e.bijective.comp (intEuclidStdGen_generates (2 * n))
  · let ei := cpAffineChart n (idx p)
    let U := ei.symm '' Metric.ball (ei p) 1; let K := ei.symm '' Metric.closedBall (ei p) 1
    have hUopen : IsOpen U := by
      rw [show U = ei.source ∩ ei ⁻¹' Metric.ball (ei p) 1 from Set.ext fun q =>
        ⟨fun ⟨y, hy, hyq⟩ => ⟨hyq ▸ ei.map_target (Set.mem_univ _), show ei q ∈ Metric.ball (ei p) 1 by rw [← hyq, ei.right_inv (Set.mem_univ _)]; exact hy⟩,
         fun ⟨hqs, hqb⟩ => ⟨ei q, hqb, ei.left_inv hqs⟩⟩]
      exact ei.continuousOn.isOpen_inter_preimage ei.open_source Metric.isOpen_ball
    have hUK : U ⊆ K := Set.image_mono Metric.ball_subset_closedBall
    have hKsub : K ⊆ ei.source := by rintro _ ⟨_, _, rfl⟩; exact ei.map_target (Set.mem_univ _)
    have hKc : IsCompact K := (isCompact_closedBall (ei p) 1).image_of_continuousOn (ei.continuousOn_symm.mono (Set.subset_univ _))
    have heK : ei '' K = Metric.closedBall (ei p) 1 := Set.ext fun y =>
      ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ => hy ▸ (ei.right_inv (Set.mem_univ _)).symm ▸ hz, fun hy => ⟨ei.symm y, ⟨y, hy, rfl⟩, ei.right_inv (Set.mem_univ _)⟩⟩
    have hpK : p ∈ K := ⟨ei p, Metric.mem_closedBall_self zero_le_one, ei.left_inv (hidx p)⟩
    have hKiso := intRelHomology_chart_convex_iso_point ei hKc hKsub (heK.symm ▸ convex_closedBall (ei p) 1) hpK (2 * n)
    let αK := (LinearEquiv.ofBijective _ hKiso).symm (gen p)
    refine ⟨U, hUopen, ⟨ei p, Metric.mem_ball_self zero_lt_one, ei.left_inv (hidx p)⟩,
      intTopRelHomologyMap (A := Kᶜ) (B := Uᶜ) (ContinuousMap.id _) (Set.compl_subset_compl.mpr hUK) (2 * n) αK, fun q hqU => ?_⟩
    have hqK : q ∈ K := hUK hqU; have hqi : q ∈ ei.source := hKsub hqK
    dsimp only [gen]; rw [cpChartTransition_compat n (idx q) (idx p) q (hidx q) hqi]
    apply (intChartLocalHomologyEquiv ei hqi (2 * n)).injective; rw [LinearEquiv.apply_symm_apply]
    have hExcK : ei.sourceᶜ ⊆ interior (Kᶜ : Set _) := by rw [hKc.isClosed.isOpen_compl.interior_eq]; exact Set.compl_subset_compl.mpr hKsub
    obtain ⟨w, hw⟩ := (intTopRelHomology_excision_open ei.open_source hExcK (2 * n)).surjective αK
    let φ : C(↥ei.source, EuclideanSpace ℝ (Fin (2 * n))) := ⟨fun u => ei u.1, ei.continuousOn.comp_continuous continuous_subtype_val fun u => u.2⟩
    have hφK : Set.MapsTo φ (Subtype.val ⁻¹' Kᶜ) ((Metric.closedBall (ei p) 1)ᶜ) := fun u hu hmem => hu ⟨ei u.1, hmem, ei.left_inv u.2⟩
    let β := intTopRelHomologyMap (A := Subtype.val ⁻¹' Kᶜ) (B := (Metric.closedBall (ei p) 1)ᶜ) φ hφK (2 * n) w
    have hAt : ∀ (r : ComplexProjManifold n) (hrK : r ∈ K) (hri : r ∈ ei.source),
        intChartLocalHomologyEquiv ei hri (2 * n) (intLocalRestrictMap r hrK (2 * n) (intTopRelHomology_excision_open ei.open_source hExcK (2 * n) w)) =
          intTopRelHomologyMap (A := (Metric.closedBall (ei p) 1)ᶜ) (B := puncturedEuclid (2 * n))
            ⟨Homeomorph.subRight (ei r), (Homeomorph.subRight (ei r)).continuous⟩
            (fun z hz h0 => hz (by rw [sub_eq_zero.mp h0]; exact heK ▸ ⟨r, hrK, rfl⟩)) (2 * n) β := fun r hrK hri => by
      have hExcR : ei.sourceᶜ ⊆ interior ({r}ᶜ : Set _) := by rw [isOpen_compl_singleton.interior_eq]; intro z hz hEq; exact hz (Set.mem_singleton_iff.mp hEq ▸ hri)
      have h1 : intLocalRestrictMap r hrK (2 * n) (intTopRelHomology_excision_open ei.open_source hExcK (2 * n) w) =
          intTopRelHomology_excision_open ei.open_source hExcR (2 * n)
            (intTopRelHomologyMap (A := Subtype.val ⁻¹' Kᶜ) (B := Subtype.val ⁻¹' ({r}ᶜ : Set _))
              (ContinuousMap.id ↥ei.source) (fun u hu hEq => hu ((show u.1 = r from Set.mem_singleton_iff.mp hEq) ▸ hrK)) (2 * n) w) :=
        (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' Kᶜ) (B := Kᶜ) (C := ({r}ᶜ : Set _))
          (f := ⟨Subtype.val, continuous_subtype_val⟩) (g := ContinuousMap.id _) (h := ⟨Subtype.val, continuous_subtype_val⟩)
          (hf := fun _ h => h) (hg := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hrK))
          (hh := fun u hu hEq => hu ((show u.1 = r from Set.mem_singleton_iff.mp hEq) ▸ hrK)) (fun _ => rfl) (2 * n) w).trans
          (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' Kᶜ) (B := Subtype.val ⁻¹' ({r}ᶜ : Set _)) (C := ({r}ᶜ : Set _))
            (f := ContinuousMap.id ↥ei.source) (g := ⟨Subtype.val, continuous_subtype_val⟩) (h := ⟨Subtype.val, continuous_subtype_val⟩)
            (hf := fun u hu hEq => hu ((show u.1 = r from Set.mem_singleton_iff.mp hEq) ▸ hrK)) (hg := fun _ h => h)
            (hh := fun u hu hEq => hu ((show u.1 = r from Set.mem_singleton_iff.mp hEq) ▸ hrK)) (fun _ => rfl) (2 * n) w).symm
      rw [h1, intChartLocalHomologyEquiv_excision_apply ei hri (2 * n) hExcR]
      let gR : C(↥ei.source, EuclideanSpace ℝ (Fin (2 * n))) :=
        ⟨fun u => ei u.1 - ei r, (ei.continuousOn.comp_continuous continuous_subtype_val fun u => u.2).sub continuous_const⟩
      have hgR : Set.MapsTo gR (Subtype.val ⁻¹' Kᶜ) (puncturedEuclid (2 * n)) :=
        fun u hu h0 => hu ((ei.injOn u.2 hri (sub_eq_zero.mp h0)) ▸ hrK)
      exact (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' Kᶜ) (B := Subtype.val ⁻¹' ({r}ᶜ : Set _))
        (C := puncturedEuclid (2 * n)) (f := ContinuousMap.id ↥ei.source) (g := gR) (h := gR)
        (hf := fun u hu hEq => hu ((show u.1 = r from Set.mem_singleton_iff.mp hEq) ▸ hrK))
        (hg := fun u hu h0 => hu (ei.injOn u.2 hri (sub_eq_zero.mp h0))) (hh := hgR) (fun _ => rfl) (2 * n) w).trans
        (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' Kᶜ) (B := (Metric.closedBall (ei p) 1)ᶜ)
          (C := puncturedEuclid (2 * n)) (f := φ) (g := ⟨Homeomorph.subRight (ei r), (Homeomorph.subRight (ei r)).continuous⟩)
          (h := gR) (hf := hφK) (hg := fun z hz h0 => hz (by rw [sub_eq_zero.mp h0]; exact heK ▸ ⟨r, hrK, rfl⟩))
          (hh := hgR) (fun _ => rfl) (2 * n) w).symm
    have hstep : intLocalRestrictMap q hqU (2 * n) (intTopRelHomologyMap (A := Kᶜ) (B := Uᶜ) (ContinuousMap.id _) (Set.compl_subset_compl.mpr hUK) (2 * n) αK) =
        intLocalRestrictMap q hqK (2 * n) αK :=
      intTopRelHomologyMap_comp_apply (A := Kᶜ) (B := Uᶜ) (C := ({q}ᶜ : Set _)) (f := ContinuousMap.id _) (g := ContinuousMap.id _)
        (h := ContinuousMap.id _) (fun _ => rfl) (2 * n) αK
    rw [hstep, ← hw, hAt q hqK hqi]
    have hpVal : intTopRelHomologyMap (A := (Metric.closedBall (ei p) 1)ᶜ) (B := puncturedEuclid (2 * n))
        ⟨Homeomorph.subRight (ei p), (Homeomorph.subRight (ei p)).continuous⟩
        (fun z hz h0 => hz (by rw [sub_eq_zero.mp h0]; exact Metric.mem_closedBall_self zero_le_one)) (2 * n) β = intEuclidStdGen (2 * n) := by
      have hαp : intLocalRestrictMap p hpK (2 * n) αK = gen p := (LinearEquiv.ofBijective _ hKiso).apply_symm_apply (gen p)
      rw [← hAt p hpK (hidx p), hw, hαp]; exact (intChartLocalHomologyEquiv ei (hidx p) (2 * n)).apply_symm_apply _
    rw [← hpVal]
    let H : ContinuousMap.Homotopy ⟨Homeomorph.subRight (ei q), (Homeomorph.subRight (ei q)).continuous⟩
        ⟨Homeomorph.subRight (ei p), (Homeomorph.subRight (ei p)).continuous⟩ :=
      { toFun := fun s => s.2 - ((1 - (s.1 : ℝ)) • ei q + (s.1 : ℝ) • ei p)
        continuous_toFun := continuous_snd.sub (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
        map_zero_left := fun _ => by simp
        map_one_left := fun _ => by simp }
    have hH : ∀ (t : unitInterval) (z : EuclideanSpace ℝ (Fin (2 * n))), z ∈ (Metric.closedBall (ei p) 1)ᶜ → H (t, z) ∈ puncturedEuclid (2 * n) :=
      fun t z hz h0 => by
        have hzeq : z = (1 - (t : ℝ)) • ei q + (t : ℝ) • ei p := sub_eq_zero.mp h0
        exact hz (hzeq ▸ (convex_closedBall (ei p) 1) (heK ▸ ⟨q, hqK, rfl⟩) (Metric.mem_closedBall_self zero_le_one)
          (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ)))
    exact congrArg (fun ψ => ψ β) (intTopRelHomologyMap_eq_of_pairHomotopy (A := (Metric.closedBall (ei p) 1)ᶜ) (B := puncturedEuclid (2 * n))
      (hf := fun z hz h0 => hz (by rw [sub_eq_zero.mp h0]; exact heK ▸ ⟨q, hqK, rfl⟩))
      (hg := fun z hz h0 => hz (by rw [sub_eq_zero.mp h0]; exact Metric.mem_closedBall_self zero_le_one)) ⟨H, hH⟩ (2 * n))

/-- Canonical complex integral orientation on `ℂℙ^n` matching `(Re z₀, Im z₀, …, Re z_{n-1}, Im z_{n-1})`. -/
def complexProjIntOrientation (n : ℕ) : IntManifoldOrientation (2 * n) (ComplexProjManifold n) :=
  if Even (n * (n - 1) / 2) then complexProjChartIntOrientation n else (complexProjChartIntOrientation n).reverse

lemma complexProjIntOrientation_localGen (n : ℕ) (i : Fin (n + 1)) {p : ComplexProjManifold n}
    (hp : p ∈ (cpAffineChart n i).source) : (complexProjIntOrientation n).localGen p =
      ((-1 : ℤ) ^ (n * (n - 1) / 2)) • (intChartLocalHomologyEquiv (cpAffineChart n i) hp (2 * n)).symm (intEuclidStdGen (2 * n)) := by
  unfold complexProjIntOrientation; split_ifs with h
  · rw [h.neg_one_pow, one_zsmul]; exact cpChartTransition_compat n _ i p _ hp
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow, neg_one_zsmul]; exact congrArg Neg.neg (cpChartTransition_compat n _ i p _ hp)

/-! ### 2. Integral Homology of `ℂℙ¹` and Degree-2 Integral Cohomology of `ℂℙ²` -/

private def puncturedTwoHomologyEquivSphereOne (m : ℕ) :
    IntTopHomology ↥(puncturedEuclid 2) m ≃ₗ[ℤ] IntTopHomology (Sphere 1) m := by
  let rS : C(↥(puncturedEuclid 2), Sphere 1) := ⟨fun x => ⟨‖x.1‖⁻¹ • x.1, by simp [unitSphere, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]⟩,
    continuous_induced_rng.mpr (((continuous_norm.comp continuous_subtype_val).inv₀ fun x => norm_ne_zero_iff.mpr x.2).smul continuous_subtype_val)⟩
  let iS : C(Sphere 1, ↥(puncturedEuclid 2)) := ⟨fun y => ⟨y.1, fun h0 => by
      have h : ‖y.1‖ = 1 := by simpa [unitSphere] using y.2
      rw [Set.mem_singleton_iff.mp h0, norm_zero] at h; norm_num at h⟩, continuous_subtype_val.subtype_mk _⟩
  have hri : rS.comp iS = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (by
    have hy : ‖y.1‖ = 1 := by simpa [unitSphere] using y.2
    change ‖y.1‖⁻¹ • y.1 = y.1; rw [hy, inv_one, one_smul])
  let hir : ContinuousMap.Homotopy (iS.comp rS) (ContinuousMap.id _) := ContinuousMap.Homotopy.symm
    { toFun := fun p => ⟨((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1‖⁻¹) • p.2.1, smul_ne_zero (by
        have hpos : 0 < ‖p.2.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr p.2.2)
        by_cases ht : (p.1 : ℝ) = 0; · rw [ht]; norm_num
        · linarith [mul_pos (lt_of_le_of_ne p.1.2.1 (Ne.symm ht)) hpos, p.1.2.2]) p.2.2⟩
      continuous_toFun := (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).inv₀ fun p => norm_ne_zero_iff.mpr p.2.2))).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left := fun _ => Subtype.ext (by simp), map_one_left := fun _ => Subtype.ext (by simp [rS, iS]) }
  exact LinearEquiv.ofBijective (intTopHomologyMap rS m) (intTopHomologyMap_bijective_of_homotopyEquiv rS iS hir (by rw [hri]; exact ContinuousMap.Homotopy.refl _) m)

private lemma cp1_homology_two_and_one :
    Nonempty (IntTopHomology (ComplexProjManifold 1) 2 ≃ₗ[ℤ] ℤ) ∧ Subsingleton (IntTopHomology (ComplexProjManifold 1) 1) := by
  let U0 : Set (ComplexProjManifold 1) := cpChartSource 1 0; let U1 : Set (ComplexProjManifold 1) := cpChartSource 1 1
  have hU0 : IsOpen U0 := isOpen_cpChartSource 1 0; have hU1 : IsOpen U1 := isOpen_cpChartSource 1 1
  have hcov : U0 ∪ U1 = Set.univ := Set.eq_univ_of_forall fun p => by obtain ⟨i, hi⟩ := cpAffineChart_exists_mem 1 p; fin_cases i; exact Or.inl hi; exact Or.inr hi
  let eW : ↥(U0 ∪ U1 : Set (ComplexProjManifold 1)) ≃ₜ ComplexProjManifold 1 :=
    { toFun := Subtype.val, invFun := fun p => ⟨p, hcov.symm ▸ Set.mem_univ p⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val, continuous_invFun := continuous_id.subtype_mk _ }
  let chartH (i : Fin 2) : ↥(cpChartSource 1 i) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun u => cpAffineChart 1 i u.1, invFun := fun y => ⟨(cpAffineChart 1 i).symm y, (cpAffineChart 1 i).map_target (Set.mem_univ _)⟩
      left_inv := fun u => Subtype.ext ((cpAffineChart 1 i).left_inv u.2), right_inv := fun y => (cpAffineChart 1 i).right_inv (Set.mem_univ _)
      continuous_toFun := (cpAffineChart 1 i).continuousOn.comp_continuous continuous_subtype_val fun u => u.2
      continuous_invFun := ((cpAffineChart 1 i).continuousOn_symm.comp_continuous continuous_id fun _ => Set.mem_univ _).subtype_mk fun _ => (cpAffineChart 1 i).map_target (Set.mem_univ _) }
  have hmem01 : ∀ (y : EuclideanSpace ℝ (Fin 2)), y ≠ 0 ↔ (cpAffineChart 1 0).symm y ∈ U1 := fun y => by
    change y ≠ 0 ↔ ((‖cpLiftVec 1 0 ((complexToRealEquiv 1).symm y)‖⁻¹ : ℝ) : ℂ) * cpLiftVec 1 0 ((complexToRealEquiv 1).symm y) 1 ≠ 0
    have hne : ((‖cpLiftVec 1 0 ((complexToRealEquiv 1).symm y)‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (cpLiftVec_ne_zero 1 0 _)))
    rw [mul_ne_zero_iff_left hne, show (1 : Fin 2) = (0 : Fin 2).succAbove 0 from rfl, cpLiftVec_apply_succAbove]
    exact not_congr ⟨fun h => by rw [h, map_zero]; rfl, fun h => (complexToRealEquiv 1).symm.injective (PiLp.ext fun k => by fin_cases k; exact h)⟩
  let φ01 : ↥(U0 ∩ U1 : Set (ComplexProjManifold 1)) ≃ₜ ↥(puncturedEuclid 2) :=
    { toFun := fun u => ⟨cpAffineChart 1 0 u.1, (hmem01 _).mpr (by rw [(cpAffineChart 1 0).left_inv u.2.1]; exact u.2.2)⟩
      invFun := fun y => ⟨(cpAffineChart 1 0).symm y.1, (cpAffineChart 1 0).map_target (Set.mem_univ _), (hmem01 y.1).mp y.2⟩
      left_inv := fun u => Subtype.ext ((cpAffineChart 1 0).left_inv u.2.1)
      right_inv := fun y => Subtype.ext ((cpAffineChart 1 0).right_inv (Set.mem_univ _))
      continuous_toFun := ((cpAffineChart 1 0).continuousOn.comp_continuous continuous_subtype_val fun u => u.2.1).subtype_mk
        fun u => (hmem01 _).mpr (by change (cpAffineChart 1 0).symm (cpAffineChart 1 0 u.1) ∈ U1; rw [(cpAffineChart 1 0).left_inv u.2.1]; exact u.2.2)
      continuous_invFun := ((cpAffineChart 1 0).continuousOn_symm.comp_continuous continuous_subtype_val fun _ => Set.mem_univ _).subtype_mk
        fun y => ⟨(cpAffineChart 1 0).map_target (Set.mem_univ _), (hmem01 y.1).mp y.2⟩ }
  have hUi_pos : ∀ i r, 0 < r → Subsingleton (IntTopHomology ↥(cpChartSource 1 i) r) := fun i r hr =>
    (intTopHomologyEquivOfHomeomorph (chartH i) r).toEquiv.subsingleton_congr.mpr (intTopHomology_contractible_pos_subsingleton _ r hr)
  rcases (intTopHomology_sphere 1).2 le_rfl with ⟨⟨eS0⟩, ⟨eS1⟩, _⟩
  constructor
  · have := hUi_pos 0 2 (by norm_num); have := hUi_pos 1 2 (by norm_num)
    have := hUi_pos 0 1 zero_lt_one; have := hUi_pos 1 1 zero_lt_one
    have hbij : Function.Bijective (intAbsMVConnecting hU0 hU1 1) :=
      ⟨LinearMap.ker_eq_bot.mp (by rw [intAbsMV_exact_at_union hU0 hU1 1, eq_bot_iff]; rintro _ ⟨p, rfl⟩; rw [Subsingleton.elim p 0, map_zero]; rfl),
       fun c => by have hc : c ∈ LinearMap.ker (intAbsMVIncl U0 U1 1) := Subsingleton.elim _ _; rw [intAbsMV_exact_at_inter hU0 hU1 1] at hc; exact hc⟩
    exact ⟨(intTopHomologyEquivOfHomeomorph eW 2).symm.trans ((LinearEquiv.ofBijective _ hbij).trans
      ((intTopHomologyEquivOfHomeomorph φ01 1).trans ((puncturedTwoHomologyEquivSphereOne 1).trans eS1)))⟩
  · have := hUi_pos 0 1 zero_lt_one; have := hUi_pos 1 1 zero_lt_one
    have hker1 : Function.Injective (intAbsMVConnecting hU0 hU1 0) :=
      LinearMap.ker_eq_bot.mp (by rw [intAbsMV_exact_at_union hU0 hU1 0, eq_bot_iff]; rintro _ ⟨p, rfl⟩; rw [Subsingleton.elim p 0, map_zero]; rfl)
    let e01 : IntTopHomology ↥(U0 ∩ U1 : Set (ComplexProjManifold 1)) 0 ≃ₗ[ℤ] ℤ :=
      (intTopHomologyEquivOfHomeomorph φ01 0).trans ((puncturedTwoHomologyEquivSphereOne 0).trans eS0)
    let e0 : IntTopHomology ↥U0 0 ≃ₗ[ℤ] ℤ := (intTopHomologyEquivOfHomeomorph (chartH 0) 0).trans (intTopHomology_contractible_zero_equiv _)
    let g : ℤ →ₗ[ℤ] ℤ := e0.toLinearMap.comp ((intTopHomologyMap (openIncl Set.inter_subset_left) 0).comp e01.symm.toLinearMap)
    have hg_surj : Function.Surjective g := fun c => by
      have haug0 : ∀ z, e0 z = intHomologyKronecker (topSSet ↥U0) 0 (intCohomologyOne _) z := fun z =>
        Quotient.inductionOn' z fun w => by change intKronecker _ 0 (intCochainOne _) (intChainMap _ 0 (intChainMap _ 0 w.1)) = _; rw [intKronecker_chainMap, intKronecker_chainMap]; rfl
      let p01 : ↥(U0 ∩ U1 : Set (ComplexProjManifold 1)) := φ01.symm ⟨EuclideanSpace.single 0 1, fun h => by have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h; simp at this⟩
      let σ : (topSSet ↥(U0 ∩ U1 : Set (ComplexProjManifold 1))) _⦋0⦌ := ((TopCat.of _).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => p01, continuous_const⟩
      refine ⟨e01 (c • intHomologyMk _ 0 ⟨intSimplexChain _ σ, trivial⟩), ?_⟩
      change e0 (intTopHomologyMap (openIncl Set.inter_subset_left) 0 (e01.symm (e01 _))) = c
      rw [e01.symm_apply_apply, haug0, map_zsmul, map_zsmul]
      change c * intKronecker (topSSet ↥U0) 0 (intCochainOne _) (intChainMap _ 0 (intSimplexChain _ σ)) = c
      rw [intKronecker_chainMap, intKronecker_simplex]; change c * 1 = c; exact mul_one c
    have hg_inj : Function.Injective g := by
      obtain ⟨u, hu⟩ := hg_surj 1
      have hg1 : g 1 ≠ 0 := fun h0 => by
        have hgu : g u = u * g 1 := by rw [← smul_eq_mul, ← map_zsmul]; simp
        rw [h0, mul_zero] at hgu; exact one_ne_zero (hu.symm.trans hgu)
      exact LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun a ha => by
        have h1 : g a = a * g 1 := by rw [← smul_eq_mul, ← map_zsmul]; simp
        exact (mul_eq_zero.mp (h1.symm.trans ha)).resolve_right hg1
    have h0_sub : Subsingleton (IntTopHomology ↥(U0 ∪ U1 : Set (ComplexProjManifold 1)) 1) := ⟨fun a b => hker1 (by
      have hfst : ∀ x, intTopHomologyMap (openIncl Set.inter_subset_left) 0 (intAbsMVConnecting hU0 hU1 0 x) = 0 := fun x =>
        congrArg Prod.fst (LinearMap.mem_ker.mp (show intAbsMVConnecting hU0 hU1 0 x ∈ LinearMap.ker (intAbsMVIncl U0 U1 0) by
          rw [intAbsMV_exact_at_inter hU0 hU1 0]; exact ⟨x, rfl⟩))
      exact e01.injective (hg_inj (by
        change e0 (intTopHomologyMap (openIncl Set.inter_subset_left) 0 (e01.symm (e01 _))) = e0 (intTopHomologyMap (openIncl Set.inter_subset_left) 0 (e01.symm (e01 _)))
        rw [e01.symm_apply_apply, e01.symm_apply_apply, hfst a, hfst b])))⟩
    exact (intTopHomologyEquivOfHomeomorph eW 1).symm.toEquiv.subsingleton_congr.mpr h0_sub

private lemma cp2_punctured_homotopyEquiv_cp1 :
    ∃ (ι : C(ComplexProjManifold 1, ↥({cpBasepoint 2}ᶜ : Set (ComplexProjManifold 2))))
      (r : C(↥({cpBasepoint 2}ᶜ : Set (ComplexProjManifold 2)), ComplexProjManifold 1)),
      Nonempty (ContinuousMap.Homotopy (r.comp ι) (ContinuousMap.id _)) ∧
      Nonempty (ContinuousMap.Homotopy (ι.comp r) (ContinuousMap.id _)) := by
  classical
  let A : Set (ComplexProjManifold 2) := {cpBasepoint 2}ᶜ
  have htail_ne : ∀ z : ComplexSphere 2, cpProj 2 z ∈ A → (WithLp.toLp 2 (fun j : Fin 2 => z.1 j.succ) : EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
    intro z hz h0; apply hz
    have hz1 : z.1 1 = 0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h0
    have hz2 : z.1 2 = 0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) h0
    have hnorm0 : ‖z.1 0‖ = 1 := by
      have hsq := congrArg (· ^ 2) (norm_eq_of_mem_sphere z)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hz1, hz2] at hsq
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_pow] at hsq
      nlinarith [norm_nonneg (z.1 0)]
    refine cpProj_eq_iff.mpr ⟨mkCircle (star (z.1 0)) (by rw [norm_star]; exact hnorm0), PiLp.ext fun k => ?_⟩
    fin_cases k
    · change star (z.1 0) * z.1 0 = 1; rw [RCLike.star_def, mul_comm, Complex.mul_conj', hnorm0]; simp
    · change star (z.1 0) * z.1 1 = 0; rw [hz1, mul_zero]
    · change star (z.1 0) * z.1 2 = 0; rw [hz2, mul_zero]
  let embS : ComplexSphere 1 → ComplexSphere 2 := fun z =>
    ⟨WithLp.toLp 2 (Fin.cons (0 : ℂ) fun j => z.1 j), by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 (Fin.cons (0 : ℂ) fun j => z.1 j) : EuclideanSpace ℂ (Fin 3))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp only [Fin.cons_zero, norm_zero, zero_pow two_ne_zero, zero_add, Fin.cons_succ]
        rw [← EuclideanSpace.norm_sq_eq, norm_eq_of_mem_sphere z, one_pow]
      nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.cons (0 : ℂ) fun j => z.1 j) : EuclideanSpace ℂ (Fin 3))]⟩
  have hemb_mem : ∀ z : ComplexSphere 1, cpProj 2 (embS z) ∈ A := fun z h => by
    rcases cpProj_eq_iff.mp h with ⟨u, hu⟩; have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 0) hu; simp [embS, complexSphereBasepoint] at h0
  let ι : C(ComplexProjManifold 1, ↥A) :=
    ⟨Quotient.lift (fun z => ⟨cpProj 2 (embS z), hemb_mem z⟩) fun z w ⟨u, hu⟩ => Subtype.ext (cpProj_eq_iff.mpr ⟨u, PiLp.ext fun k =>
        Fin.cases (by simp [embS]) (fun j => by simpa [embS] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v j) hu) k⟩),
      (isQuotientMap_cpProj 1).continuous_iff.mpr <| ((continuous_cpProj 2).comp <|
        ((piToComplexEuclid 3).continuous.comp (continuous_pi fun k =>
          Fin.cases continuous_const (fun j => (EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp continuous_subtype_val) k)).subtype_mk _).subtype_mk _⟩
  let qA : ↥(cpProj 2 ⁻¹' A) → ↥A := fun z => ⟨cpProj 2 z.1, z.2⟩
  have hqA_open : IsOpenMap qA := fun V hV => by
    rcases isOpen_induced_iff.mp hV with ⟨W, hWo, rfl⟩
    refine isOpen_induced_iff.mpr ⟨cpProj 2 '' (W ∩ cpProj 2 ⁻¹' A),
      isOpenMap_cpProj 2 _ (hWo.inter (isOpen_compl_singleton.preimage (continuous_cpProj 2))),
      Set.ext fun ⟨p, hp⟩ => ⟨fun ⟨z, ⟨hzW, hzA⟩, hzp⟩ => ⟨⟨z, hzA⟩, hzW, Subtype.ext hzp⟩,
        fun ⟨⟨z, hzA⟩, hzW, hzp⟩ => ⟨z, ⟨hzW, hzA⟩, congrArg Subtype.val hzp⟩⟩⟩
  have hqA_cont : Continuous qA := ((continuous_cpProj 2).comp continuous_subtype_val).subtype_mk _
  have hqA_surj : Function.Surjective qA := fun ⟨p, hp⟩ => by obtain ⟨z, rfl⟩ : ∃ z, cpProj 2 z = p := Quotient.mk_surjective p; exact ⟨⟨z, hp⟩, rfl⟩
  let unitS {k : ℕ} (v : EuclideanSpace ℂ (Fin (k + 1))) (hv : v ≠ 0) : ComplexSphere k :=
    ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, by rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  let tailVec (z : ComplexSphere 2) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun j : Fin 2 => z.1 j.succ
  have hcont_tail : Continuous tailVec := (piToComplexEuclid 2).continuous.comp (continuous_pi fun j => (EuclideanSpace.proj (𝕜 := ℂ) j.succ).continuous.comp continuous_subtype_val)
  let rFun : ↥A → ComplexProjManifold 1 := fun p =>
    Quotient.hrecOn p.1 (fun z => if hz : cpProj 2 z ∈ A then cpProj 1 (unitS (tailVec z) (htail_ne z hz)) else cpBasepoint 1)
      (fun z w ⟨u, hu⟩ => by
        apply heq_of_eq; have htw : tailVec w = (u : ℂ) • tailVec z := PiLp.ext fun j => (congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v j.succ) hu).symm
        have hnw : ‖tailVec w‖ = ‖tailVec z‖ := by rw [htw, norm_smul, Circle.norm_coe, one_mul]
        have heqA : (cpProj 2 z ∈ A) ↔ (cpProj 2 w ∈ A) := by rw [cpProj_eq_iff.mpr ⟨u, hu⟩]
        by_cases hz : cpProj 2 z ∈ A
        · rw [dif_pos hz, dif_pos (heqA.mp hz)]
          exact cpProj_eq_iff.mpr ⟨u, by change (u : ℂ) • (((‖tailVec z‖⁻¹ : ℝ) : ℂ) • tailVec z) = ((‖tailVec w‖⁻¹ : ℝ) : ℂ) • tailVec w; rw [hnw, htw, smul_comm]⟩
        · rw [dif_neg hz, dif_neg (mt heqA.mpr hz)])
  have hr_apply : ∀ (z : ComplexSphere 2) (hz : cpProj 2 z ∈ A), rFun ⟨cpProj 2 z, hz⟩ = cpProj 1 (unitS (tailVec z) (htail_ne z hz)) := fun _ hz => dif_pos hz
  have hr_cont : Continuous rFun := (hqA_open.isQuotientMap hqA_cont hqA_surj).continuous_iff.mpr <| by
    rw [show (rFun ∘ qA) = fun z => cpProj 1 (unitS (tailVec z.1) (htail_ne z.1 z.2)) from funext fun z => hr_apply z.1 z.2]
    exact (continuous_cpProj 1).comp (((Complex.continuous_ofReal.comp ((continuous_norm.comp (hcont_tail.comp continuous_subtype_val)).inv₀
      fun z => norm_ne_zero_iff.mpr (htail_ne z.1 z.2))).smul (hcont_tail.comp continuous_subtype_val)).subtype_mk _)
  let r : C(↥A, ComplexProjManifold 1) := ⟨rFun, hr_cont⟩
  have hri : r.comp ι = ContinuousMap.id _ := ContinuousMap.ext fun p => by
    obtain ⟨z, rfl⟩ : ∃ z, cpProj 1 z = p := Quotient.mk_surjective p
    change rFun ⟨cpProj 2 (embS z), hemb_mem z⟩ = cpProj 1 z; rw [hr_apply]; congr 1; apply Subtype.ext
    have ht : tailVec (embS z) = z.1 := PiLp.ext fun _ => rfl
    change ((‖tailVec (embS z)‖⁻¹ : ℝ) : ℂ) • tailVec (embS z) = z.1; rw [ht, norm_eq_of_mem_sphere z, inv_one, Complex.ofReal_one, one_smul]
  let defVec (t : unitInterval) (z : ComplexSphere 2) : EuclideanSpace ℂ (Fin 3) :=
    WithLp.toLp 2 (Fin.cons (((1 - (t : ℝ) : ℝ) : ℂ) * z.1 0) fun j : Fin 2 => z.1 j.succ)
  have hdef_ne : ∀ t z, cpProj 2 z ∈ A → defVec t z ≠ 0 := fun t z hz h0 => htail_ne z hz (PiLp.ext fun j => congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v j.succ) h0)
  have hdef_A : ∀ t z (hz : cpProj 2 z ∈ A), cpProj 2 (unitS (defVec t z) (hdef_ne t z hz)) ∈ A := fun t z hz h => by
    rcases cpProj_eq_iff.mp h with ⟨u, hu⟩
    have hne : ((‖defVec t z‖⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hdef_ne t z hz)))
    exact htail_ne z hz (PiLp.ext fun j => by
      have hj : (u : ℂ) * (((‖defVec t z‖⁻¹ : ℝ) : ℂ) * z.1 j.succ) = 0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v j.succ) hu
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left (Circle.coe_ne_zero u))).resolve_left hne)
  let hFun : unitInterval × ↥A → ↥A := fun q =>
    Quotient.hrecOn q.2.1 (fun z => if hz : cpProj 2 z ∈ A then ⟨cpProj 2 (unitS (defVec q.1 z) (hdef_ne q.1 z hz)), hdef_A q.1 z hz⟩ else q.2)
      (fun z w ⟨u, hu⟩ => by
        apply heq_of_eq; have hdw : defVec q.1 w = (u : ℂ) • defVec q.1 z := PiLp.ext fun k =>
          Fin.cases (by change (((1 - (q.1 : ℝ) : ℝ) : ℂ) * w.1 0) = (u : ℂ) * (((1 - (q.1 : ℝ) : ℝ) : ℂ) * z.1 0)
                        rw [(congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 0) hu).symm]; simp only [PiLp.smul_apply, smul_eq_mul]; ring)
            (fun j => (congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v j.succ) hu).symm) k
        have hnd : ‖defVec q.1 w‖ = ‖defVec q.1 z‖ := by rw [hdw, norm_smul, Circle.norm_coe, one_mul]
        have heqA : (cpProj 2 z ∈ A) ↔ (cpProj 2 w ∈ A) := by rw [cpProj_eq_iff.mpr ⟨u, hu⟩]
        by_cases hz : cpProj 2 z ∈ A
        · rw [dif_pos hz, dif_pos (heqA.mp hz)]
          exact Subtype.ext (cpProj_eq_iff.mpr ⟨u, by change (u : ℂ) • (((‖defVec q.1 z‖⁻¹ : ℝ) : ℂ) • defVec q.1 z) = ((‖defVec q.1 w‖⁻¹ : ℝ) : ℂ) • defVec q.1 w; rw [hnd, hdw, smul_comm]⟩)
        · rw [dif_neg hz, dif_neg (mt heqA.mpr hz)])
  have hh_apply : ∀ t z (hz : cpProj 2 z ∈ A), hFun (t, ⟨cpProj 2 z, hz⟩) = ⟨cpProj 2 (unitS (defVec t z) (hdef_ne t z hz)), hdef_A t z hz⟩ := fun _ _ hz => dif_pos hz
  have hh_cont : Continuous hFun := ((IsOpenMap.id.prodMap hqA_open).isQuotientMap (continuous_id.prodMap hqA_cont) (Function.surjective_id.prodMap hqA_surj)).continuous_iff.mpr <| by
    rw [show (hFun ∘ Prod.map id qA) = fun p => ⟨cpProj 2 (unitS (defVec p.1 p.2.1) (hdef_ne p.1 p.2.1 p.2.2)), hdef_A p.1 p.2.1 p.2.2⟩ from funext fun p => hh_apply p.1 p.2.1 p.2.2]
    have hcDef : Continuous (fun p : unitInterval × ↥(cpProj 2 ⁻¹' A) => defVec p.1 p.2.1) :=
      (piToComplexEuclid 3).continuous.comp (continuous_pi fun k =>
        Fin.cases ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
            ((EuclideanSpace.proj (𝕜 := ℂ) 0).continuous.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
          (fun j => (EuclideanSpace.proj (𝕜 := ℂ) j.succ).continuous.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))) k)
    exact ((continuous_cpProj 2).comp (((Complex.continuous_ofReal.comp ((continuous_norm.comp hcDef).inv₀
      fun p => norm_ne_zero_iff.mpr (hdef_ne p.1 p.2.1 p.2.2))).smul hcDef).subtype_mk _)).subtype_mk _
  let H : ContinuousMap.Homotopy (ContinuousMap.id ↥A) (ι.comp r) :=
    { toFun := hFun, continuous_toFun := hh_cont
      map_zero_left := fun ⟨p, hp⟩ => by
        obtain ⟨z, rfl⟩ : ∃ z, cpProj 2 z = p := Quotient.mk_surjective p
        rw [hh_apply]; refine Subtype.ext (congrArg (cpProj 2) (Subtype.ext ?_))
        have hd0 : defVec 0 z = z.1 := PiLp.ext fun k => Fin.cases (by simp [defVec]) (fun _ => rfl) k
        change ((‖defVec 0 z‖⁻¹ : ℝ) : ℂ) • defVec 0 z = z.1; rw [hd0, norm_eq_of_mem_sphere z, inv_one, Complex.ofReal_one, one_smul]
      map_one_left := fun ⟨p, hp⟩ => by
        obtain ⟨z, rfl⟩ : ∃ z, cpProj 2 z = p := Quotient.mk_surjective p
        rw [hh_apply]; change _ = ι (rFun ⟨cpProj 2 z, hp⟩); rw [hr_apply]
        refine Subtype.ext (congrArg (cpProj 2) (Subtype.ext ?_))
        have hd1 : defVec 1 z = WithLp.toLp 2 (Fin.cons (0 : ℂ) fun j => (tailVec z) j) := PiLp.ext fun k => Fin.cases (by simp [defVec]) (fun _ => rfl) k
        have hn1 : ‖defVec 1 z‖ = ‖tailVec z‖ := by
          have hsq : ‖defVec 1 z‖ ^ 2 = ‖tailVec z‖ ^ 2 := by
            rw [hd1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp only [Fin.cons_zero, norm_zero, zero_pow two_ne_zero, zero_add, Fin.cons_succ]
            rw [← EuclideanSpace.norm_sq_eq]
          nlinarith [norm_nonneg (defVec 1 z), norm_nonneg (tailVec z)]
        apply PiLp.ext; intro k; refine Fin.cases (by simp [defVec, embS, unitS]) (fun j => ?_) k
        change ((‖defVec 1 z‖⁻¹ : ℝ) : ℂ) * z.1 j.succ = ((‖tailVec z‖⁻¹ : ℝ) : ℂ) * z.1 j.succ; rw [hn1] }
  exact ⟨ι, r, ⟨by rw [hri]; exact ContinuousMap.Homotopy.refl _⟩, ⟨H.symm⟩⟩

/-- **Integral Cohomology of `ℂℙ²` in Degree 2:** `H²(ℂℙ²; ℤ) ≃ₗ[ℤ] ℤ`. -/
theorem cp2_intCohomology_two_equiv_int : Nonempty (IntTopCohomology (ComplexProjManifold 2) 2 ≃ₗ[ℤ] ℤ) := by
  let A : Set (ComplexProjManifold 2) := {cpBasepoint 2}ᶜ
  obtain ⟨ι, r, ⟨hri⟩, ⟨hir⟩⟩ := cp2_punctured_homotopyEquiv_cp1
  let eA : ∀ m, IntTopHomology ↥A m ≃ₗ[ℤ] IntTopHomology (ComplexProjManifold 1) m := fun m =>
    LinearEquiv.ofBijective (intTopHomologyMap r m) (intTopHomologyMap_bijective_of_homotopyEquiv r ι hir hri m)
  let iso : ((subspaceSubcomplex (ComplexProjManifold 2) A : (topSSet _).Subcomplex) : SSet.{0}) ≅ topSSet ↥A :=
    { hom :=
        { app := fun j => TypeCat.ofHom fun σ => ((TopCat.of ↥A).toSSetObjEquiv j).symm
            ⟨fun t => ⟨((TopCat.of _).toSSetObjEquiv j σ.1) t, σ.2 ⟨t, rfl⟩⟩, ((TopCat.of _).toSSetObjEquiv j σ.1).continuous.subtype_mk _⟩
          naturality := fun _ _ _ => by ext σ; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext _; rfl }
      inv :=
        { app := fun j => TypeCat.ofHom fun τ => ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app j τ,
            by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥A).toSSetObjEquiv j τ) t).2⟩
          naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of _).toSSetObjEquiv _).injective; ext _; rfl }
      hom_inv_id := by ext _ σ; apply Subtype.ext; apply ((TopCat.of _).toSSetObjEquiv _).injective; ext _; rfl
      inv_hom_id := by ext _ τ; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext _; rfl }
  have hInclBij : ∀ m, m = 1 ∨ m = 2 → Function.Bijective (intHomIncl (topSSet (ComplexProjManifold 2)) (subspaceSubcomplex _ A) m) := fun m hm => by
    have : Subsingleton (IntTopRelHomology (ComplexProjManifold 2) A m) := intLocalHomology_subsingleton_of_ne (d := 2 * 2) (cpBasepoint 2) (by omega)
    have : Subsingleton (IntTopRelHomology (ComplexProjManifold 2) A (m + 1)) := intLocalHomology_subsingleton_of_ne (d := 2 * 2) (cpBasepoint 2) (by omega)
    exact ⟨LinearMap.ker_eq_bot.mp (by rw [intHomPairLES_exact_sub _ _ m, eq_bot_iff]; rintro _ ⟨y, rfl⟩; rw [Subsingleton.elim y 0, map_zero]; rfl),
      fun x => by have hx : x ∈ LinearMap.ker (intHomQuot (topSSet (ComplexProjManifold 2)) (subspaceSubcomplex _ A) m) := Subsingleton.elim _ _; rw [intHomPairLES_exact_abs _ _ m] at hx; exact hx⟩
  rcases cp1_homology_two_and_one with ⟨⟨eCP1_2⟩, hCP1_1⟩
  let eDom := (intTopRelHomologyEmptyEquiv (ComplexProjManifold 2) 2).trans ((LinearEquiv.ofBijective _ (hInclBij 2 (Or.inr rfl))).symm.trans
    ((LinearEquiv.ofBijective _ (intHomologyMap_bijective_of_iso iso 2)).trans ((eA 2).trans eCP1_2)))
  have hRel1 : Module.Free ℤ (IntTopRelHomology (ComplexProjManifold 2) ∅ 1) :=
    let _ := ((intTopRelHomologyEmptyEquiv (ComplexProjManifold 2) 1).trans ((LinearEquiv.ofBijective _ (hInclBij 1 (Or.inl rfl))).symm.trans
      ((LinearEquiv.ofBijective _ (intHomologyMap_bijective_of_iso iso 1)).trans (eA 1)))).toEquiv.subsingleton_congr.mpr hCP1_1
    Module.Free.of_subsingleton ℤ _
  let eDual : (IntTopRelHomology (ComplexProjManifold 2) ∅ 2 →ₗ[ℤ] ℤ) ≃ₗ[ℤ] ℤ := LinearEquiv.ofLinearMap (LinearMap.applyₗ (eDom.symm 1))
    { toFun := fun c => c • eDom.toLinearMap, map_add' := fun _ _ => add_smul _ _ _, map_smul' := fun _ _ => mul_smul _ _ _ }
    (LinearMap.ext fun c => by change c * eDom (eDom.symm 1) = c; rw [eDom.apply_symm_apply, mul_one])
    (LinearMap.ext fun ψ => LinearMap.ext fun z => by
      obtain ⟨m, rfl⟩ := eDom.symm.surjective z; change ψ (eDom.symm 1) * eDom (eDom.symm m) = ψ (eDom.symm m)
      rw [eDom.apply_symm_apply, show eDom.symm m = m • eDom.symm 1 by rw [← map_zsmul, smul_eq_mul, mul_one], map_zsmul, smul_eq_mul, mul_comm])
  exact ⟨(intTopRelCohomologyEmptyEquiv (ComplexProjManifold 2) 2).symm.trans
    ((LinearEquiv.ofBijective _ (intRelKronecker_bijective_of_prev_free (topSSet (ComplexProjManifold 2)) (subspaceSubcomplex _ ∅) 2 (Or.inr hRel1))).trans eDual)⟩

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
