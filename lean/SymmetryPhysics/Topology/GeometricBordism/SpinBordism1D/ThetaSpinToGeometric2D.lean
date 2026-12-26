/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.ThetaSpinRayFrame2D
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinBordismOneIso
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismGroup

/-!
# Forgetful Homomorphism `thetaToSpinBordism1Hom : Ω₁^{Spin(k, N, m)}(pt) →+ Ω₁^Spin`

Completes the geometric forgetful functor from codimension-`k` normal `Spin` bordism to 1D
double-cover Spin bordism:

1. **1D object map (`thetaToSpinManifold1`):** assigns to every
   `ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit` a `SpinManifold1` and evaluates on
   `s1LieSpinThetaManifoldK` (`spinBordism1Class_thetaToSpinManifold1_s1Lie`).
2. **Collar spin isomorphisms & bordism functor (`collar_rayVec`, `collar_spin_iso`,
   `thetaToSpinBordism1`):** identifies the restriction of `thetaBordismToSpinStructure2 B` to
   the left (outward) and right (inward) collars with `thetaToSpinStructure1 s` and
   `thetaToSpinStructure1 t`.
3. **Group homomorphism & surjectivity (`thetaToSpinBordism1Hom`,
   `thetaToSpinBordism1Hom_surjective`, `s1LieSpinThetaManifoldK_ne_zero`):** proves that
   `thetaToSpinBordism1Hom` is a surjective `AddMonoidHom` sending `[s1LieSpinThetaManifoldK]` to
   `[lieSpinCircleManifold] ≠ 0`.
-/

noncomputable section

open Matrix Set Metric Topology TopologicalSpace Manifold ContDiff Function
open scoped RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Tubular
  SymmetryPhysics.Topology.GeometricBordism.Thom SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
  SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. 1D Spin Manifold Map and Evaluation on `s1LieSpinThetaManifoldK` -/

/-- Geometric 1-dimensional spin manifold associated to a normal `Spin` singular 1-manifold. -/
abbrev thetaToSpinManifold1 {k N m : ℕ} {hN : 1 + k ≤ N}
    (s : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit) : SpinManifold1 :=
  ⟨thetaToOriented1 s, thetaToSpinStructure1 s⟩

lemma spinBordism1Class_thetaToSpinManifold1_s1Lie (k N m : ℕ) (hk : 2 ≤ k) (hN : 1 + k ≤ N) :
    spinBordism1Class (thetaToSpinManifold1 (s1LieSpinThetaManifoldK k N m hk hN)) =
      spinBordism1Class SpinManifold1.lieSpinCircleManifold := by
  obtain ⟨hor, hspin⟩ := thetaToSpin1_s1Lie_iso k N m hk hN
  have hrev : spinBordism1Class (thetaToSpinManifold1 (s1LieSpinThetaManifoldK k N m hk hN)) =
      -spinBordism1Class SpinManifold1.lieSpinCircleManifold :=
    Quotient.sound ⟨SpinBordism1.ofOrientPreservingDiffeo
      (t := SpinManifold1.lieSpinCircleManifold.reverse)
      (Diffeomorph.refl (𝓡 1) (SmoothSphere 1) ∞) hor hspin⟩
  rw [hrev]
  exact neg_eq_of_add_eq_zero_right (spinBordism1_add_self _)

/-! ### 2. Collar Ray Identification, Boundary Spin Isomorphisms, and Bordism Functor -/

section BordismFunctor

variable {k N m : ℕ} {hN : 1 + k ≤ N} {hN1 : 1 + k + 1 ≤ N}
  {s t : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit}

private lemma collar_slabE_deriv (B : ThetaBordism hN1 s t)
    {M_bdy : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit}
    (cB : BoundaryCollar (𝓡 1) ∞ M_bdy.M B.Slab) (α β : ℝ)
    (hE : ∀ (x : M_bdy.M) (r : EuclideanHalfSpace 1) (hr : r.1 0 < 1),
      slabE B (cB.val ⟨(x, r), hr⟩) = snocVec (1 + k) (M_bdy.e x, β + α * r.1 0))
    (x : M_bdy.M) (v : TangentSpace J2 (x, (0 : EuclideanHalfSpace 1))) :
    (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) (cB.bdy x)
      (mfderiv J2 J2 (cB.extendVal (cB.bdy x)) (x, (0 : EuclideanHalfSpace 1)) v) :
        EuclideanSpace ℝ (Fin (1 + k + 1))) =
      snocVec (1 + k) ((mfderiv (𝓡 1) (𝓡 (1 + k)) M_bdy.e x v.1 : EuclideanSpace ℝ (Fin (1 + k))),
        α * (v.2 : EuclideanSpace ℝ (Fin 1)) 0) := by
  have hF_md : MDifferentiableAt J2 J2 (cB.extendVal (cB.bdy x)) (x, (0 : EuclideanHalfSpace 1)) :=
    ((cB.contMDiffOn_extendVal _).contMDiffAt
      ((isOpen_collarDomain M_bdy.M).mem_nhds (mem_collarDomain_zero x))).mdifferentiableAt (by simp)
  have hval0 : cB.extendVal (cB.bdy x) (x, (0 : EuclideanHalfSpace 1)) = cB.bdy x :=
    cB.extendVal_of_lt _ (mem_collarDomain_zero x)
  have hcomp := mfderiv_comp (I := J2) (I' := J2) (I'' := 𝓡 (1 + k + 1)) (x, (0 : EuclideanHalfSpace 1))
    (by rw [hval0]; exact (contMDiff_slabE B (cB.bdy x)).mdifferentiableAt (by simp)) hF_md
  have hfn_eq : (slabE B ∘ cB.extendVal (cB.bdy x)) =ᶠ[𝓝 (x, (0 : EuclideanHalfSpace 1))]
      fun p : M_bdy.M × EuclideanHalfSpace 1 => snocVec (1 + k) (M_bdy.e p.1, β + α * p.2.1 0) := by
    filter_upwards [(isOpen_collarDomain M_bdy.M).mem_nhds (mem_collarDomain_zero x)] with p hp
    change slabE B (cB.extendVal (cB.bdy x) p) = _; rw [cB.extendVal_of_lt _ hp, hE p.1 p.2 hp]
  have h1 := ((M_bdy.e_smooth x).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    (x, (0 : EuclideanHalfSpace 1)) (hasMFDerivAt_fst (I := 𝓡 1) (I' := 𝓡∂ 1) (x, (0 : EuclideanHalfSpace 1)))
  have hlin : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 1) => β + α * r 0)
      (α • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (0 : EuclideanSpace ℝ (Fin 1)) := by
    have h := (hasFDerivAt_const β (0 : EuclideanSpace ℝ (Fin 1))).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.const_mul α)
    rw [zero_add] at h; exact h
  have hmodel : HasMFDerivAt (𝓡∂ 1) (𝓡 1) (fun r : EuclideanHalfSpace 1 => r.1) (0 : EuclideanHalfSpace 1)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) :=
    ⟨((ModelWithCorners.contMDiff (n := ∞) (𝓡∂ 1)) (0 : EuclideanHalfSpace 1)).continuousAt,
      (hasFDerivWithinAt_id (0 : EuclideanSpace ℝ (Fin 1)) (range (𝓡∂ 1))).congr
        (fun y hy => (𝓡∂ 1).right_inv hy) ((𝓡∂ 1).right_inv ⟨(0 : EuclideanHalfSpace 1), rfl⟩)⟩
  have h2 := (hlin.hasMFDerivAt.comp (0 : EuclideanHalfSpace 1) hmodel).comp
    (x, (0 : EuclideanHalfSpace 1)) (hasMFDerivAt_snd (I := 𝓡 1) (I' := 𝓡∂ 1) (x, (0 : EuclideanHalfSpace 1)))
  have hsnoc_md : HasMFDerivAt ((𝓡 (1 + k)).prod 𝓘(ℝ, ℝ)) (𝓡 (1 + k + 1)) (snocVec (1 + k))
      (M_bdy.e x, β + α * (0 : EuclideanHalfSpace 1).1 0) (snocVec (1 + k)).toContinuousLinearMap :=
    ⟨(snocVec (1 + k)).continuous.continuousAt, (snocVec (1 + k)).toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt⟩
  have hdir := hsnoc_md.comp (x, (0 : EuclideanHalfSpace 1)) (h1.prodMk h2)
  have hmf := (hdir.congr_of_eventuallyEq hfn_eq).mfderiv
  have hL := hcomp.symm.trans hmf
  have hval : (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) (cB.extendVal (cB.bdy x) (x, (0 : EuclideanHalfSpace 1)))
      (mfderiv J2 J2 (cB.extendVal (cB.bdy x)) (x, (0 : EuclideanHalfSpace 1)) v) :
        EuclideanSpace ℝ (Fin (1 + k + 1))) =
      snocVec (1 + k) ((mfderiv (𝓡 1) (𝓡 (1 + k)) M_bdy.e x v.1 : EuclideanSpace ℝ (Fin (1 + k))),
        α * (v.2 : EuclideanSpace ℝ (Fin 1)) 0) :=
    congrArg (fun L => L v) hL
  have hcast : (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) (cB.bdy x)
      (mfderiv J2 J2 (cB.extendVal (cB.bdy x)) (x, (0 : EuclideanHalfSpace 1)) v) :
        EuclideanSpace ℝ (Fin (1 + k + 1))) =
      (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) (cB.extendVal (cB.bdy x) (x, (0 : EuclideanHalfSpace 1)))
        (mfderiv J2 J2 (cB.extendVal (cB.bdy x)) (x, (0 : EuclideanHalfSpace 1)) v) :
          EuclideanSpace ℝ (Fin (1 + k + 1))) := by rw [hval0]
  exact hcast.trans hval

private lemma collar_rayVec (B : ThetaBordism hN1 s t)
    {M_bdy : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit}
    (cB : BoundaryCollar (𝓡 1) ∞ M_bdy.M B.Slab) (α β normalSign : ℝ) (hns_ne : normalSign ≠ 0)
    (hneg : normalSign * α < 0)
    (hE : ∀ (x : M_bdy.M) (r : EuclideanHalfSpace 1) (hr : r.1 0 < 1),
      slabE B (cB.val ⟨(x, r), hr⟩) = snocVec (1 + k) (M_bdy.e x, β + α * r.1 0))
    (hlift : ∀ (x : M_bdy.M) (r : EuclideanHalfSpace 1) (hr : r.1 0 < 1),
      B.lift.lift (cB.val ⟨(x, r), hr⟩).1 = M_bdy.lift.lift x) (x : M_bdy.M) :
    rayVec1 B (collarNormalSection cB normalSign x) = snocVec (1 + k) (0, -1) ∧
    rayVec2 B (collarNormalSection cB normalSign x) = snocVec (1 + k) (posUnitTangent1 M_bdy x, 0) := by
  let v0 : E2 := (0, normalSign • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hv0_ne : e2ToR2 v0 ≠ 0 := fun h0 => hns_ne (by
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h0
    change normalSign * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 0 at h; simpa using h)
  let L₁ : E2 →L[ℝ] E2 := mfderiv J2 J2 (cB.extendVal (cB.bdy x)) (x, (0 : EuclideanHalfSpace 1))
  have hcomp_deriv : (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) (cB.bdy x) (L₁ v0) :
      EuclideanSpace ℝ (Fin (1 + k + 1))) = snocVec (1 + k) (0, normalSign * α) := by
    have h := collar_slabE_deriv B cB α β hE x v0
    have hz : (mfderiv (𝓡 1) (𝓡 (1 + k)) M_bdy.e x (0 : EuclideanSpace ℝ (Fin 1)) :
        EuclideanSpace ℝ (Fin (1 + k))) = 0 := map_zero _
    have h2 : α * v0.2 0 = normalSign * α := by simp [v0, mul_comm]
    change (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) (cB.bdy x) (L₁ v0) : EuclideanSpace ℝ (Fin (1 + k + 1))) =
      snocVec (1 + k) ((mfderiv (𝓡 1) (𝓡 (1 + k)) M_bdy.e x (0 : EuclideanSpace ℝ (Fin 1)) :
        EuclideanSpace ℝ (Fin (1 + k))), α * v0.2 0) at h
    rw [h, hz, h2]; rfl
  have hv1 : rayVec1 B (collarNormalSection cB normalSign x) = snocVec (1 + k) (0, -1) := by
    have hL₁v0 : L₁ v0 ≠ 0 := fun h0 => by
      have h1 : (0 : EuclideanSpace ℝ (Fin (1 + k + 1))) = snocVec (1 + k) (0, normalSign * α) := by
        rw [← hcomp_deriv, h0]; exact (map_zero (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) (cB.bdy x))).symm
      have h := congrArg (fun u : EuclideanSpace ℝ (Fin (1 + k + 1)) => u (Fin.last (1 + k))) h1
      rw [snocVec_last] at h; exact hneg.ne h.symm
    have hsc : e2ToR2.symm (normalizeR2 (e2ToR2 v0)).1 = ‖e2ToR2 v0‖⁻¹ • v0 := by
      rw [normalizeR2_of_ne_zero hv0_ne, map_smul, e2ToR2.symm_apply_apply]
    have hne : e2ToR2 (L₁ (e2ToR2.symm (normalizeR2 (e2ToR2 v0)).1)) ≠ 0 := fun h0 => by
      rw [hsc, map_smul, map_smul] at h0
      exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv0_ne))
        (fun h => hL₁v0 (e2ToR2.injective (by simpa using h))) h0
    set c₀ := ‖e2ToR2 (L₁ (e2ToR2.symm (normalizeR2 (e2ToR2 v0)).1))‖⁻¹ * ‖e2ToR2 v0‖⁻¹
    have hc_pos : 0 < c₀ := mul_pos (inv_pos.mpr (norm_pos_iff.mpr hne)) (inv_pos.mpr (norm_pos_iff.mpr hv0_ne))
    have he2 : e2ToR2.symm ((collarNormalSection cB normalSign x).2 : SmoothSphere 1).1 = c₀ • L₁ v0 := by
      change e2ToR2.symm (actUnit L₁ (normalizeR2 (e2ToR2 v0))).1 = _
      unfold actUnit
      rw [normalizeR2_of_ne_zero hne, map_smul, e2ToR2.symm_apply_apply]
      dsimp only [c₀]; rw [hsc, map_smul, smul_smul]
    let raw : EuclideanSpace ℝ (Fin (1 + k + 1)) :=
      mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) (cB.bdy x) (e2ToR2.symm ((collarNormalSection cB normalSign x).2 : SmoothSphere 1).1)
    have hraw : raw = (c₀ * (-(normalSign * α))) • snocVec (1 + k) (0, -1) := by
      have hsm : raw = c₀ • snocVec (1 + k) (0, normalSign * α) := by
        have h1 : raw = c₀ • (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) (cB.bdy x) (L₁ v0) :
            EuclideanSpace ℝ (Fin (1 + k + 1))) := by
          dsimp only [raw]; rw [he2]
          exact map_smul (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) (cB.bdy x)) c₀ (L₁ v0)
        exact h1.trans (congrArg (c₀ • ·) hcomp_deriv)
      rw [hsm, ← map_smul (snocVec (1 + k)), ← map_smul (snocVec (1 + k))]
      congr 1; exact Prod.ext (by simp) (by simp only [Prod.smul_snd, smul_eq_mul]; ring)
    have hpos_sc : 0 < c₀ * (-(normalSign * α)) := mul_pos hc_pos (neg_pos.mpr hneg)
    have hnorm_eL : ‖snocVec (1 + k) (0, (-1 : ℝ))‖ = 1 := by
      have hsq : ‖snocVec (1 + k) (0, (-1 : ℝ))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, snocVec_last]; simp [snocVec_castSucc]
      nlinarith [norm_nonneg (snocVec (1 + k) (0, (-1 : ℝ)))]
    change ‖raw‖⁻¹ • raw = snocVec (1 + k) (0, -1)
    rw [hraw, norm_smul, Real.norm_eq_abs, abs_of_pos hpos_sc, hnorm_eL, mul_one, smul_smul,
      inv_mul_cancel₀ hpos_sc.ne', one_smul]
  refine ⟨hv1, (rayVec2_unique B ?_ ?_ ?_ ?_).symm⟩
  · rcases (posUnitTangent1_spec M_bdy x).1 with ⟨wM, hwM⟩
    have hval := collar_slabE_deriv B cB α β hE x ((wM : EuclideanSpace ℝ (Fin 1)), 0)
    have hwM' : (mfderiv (𝓡 1) (𝓡 (1 + k)) M_bdy.e x wM : EuclideanSpace ℝ (Fin (1 + k))) = posUnitTangent1 M_bdy x := hwM
    simp only [PiLp.zero_apply, mul_zero] at hval; rw [hwM'] at hval
    have hmem : (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) (cB.bdy x) (L₁ (wM, 0)) :
        EuclideanSpace ℝ (Fin (1 + k + 1))) ∈ tangentSubspace 2 B.E (cB.bdy x).1 :=
      range_mfderiv_slabE B (cB.bdy x) ▸ ⟨_, rfl⟩
    exact hval ▸ hmem
  · have hsq : ‖snocVec (1 + k) (posUnitTangent1 M_bdy x, 0)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, snocVec_last]
      simp only [snocVec_castSucc, norm_zero, zero_pow two_ne_zero, add_zero]
      have h1 := congrArg (· ^ 2) (posUnitTangent1_spec M_bdy x).2.1
      rw [EuclideanSpace.norm_sq_eq, one_pow] at h1; exact h1
    nlinarith [norm_nonneg (snocVec (1 + k) (posUnitTangent1 M_bdy x, 0))]
  · rw [hv1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_castSucc]
    simp [snocVec_castSucc, snocVec_last]
  · obtain ⟨p_M, hp_M⟩ := Quotient.exists_rep (M_bdy.lift.lift x)
    have hp_B : Quotient.mk _ p_M = B.lift.lift (cB.bdy x).1 := hp_M.trans (hlift x 0 (by simp)).symm
    let F_M := unpadStiefel hN p_M.frame fun _ hi a =>
      stiefel_tail_zero_of_normalGaussMap M_bdy.e_imm hN (spinLift_stiefelToGr M_bdy.lift hp_M) hi a
    have hF_B : unpadStiefel hN1 p_M.frame (fun _ hi a =>
        stiefel_tail_zero_of_bordismNormalGaussMap B.E_imm hN1 (spinLift_stiefelToGr B.lift hp_B) hi a) =
        padStiefel (Nat.le_succ (1 + k)) F_M := Subtype.ext <| by
      ext r a; refine Fin.lastCases ?_ (fun r' => ?_) r
      · simp only [unpadStiefel, padStiefel, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
        exact stiefel_tail_zero_of_normalGaussMap M_bdy.e_imm hN (spinLift_stiefelToGr M_bdy.lift hp_M) (by simp) a
      · simp [unpadStiefel, padStiefel, F_M]
    change 0 < (frameMat2 (rayVec1 B (collarNormalSection cB normalSign x))
      (snocVec (1 + k) (posUnitTangent1 M_bdy x, 0)) (repFrame2 B (cB.bdy x))).det
    rw [hv1, ← frameMat2_det_eq_repFrame2 B (cB.bdy x) _ _ hp_B, hF_B]
    have hswap : (frameMat2 (snocVec (1 + k) (0, -1)) (snocVec (1 + k) (posUnitTangent1 M_bdy x, 0))
        (padStiefel (Nat.le_succ (1 + k)) F_M)).det =
        (0 * 0 - 1 * 1) * (frameMat2 (snocVec (1 + k) (posUnitTangent1 M_bdy x, 0))
          (snocVec (1 + k) (0, -1)) (padStiefel (Nat.le_succ (1 + k)) F_M)).det := by
      rw [← frameMat2_det_linearComb]; simp
    rw [hswap, frameMat2_snoc_det, (posUnitTangent1_spec M_bdy x).2.2 p_M hp_M]; norm_num

private lemma spinDoubleCoverMk_congr {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {k d N m : ℕ} (ι : Fin k ↪ Fin d)
    (b : C(X, (spinStructure k N m).B)) (M : C(SpinLiftFiber b, Matrix.specialOrthogonalGroup (Fin d) ℝ))
    (hM_eq : ∀ (xp : SpinLiftFiber b) (g : SpinGroup k),
      M ⟨(xp.1.1, g • xp.1.2), (spinPrincipal_mk_smul xp.1.2 g).trans xp.2⟩ =
        M xp * (spinToSO d (spinEmbed ι g))⁻¹)
    {x₁ x₂ : X} (hx : x₁ = x₂) {p₁ p₂ : SpinPrincipal k N m} (hp_eq : p₁ = p₂)
    {hp₁ : Quotient.mk _ p₁ = b x₁} {hp₂ : Quotient.mk _ p₂ = b x₂}
    {h₁ h₂ : SpinGroup d} (hh_eq : h₁ = h₂)
    {hso₁ : spinToSO d h₁ = M ⟨(x₁, p₁), hp₁⟩} {hso₂ : spinToSO d h₂ = M ⟨(x₂, p₂), hp₂⟩} :
    spinDoubleCoverMk I ι b M hM_eq x₁ p₁ hp₁ h₁ hso₁ =
      spinDoubleCoverMk I ι b M hM_eq x₂ p₂ hp₂ h₂ hso₂ := by
  subst hx; subst hp_eq; subst hh_eq; rfl

private lemma collar_so_rot (B : ThetaBordism hN1 s t)
    {M_bdy : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit}
    (cB : BoundaryCollar (𝓡 1) ∞ M_bdy.M B.Slab) (α β normalSign : ℝ) (hns_ne : normalSign ≠ 0)
    (hneg : normalSign * α < 0)
    (hE : ∀ (x : M_bdy.M) (r : EuclideanHalfSpace 1) (hr : r.1 0 < 1),
      slabE B (cB.val ⟨(x, r), hr⟩) = snocVec (1 + k) (M_bdy.e x, β + α * r.1 0))
    (hlift : ∀ (x : M_bdy.M) (r : EuclideanHalfSpace 1) (hr : r.1 0 < 1),
      B.lift.lift (cB.val ⟨(x, r), hr⟩).1 = M_bdy.lift.lift x)
    (x : M_bdy.M) (p : SpinPrincipal k N m) (hp : Quotient.mk _ p = M_bdy.lift.lift x)
    (h : SpinGroup (1 + k)) (hh : spinToSO (1 + k) h = thetaFrameMap1 M_bdy ⟨(x, p), hp⟩) :
    spinToSO (1 + k + 1) (spinEmbed Fin.castSuccEmb h *
        spinPlanarRot (1 + k + 1) 0 (Fin.last (1 + k)) (zero_ne_last_1k1 k) (-(Real.pi / 2))) =
      thetaFrameMap2 B ⟨(collarNormalSection cB normalSign x, p),
        hp.trans (show bordismRayLift B (collarNormalSection cB normalSign x) = M_bdy.lift.lift x from
          hlift x 0 (by simp)).symm⟩ :=
  Subtype.ext (by
    have ⟨hv1, hv2⟩ := collar_rayVec B cB α β normalSign hns_ne hneg hE hlift x
    let F_M := unpadStiefel hN p.frame fun _ hi a =>
      stiefel_tail_zero_of_normalGaussMap M_bdy.e_imm hN (spinLift_stiefelToGr M_bdy.lift hp) hi a
    have hF_B : unpadStiefel hN1 p.frame (fun _ hi a =>
        stiefel_tail_zero_of_bordismNormalGaussMap B.E_imm hN1
          (spinLift_stiefelToGr B.lift (hp.trans (hlift x 0 (by simp)).symm)) hi a) =
        padStiefel (Nat.le_succ (1 + k)) F_M := Subtype.ext <| by
      ext r a; refine Fin.lastCases ?_ (fun r' => ?_) r
      · simp only [unpadStiefel, padStiefel, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
        exact stiefel_tail_zero_of_normalGaussMap M_bdy.e_imm hN (spinLift_stiefelToGr M_bdy.lift hp) (by simp) a
      · simp [unpadStiefel, padStiefel, F_M]
    rw [map_mul, spinToSO_spinPlanarRot]
    change (spinToSO (1 + k + 1) (spinEmbed Fin.castSuccEmb h)).1 * _ = frameMat2 (rayVec1 B _) (rayVec2 B _) _
    rw [spinEmbed_castSucc_eq_frameMat2 (posUnitTangent1 M_bdy x) F_M h (congrArg Subtype.val hh),
      frameMat2_mul_planarRot_0_last, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
      hv1, hv2, hF_B]
    congr 1 <;> [ (ext r; refine Fin.lastCases ?_ (fun r' => ?_) r <;> simp [snocVec_last, snocVec_castSucc]);
      (ext r; refine Fin.lastCases ?_ (fun r' => ?_) r <;> simp [snocVec_last, snocVec_castSucc]) ])

private lemma spinEmbed_castSucc_finNatAdd1 {k : ℕ} (g : SpinGroup k) :
    spinEmbed Fin.castSuccEmb (spinEmbed (finNatAdd1Emb k) g) = spinEmbed (fin2NormEmb k) g := by
  apply Subtype.ext; apply Subtype.ext
  change cliffordEmbed Fin.castSuccEmb (cliffordEmbed (finNatAdd1Emb k) g.1.1) =
    cliffordEmbed (fin2NormEmb k) g.1.1
  have hcmp : (cliffordEmbed Fin.castSuccEmb).comp (cliffordEmbed (finNatAdd1Emb k)) =
      cliffordEmbed (fin2NormEmb k) := by ext i; simp [cliffordEmbed_ι, extendByZero_single]; rfl
  exact congrArg (fun φ => φ g.1.1) hcmp

/-- Unified boundary spin-structure isomorphism for both left (`collarOutwardSection`) and right
(`collarInwardSection`) collars of `B.Slab`. -/
private def collar_spin_iso (B : ThetaBordism hN1 s t)
    {M_bdy : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit}
    (cB : BoundaryCollar (𝓡 1) ∞ M_bdy.M B.Slab) (α β normalSign : ℝ) (hns_ne : normalSign ≠ 0)
    (hneg : normalSign * α < 0)
    (hE : ∀ (x : M_bdy.M) (r : EuclideanHalfSpace 1) (hr : r.1 0 < 1),
      slabE B (cB.val ⟨(x, r), hr⟩) = snocVec (1 + k) (M_bdy.e x, β + α * r.1 0))
    (hlift : ∀ (x : M_bdy.M) (r : EuclideanHalfSpace 1) (hr : r.1 0 < 1),
      B.lift.lift (cB.val ⟨(x, r), hr⟩).1 = M_bdy.lift.lift x) :
    SpinStructure1Iso
      ((spinDoubleCoverOfEquivFrame I_UT (fin2NormEmb k) (bordismRayLift B) (thetaFrameMap2 B)
          (thetaFrameMap2_equiv B)).pullback (contMDiff_collarNormalSection cB hns_ne))
      (thetaToSpinStructure1 M_bdy) := by
  let cov2 := spinDoubleCoverOfEquivFrame I_UT (fin2NormEmb k) (bordismRayLift B) (thetaFrameMap2 B) (thetaFrameMap2_equiv B)
  let rot0 := spinPlanarRot (1 + k + 1) 0 (Fin.last (1 + k)) (zero_ne_last_1k1 k) (-(Real.pi / 2))
  have hcomm : ∀ g : SpinGroup k, spinEmbed (fin2NormEmb k) g * rot0 = rot0 * spinEmbed (fin2NormEmb k) g := fun g =>
    spinEmbed_comm_of_disjoint (fin2NormEmb k) (fin2Embed 0 (Fin.last (1 + k)) (zero_ne_last_1k1 k))
      (Set.disjoint_left.mpr fun _ ⟨a, ha⟩ ⟨i, hi⟩ => by
        fin_cases i
        · exact zero_notMem_range_fin2NormEmb k ⟨a, ha.trans hi.symm⟩
        · exact last_notMem_range_fin2NormEmb k ⟨a, ha.trans hi.symm⟩) g _
  have hlift_bdy : ∀ x : M_bdy.M,
      bordismRayLift B (collarNormalSection cB normalSign x) = M_bdy.lift.lift x :=
    fun x => hlift x 0 (by simp)
  have hso_rot := fun x p hp h hh => collar_so_rot B cB α β normalSign hns_ne hneg hE hlift x p hp h hh
  let mapPre : SpinCoverPre M_bdy.lift.lift (thetaFrameMap1 M_bdy) →
      (cov2.pullback (contMDiff_collarNormalSection cB hns_ne)).Total :=
    fun q => ⟨(q.1.1.1.1, spinDoubleCoverMk I_UT (fin2NormEmb k) (bordismRayLift B) (thetaFrameMap2 B) (thetaFrameMap2_equiv B)
        (collarNormalSection cB normalSign q.1.1.1.1) q.1.1.1.2 (q.1.1.2.trans (hlift_bdy q.1.1.1.1).symm)
        (spinEmbed Fin.castSuccEmb q.1.2 * rot0) (hso_rot q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)),
      (spinDoubleCoverMk_proj I_UT (fin2NormEmb k) (bordismRayLift B) (thetaFrameMap2 B) (thetaFrameMap2_equiv B)
        (collarNormalSection cB normalSign q.1.1.1.1) q.1.1.1.2 (q.1.1.2.trans (hlift_bdy q.1.1.1.1).symm)
        (spinEmbed Fin.castSuccEmb q.1.2 * rot0) (hso_rot q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)).symm⟩
  have hmapPre_cont : Continuous mapPre :=
    Continuous.subtype_mk
      (((continuous_fst (X := M_bdy.M) (Y := SpinPrincipal k N m)).comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        (continuous_spinDoubleCoverMk I_UT (fin2NormEmb k) (bordismRayLift B) (thetaFrameMap2 B) (thetaFrameMap2_equiv B)
          (fun q : SpinCoverPre M_bdy.lift.lift (thetaFrameMap1 M_bdy) => collarNormalSection cB normalSign q.1.1.1.1)
          (fun q => q.1.1.1.2) (fun q => spinEmbed Fin.castSuccEmb q.1.2 * rot0)
          ((contMDiff_collarNormalSection cB hns_ne).continuous.comp
            ((continuous_fst (X := M_bdy.M) (Y := SpinPrincipal k N m)).comp
              (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))))
          ((continuous_snd (X := M_bdy.M) (Y := SpinPrincipal k N m)).comp
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
          (((continuous_spinEmbed Fin.castSuccEmb).comp (continuous_snd.comp continuous_subtype_val)).mul continuous_const)
          (fun q => q.1.1.2.trans (hlift_bdy q.1.1.1.1).symm)
          (fun q => hso_rot q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2))) _
  let mapQ : (thetaToSpinStructure1 M_bdy).Total →
      (cov2.pullback (contMDiff_collarNormalSection cB hns_ne)).Total :=
    Quotient.lift mapPre fun q₁ q₂ ⟨hx, g, hp, hh⟩ => by
      apply Subtype.ext; dsimp only [mapPre]; refine Prod.ext hx ?_
      have hh' : (spinEmbed Fin.castSuccEmb q₁.1.2 * rot0) * (spinEmbed (fin2NormEmb k) g)⁻¹ =
          spinEmbed Fin.castSuccEmb q₂.1.2 * rot0 := by
        have hc : (spinEmbed (fin2NormEmb k) g)⁻¹ * rot0 = rot0 * (spinEmbed (fin2NormEmb k) g)⁻¹ := by
          simpa [map_inv] using hcomm g⁻¹
        rw [← hh, map_mul, map_inv, spinEmbed_castSucc_finNatAdd1, mul_assoc, ← hc, ← mul_assoc]
      exact (spinDoubleCoverMk_smul I_UT (fin2NormEmb k) (bordismRayLift B) (thetaFrameMap2 B) (thetaFrameMap2_equiv B)
          (collarNormalSection cB normalSign q₁.1.1.1.1) q₁.1.1.1.2 _ _ _ g).symm.trans
        (spinDoubleCoverMk_congr I_UT (fin2NormEmb k) (bordismRayLift B) (thetaFrameMap2 B) (thetaFrameMap2_equiv B)
          (congrArg (collarNormalSection cB normalSign) hx) hp hh')
  exact SmoothDoubleCover.isoSymm (SmoothDoubleCover.isoOfContinuousMap
    (P₁ := thetaToSpinStructure1 M_bdy) (P₂ := cov2.pullback (contMDiff_collarNormalSection cB hns_ne))
    mapQ (hmapPre_cont.quotient_lift _)
    (fun q => Quotient.inductionOn q fun _ => rfl)
    (fun q => Quotient.inductionOn q fun r => by
      apply Subtype.ext; refine Prod.ext rfl ?_
      change spinDoubleCoverMk I_UT (fin2NormEmb k) (bordismRayLift B) (thetaFrameMap2 B) (thetaFrameMap2_equiv B)
          (collarNormalSection cB normalSign r.1.1.1.1) r.1.1.1.2 (r.1.1.2.trans (hlift_bdy r.1.1.1.1).symm)
          (spinEmbed Fin.castSuccEmb (-r.1.2) * rot0) _ =
        cov2.deck
          (spinDoubleCoverMk I_UT (fin2NormEmb k) (bordismRayLift B) (thetaFrameMap2 B) (thetaFrameMap2_equiv B)
            (collarNormalSection cB normalSign r.1.1.1.1) r.1.1.1.2 (r.1.1.2.trans (hlift_bdy r.1.1.1.1).symm)
            (spinEmbed Fin.castSuccEmb r.1.2 * rot0) _)
      rw [spinDoubleCoverMk_deck]
      exact spinDoubleCoverMk_congr I_UT (fin2NormEmb k) (bordismRayLift B) (thetaFrameMap2 B) (thetaFrameMap2_equiv B)
        rfl rfl (by rw [spinEmbed_neg, spin_neg_mul])))

/-- Forgetful map sending a collared normal `Spin` bordism `B` to a geometric `SpinBordism1`. -/
def thetaToSpinBordism1 (B : ThetaBordism hN1 s t) :
    SpinBordism1 (thetaToSpinManifold1 s) (thetaToSpinManifold1 t) where
  W := thetaBordismToOriented2 B
  spinW := thetaBordismToSpinStructure2 B
  leftCollar := ThetaBordism.Slab.slabLeftCollar B
  rightCollar := ThetaBordism.Slab.slabRightCollar B
  disjoint_collars := Set.disjoint_left.mpr fun z h1 h2 => by
    have h1' : B.E z.1 (Fin.last (1 + k)) < B.δ := h1
    have h2' : B.L - B.δ < B.E z.1 (Fin.last (1 + k)) := h2; linarith [B.δ_lt]
  boundary_eq := ThetaBordism.Slab.boundary_slab B
  left_orient := thetaBordismToOriented2_left_orient B
  right_orient := thetaBordismToOriented2_right_orient B
  left_spin := ⟨collar_spin_iso B (ThetaBordism.Slab.slabLeftCollar B) B.δ 0 (-1) (by norm_num) (by linarith [B.δ_pos])
    (fun x r _ => by change B.E (B.leftCollar (x, ⟨B.δ * r.1 0, _⟩)).1 = snocVec (1 + k) (s.e x, 0 + B.δ * r.1 0); rw [B.leftCollar_E, zero_add])
    (fun x r _ => by change B.lift.lift (B.leftCollar (x, ⟨B.δ * r.1 0, _⟩)).1 = s.lift.lift x; exact B.leftCollar_lift x _)⟩
  right_spin := ⟨collar_spin_iso B (ThetaBordism.Slab.slabRightCollar B) (-B.δ) B.L 1 one_ne_zero (by linarith [B.δ_pos])
    (fun y r _ => by change B.E (B.rightCollar (y, ⟨B.L - B.δ * r.1 0, _⟩)).1 = snocVec (1 + k) (t.e y, B.L + (-B.δ) * r.1 0); rw [B.rightCollar_E]; congr 1; exact Prod.ext rfl (by ring))
    (fun y r _ => by change B.lift.lift (B.rightCollar (y, ⟨B.L - B.δ * r.1 0, _⟩)).1 = t.lift.lift y; exact B.rightCollar_lift y _)⟩

end BordismFunctor

/-! ### 3. Group Homomorphism `thetaToSpinBordism1Hom` and Non-Triviality of `[s1LieSpinThetaManifoldK]` -/

private lemma thetaToSpinManifold1_sum_class {k N m : ℕ} {hN : 1 + k ≤ N}
    (s t : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit) :
    spinBordism1Class (thetaToSpinManifold1 (s.sum (by omega) t)) =
      spinBordism1Class (thetaToSpinManifold1 s) + spinBordism1Class (thetaToSpinManifold1 t) := by
  let st := s.sum (by omega) t
  let vShift : EuclideanSpace ℝ (Fin (1 + k)) :=
    ThetaSingularManifold.sepShift (by omega) s t • EuclideanSpace.single (⟨0, by omega⟩ : Fin (1 + k)) (1 : ℝ)
  have hinl_md : ContMDiff (𝓡 1) (𝓡 1) ∞ (Sum.inl : s.M → st.M) := ContMDiff.inl
  have hinr_md : ContMDiff (𝓡 1) (𝓡 1) ∞ (Sum.inr : t.M → st.M) := ContMDiff.inr
  have ht_tan_inl : ∀ x : s.M, tangentSubspace 1 st.e (.inl x) = tangentSubspace 1 s.e x := fun x => by
    have hcomp := mfderiv_comp x ((st.e_smooth (.inl x)).mdifferentiableAt (by simp)) (hinl_md.mdifferentiable (by simp) x)
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      mfderiv (𝓡 1) (𝓡 1) (Sum.inl : s.M → st.M) x
    have hbij : Function.Bijective L := by
      let elimL : st.M → s.M := Sum.elim id (fun _ => x)
      have helim_md : ContMDiff (𝓡 1) (𝓡 1) ∞ elimL := ContMDiff.sumElim contMDiff_id (contMDiff_const (c := x))
      have h := mfderiv_comp x (helim_md.mdifferentiable (by simp) (.inl x)) (hinl_md.mdifferentiable (by simp) x)
      have h_id : (mfderiv (𝓡 1) (𝓡 1) (elimL ∘ (Sum.inl : s.M → st.M)) x :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) = ContinuousLinearMap.id ℝ _ := mfderiv_id
      have hinj : Function.Injective L := fun a b hab => by
        have h' := h.symm.trans h_id
        have ha : mfderiv (𝓡 1) (𝓡 1) elimL (.inl x) (L a) = a := congrArg (fun T => T a) h'
        have hb : mfderiv (𝓡 1) (𝓡 1) elimL (.inl x) (L b) = b := congrArg (fun T => T b) h'
        rw [← ha, ← hb, hab]
      exact ⟨hinj, LinearMap.surjective_of_injective (f := L.toLinearMap) hinj⟩
    have hpt : ∀ a : EuclideanSpace ℝ (Fin 1),
        (mfderiv (𝓡 1) (𝓡 (1 + k)) st.e (.inl x) (L a) : EuclideanSpace ℝ (Fin (1 + k))) =
          mfderiv (𝓡 1) (𝓡 (1 + k)) s.e x a := fun a => (congrArg (fun T => T a) hcomp).symm
    ext w; constructor
    · rintro ⟨u, rfl⟩; obtain ⟨a, rfl⟩ := hbij.2 u; exact ⟨a, (hpt a).symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨L a, hpt a⟩
  have ht_tan_inr : ∀ y : t.M, tangentSubspace 1 st.e (.inr y) = tangentSubspace 1 t.e y := fun y => by
    have hcomp := mfderiv_comp y ((st.e_smooth (.inr y)).mdifferentiableAt (by simp)) (hinr_md.mdifferentiable (by simp) y)
    have hsh : mfderiv (𝓡 1) (𝓡 (1 + k)) (st.e ∘ (Sum.inr : t.M → st.M)) y = mfderiv (𝓡 1) (𝓡 (1 + k)) t.e y := by
      have heq : st.e ∘ (Sum.inr : t.M → st.M) = fun z => t.e z + vShift := rfl
      rw [heq]
      have hadd := (((hasFDerivAt_id (t.e y)).add_const vShift).hasMFDerivAt.comp y
        ((t.e_smooth y).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      exact hadd.trans (ContinuousLinearMap.id_comp _)
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      mfderiv (𝓡 1) (𝓡 1) (Sum.inr : t.M → st.M) y
    have hbij : Function.Bijective L := by
      let elimR : st.M → t.M := Sum.elim (fun _ => y) id
      have helim_md : ContMDiff (𝓡 1) (𝓡 1) ∞ elimR := ContMDiff.sumElim (contMDiff_const (c := y)) contMDiff_id
      have h := mfderiv_comp y (helim_md.mdifferentiable (by simp) (.inr y)) (hinr_md.mdifferentiable (by simp) y)
      have h_id : (mfderiv (𝓡 1) (𝓡 1) (elimR ∘ (Sum.inr : t.M → st.M)) y :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) = ContinuousLinearMap.id ℝ _ := mfderiv_id
      have hinj : Function.Injective L := fun a b hab => by
        have h' := h.symm.trans h_id
        have ha : mfderiv (𝓡 1) (𝓡 1) elimR (.inr y) (L a) = a := congrArg (fun T => T a) h'
        have hb : mfderiv (𝓡 1) (𝓡 1) elimR (.inr y) (L b) = b := congrArg (fun T => T b) h'
        rw [← ha, ← hb, hab]
      exact ⟨hinj, LinearMap.surjective_of_injective (f := L.toLinearMap) hinj⟩
    have hpt : ∀ a : EuclideanSpace ℝ (Fin 1),
        (mfderiv (𝓡 1) (𝓡 (1 + k)) st.e (.inr y) (L a) : EuclideanSpace ℝ (Fin (1 + k))) =
          mfderiv (𝓡 1) (𝓡 (1 + k)) t.e y a := fun a =>
      (congrArg (fun T => T a) (hsh.symm.trans hcomp)).symm
    ext w; constructor
    · rintro ⟨u, rfl⟩; obtain ⟨a, rfl⟩ := hbij.2 u; exact ⟨a, (hpt a).symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨L a, hpt a⟩
  have hpos_inl : ∀ x : s.M, posUnitTangent1 st (.inl x) = posUnitTangent1 s x := fun x => by
    obtain ⟨p, hp⟩ := Quotient.exists_rep (s.lift.lift x)
    symm; refine posUnitTangent1_unique st (ht_tan_inl x ▸ (posUnitTangent1_spec s x).1) (posUnitTangent1_spec s x).2.1 hp ?_
    rw [show unpadStiefel hN p.frame _ = unpadStiefel hN p.frame (fun _ hi a =>
        stiefel_tail_zero_of_normalGaussMap s.e_imm hN (spinLift_stiefelToGr s.lift hp) hi a) from Subtype.ext rfl,
      (posUnitTangent1_spec s x).2.2 p hp]; exact zero_lt_one
  have hpos_inr : ∀ y : t.M, posUnitTangent1 st (.inr y) = posUnitTangent1 t y := fun y => by
    obtain ⟨p, hp⟩ := Quotient.exists_rep (t.lift.lift y)
    symm; refine posUnitTangent1_unique st (ht_tan_inr y ▸ (posUnitTangent1_spec t y).1) (posUnitTangent1_spec t y).2.1 hp ?_
    rw [show unpadStiefel hN p.frame _ = unpadStiefel hN p.frame (fun _ hi a =>
        stiefel_tail_zero_of_normalGaussMap t.e_imm hN (spinLift_stiefelToGr t.lift hp) hi a) from Subtype.ext rfl,
      (posUnitTangent1_spec t y).2.2 p hp]; exact zero_lt_one
  refine Quotient.sound ⟨SpinBordism1.ofOrientPreservingDiffeo
    (s := thetaToSpinManifold1 st) (t := (thetaToSpinManifold1 s).sum (thetaToSpinManifold1 t))
    (Diffeomorph.refl (𝓡 1) (s.M ⊕ t.M) ∞) ?_ ⟨?_⟩⟩
  · rintro e₁ he₁ e₂ (⟨c₂, hc₂, rfl⟩ | ⟨c₂, hc₂, rfl⟩) y hy1 hy2
    · exact (thetaToOriented1 st).orientAtlas_pos e₁ he₁ _
        ⟨((thetaToOriented1 s).sum (thetaToOriented1 t)).orientAtlas_subset (Or.inl ⟨c₂, hc₂, rfl⟩),
          fun z hz => by
            rcases hz with ⟨x, hx, rfl⟩
            change 0 < ⟪posUnitTangent1 st (.inl x), chartTan1 s.e c₂ x⟫
            rw [hpos_inl x]; exact hc₂.2 x hx⟩ y ⟨hy1, hy2⟩
    · exact (thetaToOriented1 st).orientAtlas_pos e₁ he₁ _
        ⟨((thetaToOriented1 s).sum (thetaToOriented1 t)).orientAtlas_subset (Or.inr ⟨c₂, hc₂, rfl⟩),
          fun z hz => by
            rcases hz with ⟨w, hw, rfl⟩
            change 0 < ⟪posUnitTangent1 st (.inr w : st.M),
              fderiv ℝ (fun u => (t.e ∘ c₂.symm) u + vShift) (c₂ w) (EuclideanSpace.single 0 1)⟫
            have hdiff := (((contMDiffOn_iff_contDiffOn.mp (t.e_smooth.comp_contMDiffOn
              (contMDiffOn_symm_of_mem_maximalAtlas hc₂.1))).contDiffAt
              (c₂.open_target.mem_nhds (c₂.map_source hw))).differentiableAt (by simp)).hasFDerivAt
            rw [hpos_inr w, (hdiff.add_const vShift).fderiv]; exact hc₂.2 w hw⟩ y ⟨hy1, hy2⟩
  · have hso_inl : ∀ q : SpinCoverPre s.lift.lift (thetaFrameMap1 s),
        spinToSO (1 + k) q.1.2 = thetaFrameMap1 st ⟨((.inl q.1.1.1.1 : st.M), q.1.1.1.2), q.1.1.2⟩ := fun q =>
      Subtype.ext (by
        change (spinToSO (1 + k) q.1.2).1 = frameMat1 (posUnitTangent1 st (.inl q.1.1.1.1)) _
        rw [hpos_inl, congrArg Subtype.val q.2]; rfl)
    have hso_inr : ∀ q : SpinCoverPre t.lift.lift (thetaFrameMap1 t),
        spinToSO (1 + k) q.1.2 = thetaFrameMap1 st ⟨((.inr q.1.1.1.1 : st.M), q.1.1.1.2), q.1.1.2⟩ := fun q =>
      Subtype.ext (by
        change (spinToSO (1 + k) q.1.2).1 = frameMat1 (posUnitTangent1 st (.inr q.1.1.1.1)) _
        rw [hpos_inr, congrArg Subtype.val q.2]; rfl)
    let toSt : ((thetaToSpinStructure1 s).sum (thetaToSpinStructure1 t)).Total → (thetaToSpinStructure1 st).Total :=
      Sum.elim
        (Quotient.lift (fun q : SpinCoverPre s.lift.lift (thetaFrameMap1 s) =>
            spinDoubleCoverMk (𝓡 1) (finNatAdd1Emb k) st.lift.lift (thetaFrameMap1 st) (thetaFrameMap1_equiv st)
              (.inl q.1.1.1.1) q.1.1.1.2 q.1.1.2 q.1.2 (hso_inl q))
          fun q₁ q₂ ⟨hx, g, hp, hh⟩ =>
            (spinDoubleCoverMk_smul (𝓡 1) (finNatAdd1Emb k) st.lift.lift (thetaFrameMap1 st) (thetaFrameMap1_equiv st)
              (.inl q₁.1.1.1.1) q₁.1.1.1.2 q₁.1.1.2 q₁.1.2 (hso_inl q₁) g).symm.trans
            (spinDoubleCoverMk_congr (𝓡 1) (finNatAdd1Emb k) st.lift.lift (thetaFrameMap1 st) (thetaFrameMap1_equiv st)
              (congrArg Sum.inl hx) hp hh))
        (Quotient.lift (fun q : SpinCoverPre t.lift.lift (thetaFrameMap1 t) =>
            spinDoubleCoverMk (𝓡 1) (finNatAdd1Emb k) st.lift.lift (thetaFrameMap1 st) (thetaFrameMap1_equiv st)
              (.inr q.1.1.1.1) q.1.1.1.2 q.1.1.2 q.1.2 (hso_inr q))
          fun q₁ q₂ ⟨hx, g, hp, hh⟩ =>
            (spinDoubleCoverMk_smul (𝓡 1) (finNatAdd1Emb k) st.lift.lift (thetaFrameMap1 st) (thetaFrameMap1_equiv st)
              (.inr q₁.1.1.1.1) q₁.1.1.1.2 q₁.1.1.2 q₁.1.2 (hso_inr q₁) g).symm.trans
            (spinDoubleCoverMk_congr (𝓡 1) (finNatAdd1Emb k) st.lift.lift (thetaFrameMap1 st) (thetaFrameMap1_equiv st)
              (congrArg Sum.inr hx) hp hh))
    have htoSt_cont : Continuous toSt := Continuous.sumElim
      ((continuous_spinDoubleCoverMk (𝓡 1) (finNatAdd1Emb k) st.lift.lift (thetaFrameMap1 st) (thetaFrameMap1_equiv st)
          (fun q : SpinCoverPre s.lift.lift (thetaFrameMap1 s) => (.inl q.1.1.1.1 : st.M))
          (fun q => q.1.1.1.2) (fun q => q.1.2)
          (continuous_inl.comp ((continuous_fst (X := s.M) (Y := SpinPrincipal k N m)).comp
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))))
          ((continuous_snd (X := s.M) (Y := SpinPrincipal k N m)).comp
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
          (continuous_snd.comp continuous_subtype_val) (fun q => q.1.1.2) hso_inl).quotient_lift _)
      ((continuous_spinDoubleCoverMk (𝓡 1) (finNatAdd1Emb k) st.lift.lift (thetaFrameMap1 st) (thetaFrameMap1_equiv st)
          (fun q : SpinCoverPre t.lift.lift (thetaFrameMap1 t) => (.inr q.1.1.1.1 : st.M))
          (fun q => q.1.1.1.2) (fun q => q.1.2)
          (continuous_inr.comp ((continuous_fst (X := t.M) (Y := SpinPrincipal k N m)).comp
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))))
          ((continuous_snd (X := t.M) (Y := SpinPrincipal k N m)).comp
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
          (continuous_snd.comp continuous_subtype_val) (fun q => q.1.1.2) hso_inr).quotient_lift _)
    exact SmoothDoubleCover.isoTrans
      (SmoothDoubleCover.isoOfContinuousMap
        (P₁ := ((thetaToSpinStructure1 s).sum (thetaToSpinStructure1 t)).pullback (contMDiff_id (I := 𝓡 1)))
        (P₂ := (thetaToSpinStructure1 s).sum (thetaToSpinStructure1 t))
        (fun p => p.1.2) (continuous_snd.comp continuous_subtype_val) (fun p => p.2.symm) (fun _ => rfl))
      (SmoothDoubleCover.isoOfContinuousMap (P₁ := (thetaToSpinStructure1 s).sum (thetaToSpinStructure1 t))
        (P₂ := thetaToSpinStructure1 st) toSt htoSt_cont
        (fun | .inl q => Quotient.inductionOn q fun _ => rfl | .inr q => Quotient.inductionOn q fun _ => rfl)
        (fun | .inl q => Quotient.inductionOn q fun _ => rfl | .inr q => Quotient.inductionOn q fun _ => rfl))

/-- Forgetful group homomorphism `Ω₁^{Spin(k, N, m)}(pt) →+ Ω₁^Spin`. -/
def thetaToSpinBordism1Hom (k N m : ℕ) (h2 : 2 ≤ 1 + k) (hN2 : 1 + k + 2 ≤ N) :
    ThetaBordismGroup 1 k N h2 hN2 (spinStructure k N m) PUnit →+ SpinBordismGroup1 where
  toFun := Quotient.lift (fun s => spinBordism1Class (thetaToSpinManifold1 s))
    fun _ _ ⟨B⟩ => Quotient.sound ⟨thetaToSpinBordism1 B⟩
  map_zero' := by
    let s₀ := ThetaSingularManifold.empty 1 k N (by omega) (spinStructure k N m) PUnit
    have : IsEmpty (thetaToOriented1 s₀).M := inferInstanceAs (IsEmpty PEmpty)
    exact Quotient.sound ⟨SpinBordism1.ofOrientPreservingDiffeo
      (s := thetaToSpinManifold1 s₀) (t := SpinManifold1.empty) (Diffeomorph.refl (𝓡 1) PEmpty ∞)
      (fun _ _ _ he₂ _ _ _ => he₂.elim)
      ⟨SmoothDoubleCover.isoOfContinuousMap (P₁ := SmoothDoubleCover.empty.pullback (contMDiff_id (I := 𝓡 1)))
        (fun p => p.1.1.elim) (continuous_iff_continuousAt.mpr fun p => p.1.1.elim)
        (fun p => p.1.1.elim) (fun p => p.1.1.elim)⟩⟩
  map_add' a b := Quotient.inductionOn₂ a b fun s t => thetaToSpinManifold1_sum_class s t

@[simp] lemma thetaToSpinBordism1Hom_mk {k N m : ℕ} {h2 : 2 ≤ 1 + k} {hN2 : 1 + k + 2 ≤ N}
    (s : ThetaSingularManifold 1 k N (by omega) (spinStructure k N m) PUnit) :
    thetaToSpinBordism1Hom k N m h2 hN2 (ThetaBordismGroup.mk s) = spinBordism1Class (thetaToSpinManifold1 s) := rfl

lemma thetaToSpinBordism1Hom_s1Lie (k N m : ℕ) (hk : 2 ≤ k) (hN2 : 1 + k + 2 ≤ N) :
    thetaToSpinBordism1Hom k N m (by omega) hN2
      (ThetaBordismGroup.mk (s1LieSpinThetaManifoldK k N m hk (by omega))) =
      spinBordism1Class SpinManifold1.lieSpinCircleManifold :=
  spinBordism1Class_thetaToSpinManifold1_s1Lie k N m hk (by omega)

/-- `thetaToSpinBordism1Hom` is surjective onto `SpinBordismGroup1`. -/
theorem thetaToSpinBordism1Hom_surjective (k N m : ℕ) (hk : 2 ≤ k) (hN2 : 1 + k + 2 ≤ N) :
    Function.Surjective (thetaToSpinBordism1Hom k N m (by omega) hN2) := fun y => by
  rcases spinBordism1_eq_zero_or_lie y with rfl | rfl
  · exact ⟨0, map_zero _⟩
  · exact ⟨ThetaBordismGroup.mk (s1LieSpinThetaManifoldK k N m hk (by omega)), thetaToSpinBordism1Hom_s1Lie k N m hk hN2⟩

/-- The twisted Lie-framed circle represents a nonzero class in `Ω₁^{Spin(k, N, m)}(pt)`. -/
theorem s1LieSpinThetaManifoldK_ne_zero (k N m : ℕ) (hk : 2 ≤ k) (hN2 : 1 + k + 2 ≤ N) :
    (ThetaBordismGroup.mk (s1LieSpinThetaManifoldK k N m hk (by omega)) :
      ThetaBordismGroup 1 k N (by omega) hN2 (spinStructure k N m) PUnit) ≠ 0 := fun h0 =>
  spinBordism1Class_lie_ne_zero <| by
    have := congrArg (thetaToSpinBordism1Hom k N m (by omega) hN2) h0
    rwa [thetaToSpinBordism1Hom_s1Lie, map_zero] at this

end SymmetryPhysics.Topology.GeometricBordism.Theta
