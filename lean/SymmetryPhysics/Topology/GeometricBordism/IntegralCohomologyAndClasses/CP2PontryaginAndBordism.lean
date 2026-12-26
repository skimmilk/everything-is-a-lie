/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.FirstPontryaginBordism

/-!
# First Pontryagin Number of `ℂℙ²` via the Euler Bundle Isomorphism

Constructs the explicit real vector bundle isomorphism `Tℂℙ² ⊕ ℂ ≃_ℝ 𝒪(-1)³` over
`cp2ToProjBundle : ComplexProjManifold 2 ≃ₜ ComplexProjBundle (Fin 3 → ℂ) (cpTrivBundle 3)` and
evaluates the first Pontryagin number of `ℂℙ²`:

1. `cp2Euler_chart_hor_indep`: chart-independence of the horizontal lift in `ℂ³`.
2. `cp2_euler_pontryagin_pullback`: `cp2ToProjBundle^* p₁(𝒪(-1)³) = p₁(Tℂℙ² ⊕ ℂ)`.
3. `cp2_firstPontryagin_eval`: `⟨p₁(Tℂℙ²), [ℂℙ²]_ℤ⟩ = 3`.
4. `firstPontryaginBordismHom_cp2`: `firstPontryaginBordismHom` sends `[ℂℙ²] ↦ 3`.
5. `cp2_hirzebruch_signature_check`: `3 * σ(ℂℙ²) = ⟨p₁(Tℂℙ²), [ℂℙ²]_ℤ⟩ = 3`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology Manifold IsManifold Set Function
open scoped BigOperators Classical ContDiff InnerProductSpace

namespace SymmetryPhysics.Topology.GeometricBordism
open PoincareDuality Mod2CapProduct LocalEuclideanHomology IntegralCohomology
  ThomCohomology Tubular PontryaginThom Tangential Theta ComplexProj

private def cp2ToProjBundle : ComplexProjManifold 2 ≃ₜ ComplexProjBundle (Fin 3 → ℂ) (cpTrivBundle 3) :=
  (complexProjSpaceHomeomorphManifold 2).symm.trans (cpSpaceHomeoBundle 3)

private lemma cp2ToProjBundle_proj (z : ComplexSphere 2) :
    cp2ToProjBundle (cpProj 2 z) =
      projBundleMk (Bundle.TotalSpace.mk' (Fin 3 → ℂ) (E := cpTrivBundle 3) PUnit.unit (z.1 : Fin 3 → ℂ))
        (fun h => by
          have h1 := norm_eq_of_mem_sphere z
          rw [show z.1 = 0 from PiLp.ext fun a => congrFun h a, norm_zero] at h1; norm_num at h1) := rfl

private abbrev cp2TautLine : ComplexProjBundle (Fin 3 → ℂ) (cpTrivBundle 3) → Type :=
  TautLineBundle (Fin 3 → ℂ) (cpTrivBundle 3)
private abbrev cp2Taut3 := cp2TautLine ×ᵇ (cp2TautLine ×ᵇ cp2TautLine)
private abbrev cp2TanPlusC :=
  TangentSpace (𝓡 4) (M := ComplexProjManifold 2) ×ᵇ Bundle.Trivial (ComplexProjManifold 2) ℂ

private local instance : CompactSpace (ComplexProjBundle (Fin 3 → ℂ) (cpTrivBundle 3)) :=
  compactSpace_complexProjBundle (E := cpTrivBundle 3) (ContinuousLinearEquiv.refl ℂ (Fin 3 → ℂ))
private local instance : FiberBundle ℂ cp2TautLine :=
  instFiberBundleTautLine (cpTrivBundle 3) (ContinuousLinearEquiv.refl ℂ (Fin 3 → ℂ))
private local instance : VectorBundle ℂ ℂ cp2TautLine :=
  instVectorBundleComplexTautLine (cpTrivBundle 3) (ContinuousLinearEquiv.refl ℂ (Fin 3 → ℂ))
private local instance : VectorBundle ℝ ℂ cp2TautLine :=
  instVectorBundleRealTautLine (cpTrivBundle 3) (ContinuousLinearEquiv.refl ℂ (Fin 3 → ℂ))

private def e4C : (EuclideanSpace ℝ (Fin 4) × ℂ) ≃L[ℝ] (Fin 6 → ℝ) :=
  ((EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearEquiv.prodCongr complexToFin2Real).trans (prodFinEquiv 4 2)
private def eL2 : (ℂ × ℂ) ≃L[ℝ] (Fin 4 → ℝ) :=
  (complexToFin2Real.prodCongr complexToFin2Real).trans (prodFinEquiv 2 2)
private def eL3 : (ℂ × (ℂ × ℂ)) ≃L[ℝ] (Fin 6 → ℝ) :=
  (complexToFin2Real.prodCongr eL2).trans (prodFinEquiv 2 4)

private def cp2EulerHor (z : ComplexSphere 2) (i : Fin 3) (v : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℂ (Fin 3) :=
  let w := (complexToRealEquiv 2).symm (mfderiv (𝓡 4) (𝓡 4) (ComplexProj.cpAffineChart 2 i) (cpProj 2 z) v)
  let V : EuclideanSpace ℂ (Fin 3) := z.1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℂ) i 0 fun k => w k)
  V - (⟪z.1, V⟫_ℂ) • z.1

private def cp2EulerMapVec (z : ComplexSphere 2) (i : Fin 3) (v : EuclideanSpace ℝ (Fin 4))
    (lam : ℂ) (a : Fin 3) : Fin 3 → ℂ :=
  (star ((cp2EulerHor z i v + lam • z.1) a)) • (z.1 : Fin 3 → ℂ)

private def cp2LiftCoordCLM (i a : Fin 3) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  i.succAboveCases (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ) (fun m => EuclideanSpace.proj (𝕜 := ℂ) m) a

private lemma cp2LiftCoordCLM_apply (i a : Fin 3) (w : EuclideanSpace ℂ (Fin 2)) :
    cp2LiftCoordCLM i a w = Fin.insertNth (α := fun _ => ℂ) i 0 (fun m => w m) a :=
  i.succAboveCases (by simp [cp2LiftCoordCLM]) (fun m => by simp [cp2LiftCoordCLM]) a

private def cp2TransC (i j : Fin 3) (u : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun m : Fin 2 => (cpLiftVec 2 i u (j.succAbove m) : ℂ) / (cpLiftVec 2 i u j : ℂ)

private lemma cp2ChartTrans_eq (i j : Fin 3) (y : EuclideanSpace ℝ (Fin (2 * 2))) :
    ComplexProj.cpAffineChart 2 j ((ComplexProj.cpAffineChart 2 i).symm y) =
      complexToRealEquiv 2 (cp2TransC i j ((complexToRealEquiv 2).symm y)) := by
  have hne : ((‖cpLiftVec 2 i ((complexToRealEquiv 2).symm y)‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (cpLiftVec_ne_zero 2 i _)))
  change complexToRealEquiv 2 (WithLp.toLp 2 fun m : Fin 2 =>
    (((‖cpLiftVec 2 i ((complexToRealEquiv 2).symm y)‖⁻¹ : ℝ) : ℂ) * cpLiftVec 2 i ((complexToRealEquiv 2).symm y) (j.succAbove m)) /
    (((‖cpLiftVec 2 i ((complexToRealEquiv 2).symm y)‖⁻¹ : ℝ) : ℂ) * cpLiftVec 2 i ((complexToRealEquiv 2).symm y) j)) = _
  congr 1; apply PiLp.ext; intro m; exact mul_div_mul_left _ _ hne

private lemma cp2TransC_hasFDerivAt {i j : Fin 3} (u₀ : EuclideanSpace ℂ (Fin 2))
    (hgj_ne : (cpLiftVec 2 i u₀ j : ℂ) ≠ 0) :
    let D_k (m : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
      ((cpLiftVec 2 i u₀ j : ℂ)⁻¹) • cp2LiftCoordCLM i (j.succAbove m) -
        ((cpLiftVec 2 i u₀ (j.succAbove m) : ℂ) / (cpLiftVec 2 i u₀ j : ℂ) ^ 2) • cp2LiftCoordCLM i j
    HasFDerivAt (cp2TransC i j)
      (∑ m : Fin 2, (D_k m).smulRight (EuclideanSpace.single m (1 : ℂ))) u₀ := by
  intro D_k
  have hlift_deriv : ∀ a : Fin 3, HasFDerivAt (fun u : EuclideanSpace ℂ (Fin 2) => (cpLiftVec 2 i u a : ℂ)) (cp2LiftCoordCLM i a) u₀ := fun a =>
    i.succAboveCases
      (by have hL0 : cp2LiftCoordCLM i i = 0 := by simp [cp2LiftCoordCLM]
          rw [hL0]; simp only [cpLiftVec_apply_self]; exact hasFDerivAt_const (1 : ℂ) u₀)
      (fun m => by
          have hLm : cp2LiftCoordCLM i (i.succAbove m) = EuclideanSpace.proj (𝕜 := ℂ) m := by simp [cp2LiftCoordCLM]
          rw [hLm]; simp only [cpLiftVec_apply_succAbove]; exact (EuclideanSpace.proj (𝕜 := ℂ) m).hasFDerivAt) a
  have htrans_k : ∀ m : Fin 2, HasFDerivAt (fun u : EuclideanSpace ℂ (Fin 2) => (cpLiftVec 2 i u (j.succAbove m) : ℂ) / (cpLiftVec 2 i u j : ℂ)) (D_k m) u₀ := fun m => by
    have hinv := (hasFDerivAt_inv hgj_ne).comp u₀ (hlift_deriv j)
    have hd := ((hlift_deriv (j.succAbove m)).mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
    dsimp only [D_k]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      add_apply, sub_apply, smul_apply, smul_eq_mul, Function.comp_apply, div_eq_mul_inv]
    ring
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun m _ =>
    (htrans_k m).smul_const (EuclideanSpace.single m (1 : ℂ))
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  apply PiLp.ext; intro k
  fin_cases k <;> simp [cp2TransC, Fin.sum_univ_two]

private lemma cp2ChartTransDeriv (z : ComplexSphere 2) {i j : Fin 3} (hi : z.1 i ≠ 0) (hj : z.1 j ≠ 0) :
    let ei := ComplexProj.cpAffineChart 2 i
    let ej := ComplexProj.cpAffineChart 2 j
    let y₀ := ei (cpProj 2 z)
    let D_k (m : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
      ((z.1 j / z.1 i)⁻¹) • cp2LiftCoordCLM i (j.succAbove m) -
        ((z.1 (j.succAbove m) / z.1 i) / (z.1 j / z.1 i) ^ 2) • cp2LiftCoordCLM i j
    HasFDerivAt (ej ∘ ei.symm)
      ((complexToRealEquiv 2).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (((∑ m : Fin 2, (D_k m).smulRight (EuclideanSpace.single m (1 : ℂ))).restrictScalars ℝ).comp
          (complexToRealEquiv 2).symm.toContinuousLinearEquiv.toContinuousLinearMap)) y₀ := by
  intro ei ej y₀ D_k
  let u₀ := (complexToRealEquiv 2).symm y₀
  have hu₀ : ∀ m : Fin 2, u₀ m = z.1 (i.succAbove m) / z.1 i := fun m => by
    change ((complexToRealEquiv 2).symm (complexToRealEquiv 2 (WithLp.toLp 2 fun m => z.1 (i.succAbove m) / z.1 i))) m = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hlift_val : ∀ a : Fin 3, cpLiftVec 2 i u₀ a = z.1 a / z.1 i := fun a =>
    i.succAboveCases (by simp [cpLiftVec_apply_self, div_self hi])
      (fun m => by simp [cpLiftVec_apply_succAbove, hu₀ m]) a
  have hgj_ne : (cpLiftVec 2 i u₀ j : ℂ) ≠ 0 := by rw [hlift_val j]; exact div_ne_zero hj hi
  have hC := cp2TransC_hasFDerivAt u₀ hgj_ne
  simp only [hlift_val] at hC
  have hcomp_R := (complexToRealEquiv 2).toContinuousLinearEquiv.hasFDerivAt.comp y₀
    ((hC.restrictScalars ℝ).comp y₀ (complexToRealEquiv 2).symm.toContinuousLinearEquiv.hasFDerivAt)
  exact hcomp_R.congr_of_eventuallyEq (Filter.Eventually.of_forall (cp2ChartTrans_eq i j))

private lemma cp2ChartDeriv (z : ComplexSphere 2) {i j : Fin 3} (hi : z.1 i ≠ 0) (hj : z.1 j ≠ 0)
    (v : EuclideanSpace ℝ (Fin 4)) (k : Fin 2) :
    let w_i := (complexToRealEquiv 2).symm (mfderiv (𝓡 4) (𝓡 4) (ComplexProj.cpAffineChart 2 i) (cpProj 2 z) v)
    let w_j := (complexToRealEquiv 2).symm (mfderiv (𝓡 4) (𝓡 4) (ComplexProj.cpAffineChart 2 j) (cpProj 2 z) v)
    let L := fun a => Fin.insertNth (α := fun _ => ℂ) i 0 (fun m => w_i m) a
    w_j k = (z.1 j / z.1 i)⁻¹ * L (j.succAbove k) -
      (z.1 (j.succAbove k) / z.1 i) / (z.1 j / z.1 i) ^ 2 * L j := by
  intro w_i w_j L
  let p := cpProj 2 z
  let ei := ComplexProj.cpAffineChart 2 i; let ej := ComplexProj.cpAffineChart 2 j
  have hpi : p ∈ ei.source := hi
  have hR_deriv := cp2ChartTransDeriv z hi hj
  have hcomp_ej : mfderiv (𝓡 4) (𝓡 4) ej p = (fderiv ℝ (ej ∘ ei.symm) (ei p)).comp (mfderiv (𝓡 4) (𝓡 4) ei p) := by
    have hei_mem : ei ∈ maximalAtlas (𝓡 4) ∞ (ComplexProjManifold 2) :=
      IsManifold.subset_maximalAtlas (by change ei ∈ Set.range (ComplexProj.cpAffineChart 2); exact ⟨i, rfl⟩)
    have hei_md : MDifferentiableAt (𝓡 4) (𝓡 4) ei p :=
      ((contMDiffOn_of_mem_maximalAtlas hei_mem).contMDiffAt (ei.open_source.mem_nhds hpi)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp p (f := ei) (g := ej ∘ ei.symm) hR_deriv.differentiableAt.mdifferentiableAt hei_md
    rw [mfderiv_eq_fderiv] at hcomp
    have hloc : ((ej ∘ ei.symm) ∘ ei) =ᶠ[𝓝 p] ej := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ei.source, ei.open_source.mem_nhds hpi, fun q hq => by change ej (ei.symm (ei q)) = ej q; rw [ei.left_inv hq]⟩
    rw [← hloc.mfderiv_eq]; exact hcomp
  have hmv : mfderiv (𝓡 4) (𝓡 4) ej p v = fderiv ℝ (ej ∘ ei.symm) (ei p) (mfderiv (𝓡 4) (𝓡 4) ei p v) :=
    congrArg (fun φ : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) (ej p) => φ v) hcomp_ej
  change ((complexToRealEquiv 2).symm (mfderiv (𝓡 4) (𝓡 4) ej p v)) k = _
  rw [hmv, hR_deriv.fderiv]
  change ((complexToRealEquiv 2).symm (complexToRealEquiv 2
    ((∑ m : Fin 2, (((z.1 j / z.1 i)⁻¹) • cp2LiftCoordCLM i (j.succAbove m) -
      ((z.1 (j.succAbove m) / z.1 i) / (z.1 j / z.1 i) ^ 2) • cp2LiftCoordCLM i j).smulRight
        (EuclideanSpace.single m (1 : ℂ))) w_i))) k = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  fin_cases k <;> simp [Fin.sum_univ_two, cp2LiftCoordCLM_apply, L]

private lemma cp2Euler_chart_hor_indep (z : ComplexSphere 2) {i j : Fin 3} (hi : z.1 i ≠ 0) (hj : z.1 j ≠ 0)
    (v : EuclideanSpace ℝ (Fin 4)) : cp2EulerHor z i v = cp2EulerHor z j v := by
  let w_i := (complexToRealEquiv 2).symm (mfderiv (𝓡 4) (𝓡 4) (ComplexProj.cpAffineChart 2 i) (cpProj 2 z) v)
  let w_j := (complexToRealEquiv 2).symm (mfderiv (𝓡 4) (𝓡 4) (ComplexProj.cpAffineChart 2 j) (cpProj 2 z) v)
  let V_i : EuclideanSpace ℂ (Fin 3) := z.1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℂ) i 0 fun k => w_i k)
  let V_j : EuclideanSpace ℂ (Fin 3) := z.1 j • WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℂ) j 0 fun k => w_j k)
  have hV_diff : V_j = V_i - (V_i j / z.1 j) • z.1 := by
    apply PiLp.ext; intro a
    refine j.succAboveCases ?_ (fun k => ?_) a
    · simp only [V_j, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.insertNth_apply_same, mul_zero]
      rw [div_mul_cancel₀ _ hj, sub_self]
    · simp only [V_j, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.insertNth_apply_succAbove]
      rw [cp2ChartDeriv z hi hj v k]
      set a1 := z.1 i; set a2 := z.1 j; set a3 := z.1 (j.succAbove k)
      set b1 := Fin.insertNth (α := fun _ => ℂ) i 0 (fun m => w_i m) (j.succAbove k)
      set b2 := Fin.insertNth (α := fun _ => ℂ) i 0 (fun m => w_i m) j
      change a2 * ((a2 / a1)⁻¹ * b1 - (a3 / a1) / (a2 / a1) ^ 2 * b2) = a1 * b1 - a1 * b2 / a2 * a3
      field_simp [hi, hj]
  have hnorm1 : ⟪z.1, z.1⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere z]; norm_num
  have hsm_z : ∀ c : ℂ, ⟪z.1, c • z.1⟫_ℂ = c := fun c => by rw [inner_smul_right, hnorm1, mul_one]
  have hinner_diff : ⟪z.1, V_j⟫_ℂ = ⟪z.1, V_i⟫_ℂ - V_i j / z.1 j := by rw [hV_diff, inner_sub_right, hsm_z]
  change V_i - ⟪z.1, V_i⟫_ℂ • z.1 = V_j - ⟪z.1, V_j⟫_ℂ • z.1
  rw [hinner_diff, hV_diff, sub_smul]; abel

private lemma cp2EulerMapVec_mem (z : ComplexSphere 2) (i : Fin 3) (v : EuclideanSpace ℝ (Fin 4))
    (lam : ℂ) (a : Fin 3) :
    cp2EulerMapVec z i v lam a ∈ tautLineSubmodule (Fin 3 → ℂ) (cpTrivBundle 3) (cp2ToProjBundle (cpProj 2 z)) :=
  ⟨⟨Bundle.TotalSpace.mk' (Fin 3 → ℂ) (E := cpTrivBundle 3) PUnit.unit (z.1 : Fin 3 → ℂ),
    fun h => by have h1 := norm_eq_of_mem_sphere z; rw [show z.1 = 0 from PiLp.ext fun b => congrFun h b, norm_zero] at h1; norm_num at h1⟩,
    star ((cp2EulerHor z i v + lam • z.1) a), (cp2ToProjBundle_proj z).symm, rfl⟩

private lemma cp2EulerMapVec_u1 (z : ComplexSphere 2) (u : Circle) (i : Fin 3)
    (v : EuclideanSpace ℝ (Fin 4)) (lam : ℂ) (a : Fin 3) :
    cp2EulerMapVec (circleActSphere 2 u z) i v lam a = cp2EulerMapVec z i v lam a := by
  let c : ℂ := (u : ℂ)
  have hc_star : star c * c = 1 := circle_star_mul u
  have hact_val : (circleActSphere 2 u z).1 = c • z.1 := rfl
  have hp : cpProj 2 (circleActSphere 2 u z) = cpProj 2 z := (cpProj_eq_iff.mpr ⟨u, rfl⟩).symm
  have hhor : cp2EulerHor (circleActSphere 2 u z) i v = c • cp2EulerHor z i v := by
    dsimp only [cp2EulerHor]; rw [hp, hact_val]
    let V0 : EuclideanSpace ℂ (Fin 3) :=
      WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℂ) i 0 fun k =>
        ((complexToRealEquiv 2).symm (mfderiv (𝓡 4) (𝓡 4) (ComplexProj.cpAffineChart 2 i) (cpProj 2 z) v)) k)
    change (c * z.1 i) • V0 - ⟪c • z.1, (c * z.1 i) • V0⟫_ℂ • (c • z.1) = c • (z.1 i • V0 - ⟪z.1, z.1 i • V0⟫_ℂ • z.1)
    rw [mul_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← RCLike.star_def, hc_star, one_mul,
      smul_comm (⟪z.1, z.1 i • V0⟫_ℂ) c z.1, ← smul_sub]
  dsimp only [cp2EulerMapVec]; rw [hhor, hact_val]
  have hW : c • cp2EulerHor z i v + lam • (c • z.1) = c • (cp2EulerHor z i v + lam • z.1) := by
    rw [smul_add, smul_comm lam c z.1]
  rw [hW]; ext b
  change star (c * (cp2EulerHor z i v + lam • z.1) a) * (c * z.1 b) = star ((cp2EulerHor z i v + lam • z.1) a) * z.1 b
  rw [star_mul]
  calc star ((cp2EulerHor z i v + lam • z.1) a) * star c * (c * z.1 b)
      = (star c * c) * (star ((cp2EulerHor z i v + lam • z.1) a) * z.1 b) := by ring
    _ = star ((cp2EulerHor z i v + lam • z.1) a) * z.1 b := by rw [hc_star, one_mul]

private def cp2IdxOf (p : ComplexProjManifold 2) : Fin 3 := Classical.choose (cpAffineChart_exists_mem 2 p)
private lemma cp2IdxOf_mem (p : ComplexProjManifold 2) : p ∈ (ComplexProj.cpAffineChart 2 (cp2IdxOf p)).source :=
  Classical.choose_spec (cpAffineChart_exists_mem 2 p)
private def cp2SecOf (p : ComplexProjManifold 2) : ComplexSphere 2 :=
  cpNormLift 2 (cp2IdxOf p) ((complexToRealEquiv 2).symm (ComplexProj.cpAffineChart 2 (cp2IdxOf p) p))
private lemma cp2SecOf_proj (p : ComplexProjManifold 2) : cpProj 2 (cp2SecOf p) = p :=
  (ComplexProj.cpAffineChart 2 (cp2IdxOf p)).left_inv (cp2IdxOf_mem p)
private lemma cp2SecOf_ne (p : ComplexProjManifold 2) : (cp2SecOf p).1 (cp2IdxOf p) ≠ 0 := by
  change (((‖cpLiftVec 2 (cp2IdxOf p) _‖⁻¹ : ℝ) : ℂ) * cpLiftVec 2 (cp2IdxOf p) _ (cp2IdxOf p)) ≠ 0
  rw [cpLiftVec_apply_self, mul_one, Complex.ofReal_ne_zero]
  exact inv_ne_zero (norm_ne_zero_iff.mpr (cpLiftVec_ne_zero 2 (cp2IdxOf p) _))

private def cp2EulerFiberEquiv (p : ComplexProjManifold 2) :
    (TangentSpace (𝓡 4) p × ℂ) ≃ₗ[ℝ] (cp2TautLine ×ᵇ (cp2TautLine ×ᵇ cp2TautLine)) (cp2ToProjBundle p) := by
  let z := cp2SecOf p; let i := cp2IdxOf p
  have hz : cpProj 2 z = p := cp2SecOf_proj p; have hzi : z.1 i ≠ 0 := cp2SecOf_ne p
  let toL (a : Fin 3) (x : TangentSpace (𝓡 4) p × ℂ) : cp2TautLine (cp2ToProjBundle p) :=
    ⟨cp2EulerMapVec z i x.1 x.2 a, by rw [← hz]; exact cp2EulerMapVec_mem z i x.1 x.2 a⟩
  let ei := ComplexProj.cpAffineChart 2 i
  have hei_mem : ei ∈ maximalAtlas (𝓡 4) ∞ (ComplexProjManifold 2) :=
    IsManifold.subset_maximalAtlas (by change ei ∈ Set.range (ComplexProj.cpAffineChart 2); exact ⟨i, rfl⟩)
  have hD_ei_bij : Function.Bijective (mfderiv (𝓡 4) (𝓡 4) ei p) := by
    have hmd1 : MDifferentiableAt (𝓡 4) (𝓡 4) ei p :=
      ((contMDiffOn_of_mem_maximalAtlas hei_mem).contMDiffAt (ei.open_source.mem_nhds (cp2IdxOf_mem p))).mdifferentiableAt (by simp)
    have hmd2 : MDifferentiableAt (𝓡 4) (𝓡 4) ei.symm (ei p) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hei_mem).contMDiffAt (ei.open_target.mem_nhds (Set.mem_univ _))).mdifferentiableAt (by simp)
    have hcomp1 := mfderiv_comp (ei p) (by rw [ei.left_inv (cp2IdxOf_mem p)]; exact hmd1) hmd2
    have hcomp2 := mfderiv_comp p (f := ei) (g := ei.symm) hmd2 hmd1
    have hloc1 : (ei ∘ ei.symm) =ᶠ[𝓝 (ei p)] id := Filter.Eventually.of_forall fun y => ei.right_inv (Set.mem_univ y)
    have hloc2 : (ei.symm ∘ ei) =ᶠ[𝓝 p] id := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ei.source, ei.open_source.mem_nhds (cp2IdxOf_mem p), fun q hq => ei.left_inv hq⟩
    rw [hloc1.mfderiv_eq, mfderiv_id] at hcomp1; rw [hloc2.mfderiv_eq, mfderiv_id] at hcomp2
    refine ⟨fun v₁ v₂ hv => ?_, fun w => ⟨mfderiv (𝓡 4) (𝓡 4) ei.symm (ei p) w, ?_⟩⟩
    · have h1 := congrArg (fun φ : _ →L[ℝ] _ => φ v₁) hcomp2
      have h2 := congrArg (fun φ : _ →L[ℝ] _ => φ v₂) hcomp2
      simp only [ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2]; exact congrArg (mfderiv (𝓡 4) (𝓡 4) ei.symm (ei p)) hv
    · have h1 := congrArg (fun φ : _ →L[ℝ] _ => φ w) hcomp1
      simp only [ContinuousLinearMap.id_apply] at h1
      rw [ei.left_inv (cp2IdxOf_mem p)] at h1; exact h1.symm
  let D_ei : TangentSpace (𝓡 4) p ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearEquiv.ofBijective (mfderiv (𝓡 4) (𝓡 4) ei p).toLinearMap hD_ei_bij
  have hV_of_D : ∀ u : TangentSpace (𝓡 4) p, cp2EulerHor z i u =
      let w := (complexToRealEquiv 2).symm (D_ei u)
      let V : EuclideanSpace ℂ (Fin 3) := z.1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℂ) i 0 fun k => w k)
      V - ⟪z.1, V⟫_ℂ • z.1 := fun u => by dsimp only [cp2EulerHor, D_ei]; rw [hz]; rfl
  let toFin : (TangentSpace (𝓡 4) p × ℂ) →ₗ[ℝ] (cp2TautLine ×ᵇ (cp2TautLine ×ᵇ cp2TautLine)) (cp2ToProjBundle p) :=
    { toFun := fun x => (toL 0 x, (toL 1 x, toL 2 x))
      map_add' := fun x y => by
        have hlin : ∀ a, cp2EulerMapVec z i (x.1 + y.1) (x.2 + y.2) a =
            cp2EulerMapVec z i x.1 x.2 a + cp2EulerMapVec z i y.1 y.2 a := fun a => by
          dsimp only [cp2EulerMapVec]; rw [hV_of_D (x.1 + y.1), hV_of_D x.1, hV_of_D y.1]
          let Vx : EuclideanSpace ℂ (Fin 3) :=
            z.1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℂ) i 0 fun k => ((complexToRealEquiv 2).symm (D_ei x.1)) k)
          let Vy : EuclideanSpace ℂ (Fin 3) :=
            z.1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℂ) i 0 fun k => ((complexToRealEquiv 2).symm (D_ei y.1)) k)
          have hadd_V : z.1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℂ) i 0 fun k =>
                ((complexToRealEquiv 2).symm (D_ei (x.1 + y.1))) k) = Vx + Vy := by
            rw [map_add, map_add, ← smul_add]; congr 1; apply PiLp.ext; intro b
            refine i.succAboveCases (by simp) (fun k => by simp) b
          change star ((_ - ⟪z.1, _⟫_ℂ • z.1 + (x.2 + y.2) • z.1) a) • (z.1 : Fin 3 → ℂ) =
            star ((Vx - ⟪z.1, Vx⟫_ℂ • z.1 + x.2 • z.1) a) • (z.1 : Fin 3 → ℂ) +
            star ((Vy - ⟪z.1, Vy⟫_ℂ • z.1 + y.2 • z.1) a) • (z.1 : Fin 3 → ℂ)
          rw [hadd_V, inner_add_right, add_smul, add_smul]
          ext b; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.sub_apply,
            PiLp.smul_apply, star_add, star_sub]; ring
        exact Prod.ext (Subtype.ext (hlin 0)) (Prod.ext (Subtype.ext (hlin 1)) (Subtype.ext (hlin 2)))
      map_smul' := fun r x => by
        have hsm : ∀ a, cp2EulerMapVec z i (r • x.1) (r • x.2) a = r • cp2EulerMapVec z i x.1 x.2 a := fun a => by
          dsimp only [cp2EulerMapVec]; rw [hV_of_D (r • x.1), hV_of_D x.1]
          let Vx : EuclideanSpace ℂ (Fin 3) :=
            z.1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℂ) i 0 fun k => ((complexToRealEquiv 2).symm (D_ei x.1)) k)
          have hsm_V : z.1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℂ) i 0 fun k =>
                ((complexToRealEquiv 2).symm (D_ei (r • x.1))) k) = (r : ℂ) • Vx := by
            rw [map_smul, map_smul, smul_comm]; congr 1; apply PiLp.ext; intro b
            refine i.succAboveCases (by simp) (fun k => by simp [Complex.real_smul]) b
          change star ((_ - ⟪z.1, _⟫_ℂ • z.1 + (r • x.2) • z.1) a) • (z.1 : Fin 3 → ℂ) =
            r • (star ((Vx - ⟪z.1, Vx⟫_ℂ • z.1 + x.2 • z.1) a) • (z.1 : Fin 3 → ℂ))
          rw [hsm_V, inner_smul_right, mul_smul, ← smul_sub, Complex.real_smul, mul_smul, ← smul_add]
          ext b; change star ((r : ℂ) * (Vx - ⟪z.1, Vx⟫_ℂ • z.1 + x.2 • z.1) a) * z.1 b =
            (r : ℂ) * (star ((Vx - ⟪z.1, Vx⟫_ℂ • z.1 + x.2 • z.1) a) * z.1 b)
          rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
        exact Prod.ext (Subtype.ext (hsm 0)) (Prod.ext (Subtype.ext (hsm 1)) (Subtype.ext (hsm 2))) }
  have hnorm1 : ⟪z.1, z.1⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere z]; norm_num
  have hsm_z : ∀ c : ℂ, ⟪z.1, c • z.1⟫_ℂ = c := fun c => by rw [inner_smul_right, hnorm1, mul_one]
  let fromFin : (cp2TautLine ×ᵇ (cp2TautLine ×ᵇ cp2TautLine)) (cp2ToProjBundle p) → TangentSpace (𝓡 4) p × ℂ := fun q =>
    let W : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 fun a =>
      star (⟪z.1, WithLp.toLp 2 (Fin.cases q.1.1 (Fin.cases q.2.1.1 (fun _ => q.2.2.1)) a)⟫_ℂ)
    let lam : ℂ := ⟪z.1, W⟫_ℂ
    let w_hor : EuclideanSpace ℂ (Fin 3) := W - lam • z.1
    let w_loc : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun k =>
      (w_hor (i.succAbove k) - (w_hor i / z.1 i) * z.1 (i.succAbove k)) / z.1 i
    (D_ei.symm (complexToRealEquiv 2 w_loc), lam)
  refine LinearEquiv.ofBijective toFin ⟨fun x y hxy => ?_, fun q => ⟨fromFin q, ?_⟩⟩
  · have hW_eq : ∀ a : Fin 3, (cp2EulerHor z i x.1 + x.2 • z.1) a = (cp2EulerHor z i y.1 + y.2 • z.1) a := fun a => by
      have ha : cp2EulerMapVec z i x.1 x.2 a = cp2EulerMapVec z i y.1 y.2 a := by
        fin_cases a
        · exact congrArg Subtype.val (congrArg Prod.fst hxy)
        · exact congrArg Subtype.val (congrArg Prod.fst (congrArg Prod.snd hxy))
        · exact congrArg Subtype.val (congrArg Prod.snd (congrArg Prod.snd hxy))
      exact star_injective (mul_right_cancel₀ hzi (congrFun ha i))
    have hW : cp2EulerHor z i x.1 + x.2 • z.1 = cp2EulerHor z i y.1 + y.2 • z.1 := PiLp.ext hW_eq
    have hhor_orth : ∀ w : TangentSpace (𝓡 4) p, ⟪z.1, cp2EulerHor z i w⟫_ℂ = 0 := fun w => by
      rw [hV_of_D w]
      let V : EuclideanSpace ℂ (Fin 3) :=
        z.1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℂ) i 0 fun k => ((complexToRealEquiv 2).symm (D_ei w)) k)
      change ⟪z.1, V - ⟪z.1, V⟫_ℂ • z.1⟫_ℂ = 0; rw [inner_sub_right, hsm_z, sub_self]
    have hlam : x.2 = y.2 := by
      have h1 := congrArg (fun U => ⟪z.1, U⟫_ℂ) hW
      rw [inner_add_right, inner_add_right, hhor_orth x.1, hhor_orth y.1, zero_add, zero_add, hsm_z, hsm_z] at h1
      exact h1
    rw [hlam, add_right_cancel_iff] at hW
    refine Prod.ext (D_ei.injective ((complexToRealEquiv 2).symm.injective (PiLp.ext fun k => ?_))) hlam
    rw [hV_of_D x.1, hV_of_D y.1] at hW
    let vx := (complexToRealEquiv 2).symm (D_ei x.1); let vy := (complexToRealEquiv 2).symm (D_ei y.1)
    let Vx : EuclideanSpace ℂ (Fin 3) := z.1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℂ) i 0 fun k => vx k)
    let Vy : EuclideanSpace ℂ (Fin 3) := z.1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℂ) i 0 fun k => vy k)
    have hi_eq := congrArg (fun U : EuclideanSpace ℂ (Fin 3) => U i) hW
    have hk_eq := congrArg (fun U : EuclideanSpace ℂ (Fin 3) => U (i.succAbove k)) hW
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.insertNth_apply_same] at hi_eq
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove] at hk_eq
    have hμ : ⟪z.1, Vx⟫_ℂ = ⟪z.1, Vy⟫_ℂ := mul_right_cancel₀ hzi (by linear_combination -hi_eq)
    change z.1 i * vx k - ⟪z.1, Vx⟫_ℂ * z.1 (i.succAbove k) = z.1 i * vy k - ⟪z.1, Vy⟫_ℂ * z.1 (i.succAbove k) at hk_eq
    rw [hμ, sub_left_inj] at hk_eq; exact mul_left_cancel₀ hzi hk_eq
  · have hq_vec : ∀ a : Fin 3, (Fin.cases q.1.1 (Fin.cases q.2.1.1 (fun _ => q.2.2.1)) a : Fin 3 → ℂ) =
        (⟪z.1, WithLp.toLp 2 (Fin.cases q.1.1 (Fin.cases q.2.1.1 (fun _ => q.2.2.1)) a)⟫_ℂ) • (z.1 : Fin 3 → ℂ) := by
      have hmem : ∀ (u : cp2TautLine (cp2ToProjBundle p)), ∃ c : ℂ, u.1 = c • (z.1 : Fin 3 → ℂ) := fun u => by
        have hu : u.1 ∈ tautLineSubmodule (Fin 3 → ℂ) (cpTrivBundle 3) (cp2ToProjBundle (cpProj 2 z)) := by rw [hz]; exact u.2
        rw [cp2ToProjBundle_proj] at hu; rcases hu with ⟨r, c, hr, hru⟩; rcases Quotient.exact hr with ⟨t, ht⟩
        have hr_eq : (t : ℂ) • r.1.2 = (z.1 : Fin 3 → ℂ) := eq_of_heq (Bundle.TotalSpace.ext_iff.mp ht).2
        have hr_eq' : r.1.2 = ((t⁻¹ : ℂˣ) : ℂ) • (z.1 : Fin 3 → ℂ) := by
          rw [← hr_eq, ← mul_smul, show ((t⁻¹ : ℂˣ) : ℂ) * (t : ℂ) = 1 from by exact_mod_cast t.inv_mul, one_smul]
        refine ⟨c * ((t⁻¹ : ℂˣ) : ℂ), ?_⟩
        have hu_eq : u.1 = c • r.1.2 := (eq_of_heq (Bundle.TotalSpace.ext_iff.mp hru).2).symm
        rw [hu_eq, hr_eq', smul_smul]
      have hproj : ∀ (u : cp2TautLine (cp2ToProjBundle p)), u.1 = (⟪z.1, WithLp.toLp 2 u.1⟫_ℂ) • (z.1 : Fin 3 → ℂ) := fun u => by
        rcases hmem u with ⟨c, hc⟩
        rw [hc, show WithLp.toLp 2 (c • (z.1 : Fin 3 → ℂ)) = c • z.1 from rfl, hsm_z]
      intro a; fin_cases a
      · exact hproj q.1
      · exact hproj q.2.1
      · exact hproj q.2.2
    let W : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 fun a =>
      star (⟪z.1, WithLp.toLp 2 (Fin.cases q.1.1 (Fin.cases q.2.1.1 (fun _ => q.2.2.1)) a)⟫_ℂ)
    let lam : ℂ := ⟪z.1, W⟫_ℂ
    let w_hor : EuclideanSpace ℂ (Fin 3) := W - lam • z.1
    let w_loc : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun k =>
      (w_hor (i.succAbove k) - (w_hor i / z.1 i) * z.1 (i.succAbove k)) / z.1 i
    have hhor_eq : cp2EulerHor z i (D_ei.symm (complexToRealEquiv 2 w_loc)) = w_hor := by
      rw [hV_of_D, D_ei.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]
      have hV : z.1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℂ) i 0 fun k => w_loc k) = w_hor - (w_hor i / z.1 i) • z.1 := by
        apply PiLp.ext; intro a
        refine i.succAboveCases ?_ (fun k => ?_) a
        · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.insertNth_apply_same, mul_zero]
          rw [div_mul_cancel₀ _ hzi, sub_self]
        · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.insertNth_apply_succAbove, w_loc]
          rw [mul_div_cancel₀ _ hzi]
      have hw_orth : ⟪z.1, w_hor⟫_ℂ = 0 := by dsimp only [w_hor]; rw [inner_sub_right, hsm_z, sub_self]
      dsimp only; rw [hV, inner_sub_right, hw_orth, zero_sub, hsm_z, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hW_rec : cp2EulerHor z i (fromFin q).1 + (fromFin q).2 • z.1 = W := by
      change cp2EulerHor z i (D_ei.symm (complexToRealEquiv 2 w_loc)) + lam • z.1 = W
      rw [hhor_eq]; exact sub_add_cancel W (lam • z.1)
    have hcomp : ∀ a : Fin 3, cp2EulerMapVec z i (fromFin q).1 (fromFin q).2 a =
        Fin.cases q.1.1 (Fin.cases q.2.1.1 (fun _ => q.2.2.1)) a := fun a => by
      dsimp only [cp2EulerMapVec]; rw [hW_rec, hq_vec a]; simp [W]
    exact Prod.ext (Subtype.ext (hcomp 0)) (Prod.ext (Subtype.ext (hcomp 1)) (Subtype.ext (hcomp 2)))

private def cp2TupleProj {α : Type} (x : α × (α × α)) : Fin 3 → α := ![x.1, x.2.1, x.2.2]

private lemma cp2EulerFiberEquiv_val (p : ComplexProjManifold 2) (x : TangentSpace (𝓡 4) p × ℂ) (a : Fin 3) :
    (cp2TupleProj (cp2EulerFiberEquiv p x) a).1 = cp2EulerMapVec (cp2SecOf p) (cp2IdxOf p) x.1 x.2 a := by
  fin_cases a <;> rfl

/-- **Euler Bundle Isomorphism:** `Tℂℙ² ⊕ ℂ ≃_ℝ 𝒪(-1)³` over `cp2ToProjBundle`. -/
private theorem cp2_euler_pontryagin_pullback :
    intTopCohomologyMap ⟨cp2ToProjBundle, cp2ToProjBundle.continuous⟩ 4
      (pontryaginClassGen (F := ℂ × (ℂ × ℂ)) cp2Taut3 eL3 1) =
    pontryaginClassGen (F := EuclideanSpace ℝ (Fin 4) × ℂ) cp2TanPlusC e4C 1 := by
  let φ_fn : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × ℂ) cp2TanPlusC →
      Bundle.TotalSpace (ℂ × (ℂ × ℂ)) cp2Taut3 :=
    fun x => Bundle.TotalSpace.mk' (ℂ × (ℂ × ℂ)) (cp2ToProjBundle x.1) (cp2EulerFiberEquiv x.1 x.2)
  have hφ_cont : Continuous φ_fn := by
    have hcomp_cont : ∀ a : Fin 3, Continuous (fun x : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × ℂ) cp2TanPlusC =>
        (Bundle.TotalSpace.mk' ℂ (cp2ToProjBundle x.1) (cp2TupleProj (cp2EulerFiberEquiv x.1 x.2) a) :
          Bundle.TotalSpace ℂ cp2TautLine)) := fun a => by
      have hvec_cont : Continuous (fun x : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × ℂ) cp2TanPlusC =>
          (cp2TupleProj (cp2EulerFiberEquiv x.1 x.2) a).1) := by
        rw [continuous_iff_continuousAt]; intro x₀
        obtain ⟨i, hi₀⟩ := cpAffineChart_exists_mem 2 x₀.1
        let ei := ComplexProj.cpAffineChart 2 i
        let U : Set (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × ℂ) cp2TanPlusC) :=
          Bundle.TotalSpace.proj ⁻¹' ei.source
        have hU_open : IsOpen U := ei.open_source.preimage (FiberBundle.continuous_proj _ _)
        have hcpLift_cont : Continuous (cpLiftVec 2 i) :=
          (EuclideanSpace.equiv (Fin 3) ℂ).symm.continuous.comp (continuous_pi fun b =>
            i.succAboveCases (by simp only [Fin.insertNth_apply_same]; exact continuous_const)
              (fun k => by simp only [Fin.insertNth_apply_succAbove]; exact (EuclideanSpace.proj (𝕜 := ℂ) k).continuous) b)
        have hcpNorm_cont : Continuous (fun w : EuclideanSpace ℂ (Fin 2) => (cpNormLift 2 i w).1) :=
          (Complex.continuous_ofReal.comp ((continuous_norm.comp hcpLift_cont).inv₀
            fun w => norm_ne_zero_iff.mpr (cpLiftVec_ne_zero 2 i w))).smul hcpLift_cont
        have hsec_cont : ContinuousOn (fun p : ComplexProjManifold 2 => (cpNormLift 2 i ((complexToRealEquiv 2).symm (ei p))).1) ei.source :=
          hcpNorm_cont.comp_continuousOn ((complexToRealEquiv 2).symm.continuous.comp_continuousOn ei.continuousOn)
        have hei_mem : ei ∈ maximalAtlas (𝓡 4) ∞ (ComplexProjManifold 2) :=
          IsManifold.subset_maximalAtlas (by change ei ∈ Set.range (ComplexProj.cpAffineChart 2); exact ⟨i, rfl⟩)
        have htm_ei : ContinuousOn (fun x : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × ℂ) cp2TanPlusC =>
            (tangentMap (𝓡 4) (𝓡 4) ei ⟨x.1, x.2.1⟩).2) U := by
          have htm := (contMDiffOn_of_mem_maximalAtlas hei_mem).continuousOn_tangentMapWithin (by simp) ei.open_source.uniqueMDiffOn
          have hcomp_tm : ContinuousOn (tangentMapWithin (𝓡 4) (𝓡 4) ei ei.source ∘ prodPr1 _ _) U :=
            htm.comp (prodPr1 _ _).continuous.continuousOn (fun _ hx => hx)
          have htriv_euc : ∀ (q₀ : EuclideanSpace ℝ (Fin 4)) (q : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
              (trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡 4) (M := EuclideanSpace ℝ (Fin 4))) q₀ q).2 = q.2 :=
            fun _ _ => by simp [trivializationAt]; rfl
          intro x hx
          have h2 := ((FiberBundle.continuousAt_totalSpace (F := EuclideanSpace ℝ (Fin 4))
            (E := TangentSpace (𝓡 4) (M := EuclideanSpace ℝ (Fin 4))) (x₀ := x)
            (tangentMapWithin (𝓡 4) (𝓡 4) ei ei.source ∘ prodPr1 _ _)).mp (hcomp_tm.continuousAt (hU_open.mem_nhds hx))).2
          refine (h2.congr (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hx, fun y hy => ?_⟩)).continuousWithinAt
          dsimp only; rw [htriv_euc]
          change mfderivWithin (𝓡 4) (𝓡 4) ei ei.source y.1 y.2.1 = mfderiv (𝓡 4) (𝓡 4) ei y.1 y.2.1
          rw [mfderivWithin_of_isOpen ei.open_source hy]
        let locFn := fun x : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × ℂ) cp2TanPlusC =>
          let z := cpNormLift 2 i ((complexToRealEquiv 2).symm (ei x.1))
          let w := (complexToRealEquiv 2).symm (tangentMap (𝓡 4) (𝓡 4) ei ⟨x.1, x.2.1⟩).2
          let V : EuclideanSpace ℂ (Fin 3) := z.1 i • WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℂ) i 0 fun k => w k)
          (star (((V - (⟪z.1, V⟫_ℂ) • z.1) + x.2.2 • z.1) a)) • (z.1 : Fin 3 → ℂ)
        have hloc_cont : ContinuousOn locFn U := by
          have hz_c : ContinuousOn (fun x => (cpNormLift 2 i ((complexToRealEquiv 2).symm (ei x.1))).1) U :=
            hsec_cont.comp (FiberBundle.continuous_proj _ _).continuousOn (fun _ hx => hx)
          have hw_c : ContinuousOn (fun x => (complexToRealEquiv 2).symm (tangentMap (𝓡 4) (𝓡 4) ei ⟨x.1, x.2.1⟩).2) U :=
            (complexToRealEquiv 2).symm.continuous.comp_continuousOn htm_ei
          have hV_c : ContinuousOn (fun x => (cpNormLift 2 i ((complexToRealEquiv 2).symm (ei x.1))).1 i •
              WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℂ) i 0 fun k =>
                ((complexToRealEquiv 2).symm (tangentMap (𝓡 4) (𝓡 4) ei ⟨x.1, x.2.1⟩).2) k)) U :=
            ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp_continuousOn hz_c).smul
              ((EuclideanSpace.equiv (Fin 3) ℂ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun b =>
                i.succAboveCases (by simp only [Fin.insertNth_apply_same]; exact continuousOn_const)
                  (fun k => by simp only [Fin.insertNth_apply_succAbove]; exact (EuclideanSpace.proj (𝕜 := ℂ) k).continuous.comp_continuousOn hw_c) b))
          have hlam_c : ContinuousOn (fun x : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × ℂ) cp2TanPlusC => x.2.2) U :=
            (continuous_iff_continuousAt.mpr fun p =>
              ((FiberBundle.continuousAt_totalSpace (F := ℂ) (E := Bundle.Trivial (ComplexProjManifold 2) ℂ)
                (prodPr1 (Bundle.Trivial (ComplexProjManifold 2) ℂ) (TangentSpace (𝓡 4) (M := ComplexProjManifold 2)) ∘
                  prodSwap _ _)).mp ((prodPr1 _ _).continuous.comp (prodSwap _ _).continuous).continuousAt).2).continuousOn
          have hW_c := (hV_c.sub ((hz_c.inner (𝕜 := ℂ) hV_c).smul hz_c)).add (hlam_c.smul hz_c)
          exact (continuous_star.comp_continuousOn ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp_continuousOn hW_c)).smul
            ((EuclideanSpace.equiv (Fin 3) ℂ).continuous.comp_continuousOn hz_c)
        refine (hloc_cont.congr fun x hx => ?_).continuousAt (hU_open.mem_nhds hi₀)
        let z_i := cpNormLift 2 i ((complexToRealEquiv 2).symm (ei x.1))
        have hzi_proj : cpProj 2 z_i = x.1 := ei.left_inv hx
        have hzi_ne : z_i.1 i ≠ 0 := by
          change (((‖cpLiftVec 2 i _‖⁻¹ : ℝ) : ℂ) * cpLiftVec 2 i _ i) ≠ 0
          rw [cpLiftVec_apply_self, mul_one, Complex.ofReal_ne_zero]
          exact inv_ne_zero (norm_ne_zero_iff.mpr (cpLiftVec_ne_zero 2 i _))
        obtain ⟨u, hu⟩ := cpProj_eq_iff.mp ((cp2SecOf_proj x.1).trans hzi_proj.symm)
        have hz_eq : z_i = circleActSphere 2 u (cp2SecOf x.1) := Subtype.ext hu.symm
        rw [cp2EulerFiberEquiv_val x.1 x.2 a, ← cp2EulerMapVec_u1 (cp2SecOf x.1) u (cp2IdxOf x.1) x.2.1 x.2.2 a]
        have hne_idx : (circleActSphere 2 u (cp2SecOf x.1)).1 (cp2IdxOf x.1) ≠ 0 :=
          mul_ne_zero (Circle.coe_ne_zero u) (cp2SecOf_ne x.1)
        let vx : EuclideanSpace ℝ (Fin 4) := x.2.1
        have hch : cp2EulerMapVec (circleActSphere 2 u (cp2SecOf x.1)) (cp2IdxOf x.1) vx x.2.2 a =
            cp2EulerMapVec z_i i vx x.2.2 a := by
          rw [← hz_eq]; dsimp only [cp2EulerMapVec]
          rw [cp2Euler_chart_hor_indep z_i (by rw [hz_eq]; exact hne_idx) hzi_ne vx]
        rw [hch]
        have hmf : ∀ (q₁ q₂ : ComplexProjManifold 2), q₁ = q₂ → ∀ (v : EuclideanSpace ℝ (Fin 4)),
            mfderiv (𝓡 4) (𝓡 4) ei q₁ v = mfderiv (𝓡 4) (𝓡 4) ei q₂ v := by rintro _ _ rfl _; rfl
        change cp2EulerMapVec z_i i x.2.1 x.2.2 a = locFn x
        dsimp only [cp2EulerMapVec, cp2EulerHor, locFn, tangentMap]
        rw [hmf (cpProj 2 z_i) x.1 hzi_proj x.2.1]
      exact continuous_induced_rng.mpr ((cp2ToProjBundle.continuous.comp (FiberBundle.continuous_proj _ _)).prodMk
        ((FiberBundle.continuous_totalSpaceMk (Fin 3 → ℂ) (cpTrivBundle 3) PUnit.unit).comp hvec_cont))
    refine continuous_to_totalSpace_vb (g := φ_fn) (cp2ToProjBundle.continuous.comp (FiberBundle.continuous_proj _ _)) fun x₀ => ?_
    let tL := trivializationAt ℂ cp2TautLine (cp2ToProjBundle x₀.1)
    let U := (fun x : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × ℂ) cp2TanPlusC => cp2ToProjBundle x.1) ⁻¹' tL.baseSet
    refine ⟨U, tL.open_baseSet.preimage (cp2ToProjBundle.continuous.comp (FiberBundle.continuous_proj _ _)),
      mem_baseSet_trivializationAt ℂ cp2TautLine (cp2ToProjBundle x₀.1), fun _ hx => ⟨hx, hx, hx⟩, ?_⟩
    have hc : ∀ a : Fin 3, ContinuousOn (fun x => (tL (Bundle.TotalSpace.mk' ℂ (cp2ToProjBundle x.1)
        (cp2TupleProj (cp2EulerFiberEquiv x.1 x.2) a))).2) U := fun a =>
      (continuous_snd.comp_continuousOn tL.continuousOn_toFun).comp (hcomp_cont a).continuousOn (fun _ hx => tL.mem_source.mpr hx)
    exact ((hc 0).prodMk ((hc 1).prodMk (hc 2))).congr fun _ _ => rfl
  exact pontryaginClassGen_pullback (E := cp2Taut3) (E' := cp2TanPlusC)
    eL3 e4C ⟨cp2ToProjBundle, cp2ToProjBundle.continuous⟩ ⟨φ_fn, hφ_cont⟩ cp2EulerFiberEquiv (fun _ _ => rfl) 1

/-- **Exact First Pontryagin Number of `ℂℙ²`:** `⟨p₁(Tℂℙ²), [ℂℙ²]_ℤ⟩ = 3`. -/
theorem cp2_firstPontryagin_eval :
    intTopKronecker 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := ComplexProjManifold 2)) 1)
      (intManifoldFundamentalClass 4 (ComplexProjManifold 2) (complexProjIntOrientation 2)) = 3 := by
  let f : C(ComplexProjManifold 2, ComplexProjBundle (Fin 3 → ℂ) (cpTrivBundle 3)) :=
    ⟨cp2ToProjBundle, cp2ToProjBundle.continuous⟩
  let pL := pontryaginClassGen cp2TautLine complexToFin2Real 1
  let pL2 := pontryaginClassGen (F := ℂ × ℂ) (cp2TautLine ×ᵇ cp2TautLine) eL2 1
  let pL3 := pontryaginClassGen (F := ℂ × (ℂ × ℂ)) cp2Taut3 eL3 1
  have hp1_L2 : (2 : ℤ) • pL2 = (2 : ℤ) • ((2 : ℤ) • pL) := by
    rw [pontryaginClassGen_sum_two_smul cp2TautLine cp2TautLine complexToFin2Real complexToFin2Real eL2, ← two_zsmul]
  have hwL3 := pontryaginClassGen_sum_two_smul cp2TautLine (cp2TautLine ×ᵇ cp2TautLine) complexToFin2Real eL2 eL3
  have hp1_L3 : (4 : ℤ) • pL3 = (12 : ℤ) • pL := by
    calc (4 : ℤ) • pL3 = (2 : ℤ) • ((2 : ℤ) • pL3) := by rw [← mul_zsmul]; norm_num
      _ = (2 : ℤ) • ((2 : ℤ) • (pL2 + pL)) := by rw [hwL3]
      _ = (2 : ℤ) • ((2 : ℤ) • pL2) + (2 : ℤ) • ((2 : ℤ) • pL) := by rw [zsmul_add, zsmul_add]
      _ = (2 : ℤ) • ((2 : ℤ) • ((2 : ℤ) • pL)) + (2 : ℤ) • ((2 : ℤ) • pL) := by rw [hp1_L2]
      _ = (12 : ℤ) • pL := by simp only [← mul_zsmul, ← add_zsmul]; norm_num
  have hstab := pontryaginClassGen_add_trivial_two_smul (TangentSpace (𝓡 4) (M := ComplexProjManifold 2))
    (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearEquiv complexToFin2Real e4C
  have h4p1 : (4 : ℤ) • pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := ComplexProjManifold 2)) 1 =
      (12 : ℤ) • intTopCohomologyMap f 4 pL := by
    calc (4 : ℤ) • pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := ComplexProjManifold 2)) 1
        = (2 : ℤ) • ((2 : ℤ) • pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := ComplexProjManifold 2)) 1) := by
          rw [← mul_zsmul]; norm_num
      _ = (2 : ℤ) • ((2 : ℤ) • pontryaginClassGen (F := EuclideanSpace ℝ (Fin 4) × ℂ) cp2TanPlusC e4C 1) := by
          unfold pontryaginClass; rw [← hstab]
      _ = (4 : ℤ) • intTopCohomologyMap f 4 pL3 := by rw [← cp2_euler_pontryagin_pullback, ← mul_zsmul]; norm_num; rfl
      _ = intTopCohomologyMap f 4 ((4 : ℤ) • pL3) := (map_zsmul _ _ _).symm
      _ = (12 : ℤ) • intTopCohomologyMap f 4 pL := by rw [hp1_L3, map_zsmul]
  have hc1_pull : intTopCohomologyMap f 2
      (chernClassGen cp2TautLine (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm 1) = -cp2ManifoldHyperplaneClass := by
    rw [chernClassGen_top cp2TautLine (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm]
    have hcomp : ∀ z, intTopCohomologyMap f 2 z =
        intTopCohomologyMap ⟨(complexProjSpaceHomeomorphManifold 2).symm, (complexProjSpaceHomeomorphManifold 2).symm.continuous⟩ 2
          (intTopCohomologyMap ⟨cpSpaceHomeoBundle 3, (cpSpaceHomeoBundle 3).continuous⟩ 2 z) :=
      fun z => Quotient.inductionOn' z fun _ => rfl
    have hneg : intTopCohomologyMap ⟨cpSpaceHomeoBundle 3, (cpSpaceHomeoBundle 3).continuous⟩ 2
        (complexEulerClassGen cp2TautLine (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm) = -cpHyperplaneClass 2 := by
      change _ = -intTopCohomologyMap ⟨cpSpaceHomeoBundle 3, (cpSpaceHomeoBundle 3).continuous⟩ 2
        (-complexEulerClassGen cp2TautLine (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm)
      rw [map_neg, neg_neg]
    rw [hcomp, hneg, map_neg]; rfl
  have hp1_pull : intTopCohomologyMap f 4 pL =
      intCup (topSSet (ComplexProjManifold 2)) cp2ManifoldHyperplaneClass cp2ManifoldHyperplaneClass := by
    rw [show pL = _ from pontryaginClass_complexLine_eq_c1_sq cp2TautLine]
    change intTopCohomologyMap f (2 + 2) (intCup (topSSet _) _ _) = _
    rw [intTopCohomologyMap_intCup, hc1_pull, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  have h4eval : (4 : ℤ) * intTopKronecker 4
      (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := ComplexProjManifold 2)) 1)
      (intManifoldFundamentalClass 4 (ComplexProjManifold 2) (complexProjIntOrientation 2)) = 12 := by
    change (4 : ℤ) • intTopKronecker 4 _ _ = 12
    rw [← LinearMap.smul_apply, ← map_zsmul, h4p1, hp1_pull, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    change (12 : ℤ) * intIntersectionPairing 1 (ComplexProjManifold 2) (complexProjIntOrientation 2)
      cp2ManifoldHyperplaneClass cp2ManifoldHyperplaneClass = 12
    rw [cp2_hyperplane_self_intersection, mul_one]
  omega

/-- **Non-vacuous evaluation on `ℂℙ²`:** `firstPontryaginBordismHom` sends `[ℂℙ²] ↦ 3`. -/
theorem firstPontryaginBordismHom_cp2 (m N : ℕ) (hm : 5 ≤ m) (hN2 : 4 + m + 2 ≤ N) :
    firstPontryaginBordismHom m N (by omega) hN2
      (ThetaBordismGroup.mk (cp2SOThetaManifold m N hm (by omega))) = 3 := by
  rw [firstPontryaginBordismHom_mk, thetaManifoldIntOrientation_cp2]
  exact cp2_firstPontryagin_eval

/-- **Concrete Hirzebruch Signature Witness on `ℂℙ²`:**
`3 * σ(ℂℙ²) = ⟨p₁(Tℂℙ²), [ℂℙ²]_ℤ⟩ = 3`. -/
theorem cp2_hirzebruch_signature_check :
    3 * manifoldSignature 1 (ComplexProjManifold 2) (complexProjIntOrientation 2) =
      intTopKronecker 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := ComplexProjManifold 2)) 1)
        (intManifoldFundamentalClass 4 (ComplexProjManifold 2) (complexProjIntOrientation 2)) ∧
    intTopKronecker 4 (pontryaginClass (r := 4) (TangentSpace (𝓡 4) (M := ComplexProjManifold 2)) 1)
        (intManifoldFundamentalClass 4 (ComplexProjManifold 2) (complexProjIntOrientation 2)) = 3 :=
  ⟨by rw [manifoldSignature_cp2_eq_one, cp2_firstPontryagin_eval]; norm_num, cp2_firstPontryagin_eval⟩

end SymmetryPhysics.Topology.GeometricBordism
