/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaOrientedBridge
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.CP2SignatureSign
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.ComplexProjOrientation

/-!
# Smooth Oriented Embedding of `ℂℙ²`

Constructs the canonical smooth embedding and normal `SO`-structure of `ℂℙ²` for oriented bordism:

1. `cp2Embed9 : ComplexProjManifold 2 → EuclideanSpace ℝ (Fin 9)` via the 9 real coordinates of
   the rank-one Hermitian projector `P = z z^*`, proved injective (`cp2Embed9_injective`), smooth
   (`cp2Embed9_smooth`), and an immersion (`cp2Embed9_imm`).
2. `cp2OrientedAtlas : OrientedAtlas (𝓡 4) (ComplexProjManifold 2)` with constant sign `-1` on
   the three standard affine charts, matching `complexProjIntOrientation 2`.
3. `cp2SOThetaManifold m N hm hN` (`5 ≤ m`, `4 + m ≤ N`) and `thetaManifoldIntOrientation_cp2`.
-/

noncomputable section

open Topology Manifold IsManifold Set Function
open scoped BigOperators Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism
open PoincareDuality Mod2CapProduct LocalEuclideanHomology IntegralCohomology
  Tubular PontryaginThom Tangential Theta ComplexProj

instance instBoundarylessManifoldComplexProjTwoFour :
    BoundarylessManifold (𝓡 4) (ComplexProjManifold 2) :=
  inferInstanceAs (BoundarylessManifold (𝓡 (2 * 2)) (ComplexProjManifold 2))

/-! ### 1. Rank-One Hermitian Projector Embedding `ℂℙ² ↪ ℝ⁹` -/

/-- Smooth rank-one projector embedding `ℂℙ² ↪ ℝ⁹` via the 9 independent real entries of `P = z z^*`. -/
def cp2Embed9 (p : ComplexProjManifold 2) : EuclideanSpace ℝ (Fin 9) :=
  let P := cpProjector 2 p
  WithLp.toLp 2 ![
    (P 0 0).re, (P 1 1).re, (P 2 2).re,
    (P 0 1).re, (P 0 1).im, (P 0 2).re, (P 0 2).im, (P 1 2).re, (P 1 2).im]

lemma cp2Embed9_injective : Injective cp2Embed9 := by
  intro p q hpq
  obtain ⟨z, rfl⟩ : ∃ z, cpProj 2 z = p := Quotient.mk_surjective p
  obtain ⟨w, rfl⟩ : ∃ w, cpProj 2 w = q := Quotient.mk_surjective q
  have hP : ∀ a b : Fin 3, cpProjector 2 (cpProj 2 z) a b = cpProjector 2 (cpProj 2 w) a b := by
    have hc : ∀ idx : Fin 9, cp2Embed9 (cpProj 2 z) idx = cp2Embed9 (cpProj 2 w) idx := fun idx => congrArg (fun v => v idx) hpq
    have hdiag : ∀ a : Fin 3, (cpProjector 2 (cpProj 2 z) a a).im = 0 ∧ (cpProjector 2 (cpProj 2 w) a a).im = 0 := fun a => by
      constructor <;> (change (_ * star _ : ℂ).im = 0; simp [Complex.mul_im]; ring)
    have hherm : ∀ (u : ComplexSphere 2) (a b : Fin 3), cpProjector 2 (cpProj 2 u) b a = star (cpProjector 2 (cpProj 2 u) a b) :=
      fun u a b => by change u.1 b * star (u.1 a) = star (u.1 a * star (u.1 b)); simp [mul_comm]
    intro a b; fin_cases a <;> fin_cases b <;> dsimp only
    · exact Complex.ext (hc 0) ((hdiag 0).1.trans (hdiag 0).2.symm)
    · exact Complex.ext (hc 3) (hc 4)
    · exact Complex.ext (hc 5) (hc 6)
    · exact (hherm z 0 1).trans ((congrArg star (Complex.ext (hc 3) (hc 4))).trans (hherm w 0 1).symm)
    · exact Complex.ext (hc 1) ((hdiag 1).1.trans (hdiag 1).2.symm)
    · exact Complex.ext (hc 7) (hc 8)
    · exact (hherm z 0 2).trans ((congrArg star (Complex.ext (hc 5) (hc 6))).trans (hherm w 0 2).symm)
    · exact (hherm z 1 2).trans ((congrArg star (Complex.ext (hc 7) (hc 8))).trans (hherm w 1 2).symm)
    · exact Complex.ext (hc 2) ((hdiag 2).1.trans (hdiag 2).2.symm)
  have hnorm_eq : ∀ a, ‖z.1 a‖ = ‖w.1 a‖ := fun a => by
    have h := hP a a; change z.1 a * star (z.1 a) = w.1 a * star (w.1 a) at h
    simp only [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow] at h
    have hsq := Complex.ofReal_injective h; nlinarith [norm_nonneg (z.1 a), norm_nonneg (w.1 a)]
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, z.1 k ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 := norm_eq_of_mem_sphere z; rw [show z.1 = 0 from PiLp.ext hall, norm_zero] at h1; norm_num at h1
  have hwk : w.1 k ≠ 0 := norm_ne_zero_iff.mp (hnorm_eq k ▸ norm_ne_zero_iff.mpr hk)
  refine cpProj_eq_iff.mpr ⟨mkCircle (w.1 k / z.1 k) (by rw [norm_div, hnorm_eq k, div_self (norm_ne_zero_iff.mpr hwk)]), PiLp.ext fun a => ?_⟩
  have h1 : (w.1 k / z.1 k) * star (w.1 k) = star (z.1 k) := by
    have hkk : z.1 k * star (z.1 k) = w.1 k * star (w.1 k) := hP k k
    rw [div_mul_eq_mul_div, ← hkk]; exact mul_div_cancel_left₀ _ hk
  exact mul_right_cancel₀ (star_ne_zero.mpr hwk) <| by
    change ((w.1 k / z.1 k) * z.1 a) * star (w.1 k) = w.1 a * star (w.1 k)
    calc ((w.1 k / z.1 k) * z.1 a) * star (w.1 k) = z.1 a * ((w.1 k / z.1 k) * star (w.1 k)) := by ring
      _ = z.1 a * star (z.1 k) := by rw [h1]
      _ = w.1 a * star (w.1 k) := hP a k

private lemma cp2Projector_chart_formula (i : Fin 3) (y : EuclideanSpace ℝ (Fin 4)) (a b : Fin 3) :
    cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y) a b =
      cpLiftVec 2 i ((complexToRealEquiv 2).symm y) a * star (cpLiftVec 2 i ((complexToRealEquiv 2).symm y) b) *
        (((1 + ∑ j : Fin 2, ‖((complexToRealEquiv 2).symm y) j‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
  let w := (complexToRealEquiv 2).symm y
  have hnorm_sq : ‖cpLiftVec 2 i w‖ ^ 2 = 1 + ∑ j : Fin 2, ‖w j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ i]
    simp [cpLiftVec_apply_self, cpLiftVec_apply_succAbove]
  change ((((‖cpLiftVec 2 i w‖⁻¹ : ℝ) : ℂ) * cpLiftVec 2 i w a) *
    star (((‖cpLiftVec 2 i w‖⁻¹ : ℝ) : ℂ) * cpLiftVec 2 i w b)) = _
  rw [star_mul, Complex.star_def, Complex.conj_ofReal]
  have hinv : (((‖cpLiftVec 2 i w‖⁻¹ : ℝ) : ℂ) * ((‖cpLiftVec 2 i w‖⁻¹ : ℝ) : ℂ)) =
      (((1 + ∑ j : Fin 2, ‖w j‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, ← sq, hnorm_sq]
  calc (((‖cpLiftVec 2 i w‖⁻¹ : ℝ) : ℂ) * cpLiftVec 2 i w a) *
        ((starRingEnd ℂ) (cpLiftVec 2 i w b) * ((‖cpLiftVec 2 i w‖⁻¹ : ℝ) : ℂ))
      = cpLiftVec 2 i w a * (starRingEnd ℂ) (cpLiftVec 2 i w b) * (((‖cpLiftVec 2 i w‖⁻¹ : ℝ) : ℂ) * ((‖cpLiftVec 2 i w‖⁻¹ : ℝ) : ℂ)) := by ring
    _ = cpLiftVec 2 i w a * star (cpLiftVec 2 i w b) * (((1 + ∑ j : Fin 2, ‖w j‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by rw [hinv]; rfl

private lemma contDiff_cp2Projector_entry (i a b : Fin 3) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y) a b) := by
  have hlift : ∀ k : Fin 3, ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => cpLiftVec 2 i ((complexToRealEquiv 2).symm y) k) := fun k =>
    i.succAboveCases (by simpa [cpLiftVec_apply_self] using contDiff_const)
      (fun j => by
        have h : (fun y : EuclideanSpace ℝ (Fin 4) => cpLiftVec 2 i ((complexToRealEquiv 2).symm y) (i.succAbove j)) =
            (((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).comp (complexToRealEquiv 2).symm.toContinuousLinearEquiv.toContinuousLinearMap) :=
          funext fun y => cpLiftVec_apply_succAbove 2 i ((complexToRealEquiv 2).symm y) j
        rw [h]; exact ContinuousLinearMap.contDiff _) k
  have hdenom : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => (1 : ℝ) + ∑ j : Fin 2, ‖((complexToRealEquiv 2).symm y) j‖ ^ 2) :=
    contDiff_const.add <| ContDiff.sum fun j _ => by
      have hsq : (fun y : EuclideanSpace ℝ (Fin 4) => ‖((complexToRealEquiv 2).symm y) j‖ ^ 2) =
          fun y => (((complexToRealEquiv 2).symm y) j).re ^ 2 + (((complexToRealEquiv 2).symm y) j).im ^ 2 :=
        funext fun y => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hsq]
      exact ((Complex.reCLM.comp (((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).comp
        (complexToRealEquiv 2).symm.toContinuousLinearEquiv.toContinuousLinearMap)).contDiff.pow 2).add
        ((Complex.imCLM.comp (((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).comp
        (complexToRealEquiv 2).symm.toContinuousLinearEquiv.toContinuousLinearMap)).contDiff.pow 2)
  have hpos : ∀ y : EuclideanSpace ℝ (Fin 4), (1 : ℝ) + ∑ j : Fin 2, ‖((complexToRealEquiv 2).symm y) j‖ ^ 2 ≠ 0 :=
    fun y => ne_of_gt <| add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hstar : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => star (cpLiftVec 2 i ((complexToRealEquiv 2).symm y) b)) :=
    Complex.conjCLE.contDiff.comp (hlift b)
  have heq : (fun y : EuclideanSpace ℝ (Fin 4) => cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y) a b) =
      fun y => cpLiftVec 2 i ((complexToRealEquiv 2).symm y) a * star (cpLiftVec 2 i ((complexToRealEquiv 2).symm y) b) *
        Complex.ofRealCLM ((1 + ∑ j : Fin 2, ‖((complexToRealEquiv 2).symm y) j‖ ^ 2 : ℝ)⁻¹) :=
    funext fun y => cp2Projector_chart_formula i y a b
  rw [heq]; exact ((hlift a).mul hstar).mul (Complex.ofRealCLM.contDiff.comp (hdenom.inv hpos))

lemma cp2Embed9_smooth : ContMDiff (𝓡 4) (𝓡 9) ∞ cp2Embed9 := by
  intro p; obtain ⟨i, hi⟩ := cpAffineChart_exists_mem 2 p
  have hc_mem : ComplexProj.cpAffineChart 2 i ∈ maximalAtlas (𝓡 4) ∞ (ComplexProjManifold 2) :=
    IsManifold.subset_maximalAtlas (by change ComplexProj.cpAffineChart 2 i ∈ Set.range (ComplexProj.cpAffineChart 2); exact ⟨i, rfl⟩)
  have hcomp : ContDiff ℝ ∞ (cp2Embed9 ∘ (ComplexProj.cpAffineChart 2 i).symm) := by
    let eL : (Fin 9 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 9) := (EuclideanSpace.equiv (Fin 9) ℝ).symm.toContinuousLinearEquiv
    refine eL.contDiff.comp (contDiff_pi.mpr fun idx => ?_)
    fin_cases idx
    · exact Complex.reCLM.contDiff.comp (contDiff_cp2Projector_entry i 0 0)
    · exact Complex.reCLM.contDiff.comp (contDiff_cp2Projector_entry i 1 1)
    · exact Complex.reCLM.contDiff.comp (contDiff_cp2Projector_entry i 2 2)
    · exact Complex.reCLM.contDiff.comp (contDiff_cp2Projector_entry i 0 1)
    · exact Complex.imCLM.contDiff.comp (contDiff_cp2Projector_entry i 0 1)
    · exact Complex.reCLM.contDiff.comp (contDiff_cp2Projector_entry i 0 2)
    · exact Complex.imCLM.contDiff.comp (contDiff_cp2Projector_entry i 0 2)
    · exact Complex.reCLM.contDiff.comp (contDiff_cp2Projector_entry i 1 2)
    · exact Complex.imCLM.contDiff.comp (contDiff_cp2Projector_entry i 1 2)
  have hAt : ContMDiffAt (𝓡 4) (𝓡 9) ∞ (cp2Embed9 ∘ (ComplexProj.cpAffineChart 2 i).symm) (ComplexProj.cpAffineChart 2 i p) :=
    hcomp.contDiffAt.contMDiffAt
  have hchart : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (ComplexProj.cpAffineChart 2 i) p :=
    (contMDiffOn_of_mem_maximalAtlas hc_mem).contMDiffAt ((ComplexProj.cpAffineChart 2 i).open_source.mem_nhds hi)
  exact (hAt.comp p hchart).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨(ComplexProj.cpAffineChart 2 i).source, (ComplexProj.cpAffineChart 2 i).open_source.mem_nhds hi, fun q hq => by
      change cp2Embed9 q = cp2Embed9 ((ComplexProj.cpAffineChart 2 i).symm (ComplexProj.cpAffineChart 2 i q))
      rw [(ComplexProj.cpAffineChart 2 i).left_inv hq]⟩)

lemma cp2Embed9_imm : ∀ p : ComplexProjManifold 2, Injective (mfderiv (𝓡 4) (𝓡 9) cp2Embed9 p) := by
  intro p
  have hmem : chartAt (EuclideanSpace ℝ (Fin 4)) p ∈ Set.range (ComplexProj.cpAffineChart 2) :=
    chart_mem_atlas (EuclideanSpace ℝ (Fin 4)) p
  obtain ⟨i, hi_eq⟩ := hmem
  have hmf : ∀ v : EuclideanSpace ℝ (Fin 4), mfderiv (𝓡 4) (𝓡 9) cp2Embed9 p v =
      fderiv ℝ (cp2Embed9 ∘ (ComplexProj.cpAffineChart 2 i).symm) (ComplexProj.cpAffineChart 2 i p) v := fun v => by
    have hmd : MDifferentiableAt (𝓡 4) (𝓡 9) cp2Embed9 p := (cp2Embed9_smooth p).mdifferentiableAt (by simp)
    change (if MDifferentiableAt (𝓡 4) (𝓡 9) cp2Embed9 p then
      fderivWithin ℝ (writtenInExtChartAt (𝓡 4) (𝓡 9) p cp2Embed9) (Set.range (𝓡 4)) (extChartAt (𝓡 4) p p) else 0) v = _
    rw [if_pos hmd, writtenInExtChartAt, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp, extChartAt,
      OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, ← hi_eq]
  let y₀ : EuclideanSpace ℝ (Fin 4) := ComplexProj.cpAffineChart 2 i p
  have hc_mem : ComplexProj.cpAffineChart 2 i ∈ maximalAtlas (𝓡 4) ∞ (ComplexProjManifold 2) :=
    IsManifold.subset_maximalAtlas (by change ComplexProj.cpAffineChart 2 i ∈ Set.range (ComplexProj.cpAffineChart 2); exact ⟨i, rfl⟩)
  intro v₁ v₂ hv
  let u₁ : EuclideanSpace ℝ (Fin 4) := v₁
  let u₂ : EuclideanSpace ℝ (Fin 4) := v₂
  let h : EuclideanSpace ℝ (Fin 4) := u₁ - u₂
  have hv' : (mfderiv (𝓡 4) (𝓡 9) cp2Embed9 p u₁ : EuclideanSpace ℝ (Fin 9)) = mfderiv (𝓡 4) (𝓡 9) cp2Embed9 p u₂ := hv
  have hh0 : fderiv ℝ (cp2Embed9 ∘ (ComplexProj.cpAffineChart 2 i).symm) y₀ h = 0 := by
    rw [show h = u₁ - u₂ from rfl, map_sub]
    exact sub_eq_zero.mpr ((hmf u₁).symm.trans (hv'.trans (hmf u₂)))
  suffices h0 : h = 0 by exact sub_eq_zero.mp h0
  have hD_proj : ∀ a b : Fin 3,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) => cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y) a b) y₀ h = 0 := by
    have hcoord : ∀ idx : Fin 9, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) => cp2Embed9 ((ComplexProj.cpAffineChart 2 i).symm y) idx) y₀ h = 0 := fun idx => by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) idx).hasFDerivAt.comp y₀
        (((cp2Embed9_smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc_mem)).contMDiffAt
          ((ComplexProj.cpAffineChart 2 i).open_target.mem_nhds (Set.mem_univ _))).mdifferentiableAt (by simp)).differentiableAt.hasFDerivAt).fderiv
      change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) idx) ∘ (cp2Embed9 ∘ (ComplexProj.cpAffineChart 2 i).symm)) y₀ h = 0
      rw [h1]; change (EuclideanSpace.proj (𝕜 := ℝ) idx) (fderiv ℝ (cp2Embed9 ∘ (ComplexProj.cpAffineChart 2 i).symm) y₀ h) = 0
      rw [hh0, map_zero]
    have hre_im : ∀ (f : EuclideanSpace ℝ (Fin 4) → ℂ), DifferentiableAt ℝ f y₀ →
        fderiv ℝ (fun y => (f y).re) y₀ h = 0 → fderiv ℝ (fun y => (f y).im) y₀ h = 0 → fderiv ℝ f y₀ h = 0 := fun f hf hre him => by
      apply Complex.ext
      · have := (Complex.reCLM.hasFDerivAt.comp y₀ hf.hasFDerivAt).fderiv
        change Complex.reCLM (fderiv ℝ f y₀ h) = 0; rw [← ContinuousLinearMap.comp_apply, ← this]; exact hre
      · have := (Complex.imCLM.hasFDerivAt.comp y₀ hf.hasFDerivAt).fderiv
        change Complex.imCLM (fderiv ℝ f y₀ h) = 0; rw [← ContinuousLinearMap.comp_apply, ← this]; exact him
    have hdiff : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y) a b) y₀ :=
      fun a b => ((contDiff_cp2Projector_entry i a b).differentiable (by simp)) y₀
    have hdiag0 : ∀ a : Fin 3, fderiv ℝ (fun y => (cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y) a a).im) y₀ h = 0 := fun a => by
      have hconst : (fun y => (cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y) a a).im) = Function.const _ (0 : ℝ) := funext fun y => by
        change (_ * star _ : ℂ).im = 0; simp [Complex.mul_im]; ring
      rw [hconst, fderiv_const]; rfl
    have hherm : ∀ a b : Fin 3,
        fderiv ℝ (fun y => cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y) a b) y₀ h = 0 →
        fderiv ℝ (fun y => cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y) b a) y₀ h = 0 := fun a b hab => by
      have heq : (fun y => cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y) b a) =
          Complex.conjCLE ∘ (fun y => cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y) a b) := funext fun y => by
        change _ * star _ = star (_ * star _); simp [mul_comm]
      rw [heq, (Complex.conjCLE.hasFDerivAt.comp y₀ (hdiff a b).hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply, hab, map_zero]
    intro a b; fin_cases a <;> fin_cases b
    · exact hre_im _ (hdiff 0 0) (hcoord 0) (hdiag0 0)
    · exact hre_im _ (hdiff 0 1) (hcoord 3) (hcoord 4)
    · exact hre_im _ (hdiff 0 2) (hcoord 5) (hcoord 6)
    · exact hherm 0 1 (hre_im _ (hdiff 0 1) (hcoord 3) (hcoord 4))
    · exact hre_im _ (hdiff 1 1) (hcoord 1) (hdiag0 1)
    · exact hre_im _ (hdiff 1 2) (hcoord 7) (hcoord 8)
    · exact hherm 0 2 (hre_im _ (hdiff 0 2) (hcoord 5) (hcoord 6))
    · exact hherm 1 2 (hre_im _ (hdiff 1 2) (hcoord 7) (hcoord 8))
    · exact hre_im _ (hdiff 2 2) (hcoord 2) (hdiag0 2)
  have hPii_ne : cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y₀) i i ≠ 0 := by
    rw [cp2Projector_chart_formula, cpLiftVec_apply_self, star_one, mul_one, one_mul]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _))))
  apply (complexToRealEquiv 2).symm.injective; rw [map_zero]; apply PiLp.ext; intro j
  let L_j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).comp (complexToRealEquiv 2).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hprod : (fun y : EuclideanSpace ℝ (Fin 4) => cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y) (i.succAbove j) i) =
      ⇑L_j * (fun y => cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y) i i) := funext fun y => by
    change cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y) (i.succAbove j) i =
      L_j y * cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y) i i
    rw [cp2Projector_chart_formula i y (i.succAbove j) i, cp2Projector_chart_formula i y i i,
      cpLiftVec_apply_succAbove, cpLiftVec_apply_self, star_one, mul_one, one_mul, one_mul]; rfl
  have hderiv := ((L_j.hasFDerivAt).mul (((contDiff_cp2Projector_entry i i i).differentiable (by simp)) y₀).hasFDerivAt).fderiv
  have h0 := hD_proj (i.succAbove j) i
  rw [hprod, hderiv] at h0
  change L_j y₀ * fderiv ℝ (fun y => cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y) i i) y₀ h +
    cpProjector 2 ((ComplexProj.cpAffineChart 2 i).symm y₀) i i * L_j h = 0 at h0
  rw [hD_proj i i, mul_zero, zero_add] at h0
  exact (mul_eq_zero.mp h0).resolve_left hPii_ne

/-! ### 2. Oriented Atlas and `ThetaSingularManifold` for `ℂℙ²` -/

/-- Oriented smooth atlas on `ℂℙ²` matching `complexProjIntOrientation 2` (`cpOrientedAtlas2`). -/
abbrev cp2OrientedAtlas : OrientedAtlas (𝓡 4) (ComplexProjManifold 2) := cpOrientedAtlas2

/-- Padded smooth embedding `ℂℙ² ↪ ℝ^{4 + m}` (`5 ≤ m`). -/
def cp2Embed (m : ℕ) (hm : 5 ≤ m) (p : ComplexProjManifold 2) : EuclideanSpace ℝ (Fin (4 + m)) :=
  padVec (by omega : 9 ≤ 4 + m) (cp2Embed9 p)

lemma cp2Embed_smooth (m : ℕ) (hm : 5 ≤ m) : ContMDiff (𝓡 4) (𝓡 (4 + m)) ∞ (cp2Embed m hm) :=
  (padVec (by omega : 9 ≤ 4 + m)).contDiff.contMDiff.comp cp2Embed9_smooth

lemma cp2Embed_injective (m : ℕ) (hm : 5 ≤ m) : Injective (cp2Embed m hm) := fun p q h =>
  cp2Embed9_injective <| by
    have := congrArg (projVec (by omega : 9 ≤ 4 + m)) h
    rwa [cp2Embed, cp2Embed, projVec_padVec, projVec_padVec] at this

lemma cp2Embed_imm (m : ℕ) (hm : 5 ≤ m) : ∀ p, Injective (mfderiv (𝓡 4) (𝓡 (4 + m)) (cp2Embed m hm) p) := by
  intro p v₁ v₂ hv
  have hle : 9 ≤ 4 + m := by omega
  have hcomp := mfderiv_comp p (f := cp2Embed9) (g := padVec hle)
    (((padVec hle).contDiff (n := (∞ : WithTop ℕ∞))).contMDiff (cp2Embed9 p) |>.mdifferentiableAt (by simp))
    ((cp2Embed9_smooth p).mdifferentiableAt (by simp))
  change mfderiv (𝓡 4) (𝓡 (4 + m)) ((padVec hle) ∘ cp2Embed9) p v₁ =
    mfderiv (𝓡 4) (𝓡 (4 + m)) ((padVec hle) ∘ cp2Embed9) p v₂ at hv
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv] at hv
  let u₁ : EuclideanSpace ℝ (Fin 9) := mfderiv (𝓡 4) (𝓡 9) cp2Embed9 p v₁
  let u₂ : EuclideanSpace ℝ (Fin 9) := mfderiv (𝓡 4) (𝓡 9) cp2Embed9 p v₂
  have h1 : projVec hle (padVec hle u₁) = projVec hle (padVec hle u₂) := congrArg (projVec hle) hv
  rw [projVec_padVec, projVec_padVec] at h1
  exact cp2Embed9_imm p h1

/-- `ℂℙ²` equipped with its canonical complex orientation as an oriented `ThetaSingularManifold`
embedded in `ℝ^{4 + m}` (`5 ≤ m`, `4 + m ≤ N`). -/
def cp2SOThetaManifold (m N : ℕ) (hm : 5 ≤ m) (hN : 4 + m ≤ N) :
    ThetaSingularManifold 4 m N hN (orientedStructure m N) PUnit.{1} where
  M := ComplexProjManifold 2
  e := cp2Embed m hm
  e_smooth := cp2Embed_smooth m hm
  e_inj := cp2Embed_injective m hm
  e_imm := cp2Embed_imm m hm
  f := ContinuousMap.const _ PUnit.unit
  lift := orientedAtlasToNormalSO hN cp2OrientedAtlas (cp2Embed m hm) (cp2Embed_smooth m hm) (cp2Embed_imm m hm)

/-- The `ThetaSingularManifold` orientation on `cp2SOThetaManifold` agrees with `complexProjIntOrientation 2`. -/
theorem thetaManifoldIntOrientation_cp2 (m N : ℕ) (hm : 5 ≤ m) (hN : 4 + m ≤ N) :
    thetaManifoldIntOrientation (cp2SOThetaManifold m N hm hN) = complexProjIntOrientation 2 := by
  have h1 : thetaManifoldIntOrientation (cp2SOThetaManifold m N hm hN) =
      orientedAtlasToIntManifoldOrientation cp2OrientedAtlas :=
    normalSOToIntManifoldOrientation_of_orientedAtlas hN (by omega) cp2OrientedAtlas _ _ _
  rw [h1]
  have hgen : (orientedAtlasToIntManifoldOrientation cp2OrientedAtlas).localGen =
      (complexProjIntOrientation 2).localGen := by
    funext p; obtain ⟨i, hi⟩ := cpAffineChart_exists_mem 2 p
    rw [orientedAtlasToIntManifoldOrientation_localGen_eq_chart cp2OrientedAtlas i hi,
      complexProjIntOrientation_localGen 2 i hi]; rfl
  cases ha : orientedAtlasToIntManifoldOrientation cp2OrientedAtlas
  cases hb : complexProjIntOrientation 2
  rw [ha, hb] at hgen; simp only at hgen; subst hgen; rfl

end SymmetryPhysics.Topology.GeometricBordism
