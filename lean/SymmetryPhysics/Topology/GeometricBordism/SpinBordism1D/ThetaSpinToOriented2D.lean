/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinFrameMat2
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismSlabEmbed
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.ThetaSpinToGeometric1D

/-!
# Normal `Spin` Bordisms to Oriented 2-Dimensional Manifolds with Boundary

Given a collared `Spin` bordism `B : ThetaBordism hN1 s t`, constructs the induced
`OrientedSmoothManifold2` structure on the compact slab `B.Slab` and proves the boundary collar
orientations:

1. `chartDeriv2`, `repFrame2`, `chartDeriv2_spec`, `continuousOn_chartDeriv2_det`: chart
   differential `E2 →L[ℝ] ℝ^{1+k+1}`, representative normal `k`-frame, nonvanishing and continuity
   of `det (frameMat2 (v₁) (v₂) (repFrame2 B w))`.
2. `thetaBordismToOriented2`: positively oriented atlas on `B.Slab` characterized by
   `0 < det [v₁ | F' | v₂]`.
3. `thetaBordismToOriented2_left_orient` and `thetaBordismToOriented2_right_orient`: proves that
   `slabLeftCollar B` is orientation-preserving and `slabRightCollar B` is orientation-reversing.
-/

noncomputable section

open Matrix Set Metric Topology TopologicalSpace Manifold ContDiff Function
open scoped RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Tubular
  SymmetryPhysics.Topology.GeometricBordism.Thom SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
  SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

section Oriented2D

variable {k N m : ℕ} {hN : 1 + k ≤ N} {hN1 : 1 + k + 1 ≤ N}
  {s t : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit}

/-- Chart differential `D(slabE B ∘ (eW.extend J2)⁻¹)(eW.extend J2 w) : E2 →L[ℝ] ℝ^{1+k+1}`. -/
def chartDeriv2 (B : ThetaBordism hN1 s t) (eW : OpenPartialHomeomorph B.Slab H2) (w : B.Slab) :
    E2 →L[ℝ] EuclideanSpace ℝ (Fin (1 + k + 1)) :=
  fderivWithin ℝ (slabE B ∘ (eW.extend J2).symm) (range J2) (eW.extend J2 w)

/-- Representative unpadded normal `k`-frame `repFrame2 B w : Stiefel k (1 + k + 1)`. -/
def repFrame2 (B : ThetaBordism hN1 s t) (w : B.Slab) : Stiefel k (1 + k + 1) :=
  unpadStiefel hN1 (Quotient.exists_rep (B.lift.lift w.1)).choose.frame fun _ hi a =>
    stiefel_tail_zero_of_bordismNormalGaussMap B.E_imm hN1
      (spinLift_stiefelToGr B.lift (Quotient.exists_rep (B.lift.lift w.1)).choose_spec) hi a

lemma frameMat2_det_eq_repFrame2 (B : ThetaBordism hN1 s t) (w : B.Slab)
    (v₁ v₂ : EuclideanSpace ℝ (Fin (1 + k + 1))) {p : SpinPrincipal k N m}
    (hp : Quotient.mk _ p = B.lift.lift w.1) :
    (frameMat2 v₁ v₂ (unpadStiefel hN1 p.frame fun _ hi a =>
      stiefel_tail_zero_of_bordismNormalGaussMap B.E_imm hN1 (spinLift_stiefelToGr B.lift hp) hi a)).det =
      (frameMat2 v₁ v₂ (repFrame2 B w)).det := by
  let p₀ := (Quotient.exists_rep (B.lift.lift w.1)).choose
  let hp₀ := (Quotient.exists_rep (B.lift.lift w.1)).choose_spec
  obtain ⟨g, hg⟩ := Quotient.exact (hp₀.trans hp.symm)
  have hg' : g • p = p₀ := hg
  have hp_eq : g⁻¹ • p₀ = p := by rw [← hg', inv_smul_smul]
  rw [show unpadStiefel hN1 p.frame _ = ((soToOrthogonal k) (spinToSO k g⁻¹)) • repFrame2 B w from
    Subtype.ext (by ext r a; exact (congrArg (fun q : SpinPrincipal k N m => q.frame.1 ⟨r.1, lt_of_lt_of_le r.2 hN1⟩ a) hp_eq).symm),
    frameMat2_det_smul]

lemma chartDeriv2_eq_mfderiv_comp (B : ThetaBordism hN1 s t) {eW : OpenPartialHomeomorph B.Slab H2}
    (heW : eW ∈ IsManifold.maximalAtlas J2 ∞ B.Slab) {w : B.Slab} (hw : w ∈ eW.source) :
    chartDeriv2 B eW w =
      (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) w).comp
        (fderivWithin ℝ (((chartAt H2 w).extend J2) ∘ (eW.extend J2).symm) (range J2) (eW.extend J2 w)) := by
  have hmd := (contMDiff_slabE B w).mdifferentiableAt (by simp)
  have h1d : HasFDerivWithinAt (slabE B ∘ ((chartAt H2 w).extend J2).symm)
      (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) w) (range J2) ((chartAt H2 w).extend J2 w) := by
    have h := hmd.2.hasFDerivWithinAt; rw [preimage_univ, preimage_univ, univ_inter] at h
    have heq : mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) w =
        fderivWithin ℝ (writtenInExtChartAt J2 (𝓡 (1 + k + 1)) w (slabE B)) (range J2) (extChartAt J2 w w) := by
      simp only [mfderiv, hmd, ↓reduceIte]; rfl
    rw [heq]; exact h
  have htr := contDiffOn_extendCoordChange_J2 heW (IsManifold.subset_maximalAtlas (chart_mem_atlas H2 w))
  have hmem : eW.extend J2 w ∈ J2.symm ⁻¹' (eW.symm.trans (chartAt H2 w)).source ∩ range J2 :=
    ⟨⟨by change J2.symm (J2 (eW w)) ∈ eW.target; rw [J2.left_inv]; exact eW.map_source hw,
      by change eW.symm (J2.symm (J2 (eW w))) ∈ (chartAt H2 w).source; rw [J2.left_inv, eW.left_inv hw]; exact mem_chart_source H2 w⟩,
      ⟨eW w, rfl⟩⟩
  have h2d : HasFDerivWithinAt (((chartAt H2 w).extend J2) ∘ (eW.extend J2).symm)
      (fderivWithin ℝ (((chartAt H2 w).extend J2) ∘ (eW.extend J2).symm) (range J2) (eW.extend J2 w))
      (range J2) (eW.extend J2 w) :=
    ((htr.differentiableOn (by simp) _ hmem).mono_of_mem_nhdsWithin
      (inter_comm _ _ ▸ inter_mem_nhdsWithin _
        (((eW.symm.trans (chartAt H2 w)).open_source.preimage J2.continuous_symm).mem_nhds hmem.1))).hasFDerivWithinAt
  have hval : (((chartAt H2 w).extend J2) ∘ (eW.extend J2).symm) (eW.extend J2 w) = (chartAt H2 w).extend J2 w := by
    change J2 (chartAt H2 w (eW.symm (J2.symm (J2 (eW w))))) = J2 (chartAt H2 w w); rw [J2.left_inv, eW.left_inv hw]
  have h1d' : HasFDerivWithinAt (slabE B ∘ ((chartAt H2 w).extend J2).symm)
      (mfderiv J2 (𝓡 (1 + k + 1)) (slabE B) w) (range J2)
      ((((chartAt H2 w).extend J2) ∘ (eW.extend J2).symm) (eW.extend J2 w)) := by rw [hval]; exact h1d
  have hcongr : (slabE B ∘ (eW.extend J2).symm) =ᶠ[𝓝[range J2] (eW.extend J2 w)]
      (slabE B ∘ ((chartAt H2 w).extend J2).symm) ∘ (((chartAt H2 w).extend J2) ∘ (eW.extend J2).symm) := by
    filter_upwards [inter_mem_nhdsWithin _ (((eW.symm.trans (chartAt H2 w)).open_source.preimage J2.continuous_symm).mem_nhds hmem.1)] with q ⟨_, _, hq2⟩
    have hq2' : eW.symm (J2.symm q) ∈ (chartAt H2 w).source := hq2
    change slabE B (eW.symm (J2.symm q)) = slabE B ((chartAt H2 w).symm (J2.symm (J2 (chartAt H2 w (eW.symm (J2.symm q))))))
    rw [J2.left_inv, (chartAt H2 w).left_inv hq2']
  exact ((h1d'.comp (eW.extend J2 w) h2d (fun _ _ => mem_range_self _)).congr_of_eventuallyEq hcongr (by
    change slabE B (eW.symm (J2.symm (J2 (eW w)))) = slabE B ((chartAt H2 w).symm (J2.symm (J2 (chartAt H2 w (eW.symm (J2.symm (J2 (eW w))))))))
    rw [J2.left_inv, eW.left_inv hw, J2.left_inv, (chartAt H2 w).left_inv (mem_chart_source H2 w)])).fderivWithin
      (J2.uniqueDiffOn _ ⟨eW w, rfl⟩)

lemma chartDeriv2_spec (B : ThetaBordism hN1 s t) {eW : OpenPartialHomeomorph B.Slab H2}
    (heW : eW ∈ IsManifold.maximalAtlas J2 ∞ B.Slab) {w : B.Slab} (hw : w ∈ eW.source) :
    Function.Injective (chartDeriv2 B eW w) ∧
    LinearMap.range (chartDeriv2 B eW w).toLinearMap = tangentSubspace 2 B.E w.1 ∧
    (frameMat2 (chartDeriv2 B eW w (EuclideanSpace.single 0 1, 0))
      (chartDeriv2 B eW w (0, EuclideanSpace.single 0 1)) (repFrame2 B w)).det ≠ 0 := by
  have hch := chartDeriv2_eq_mfderiv_comp B heW hw
  have hcomp := chart_extend_fderiv_bijective heW (IsManifold.subset_maximalAtlas (chart_mem_atlas H2 w)) hw (mem_chart_source H2 w)
  have htr_inj : Function.Injective (fderivWithin ℝ (((chartAt H2 w).extend J2) ∘ (eW.extend J2).symm) (range J2) (eW.extend J2 w)) := fun a b hab => by
    have h1 := congrArg (fun v => fderivWithin ℝ (eW.extend J2 ∘ ((chartAt H2 w).extend J2).symm) (range J2) ((chartAt H2 w).extend J2 w) v) hab
    change ((fderivWithin ℝ (eW.extend J2 ∘ ((chartAt H2 w).extend J2).symm) (range J2) ((chartAt H2 w).extend J2 w)).comp _) a =
      ((fderivWithin ℝ (eW.extend J2 ∘ ((chartAt H2 w).extend J2).symm) (range J2) ((chartAt H2 w).extend J2 w)).comp _) b at h1
    rw [hcomp] at h1; exact h1
  have htr_surj : Function.Surjective (fderivWithin ℝ (((chartAt H2 w).extend J2) ∘ (eW.extend J2).symm) (range J2) (eW.extend J2 w)) :=
    LinearMap.surjective_of_injective htr_inj
  have hinj : Function.Injective (chartDeriv2 B eW w) := by rw [hch]; exact (mfderiv_slabE_injective B w).comp htr_inj
  have hrng : LinearMap.range (chartDeriv2 B eW w).toLinearMap = tangentSubspace 2 B.E w.1 := by
    rw [hch, ← range_mfderiv_slabE B w]; ext y; constructor
    · rintro ⟨v, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨u, rfl⟩; obtain ⟨v, rfl⟩ := htr_surj u; exact ⟨v, rfl⟩
  refine ⟨hinj, hrng, fun hdet0 => ?_⟩
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let w₁ := chartDeriv2 B eW w (e0, 0); let w₂ := chartDeriv2 B eW w (0, e0)
  have hw₁_ne : w₁ ≠ 0 := fun h => by
    have := hinj (h.trans (map_zero _).symm); have h0 := congrArg (fun p : E2 => p.1 0) this; simp [e0] at h0
  let b₁ := ‖w₁‖⁻¹ • w₁
  have hb₁_norm : ‖b₁‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₁_ne)]
  let w₂' := w₂ - ⟪b₁, w₂⟫ • b₁
  have hw₂'_ne : w₂' ≠ 0 := fun h => by
    have hlin : chartDeriv2 B eW w ((-(⟪b₁, w₂⟫ * ‖w₁‖⁻¹)) • (e0, 0) + (0, e0)) = 0 := by
      rw [map_add, map_smul]; change (-(⟪b₁, w₂⟫ * ‖w₁‖⁻¹)) • w₁ + w₂ = 0
      have : w₂ - ⟪b₁, w₂⟫ • (‖w₁‖⁻¹ • w₁) = 0 := h; rw [smul_smul] at this; rw [neg_smul]; abel_nf at this ⊢; exact this
    have := hinj (hlin.trans (map_zero _).symm); have h0 := congrArg (fun p : E2 => p.2 0) this; simp [e0] at h0
  let b₂ := ‖w₂'‖⁻¹ • w₂'
  have hb₂_norm : ‖b₂‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₂'_ne)]
  have hb12 : ⟪b₁, b₂⟫ = 0 := by
    dsimp only [b₂, w₂']; rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hb₁_norm]; ring
  have hb_mem : b₁ ∈ tangentSubspace 2 B.E w.1 ∧ b₂ ∈ tangentSubspace 2 B.E w.1 := by
    have h1 : w₁ ∈ tangentSubspace 2 B.E w.1 := hrng ▸ ⟨(e0, 0), rfl⟩
    have h2 : w₂ ∈ tangentSubspace 2 B.E w.1 := hrng ▸ ⟨(0, e0), rfl⟩
    exact ⟨Submodule.smul_mem _ _ h1, Submodule.smul_mem _ _ (Submodule.sub_mem _ h2 (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h1)))⟩
  have horth : frameMat2 b₁ b₂ (repFrame2 B w) ∈ Matrix.orthogonalGroup (Fin (1 + k + 1)) ℝ :=
    frameMat2_orth hb₁_norm hb₂_norm hb12
      (fun a => by
        dsimp only [repFrame2]; rw [stiefelCol_unpadStiefel]
        exact stiefel_orth_tangent_of_bordismNormalGaussMap B.E_imm hN1
          (spinLift_stiefelToGr B.lift (Quotient.exists_rep (B.lift.lift w.1)).choose_spec) hb_mem.1 a)
      (fun a => by
        dsimp only [repFrame2]; rw [stiefelCol_unpadStiefel]
        exact stiefel_orth_tangent_of_bordismNormalGaussMap B.E_imm hN1
          (spinLift_stiefelToGr B.lift (Quotient.exists_rep (B.lift.lift w.1)).choose_spec) hb_mem.2 a)
  have hsq : ((frameMat2 b₁ b₂ (repFrame2 B w)).det) ^ 2 = 1 := by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin (1 + k + 1)) ℝ).mp horth)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; linarith [sq (frameMat2 b₁ b₂ (repFrame2 B w)).det]
  have hdet_b : (frameMat2 b₁ b₂ (repFrame2 B w)).det = (‖w₁‖⁻¹ * ‖w₂'‖⁻¹) * (frameMat2 w₁ w₂ (repFrame2 B w)).det := by
    have hb1_eq : b₁ = ‖w₁‖⁻¹ • w₁ + (0 : ℝ) • w₂ := by simp [b₁]
    have hb2_eq : b₂ = (-(‖w₂'‖⁻¹ * ⟪b₁, w₂⟫ * ‖w₁‖⁻¹)) • w₁ + ‖w₂'‖⁻¹ • w₂ := by
      dsimp only [b₂, w₂', b₁]; rw [smul_sub, smul_smul, smul_smul]; abel_nf; module
    rw [hb1_eq, hb2_eq, frameMat2_det_linearComb]; ring
  rw [hdet_b, hdet0, mul_zero] at hsq; norm_num at hsq

lemma continuousOn_chartDeriv2 (B : ThetaBordism hN1 s t)
    {eW : OpenPartialHomeomorph B.Slab H2} (heW : eW ∈ IsManifold.maximalAtlas J2 ∞ B.Slab) :
    ContinuousOn (chartDeriv2 B eW) eW.source := by
  intro w₀ hw₀
  have hcd : ContDiffOn ℝ ∞ (slabE B ∘ (eW.extend J2).symm) (eW.extend J2 '' eW.source) :=
    (contMDiffOn_iff_of_mem_maximalAtlas' (f := slabE B) heW
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (slabE B w₀))) Subset.rfl (fun _ _ => mem_univ _)).mp
      (contMDiff_slabE B).contMDiffOn
  have hS_eq : eW.extend J2 '' eW.source = range J2 ∩ J2.symm ⁻¹' eW.target := by
    have h := extend_image_inter_J2 eW Set.univ; simpa [Set.inter_univ, Set.preimage_univ] using h
  have hfd_cd : ContinuousOn (fun q => fderivWithin ℝ (slabE B ∘ (eW.extend J2).symm) (range J2) q) (eW.extend J2 '' eW.source) :=
    ((hcd.fderivWithin (hS_eq ▸ J2.uniqueDiffOn.inter (eW.open_target.preimage J2.continuous_symm)) (m := 0) (by simp)).continuousOn).congr fun q hq => by
      have hq' : q ∈ range J2 ∩ J2.symm ⁻¹' eW.target := hS_eq ▸ hq
      rw [hS_eq]; exact (fderivWithin_inter ((eW.open_target.preimage J2.continuous_symm).mem_nhds hq'.2)).symm
  exact (hfd_cd.comp (J2.continuous.comp_continuousOn eW.continuousOn_toFun) (fun _ hw => ⟨_, hw, rfl⟩)) w₀ hw₀

private lemma continuousOn_chartDeriv2_det (B : ThetaBordism hN1 s t)
    {eW : OpenPartialHomeomorph B.Slab H2} (heW : eW ∈ IsManifold.maximalAtlas J2 ∞ B.Slab) :
    ContinuousOn (fun w : B.Slab =>
      (frameMat2 (chartDeriv2 B eW w (EuclideanSpace.single 0 1, 0))
        (chartDeriv2 B eW w (0, EuclideanSpace.single 0 1)) (repFrame2 B w)).det) eW.source := by
  intro w₀ hw₀
  have hfd_cont := continuousOn_chartDeriv2 B heW
  obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep (B.lift.lift w₀.1)
  obtain ⟨U_B, σ_B, hU_Bo, hb₀, hσ_Bc, _, hσ_Bs⟩ := exists_local_section_spinPrincipal k N m p₀; rw [hp₀] at hb₀
  let W : Set B.Slab := eW.source ∩ (fun w : B.Slab => B.lift.lift w.1) ⁻¹' U_B
  have hWo : IsOpen W := eW.open_source.inter (hU_Bo.preimage (B.lift.lift.continuous.comp continuous_subtype_val))
  have hw₀W : w₀ ∈ W := ⟨hw₀, hb₀⟩
  let matFun : B.Slab → Matrix (Fin (1 + k + 1)) (Fin (1 + k + 1)) ℝ := fun w r j =>
    if j = 0 then chartDeriv2 B eW w (EuclideanSpace.single 0 1, 0) r
    else if j = Fin.last (1 + k) then chartDeriv2 B eW w (0, EuclideanSpace.single 0 1) r
    else if hj : 1 ≤ j.1 ∧ j.1 < 1 + k then (σ_B (B.lift.lift w.1)).frame.1 ⟨r.1, lt_of_lt_of_le r.2 hN1⟩ ⟨j.1 - 1, by omega⟩
    else 0
  have hmat_cont : ContinuousOn (fun w => (matFun w).det) W :=
    continuous_id.matrix_det.comp_continuousOn <| continuousOn_pi.mpr fun r => continuousOn_pi.mpr fun j =>
      fin_cases_2 (P := fun j => ContinuousOn (fun w => matFun w r j) W)
        (((EuclideanSpace.proj r).continuous.comp_continuousOn
            ((hfd_cont.mono inter_subset_left).clm_apply (continuousOn_const (c := (EuclideanSpace.single 0 1, (0 : EuclideanSpace ℝ (Fin 1))))))).congr
          fun w _ => by dsimp only [matFun]; rw [if_pos rfl]; rfl)
        (((EuclideanSpace.proj r).continuous.comp_continuousOn
            ((hfd_cont.mono inter_subset_left).clm_apply (continuousOn_const (c := ((0 : EuclideanSpace ℝ (Fin 1)), EuclideanSpace.single 0 1))))).congr
          fun w _ => by dsimp only [matFun]; rw [if_neg (zero_ne_last_1k1 k).symm, if_pos rfl]; rfl)
        (fun a => by
          have h0 : fin2NormEmb k a ≠ 0 := fun h => zero_notMem_range_fin2NormEmb k ⟨a, h⟩
          have hL : fin2NormEmb k a ≠ Fin.last (1 + k) := fun h => last_notMem_range_fin2NormEmb k ⟨a, h⟩
          have hj : 1 ≤ (fin2NormEmb k a).1 ∧ (fin2NormEmb k a).1 < 1 + k := by change 1 ≤ 1 + a.1 ∧ 1 + a.1 < 1 + k; omega
          have hfr : Continuous (fun p : SpinPrincipal k N m => p.frame.1 ⟨r.1, lt_of_lt_of_le r.2 hN1⟩ a) :=
            (continuous_apply _).comp ((continuous_apply _).comp
              ((continuous_subtype_val (p := fun M : Matrix (Fin N) (Fin k) ℝ => Mᵀ * M = 1)).comp
                ((continuous_fst (X := Stiefel k N) (Y := RealSpinorSphere k (m + 1))).comp principalTotalHomeoProd.continuous)))
          exact (hfr.comp_continuousOn (hσ_Bc.comp (B.lift.lift.continuous.comp continuous_subtype_val).continuousOn fun _ hw => hw.2)).congr
            fun w _ => by
              dsimp only [matFun]; rw [if_neg h0, if_neg hL, dif_pos hj]
              exact congrArg ((σ_B (B.lift.lift w.1)).frame.1 ⟨r.1, lt_of_lt_of_le r.2 hN1⟩) (Fin.ext (by change 1 + a.1 - 1 = a.1; omega))) j
  exact ((hmat_cont.continuousAt (hWo.mem_nhds hw₀W)).congr (Filter.Eventually.mono (hWo.mem_nhds hw₀W) fun w hw => by
    change (frameMat2 _ _ (unpadStiefel hN1 (σ_B (B.lift.lift w.1)).frame fun _ hi a =>
      stiefel_tail_zero_of_bordismNormalGaussMap B.E_imm hN1 (spinLift_stiefelToGr B.lift (hσ_Bs _ hw.2)) hi a)).det = _
    exact frameMat2_det_eq_repFrame2 B w _ _ (hσ_Bs _ hw.2))).continuousWithinAt

/-- Orientation-reversing self-diffeomorphism `(x, t) ↦ (-x, t)` of the half-space model `H2`. -/
private def flipH2 : OpenPartialHomeomorph H2 H2 :=
  (Homeomorph.neg (EuclideanSpace ℝ (Fin 1))).toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))

private lemma contMDiff_flipH2 : ContMDiff J2 J2 ∞ flipH2 := by
  rw [contMDiff_iff]
  refine ⟨continuous_neg.prodMap continuous_id, fun _ _ => ?_⟩
  exact ((contDiff_neg.comp contDiff_fst).prodMk contDiff_snd).contDiffOn.congr fun q hq => by
    have hr : (𝓡∂ 1) ((𝓡∂ 1).symm q.2) = q.2 := congrArg Prod.snd (J2.right_inv (J2.range_eq_target ▸ hq.1.1))
    exact Prod.ext rfl hr

private lemma contMDiff_flipH2_symm : ContMDiff J2 J2 ∞ flipH2.symm := contMDiff_flipH2

private lemma chartDeriv2_restrOpen_trans_flipH2 (B : ThetaBordism hN1 s t)
    {c : OpenPartialHomeomorph B.Slab H2} (hc_max : c ∈ IsManifold.maximalAtlas J2 ∞ B.Slab)
    {U : Set B.Slab} (hUo : IsOpen U) {y : B.Slab} (hy : y ∈ ((c.restrOpen U hUo).trans flipH2).source) :
    chartDeriv2 B ((c.restrOpen U hUo).trans flipH2) y =
      (chartDeriv2 B c y).comp
        ((-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))).prodMap
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) := by
  let Lflip : E2 →L[ℝ] E2 :=
    (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))).prodMap
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
  let cU := c.restrOpen U hUo
  have hflip_fd : HasFDerivWithinAt (fun q : E2 => (-q.1, q.2)) Lflip (range J2) ((cU.trans flipH2).extend J2 y) :=
    Lflip.hasFDerivAt.hasFDerivWithinAt
  have hcd : ContDiffOn ℝ ∞ (slabE B ∘ (c.extend J2).symm) (c.extend J2 '' c.source) :=
    (contMDiffOn_iff_of_mem_maximalAtlas' (f := slabE B) hc_max
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (slabE B y))) Subset.rfl (fun _ _ => mem_univ _)).mp
      (contMDiff_slabE B).contMDiffOn
  have hS_eq : c.extend J2 '' c.source = range J2 ∩ J2.symm ⁻¹' c.target := by simpa using extend_image_inter_J2 c Set.univ
  have hc_at : HasFDerivWithinAt (slabE B ∘ (c.extend J2).symm) (chartDeriv2 B c y) (range J2) (c.extend J2 y) :=
    ((hcd.differentiableOn (by simp) _ ⟨y, hy.1.1, rfl⟩).mono_of_mem_nhdsWithin
      (hS_eq.symm ▸ inter_mem_nhdsWithin _ ((c.open_target.preimage J2.continuous_symm).mem_nhds (by
        change J2.symm (J2 (c y)) ∈ c.target; rw [J2.left_inv]; exact c.map_source hy.1.1)))).hasFDerivWithinAt
  have hval : (fun q : E2 => (-q.1, q.2)) ((cU.trans flipH2).extend J2 y) = c.extend J2 y := Prod.ext (neg_neg _) rfl
  have hc_at' : HasFDerivWithinAt (slabE B ∘ (c.extend J2).symm) (chartDeriv2 B c y) (range J2)
      ((fun q : E2 => (-q.1, q.2)) ((cU.trans flipH2).extend J2 y)) := by rw [hval]; exact hc_at
  have hpt : ∀ q : E2, (slabE B ∘ ((cU.trans flipH2).extend J2).symm) q =
      (slabE B ∘ (c.extend J2).symm) (-q.1, q.2) := fun _ => rfl
  exact ((hc_at'.comp ((cU.trans flipH2).extend J2 y) hflip_fd
    (fun q ⟨⟨a, r⟩, hq⟩ => by rw [← hq]; exact ⟨(-a, r), rfl⟩)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hpt) (hpt _)).fderivWithin
    (J2.uniqueDiffOn _ ⟨(cU.trans flipH2) y, rfl⟩)

/-- Oriented smooth 2-manifold with boundary induced on `B.Slab` by a normal `Spin` bordism `B`. -/
abbrev thetaBordismToOriented2 (B : ThetaBordism hN1 s t) : OrientedSmoothManifold2.{0} where
  W := B.Slab
  orientAtlas := {eW ∈ IsManifold.maximalAtlas J2 ∞ B.Slab |
    ∀ w ∈ eW.source, 0 < (frameMat2 (chartDeriv2 B eW w (EuclideanSpace.single 0 1, 0))
      (chartDeriv2 B eW w (0, EuclideanSpace.single 0 1)) (repFrame2 B w)).det}
  orientAtlas_subset _ h := h.1
  orientAtlas_cover w := by
    let c := chartAt H2 w
    have hc_max : c ∈ IsManifold.maximalAtlas J2 ∞ B.Slab := IsManifold.subset_maximalAtlas (chart_mem_atlas H2 w)
    have hf_cont := continuousOn_chartDeriv2_det B hc_max
    have hne := (chartDeriv2_spec B hc_max (mem_chart_source H2 w)).2.2
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · let U := c.source ∩ {y | (frameMat2 (chartDeriv2 B c y (EuclideanSpace.single 0 1, 0))
          (chartDeriv2 B c y (0, EuclideanSpace.single 0 1)) (repFrame2 B y)).det < 0}
      have hUo : IsOpen U := hf_cont.isOpen_inter_preimage c.open_source isOpen_Iio
      let cU := c.restrOpen U hUo
      have hcU_max : cU ∈ IsManifold.maximalAtlas J2 ∞ B.Slab :=
        OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ((contMDiffOn_of_mem_maximalAtlas hc_max).mono fun _ hy => hy.1)
          ((contMDiffOn_symm_of_mem_maximalAtlas hc_max).mono fun _ hy => hy.1)
      refine ⟨cU.trans flipH2, ⟨OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn (cU.trans flipH2)
          (contMDiff_flipH2.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hcU_max).mono fun _ hy => hy.1))
          (((contMDiffOn_symm_of_mem_maximalAtlas hcU_max).mono Subset.rfl).comp contMDiff_flipH2_symm.contMDiffOn fun _ hy => hy.2),
          fun y hy => ?_⟩,
          ⟨⟨mem_chart_source H2 w, ⟨mem_chart_source H2 w, hneg⟩⟩, ⟨mem_univ _, mem_univ _⟩⟩⟩
      rw [chartDeriv2_restrOpen_trans_flipH2 B hc_max hUo hy,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, frameMat2_det_comp,
        show det2 ((-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))).prodMap
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) = -1 by simp [det2]]
      have hlt : (frameMat2 (chartDeriv2 B c y (EuclideanSpace.single 0 1, 0))
          (chartDeriv2 B c y (0, EuclideanSpace.single 0 1)) (repFrame2 B y)).det < 0 := hy.1.2.2
      linarith
    · let U := c.source ∩ {y | 0 < (frameMat2 (chartDeriv2 B c y (EuclideanSpace.single 0 1, 0))
          (chartDeriv2 B c y (0, EuclideanSpace.single 0 1)) (repFrame2 B y)).det}
      have hUo : IsOpen U := hf_cont.isOpen_inter_preimage c.open_source isOpen_Ioi
      exact ⟨c.restrOpen U hUo, ⟨OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
        ((contMDiffOn_of_mem_maximalAtlas hc_max).mono fun _ hy => hy.1)
        ((contMDiffOn_symm_of_mem_maximalAtlas hc_max).mono fun _ hy => hy.1),
        fun _ hy => hy.2.2⟩, ⟨mem_chart_source H2 w, ⟨mem_chart_source H2 w, hpos⟩⟩⟩
  orientAtlas_pos e₁ he₁ e₂ he₂ x hx := by
    let w := e₁.symm (J2.symm x); have hw₁ : w ∈ e₁.source := e₁.map_target hx.1.1; have hw₂ : w ∈ e₂.source := hx.1.2
    have htr : ContDiffOn ℝ ∞ (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) (J2.symm ⁻¹' (e₁.symm.trans e₂).source ∩ range J2) :=
      contDiffOn_extendCoordChange_J2 he₁.1 he₂.1
    have htr_at : HasFDerivWithinAt (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm)
        (fderivWithin ℝ (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) (range J2) x) (range J2) x :=
      ((htr.differentiableOn (by simp) x ⟨hx.1, hx.2⟩).mono_of_mem_nhdsWithin
        (inter_comm _ _ ▸ inter_mem_nhdsWithin _ (((e₁.symm.trans e₂).open_source.preimage J2.continuous_symm).mem_nhds hx.1))).hasFDerivWithinAt
    have hcd₂ : ContDiffOn ℝ ∞ (slabE B ∘ (e₂.extend J2).symm) (e₂.extend J2 '' e₂.source) :=
      (contMDiffOn_iff_of_mem_maximalAtlas' (f := slabE B) he₂.1
        (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (slabE B w))) Subset.rfl (fun _ _ => mem_univ _)).mp
        (contMDiff_slabE B).contMDiffOn
    have hS₂ : e₂.extend J2 '' e₂.source = range J2 ∩ J2.symm ⁻¹' e₂.target := by simpa using extend_image_inter_J2 e₂ Set.univ
    have he₂_at : HasFDerivWithinAt (slabE B ∘ (e₂.extend J2).symm) (chartDeriv2 B e₂ w) (range J2) (e₂.extend J2 w) :=
      ((hcd₂.differentiableOn (by simp) _ ⟨w, hw₂, rfl⟩).mono_of_mem_nhdsWithin
        (hS₂.symm ▸ inter_mem_nhdsWithin _ ((e₂.open_target.preimage J2.continuous_symm).mem_nhds (by
          change J2.symm (J2 (e₂ w)) ∈ e₂.target; rw [J2.left_inv]; exact e₂.map_source hw₂)))).hasFDerivWithinAt
    have hx_eq : e₁.extend J2 w = x := by change J2 (e₁ (e₁.symm (J2.symm x))) = x; rw [e₁.right_inv hx.1.1, J2.right_inv (J2.range_eq_target ▸ hx.2)]
    have hcongr : (slabE B ∘ (e₁.extend J2).symm) =ᶠ[𝓝[range J2] x]
        (slabE B ∘ (e₂.extend J2).symm) ∘ (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) := by
      filter_upwards [inter_mem_nhdsWithin _ (((e₁.symm.trans e₂).open_source.preimage J2.continuous_symm).mem_nhds hx.1)] with q ⟨_, _, hq2⟩
      have hq2' : e₁.symm (J2.symm q) ∈ e₂.source := hq2
      change slabE B (e₁.symm (J2.symm q)) = slabE B (e₂.symm (J2.symm (J2 (e₂ (e₁.symm (J2.symm q))))))
      rw [J2.left_inv, e₂.left_inv hq2']
    have he₂_at' : HasFDerivWithinAt (slabE B ∘ (e₂.extend J2).symm) (chartDeriv2 B e₂ w) (range J2)
        ((J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) x) := he₂_at
    have hch : chartDeriv2 B e₁ w = (chartDeriv2 B e₂ w).comp (fderivWithin ℝ (J2 ∘ (e₁.symm.trans e₂) ∘ J2.symm) (range J2) x) := by
      unfold chartDeriv2; rw [hx_eq]
      exact ((he₂_at'.comp x htr_at (fun _ _ => mem_range_self _)).congr_of_eventuallyEq hcongr (by
        change slabE B (e₁.symm (J2.symm x)) = slabE B (e₂.symm (J2.symm (J2 (e₂ w))))
        rw [J2.left_inv, e₂.left_inv hw₂])).fderivWithin (J2.uniqueDiffOn x hx.2)
    have hpos1 := he₁.2 w hw₁; rw [hch, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, frameMat2_det_comp] at hpos1
    exact pos_of_mul_pos_left hpos1 (he₂.2 w hw₂).le

private lemma thetaBordismToOriented2_collar_orient (B : ThetaBordism hN1 s t)
    {M_bdy : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit}
    (cB : BoundaryCollar (𝓡 1) ∞ M_bdy.M B.Slab) (sgn α : ℝ)
    (hα_sgn : 0 < sgn * α) (β : ℝ)
    (hE : ∀ (x : M_bdy.M) (r : EuclideanHalfSpace 1) (hr : r.1 0 < 1),
      slabE B (cB.val ⟨(x, r), hr⟩) = snocVec (1 + k) (M_bdy.e x, β + α * r.1 0))
    (hlift : ∀ (x : M_bdy.M) (r : EuclideanHalfSpace 1) (hr : r.1 0 < 1),
      B.lift.lift (cB.val ⟨(x, r), hr⟩).1 = M_bdy.lift.lift x) :
    OrientedSmoothManifold2.IsOrientCollarSign sgn (thetaToOriented1 M_bdy) (thetaBordismToOriented2 B) cB := by
  intro eM heM eW heW q hq hmem hw_src
  let eProd : OpenPartialHomeomorph (M_bdy.M × EuclideanHalfSpace 1) H2 :=
    eM.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
  let p₀ := eProd.symm (J2.symm q); let w := cB.val ⟨p₀, hmem⟩; let x₀ := p₀.1
  have hx₀_src : x₀ ∈ eM.source := eM.map_target hq.1.1.1
  have heProd : eProd ∈ IsManifold.maximalAtlas J2 ∞ (M_bdy.M × EuclideanHalfSpace 1) := by
    have hid1 : @ContMDiff ℝ _ E2 _ _ H2 _ J2 (EuclideanSpace ℝ (Fin 1) × EuclideanHalfSpace 1) _
        (prodChartedSpace _ _ _ _) E2 _ _ H2 _ J2 H2 _ (chartedSpaceSelf H2) ∞ id := by
      rw [contMDiff_iff]; exact ⟨continuous_id, fun _ _ => contDiffOn_id.congr fun v hv =>
        Prod.ext rfl (congrArg Prod.snd (J2.right_inv (J2.range_eq_target ▸ hv.1.1)))⟩
    have hid2 : @ContMDiff ℝ _ E2 _ _ H2 _ J2 H2 _ (chartedSpaceSelf H2) E2 _ _ H2 _ J2
        (EuclideanSpace ℝ (Fin 1) × EuclideanHalfSpace 1) _ (prodChartedSpace _ _ _ _) ∞ id := by
      rw [contMDiff_iff]; exact ⟨continuous_id, fun _ _ => contDiffOn_id.congr fun v hv =>
        Prod.ext rfl (congrArg Prod.snd (J2.right_inv (J2.range_eq_target ▸ hv.1.1)))⟩
    exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn eProd
      (hid1.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas heM.1).prodMap
        ((contMDiff_id (I := 𝓡∂ 1) (M := EuclideanHalfSpace 1)).contMDiffOn (s := Set.univ))))
      (((contMDiffOn_symm_of_mem_maximalAtlas heM.1).prodMap
        ((contMDiff_id (I := 𝓡∂ 1) (M := EuclideanHalfSpace 1)).contMDiffOn (s := Set.univ))).comp
        (hid2.contMDiffOn (s := eProd.target)) fun _ hx => hx)
  have hF_md : ContMDiffOn J2 J2 ∞ (cB.extendVal w) (collarDomain M_bdy.M) := cB.contMDiffOn_extendVal w
  let A : Set (M_bdy.M × EuclideanHalfSpace 1) := collarDomain M_bdy.M ∩ cB.extendVal w ⁻¹' eW.source
  have hF_cd : ContDiffOn ℝ ∞ (OrientedSmoothManifold2.collarChartMap cB eM eW w) (eProd.extend J2 '' (eProd.source ∩ A)) :=
    (contMDiffOn_iff_of_mem_maximalAtlas' (f := cB.extendVal w) heProd heW.1 inter_subset_left fun _ h => h.2.2).mp
      (hF_md.mono fun _ h => h.2.1)
  have hS_A : eProd.extend J2 '' (eProd.source ∩ A) = range J2 ∩ J2.symm ⁻¹' (eProd.target ∩ eProd.symm ⁻¹' A) :=
    extend_image_inter_J2 eProd A
  have hA_open : IsOpen (J2.symm ⁻¹' (eProd.target ∩ eProd.symm ⁻¹' A)) :=
    (eProd.continuousOn_invFun.isOpen_inter_preimage eProd.open_target
      (hF_md.continuousOn.isOpen_inter_preimage (isOpen_collarDomain M_bdy.M) eW.open_source)).preimage J2.continuous_symm
  have hq_A : q ∈ J2.symm ⁻¹' (eProd.target ∩ eProd.symm ⁻¹' A) :=
    ⟨hq.1.1, hmem, by change cB.extendVal w p₀ ∈ eW.source; rw [cB.extendVal_of_lt w hmem]; exact hw_src⟩
  have hM_at : HasFDerivWithinAt (OrientedSmoothManifold2.collarChartMap cB eM eW w)
      (fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap cB eM eW w) (range J2) q) (range J2) q :=
    ((hF_cd.differentiableOn (by simp) q (hS_A.symm ▸ ⟨hq.2, hq_A⟩)).mono_of_mem_nhdsWithin
      (hS_A.symm ▸ inter_mem_nhdsWithin _ (hA_open.mem_nhds hq_A))).hasFDerivWithinAt
  have hcdW : ContDiffOn ℝ ∞ (slabE B ∘ (eW.extend J2).symm) (eW.extend J2 '' eW.source) :=
    (contMDiffOn_iff_of_mem_maximalAtlas' (f := slabE B) heW.1
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (slabE B w))) Subset.rfl (fun _ _ => mem_univ _)).mp
      (contMDiff_slabE B).contMDiffOn
  have hSW : eW.extend J2 '' eW.source = range J2 ∩ J2.symm ⁻¹' eW.target := by simpa using extend_image_inter_J2 eW Set.univ
  have heW_at : HasFDerivWithinAt (slabE B ∘ (eW.extend J2).symm) (chartDeriv2 B eW w) (range J2) (eW.extend J2 w) :=
    ((hcdW.differentiableOn (by simp) _ ⟨w, hw_src, rfl⟩).mono_of_mem_nhdsWithin
      (hSW.symm ▸ inter_mem_nhdsWithin _ ((eW.open_target.preimage J2.continuous_symm).mem_nhds (by
        change J2.symm (J2 (eW w)) ∈ eW.target; rw [J2.left_inv]; exact eW.map_source hw_src)))).hasFDerivWithinAt
  have hval_cm : OrientedSmoothManifold2.collarChartMap cB eM eW w q = eW.extend J2 w := by
    change J2 (eW (cB.extendVal w p₀)) = J2 (eW w); rw [cB.extendVal_of_lt w hmem]
  have heW_at' : HasFDerivWithinAt (slabE B ∘ (eW.extend J2).symm) (chartDeriv2 B eW w) (range J2)
      (OrientedSmoothManifold2.collarChartMap cB eM eW w q) := by rw [hval_cm]; exact heW_at
  have hcomp_at := heW_at'.comp q hM_at (fun _ _ => mem_range_self _)
  have heM_diff : HasFDerivAt (M_bdy.e ∘ eM.symm) (fderiv ℝ (M_bdy.e ∘ eM.symm) q.1) q.1 :=
    (((contMDiffOn_iff_contDiffOn.mp (M_bdy.e_smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas heM.1))).contDiffAt (eM.open_target.mem_nhds hq.1.1.1)).differentiableAt (by simp)).hasFDerivAt
  let L_dir : E2 →L[ℝ] EuclideanSpace ℝ (Fin (1 + k + 1)) :=
    (snocVec (1 + k)).toContinuousLinearMap.comp
      (((fderiv ℝ (M_bdy.e ∘ eM.symm) q.1).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (α • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _))))
  have hdir_at : HasFDerivWithinAt (fun v : E2 => snocVec (1 + k) (M_bdy.e (eM.symm v.1), β + α * v.2 0)) L_dir (range J2) q := by
    have h := ((snocVec (1 + k)).toContinuousLinearMap.hasFDerivAt.comp q
      ((heM_diff.comp q hasFDerivAt_fst).prodMk
        ((hasFDerivAt_const β q).add ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp q hasFDerivAt_snd)).const_mul α)))).hasFDerivWithinAt (s := range J2)
    simpa [L_dir, Function.comp_def] using h
  have hcongr_dir : (fun v : E2 => snocVec (1 + k) (M_bdy.e (eM.symm v.1), β + α * v.2 0)) =ᶠ[𝓝[range J2] q]
      ((slabE B ∘ (eW.extend J2).symm) ∘ OrientedSmoothManifold2.collarChartMap cB eM eW w) := by
    filter_upwards [inter_mem_nhdsWithin _ (hA_open.mem_nhds hq_A)] with v ⟨hv_r, hv_t, hv_m, hv_w⟩
    have hv2 : ((𝓡∂ 1).symm v.2).1 0 = v.2 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0) (symm_half_val hv_r)
    symm; change slabE B (eW.symm (J2.symm (J2 (eW (cB.extendVal w (eProd.symm (J2.symm v))))))) = _
    rw [J2.left_inv, eW.left_inv hv_w, cB.extendVal_of_lt w hv_m, hE _ _ hv_m]
    change snocVec (1 + k) (M_bdy.e (eM.symm v.1), β + α * ((𝓡∂ 1).symm v.2).1 0) = _; rw [hv2]
  have hL_eq : (chartDeriv2 B eW w).comp (fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap cB eM eW w) (range J2) q) = L_dir :=
    (J2.uniqueDiffOn q hq.2).eq (hcomp_at.congr_of_eventuallyEq hcongr_dir (hcongr_dir.self_of_nhdsWithin hq.2)) hdir_at
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hL1 : L_dir (e0, 0) = snocVec (1 + k) (chartTan1 M_bdy.e eM x₀, 0) := by
    have hfst : x₀ = eM.symm q.1 := rfl
    have hq1 : q.1 ∈ eM.target := hq.1.1.1
    rw [hfst]; simp [L_dir, chartTan1, e0]; rw [eM.right_inv hq1]
  have hL2 : L_dir (0, e0) = snocVec (1 + k) (0, α) := by simp [L_dir, e0]
  obtain ⟨p_M, hp_M⟩ := Quotient.exists_rep (M_bdy.lift.lift x₀)
  have hp_B : Quotient.mk _ p_M = B.lift.lift w.1 := hp_M.trans (hlift p₀.1 p₀.2 hmem).symm
  let F_M := unpadStiefel hN p_M.frame fun _ hi a =>
    stiefel_tail_zero_of_normalGaussMap M_bdy.e_imm hN (spinLift_stiefelToGr M_bdy.lift hp_M) hi a
  have hF_B : unpadStiefel hN1 p_M.frame (fun _ hi a =>
      stiefel_tail_zero_of_bordismNormalGaussMap B.E_imm hN1 (spinLift_stiefelToGr B.lift hp_B) hi a) =
      padStiefel (Nat.le_succ (1 + k)) F_M := Subtype.ext <| by
    ext r a; refine Fin.lastCases ?_ (fun r' => ?_) r
    · simp only [unpadStiefel, padStiefel, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      exact stiefel_tail_zero_of_normalGaussMap M_bdy.e_imm hN (spinLift_stiefelToGr M_bdy.lift hp_M) (by simp) a
    · simp [unpadStiefel, padStiefel, F_M]
  have hdet_eq : det2 (fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap cB eM eW w) (range J2) q) *
      (frameMat2 (chartDeriv2 B eW w (e0, 0)) (chartDeriv2 B eW w (0, e0)) (repFrame2 B w)).det =
      α * (frameMat1 (chartTan1 M_bdy.e eM x₀) F_M).det := by
    rw [← frameMat2_det_comp]
    have h1 : chartDeriv2 B eW w (fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap cB eM eW w) (range J2) q (e0, 0)) =
        snocVec (1 + k) (chartTan1 M_bdy.e eM x₀, 0) := by change ((chartDeriv2 B eW w).comp _) (e0, 0) = _; rw [hL_eq, hL1]
    have h2 : chartDeriv2 B eW w (fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap cB eM eW w) (range J2) q (0, e0)) =
        snocVec (1 + k) (0, α) := by change ((chartDeriv2 B eW w).comp _) (0, e0) = _; rw [hL_eq, hL2]
    rw [h1, h2, ← frameMat2_det_eq_repFrame2 B w _ _ hp_B, hF_B, frameMat2_snoc_det]
  have hpos_M : 0 < (frameMat1 (chartTan1 M_bdy.e eM x₀) F_M).det := by
    have hv_mem : chartTan1 M_bdy.e eM x₀ ∈ tangentSubspace 1 M_bdy.e x₀ := by
      have hmd_s := ((contMDiffOn_symm_of_mem_maximalAtlas heM.1).contMDiffAt (eM.open_target.mem_nhds (eM.map_source hx₀_src))).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp (eM x₀) ((M_bdy.e_smooth (eM.symm (eM x₀))).mdifferentiableAt (by simp)) hmd_s
      rw [mfderiv_eq_fderiv] at hcomp
      have hsub : ∀ {y : M_bdy.M}, y = x₀ → ∀ v : TangentSpace (𝓡 1) y, mfderiv (𝓡 1) (𝓡 (1 + k)) M_bdy.e y v ∈ tangentSubspace 1 M_bdy.e x₀ := by rintro _ rfl v; exact ⟨v, rfl⟩
      change fderiv ℝ (M_bdy.e ∘ eM.symm) (eM x₀) (EuclideanSpace.single 0 1) ∈ tangentSubspace 1 M_bdy.e x₀; rw [hcomp]; exact hsub (eM.left_inv hx₀_src) _
    have hspec := posUnitTangent1_spec M_bdy x₀
    have ⟨c, hc_col⟩ : ∃ c : ℝ, chartTan1 M_bdy.e eM x₀ = c • posUnitTangent1 M_bdy x₀ := by
      rcases hv_mem with ⟨w₁, hw₁⟩; rcases hspec.1 with ⟨w₂, hw₂⟩
      let u₁ : EuclideanSpace ℝ (Fin 1) := w₁; let u₂ : EuclideanSpace ℝ (Fin 1) := w₂
      have hu₂ : u₂ 0 ≠ 0 := fun h0 => (norm_ne_zero_iff.mp (by linarith [hspec.2.1]))
        (hw₂.symm.trans ((congrArg (mfderiv (𝓡 1) (𝓡 (1 + k)) M_bdy.e x₀)
          (show w₂ = 0 by change u₂ = 0; ext i; rw [Subsingleton.elim i 0]; exact h0)).trans (map_zero _)))
      exact ⟨u₁ 0 / u₂ 0, hw₁.symm.trans ((congrArg (mfderiv (𝓡 1) (𝓡 (1 + k)) M_bdy.e x₀)
        (show w₁ = (u₁ 0 / u₂ 0) • w₂ by change u₁ = (u₁ 0 / u₂ 0) • u₂; ext i; rw [Subsingleton.elim i 0]; simp [div_mul_cancel₀ _ hu₂])).trans
          ((map_smul _ _ _).trans (congrArg _ hw₂)))⟩
    have hc_pos : 0 < c := by
      have h := heM.2 x₀ hx₀_src; rw [hc_col, inner_smul_right, real_inner_self_eq_norm_sq, hspec.2.1] at h; linarith
    have hsmul_det : (frameMat1 (c • posUnitTangent1 M_bdy x₀) F_M).det = c * (frameMat1 (posUnitTangent1 M_bdy x₀) F_M).det := by
      rw [← Matrix.det_transpose, ← Matrix.det_transpose (frameMat1 (posUnitTangent1 M_bdy x₀) F_M)]
      have hupd : (frameMat1 (c • posUnitTangent1 M_bdy x₀) F_M)ᵀ =
          Matrix.updateRow (frameMat1 (posUnitTangent1 M_bdy x₀) F_M)ᵀ (Fin.castAdd k 0) (c • fun r => posUnitTangent1 M_bdy x₀ r) := by
        ext j r; refine Fin.addCases (fun i => ?_) (fun a => ?_) j
        · rw [Subsingleton.elim i 0, Matrix.updateRow_self, Matrix.transpose_apply, frameMat1_castAdd]; rfl
        · rw [Matrix.updateRow_ne (fun h => by have := congrArg Fin.val h; simp at this),
            Matrix.transpose_apply, Matrix.transpose_apply, frameMat1_natAdd, frameMat1_natAdd]
      rw [hupd, Matrix.det_updateRow_smul]; congr 2; ext j r; refine Fin.addCases (fun i => ?_) (fun a => ?_) j
      · rw [Subsingleton.elim i 0, Matrix.updateRow_self, Matrix.transpose_apply, frameMat1_castAdd]
      · rw [Matrix.updateRow_ne (fun h => by have := congrArg Fin.val h; simp at this)]
    rw [hc_col, hsmul_det, hspec.2.2 p_M hp_M, mul_one]; exact hc_pos
  have hmul_pos : 0 < (sgn * det2 (fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap cB eM eW w) (range J2) q)) *
      (frameMat2 (chartDeriv2 B eW w (e0, 0)) (chartDeriv2 B eW w (0, e0)) (repFrame2 B w)).det := by
    rw [mul_assoc, hdet_eq, ← mul_assoc]; exact mul_pos hα_sgn hpos_M
  exact pos_of_mul_pos_left hmul_pos (heW.2 w hw_src).le

/-- The left boundary collar `slabLeftCollar B` is orientation-preserving. -/
lemma thetaBordismToOriented2_left_orient (B : ThetaBordism hN1 s t) :
    OrientedSmoothManifold2.IsOrientPreservingCollar (thetaToOriented1 s) (thetaBordismToOriented2 B)
      (ThetaBordism.Slab.slabLeftCollar B) :=
  thetaBordismToOriented2_collar_orient B (ThetaBordism.Slab.slabLeftCollar B) 1 B.δ (by linarith [B.δ_pos]) 0
    (fun x r _ => by change B.E (B.leftCollar (x, ⟨B.δ * r.1 0, _⟩)).1 = snocVec (1 + k) (s.e x, 0 + B.δ * r.1 0); rw [B.leftCollar_E, zero_add])
    (fun x r _ => by change B.lift.lift (B.leftCollar (x, ⟨B.δ * r.1 0, _⟩)).1 = s.lift.lift x; exact B.leftCollar_lift x _)

/-- The right boundary collar `slabRightCollar B` is orientation-reversing. -/
lemma thetaBordismToOriented2_right_orient (B : ThetaBordism hN1 s t) :
    OrientedSmoothManifold2.IsOrientReversingCollar (thetaToOriented1 t) (thetaBordismToOriented2 B)
      (ThetaBordism.Slab.slabRightCollar B) :=
  thetaBordismToOriented2_collar_orient B (ThetaBordism.Slab.slabRightCollar B) (-1) (-B.δ) (by nlinarith [B.δ_pos]) B.L
    (fun y r _ => by change B.E (B.rightCollar (y, ⟨B.L - B.δ * r.1 0, _⟩)).1 = snocVec (1 + k) (t.e y, B.L + (-B.δ) * r.1 0); rw [B.rightCollar_E]; congr 1; exact Prod.ext rfl (by ring))
    (fun y r _ => by change B.lift.lift (B.rightCollar (y, ⟨B.L - B.δ * r.1 0, _⟩)).1 = t.lift.lift y; exact B.rightCollar_lift y _)

end Oriented2D

end SymmetryPhysics.Topology.GeometricBordism.Theta
