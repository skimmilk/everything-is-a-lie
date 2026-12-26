/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinCoverGluing
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinSurfaceSum
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.OrientedSurfaceGlue
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinCylinderStructure
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.DiskSpinStructure

/-!
# 1-Dimensional Spin Manifolds and Collared Spin Bordisms

Defines:
1. Spin-structure and collar helpers (`isoSum`, `isoPullback`, `restrictLeft_preComp_iso`,
   `isOrientCollarSign_sumDisjoint`, `restrictLeft_sumDisjoint_iso`).
2. Compact Hausdorff boundaryless 1-dimensional spin manifolds (`SpinManifold1`) and collared
   2-dimensional spin bordisms (`SpinBordism1`).
3. Bordism operations: `ofOrientPreservingDiffeo`, `refl`, `symm`, `trans` (smooth collar gluing),
   `sum` (disjoint union), `sumReverseNull` (cylinder null-bordism of `s ⊔ (-s)`), and
   `diskNullBordism` (closed 2-disk null-bordism of `boundingSpinCircleManifold`).
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Spin Cover and Collar Helpers -/

/-- Disjoint union of two 1-dimensional spin-structure isomorphisms. -/
def isoSum {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₁]
    [IsManifold (𝓡 1) ∞ M₁]
    [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₂] [IsManifold (𝓡 1) ∞ M₂]
    {P₁ Q₁ : SpinStructure1.{u} M₁} {P₂ Q₂ : SpinStructure1.{u} M₂}
    (e₁ : SpinStructure1Iso P₁ Q₁) (e₂ : SpinStructure1Iso P₂ Q₂) :
    SpinStructure1Iso (P₁.sum P₂) (Q₁.sum Q₂) :=
  SmoothDoubleCover.isoOfContinuousMap (P₁ := P₁.sum P₂) (P₂ := Q₁.sum Q₂)
    (Sum.map e₁.toDiffeomorph e₂.toDiffeomorph) (e₁.toDiffeomorph.continuous.sumMap e₂.toDiffeomorph.continuous)
    (fun | .inl p => congrArg Sum.inl (e₁.proj_comp p) | .inr p => congrArg Sum.inr (e₂.proj_comp p))
    (fun | .inl p => congrArg Sum.inl (SmoothDoubleCover.iso_map_deck e₁ p)
         | .inr p => congrArg Sum.inr (SmoothDoubleCover.iso_map_deck e₂ p))

/-- Pullback of a 1-dimensional spin-structure isomorphism along a smooth map `f`. -/
def isoPullback {M' M : Type u} [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M'] [IsManifold (𝓡 1) ∞ M']
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] {P Q : SpinStructure1.{u} M} (e : SpinStructure1Iso P Q)
    {f : M' → M} (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f) :
    SpinStructure1Iso (P.pullback hf) (Q.pullback hf) :=
  SmoothDoubleCover.isoOfContinuousMap (P₁ := P.pullback hf) (P₂ := Q.pullback hf)
    (fun p ↦ ⟨(p.1.1, e.toDiffeomorph p.1.2), p.2.trans (e.proj_comp p.1.2).symm⟩)
    (Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      (e.toDiffeomorph.continuous.comp (continuous_snd.comp continuous_subtype_val))) _)
    (fun _ ↦ rfl) (fun p ↦ Subtype.ext (Prod.ext rfl (SmoothDoubleCover.iso_map_deck e p.1.2)))

private lemma collarNormalSection_comp_base {M' M W : Type u}
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M'] [IsManifold (𝓡 1) ∞ M']
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    (c' : BoundaryCollar (𝓡 1) ∞ M' W) (c : BoundaryCollar (𝓡 1) ∞ M W)
    (g : M' → M) (hg : ContMDiff (𝓡 1) (𝓡 1) ∞ g) {s : ℝ} (hs : s ≠ 0) (x : M')
    (hbdy : c'.bdy x = c.bdy (g x))
    (heq : c'.extendVal (c'.bdy x) =ᶠ[𝓝 (x, (0 : EuclideanHalfSpace 1))]
      c.extendVal (c.bdy (g x)) ∘ (fun p : M' × EuclideanHalfSpace 1 ↦ (g p.1, p.2))) :
    collarNormalSection c' s x = collarNormalSection c s (g x) := by
  let v0 : E2 := (0, s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hv_ne : e2ToR2 v0 ≠ 0 := fun h0 ↦ hs (by
    have h1 : (e2ToR2 v0) 1 = 0 := by rw [h0]; rfl
    change (s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 0 at h1; simpa using h1)
  have h1 : MDifferentiableAt J2 J2 (fun p : M' × EuclideanHalfSpace 1 ↦ (g p.1, p.2)) (x, 0) :=
    ((hg.comp contMDiff_fst).prodMk contMDiff_snd).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt J2 J2 (c.extendVal (c.bdy (g x))) (g x, 0) :=
    ((c.contMDiffOn_extendVal _).contMDiffAt ((isOpen_collarDomain M).mem_nhds (mem_collarDomain_zero (g x)))).mdifferentiableAt (by simp)
  have hv0_fix : mfderiv J2 J2 (fun p : M' × EuclideanHalfSpace 1 ↦ (g p.1, p.2)) (x, 0) v0 = v0 := by
    have hfst : HasMFDerivAt J2 (𝓡 1) (fun p : M' × EuclideanHalfSpace 1 ↦ g p.1) (x, (0 : EuclideanHalfSpace 1))
        ((mfderiv (𝓡 1) (𝓡 1) g x).comp (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 1) x)
          (TangentSpace (𝓡∂ 1) (0 : EuclideanHalfSpace 1)))) :=
      (((hg x).mdifferentiableAt (by simp)).hasMFDerivAt).comp (x, (0 : EuclideanHalfSpace 1))
        (hasMFDerivAt_fst (I := 𝓡 1) (I' := 𝓡∂ 1) (x, (0 : EuclideanHalfSpace 1)))
    have hprod := (hfst.prodMk (hasMFDerivAt_snd (I := 𝓡 1) (I' := 𝓡∂ 1) (x, (0 : EuclideanHalfSpace 1)))).mfderiv
    have h1' := congrArg (fun M : E2 →L[ℝ] E2 ↦ M v0) hprod
    exact h1'.trans (Prod.ext (map_zero (mfderiv (𝓡 1) (𝓡 1) g x)) rfl)
  have hval : mfderiv J2 J2 (c'.extendVal (c'.bdy x)) (x, 0) v0 =
      mfderiv J2 J2 (c.extendVal (c.bdy (g x))) (g x, 0) v0 := by
    rw [heq.mfderiv_eq]
    have hcmp : mfderiv J2 J2 (c.extendVal (c.bdy (g x)) ∘ fun p : M' × EuclideanHalfSpace 1 ↦ (g p.1, p.2)) (x, 0) v0 =
        (mfderiv J2 J2 (c.extendVal (c.bdy (g x))) (g x, 0))
          (mfderiv J2 J2 (fun p : M' × EuclideanHalfSpace 1 ↦ (g p.1, p.2)) (x, 0) v0) :=
      congrArg (fun M : E2 →L[ℝ] E2 ↦ M v0)
        (mfderiv_comp (I := J2) (I' := J2) (I'' := J2) (x, (0 : EuclideanHalfSpace 1)) h2 h1)
    exact hcmp.trans (congrArg _ hv0_fix)
  refine Bundle.TotalSpace.ext hbdy (heq_of_eq ?_)
  change actUnit (mfderiv J2 J2 (c'.extendVal (c'.bdy x)) (x, 0)) (normalizeR2 (e2ToR2 v0)) =
    actUnit (mfderiv J2 J2 (c.extendVal (c.bdy (g x))) (g x, 0)) (normalizeR2 (e2ToR2 v0))
  unfold actUnit
  have hsc : e2ToR2.symm (normalizeR2 (e2ToR2 v0)).1 = ‖e2ToR2 v0‖⁻¹ • v0 := by
    rw [normalizeR2_of_ne_zero hv_ne, map_smul, e2ToR2.symm_apply_apply]
  have hsm1 : (mfderiv J2 J2 (c'.extendVal (c'.bdy x)) (x, 0) : E2 →L[ℝ] E2) (‖e2ToR2 v0‖⁻¹ • v0) =
      ‖e2ToR2 v0‖⁻¹ • (mfderiv J2 J2 (c'.extendVal (c'.bdy x)) (x, 0) : E2 →L[ℝ] E2) v0 := map_smul _ _ _
  have hsm2 : (mfderiv J2 J2 (c.extendVal (c.bdy (g x))) (g x, 0) : E2 →L[ℝ] E2) (‖e2ToR2 v0‖⁻¹ • v0) =
      ‖e2ToR2 v0‖⁻¹ • (mfderiv J2 J2 (c.extendVal (c.bdy (g x))) (g x, 0) : E2 →L[ℝ] E2) v0 := map_smul _ _ _
  rw [hsc]
  exact congrArg (fun w : E2 ↦ normalizeR2 (e2ToR2 w)) (hsm1.trans ((congrArg (‖e2ToR2 v0‖⁻¹ • ·) hval).trans hsm2.symm))

lemma collarNormalSection_preComp {M' M W : Type u}
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M'] [IsManifold (𝓡 1) ∞ M']
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    (c : BoundaryCollar (𝓡 1) ∞ M W) (φ : Diffeomorph (𝓡 1) (𝓡 1) M' M ∞) {s : ℝ} (hs : s ≠ 0) (x : M') :
    collarNormalSection (c.preComp φ) s x = collarNormalSection c s (φ x) :=
  collarNormalSection_comp_base (c.preComp φ) c φ φ.contMDiff hs x rfl (by
    filter_upwards [(isOpen_collarDomain M').mem_nhds (mem_collarDomain_zero x)] with p hp
    rw [(c.preComp φ).extendVal_of_lt _ hp, comp_apply, c.extendVal_of_lt _ (show (φ p.1, p.2) ∈ collarDomain M from hp)]; rfl)

/-- Restricting a 2D spin structure to `c.preComp φ` is the pullback along `φ` of its restriction to `c`. -/
def SpinStructure2.restrictLeft_preComp_iso {M' M W : Type u}
    [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M'] [IsManifold (𝓡 1) ∞ M']
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    [TopologicalSpace W] [T2Space W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    (Q : SpinStructure2.{u} W) (c : BoundaryCollar (𝓡 1) ∞ M W) (φ : Diffeomorph (𝓡 1) (𝓡 1) M' M ∞) :
    SpinStructure1Iso (Q.restrictLeft (c.preComp φ)) ((Q.restrictLeft c).pullback φ.contMDiff) :=
  SmoothDoubleCover.isoOfContinuousMap
    (P₁ := Q.restrictLeft (c.preComp φ)) (P₂ := (Q.restrictLeft c).pullback φ.contMDiff)
    (fun p ↦ ⟨(p.1.1, ⟨(φ p.1.1, p.1.2), (collarNormalSection_preComp c φ (by norm_num) p.1.1).symm.trans p.2⟩), rfl⟩)
    (Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      (Continuous.subtype_mk ((φ.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)) _)) _)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

lemma isOrientCollarSign_sumDisjoint {s : ℝ} {X₁ X₂ : OrientedSmoothManifold1.{u}} {Y : OrientedSmoothManifold2.{u}}
    {c₁ : BoundaryCollar (𝓡 1) ∞ X₁.M Y.W} {c₂ : BoundaryCollar (𝓡 1) ∞ X₂.M Y.W}
    (hdisj : Disjoint c₁.target c₂.target)
    (h₁ : OrientedSmoothManifold2.IsOrientCollarSign s X₁ Y c₁)
    (h₂ : OrientedSmoothManifold2.IsOrientCollarSign s X₂ Y c₂) :
    OrientedSmoothManifold2.IsOrientCollarSign s (X₁.sum X₂) Y (c₁.sumDisjoint c₂ hdisj) := by
  refine isOrientCollarSign_of_exists_chart (X₁.sum X₂) Y (c₁.sumDisjoint c₂ hdisj) fun eM heM x hx hmem ↦ ?_
  rcases heM with ⟨e₁, he₁, hEqM⟩ | ⟨e₂, he₂, hEqM⟩
  · have hmem1 : (e₁.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm x) ∈ collarDomain X₁.M := by subst hEqM; exact hmem
    obtain ⟨eW, heW, hw⟩ := Y.orientAtlas_cover (c₁.val ⟨_, hmem1⟩)
    refine ⟨eW, heW, by subst hEqM; exact hw, ?_⟩
    have hpos := h₁ e₁ he₁ eW heW x ⟨⟨by subst hEqM; exact hx.1.1, hmem1⟩, hx.2⟩ hmem1 hw
    have hcongr : OrientedSmoothManifold2.collarChartMap (c₁.sumDisjoint c₂ hdisj) eM eW ((c₁.sumDisjoint c₂ hdisj).val ⟨_, hmem⟩) =ᶠ[𝓝[range J2] x]
        OrientedSmoothManifold2.collarChartMap c₁ e₁ eW (c₁.val ⟨_, hmem1⟩) := by
      subst hEqM
      let O := J2.symm ⁻¹' ((e₁.prod (OpenPartialHomeomorph.refl _)).target ∩
        (e₁.prod (OpenPartialHomeomorph.refl _)).symm ⁻¹' collarDomain X₁.M)
      have hOo : IsOpen O := ((e₁.prod (OpenPartialHomeomorph.refl _)).continuousOn_invFun.isOpen_inter_preimage
        (e₁.prod (OpenPartialHomeomorph.refl _)).open_target (isOpen_collarDomain X₁.M)).preimage J2.continuous_symm
      filter_upwards [inter_mem_nhdsWithin _ (hOo.mem_nhds ⟨hx.1.1, hmem1⟩)] with q ⟨_, _, hqm⟩
      have hqm1 : (e₁.symm (J2.symm q).1, (J2.symm q).2) ∈ collarDomain X₁.M := hqm
      have hqm' : ((Sum.inl (e₁.symm (J2.symm q).1), (J2.symm q).2) : (X₁.M ⊕ X₂.M) × EuclideanHalfSpace 1) ∈
          collarDomain (X₁.M ⊕ X₂.M) := hqm
      change J2 (eW ((c₁.sumDisjoint c₂ hdisj).extendVal _ (.inl (e₁.symm (J2.symm q).1), (J2.symm q).2))) =
        J2 (eW (c₁.extendVal _ (e₁.symm (J2.symm q).1, (J2.symm q).2)))
      rw [(c₁.sumDisjoint c₂ hdisj).extendVal_of_lt _ hqm', c₁.extendVal_of_lt _ hqm1]; rfl
    have hfd : fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap (c₁.sumDisjoint c₂ hdisj) eM eW
        ((c₁.sumDisjoint c₂ hdisj).val ⟨_, hmem⟩)) (range J2) x =
        fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap c₁ e₁ eW (c₁.val ⟨_, hmem1⟩)) (range J2) x :=
      hcongr.fderivWithin_eq (hcongr.self_of_nhdsWithin hx.2)
    change 0 < s * det2 (fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap (c₁.sumDisjoint c₂ hdisj) eM eW
      ((c₁.sumDisjoint c₂ hdisj).val ⟨_, hmem⟩)) (range J2) x)
    rw [hfd]; exact hpos
  · have hmem2 : (e₂.prod (OpenPartialHomeomorph.refl _)).symm (J2.symm x) ∈ collarDomain X₂.M := by subst hEqM; exact hmem
    obtain ⟨eW, heW, hw⟩ := Y.orientAtlas_cover (c₂.val ⟨_, hmem2⟩)
    refine ⟨eW, heW, by subst hEqM; exact hw, ?_⟩
    have hpos := h₂ e₂ he₂ eW heW x ⟨⟨by subst hEqM; exact hx.1.1, hmem2⟩, hx.2⟩ hmem2 hw
    have hcongr : OrientedSmoothManifold2.collarChartMap (c₁.sumDisjoint c₂ hdisj) eM eW ((c₁.sumDisjoint c₂ hdisj).val ⟨_, hmem⟩) =ᶠ[𝓝[range J2] x]
        OrientedSmoothManifold2.collarChartMap c₂ e₂ eW (c₂.val ⟨_, hmem2⟩) := by
      subst hEqM
      let O := J2.symm ⁻¹' ((e₂.prod (OpenPartialHomeomorph.refl _)).target ∩
        (e₂.prod (OpenPartialHomeomorph.refl _)).symm ⁻¹' collarDomain X₂.M)
      have hOo : IsOpen O := ((e₂.prod (OpenPartialHomeomorph.refl _)).continuousOn_invFun.isOpen_inter_preimage
        (e₂.prod (OpenPartialHomeomorph.refl _)).open_target (isOpen_collarDomain X₂.M)).preimage J2.continuous_symm
      filter_upwards [inter_mem_nhdsWithin _ (hOo.mem_nhds ⟨hx.1.1, hmem2⟩)] with q ⟨_, _, hqm⟩
      have hqm2 : (e₂.symm (J2.symm q).1, (J2.symm q).2) ∈ collarDomain X₂.M := hqm
      have hqm' : ((Sum.inr (e₂.symm (J2.symm q).1), (J2.symm q).2) : (X₁.M ⊕ X₂.M) × EuclideanHalfSpace 1) ∈
          collarDomain (X₁.M ⊕ X₂.M) := hqm
      change J2 (eW ((c₁.sumDisjoint c₂ hdisj).extendVal _ (.inr (e₂.symm (J2.symm q).1), (J2.symm q).2))) =
        J2 (eW (c₂.extendVal _ (e₂.symm (J2.symm q).1, (J2.symm q).2)))
      rw [(c₁.sumDisjoint c₂ hdisj).extendVal_of_lt _ hqm', c₂.extendVal_of_lt _ hqm2]; rfl
    have hfd : fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap (c₁.sumDisjoint c₂ hdisj) eM eW
        ((c₁.sumDisjoint c₂ hdisj).val ⟨_, hmem⟩)) (range J2) x =
        fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap c₂ e₂ eW (c₂.val ⟨_, hmem2⟩)) (range J2) x :=
      hcongr.fderivWithin_eq (hcongr.self_of_nhdsWithin hx.2)
    change 0 < s * det2 (fderivWithin ℝ (OrientedSmoothManifold2.collarChartMap (c₁.sumDisjoint c₂ hdisj) eM eW
      ((c₁.sumDisjoint c₂ hdisj).val ⟨_, hmem⟩)) (range J2) x)
    rw [hfd]; exact hpos

/-- Restricting a 2D spin structure to `c₁.sumDisjoint c₂` splits as the disjoint union of restrictions. -/
def SpinStructure2.restrictLeft_sumDisjoint_iso {M₁ M₂ W : Type u}
    [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₁] [IsManifold (𝓡 1) ∞ M₁]
    [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₂] [IsManifold (𝓡 1) ∞ M₂]
    [TopologicalSpace W] [T2Space W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    (Q : SpinStructure2.{u} W) (c₁ : BoundaryCollar (𝓡 1) ∞ M₁ W) (c₂ : BoundaryCollar (𝓡 1) ∞ M₂ W)
    (hdisj : Disjoint c₁.target c₂.target) :
    SpinStructure1Iso (Q.restrictLeft (c₁.sumDisjoint c₂ hdisj)) ((Q.restrictLeft c₁).sum (Q.restrictLeft c₂)) := by
  have hinl : ∀ x : M₁, collarOutwardSection (c₁.sumDisjoint c₂ hdisj) (Sum.inl x) = collarOutwardSection c₁ x := fun x ↦
    collarNormalSection_comp_base (c₁.sumDisjoint c₂ hdisj) c₁ (Sum.elim id (fun _ ↦ x))
      ((contMDiff_id (I := 𝓡 1)).sumElim contMDiff_const) (by norm_num) (Sum.inl x) rfl (by
        filter_upwards [((isOpen_collarDomain (M₁ ⊕ M₂)).inter (isOpen_range_inl.preimage continuous_fst)).mem_nhds
          ⟨mem_collarDomain_zero (Sum.inl x), ⟨x, rfl⟩⟩] with p ⟨hp, ⟨a, ha⟩⟩
        rcases p with ⟨m, t⟩; dsimp only at ha; subst ha
        have hp' : ((Sum.inl a, t) : (M₁ ⊕ M₂) × EuclideanHalfSpace 1) ∈ collarDomain (M₁ ⊕ M₂) := hp
        change (c₁.sumDisjoint c₂ hdisj).extendVal _ (Sum.inl a, t) = c₁.extendVal _ (a, t)
        rw [(c₁.sumDisjoint c₂ hdisj).extendVal_of_lt _ hp', c₁.extendVal_of_lt _ (show (a, t) ∈ collarDomain M₁ from hp)]; rfl)
  have hinr : ∀ y : M₂, collarOutwardSection (c₁.sumDisjoint c₂ hdisj) (Sum.inr y) = collarOutwardSection c₂ y := fun y ↦
    collarNormalSection_comp_base (c₁.sumDisjoint c₂ hdisj) c₂ (Sum.elim (fun _ ↦ y) id)
      (contMDiff_const.sumElim (contMDiff_id (I := 𝓡 1))) (by norm_num) (Sum.inr y) rfl (by
        filter_upwards [((isOpen_collarDomain (M₁ ⊕ M₂)).inter (isOpen_range_inr.preimage continuous_fst)).mem_nhds
          ⟨mem_collarDomain_zero (Sum.inr y), ⟨y, rfl⟩⟩] with p ⟨hp, ⟨b, hb⟩⟩
        rcases p with ⟨m, t⟩; dsimp only at hb; subst hb
        have hp' : ((Sum.inr b, t) : (M₁ ⊕ M₂) × EuclideanHalfSpace 1) ∈ collarDomain (M₁ ⊕ M₂) := hp
        change (c₁.sumDisjoint c₂ hdisj).extendVal _ (Sum.inr b, t) = c₂.extendVal _ (b, t)
        rw [(c₁.sumDisjoint c₂ hdisj).extendVal_of_lt _ hp', c₂.extendVal_of_lt _ (show (b, t) ∈ collarDomain M₂ from hp)]; rfl)
  exact SmoothDoubleCover.isoSymm (SmoothDoubleCover.isoOfContinuousMap
    (P₁ := (Q.restrictLeft c₁).sum (Q.restrictLeft c₂)) (P₂ := Q.restrictLeft (c₁.sumDisjoint c₂ hdisj))
    (Sum.elim
      (fun p ↦ ⟨(.inl p.1.1, p.1.2), (hinl p.1.1).trans p.2⟩)
      (fun p ↦ ⟨(.inr p.1.1, p.1.2), (hinr p.1.1).trans p.2⟩))
    (Continuous.sumElim
      (Continuous.subtype_mk ((continuous_inl.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)) _)
      (Continuous.subtype_mk ((continuous_inr.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)) _))
    (fun | .inl _ => rfl | .inr _ => rfl) (fun | .inl _ => rfl | .inr _ => rfl))

/-! ### 2. 1-Dimensional Spin Manifolds and Collared Spin Bordisms -/

/-- A compact Hausdorff boundaryless oriented smooth 1-manifold equipped with a spin structure. -/
structure SpinManifold1 where
  base : OrientedSmoothManifold1.{0}
  spin : SpinStructure1.{0} base.M

namespace SpinManifold1

instance : IsEmpty OrientedSmoothManifold1.empty.{u}.M := ⟨fun e ↦ e.elim⟩

/-- The empty 1-dimensional spin manifold `PEmpty`. -/
abbrev empty : SpinManifold1 :=
  ⟨OrientedSmoothManifold1.empty, SmoothDoubleCover.empty⟩

/-- Disjoint union of two 1-dimensional spin manifolds. -/
abbrev sum (s t : SpinManifold1) : SpinManifold1 :=
  ⟨s.base.sum t.base, s.spin.sum t.spin⟩

/-- Orientation reversal of a 1-dimensional spin manifold (underlying double cover unchanged). -/
abbrev reverse (s : SpinManifold1) : SpinManifold1 :=
  ⟨s.base.reverse, s.spin⟩

/-- The circle `S¹` with its standard orientation and Lie-framed (disconnected) spin structure. -/
abbrev lieSpinCircleManifold : SpinManifold1 :=
  ⟨orientedSmoothSphere1, lieSpinCircle⟩

/-- The circle `S¹` with its standard orientation and bounding (connected) spin structure. -/
abbrev boundingSpinCircleManifold : SpinManifold1 :=
  ⟨orientedSmoothSphere1, boundingSpinCircle⟩

end SpinManifold1

/-- A collared 2-dimensional spin bordism between 1-dimensional spin manifolds `s` and `t`. -/
structure SpinBordism1 (s t : SpinManifold1) where
  W : OrientedSmoothManifold2.{0}
  spinW : SpinStructure2.{0} W.W
  leftCollar : BoundaryCollar (𝓡 1) ∞ s.base.M W.W
  rightCollar : BoundaryCollar (𝓡 1) ∞ t.base.M W.W
  disjoint_collars : Disjoint leftCollar.target rightCollar.target
  boundary_eq : J2.boundary W.W = Set.range leftCollar.bdy ∪ Set.range rightCollar.bdy
  left_orient : OrientedSmoothManifold2.IsOrientPreservingCollar s.base W leftCollar
  right_orient : OrientedSmoothManifold2.IsOrientReversingCollar t.base W rightCollar
  left_spin : Nonempty (SpinStructure1Iso (spinW.restrictLeft leftCollar) s.spin)
  right_spin : Nonempty (SpinStructure1Iso (spinW.restrictRight rightCollar) t.spin)

namespace SpinBordism1

private def emptySpinIso {P : SpinStructure1.{0} OrientedSmoothManifold1.empty.{0}.M} :
    SpinStructure1Iso P SmoothDoubleCover.empty :=
  SmoothDoubleCover.isoOfContinuousMap (P₁ := P) (P₂ := SmoothDoubleCover.empty)
    (fun p ↦ (P.proj p).elim) (by rw [continuous_iff_continuousAt]; exact fun p ↦ (P.proj p).elim)
    (fun p ↦ (P.proj p).elim) (fun p ↦ (P.proj p).elim)

/-- An orientation-preserving diffeomorphism compatible with spin structures induces a cylinder spin bordism. -/
def ofOrientPreservingDiffeo {s t : SpinManifold1}
    (φ : Diffeomorph (𝓡 1) (𝓡 1) s.base.M t.base.M ∞)
    (hor : s.base.IsOrientPreserving φ)
    (hspin : Nonempty (SpinStructure1Iso (t.spin.pullback φ.contMDiff) s.spin)) :
    SpinBordism1 s t where
  W := orientedCylinder t.base
  spinW := cylinderSpinStructure t.base t.spin
  leftCollar := (cylLeftCollar (𝓡 1) ∞ t.base.M).preComp φ
  rightCollar := cylRightCollar (𝓡 1) ∞ t.base.M
  disjoint_collars := by
    change Disjoint ((cylLeftCollar (𝓡 1) ∞ t.base.M).preComp φ).target _
    rw [BoundaryCollar.preComp_target]; exact disjoint_cylCollars (𝓡 1) ∞ t.base.M
  boundary_eq := by
    change ((𝓡 1).prod (𝓡∂ 1)).boundary (t.base.M × Icc (0 : ℝ) 1) = _
    rw [boundary_product]; ext ⟨x, r⟩; constructor
    · rintro ⟨_, rfl | rfl⟩
      · exact Or.inl ⟨φ.symm x, by
          change (cylLeftCollar (𝓡 1) ∞ t.base.M).bdy (φ (φ.symm x)) = (x, ⊥)
          rw [φ.apply_symm_apply, cylLeftCollar_bdy]⟩
      · exact Or.inr ⟨x, cylRightCollar_bdy (𝓡 1) ∞ t.base.M x⟩
    · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
      · change (cylLeftCollar (𝓡 1) ∞ t.base.M).bdy (φ y) = (x, r) at hy
        rw [cylLeftCollar_bdy] at hy; cases hy; exact ⟨mem_univ _, Or.inl rfl⟩
      · change (cylRightCollar (𝓡 1) ∞ t.base.M).bdy y = (x, r) at hy
        rw [cylRightCollar_bdy] at hy; cases hy; exact ⟨mem_univ _, Or.inr rfl⟩
  left_orient := by
    have h := isOrientCollarSign_preComp (Or.inl rfl) (isOrientPreservingCollar_cylLeftCollar t.base) φ
      (fun e₁ he₁ e₂ he₂ y hy1 hy2 ↦ by simpa using hor e₁ he₁ e₂ he₂ y hy1 hy2)
    rwa [one_mul] at h
  right_orient := isOrientReversingCollar_cylRightCollar t.base
  left_spin := ⟨SmoothDoubleCover.isoTrans
    ((cylinderSpinStructure t.base t.spin).restrictLeft_preComp_iso (cylLeftCollar (𝓡 1) ∞ t.base.M) φ)
    (SmoothDoubleCover.isoTrans (isoPullback (cylinderSpinStructure_restrictLeft_iso t.base t.spin) φ.contMDiff)
      (Classical.choice hspin))⟩
  right_spin := ⟨cylinderSpinStructure_restrictRight_iso t.base t.spin⟩

/-- Reflexivity via the cylinder `s × [0, 1]`. -/
def refl (s : SpinManifold1) : SpinBordism1 s s where
  W := orientedCylinder s.base
  spinW := cylinderSpinStructure s.base s.spin
  leftCollar := cylLeftCollar (𝓡 1) ∞ s.base.M
  rightCollar := cylRightCollar (𝓡 1) ∞ s.base.M
  disjoint_collars := disjoint_cylCollars (𝓡 1) ∞ s.base.M
  boundary_eq := by
    change ((𝓡 1).prod (𝓡∂ 1)).boundary (s.base.M × Icc (0 : ℝ) 1) = _
    rw [boundary_product]; ext ⟨x, r⟩; constructor
    · rintro ⟨_, rfl | rfl⟩
      exacts [Or.inl ⟨x, cylLeftCollar_bdy _ _ _ x⟩, Or.inr ⟨x, cylRightCollar_bdy _ _ _ x⟩]
    · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
      · change (cylLeftCollar (𝓡 1) ∞ s.base.M).bdy y = (x, r) at hy
        rw [cylLeftCollar_bdy] at hy; cases hy; exact ⟨mem_univ _, Or.inl rfl⟩
      · change (cylRightCollar (𝓡 1) ∞ s.base.M).bdy y = (x, r) at hy
        rw [cylRightCollar_bdy] at hy; cases hy; exact ⟨mem_univ _, Or.inr rfl⟩
  left_orient := isOrientPreservingCollar_cylLeftCollar s.base
  right_orient := isOrientReversingCollar_cylRightCollar s.base
  left_spin := ⟨cylinderSpinStructure_restrictLeft_iso s.base s.spin⟩
  right_spin := ⟨cylinderSpinStructure_restrictRight_iso s.base s.spin⟩

/-- Symmetry by reversing orientation on `W` and applying the fiberwise antipodal flip `negUT`. -/
def symm {s t : SpinManifold1} (b : SpinBordism1 s t) : SpinBordism1 t s where
  W := b.W.reverse
  spinW := b.spinW.negUT
  leftCollar := b.rightCollar
  rightCollar := b.leftCollar
  disjoint_collars := b.disjoint_collars.symm
  boundary_eq := b.boundary_eq.trans (union_comm _ _)
  left_orient := by simpa [OrientedSmoothManifold2.IsOrientPreservingCollar] using
    OrientedSmoothManifold2.isOrientCollarSign_reverseW b.right_orient
  right_orient := by simpa [OrientedSmoothManifold2.IsOrientReversingCollar] using
    OrientedSmoothManifold2.isOrientCollarSign_reverseW b.left_orient
  left_spin := ⟨SmoothDoubleCover.isoTrans (b.spinW.restrictLeft_negUT_iso b.rightCollar) (Classical.choice b.right_spin)⟩
  right_spin := ⟨SmoothDoubleCover.isoTrans (b.spinW.restrictRight_negUT_iso b.leftCollar) (Classical.choice b.left_spin)⟩

/-- Transitivity by smooth collar gluing of oriented surfaces and 2-dimensional spin structures. -/
def trans {s t u : SpinManifold1} (b₁ : SpinBordism1 s t) (b₂ : SpinBordism1 t u) : SpinBordism1 s u :=
  have hcl₁ : IsClosed (Set.range b₁.rightCollar.bdy) := by
    rw [← image_univ]; exact (isCompact_univ.image b₁.rightCollar.continuous_bdy).isClosed
  have hcl₂ : IsClosed (Set.range b₂.leftCollar.bdy) := by
    rw [← image_univ]; exact (isCompact_univ.image b₂.leftCollar.continuous_bdy).isClosed
  let D : GluingData (𝓡 1) ∞ t.base.M b₁.W.W b₂.W.W :=
    { c₁ := b₁.rightCollar, c₂ := b₂.leftCollar, hclosed₁ := hcl₁, hclosed₂ := hcl₂ }
  have hdisj₁ : Disjoint b₁.leftCollar.target (Set.range D.c₁.bdy) :=
    b₁.disjoint_collars.mono_right (range_subset_iff.mpr b₁.rightCollar.bdy_mem_target)
  have hdisj₂ : Disjoint b₂.rightCollar.target (Set.range D.c₂.bdy) :=
    b₂.disjoint_collars.symm.mono_right (range_subset_iff.mpr b₂.leftCollar.bdy_mem_target)
  let φ : SpinStructure1Iso (b₁.spinW.restrictRight D.c₁) (b₂.spinW.restrictLeft D.c₂) :=
    SmoothDoubleCover.isoTrans (Classical.choice b₁.right_spin) (SmoothDoubleCover.isoSymm (Classical.choice b₂.left_spin))
  { W := OrientedSmoothManifold2.glue t.base b₁.W b₂.W D b₁.right_orient b₂.left_orient
    spinW := SpinStructure2.glue D b₁.spinW b₂.spinW φ
    leftCollar := D.pushCollarLeft b₁.leftCollar hdisj₁
    rightCollar := D.pushCollarRight b₂.rightCollar hdisj₂
    disjoint_collars := D.disjoint_U₁_U₂.mono (D.pushCollarLeft_target_subset_U₁ b₁.leftCollar hdisj₁)
      (D.pushCollarRight_target_subset_U₂ b₂.rightCollar hdisj₂)
    boundary_eq := by
      change ((𝓡 1).prod (𝓡∂ 1)).boundary D.GluedManifold = _
      rw [D.boundary_gluedManifold (by simp)]; change D.ι₁ '' (J2.boundary b₁.W.W \ _) ∪ D.ι₂ '' (J2.boundary b₂.W.W \ _) = _
      rw [b₁.boundary_eq, b₂.boundary_eq]; ext z; constructor
      · rintro (⟨w₁, ⟨⟨x, rfl⟩ | hR, hw₁⟩, rfl⟩ | ⟨w₂, ⟨hL | ⟨y, rfl⟩, hw₂⟩, rfl⟩)
        exacts [Or.inl ⟨x, rfl⟩, absurd hR hw₁, absurd hL hw₂, Or.inr ⟨y, rfl⟩]
      · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
        exacts [Or.inl ⟨_, ⟨Or.inl ⟨x, rfl⟩, Set.disjoint_left.mp hdisj₁ (b₁.leftCollar.bdy_mem_target x)⟩, rfl⟩,
          Or.inr ⟨_, ⟨Or.inr ⟨y, rfl⟩, Set.disjoint_left.mp hdisj₂ (b₂.rightCollar.bdy_mem_target y)⟩, rfl⟩]
    left_orient := OrientedSmoothManifold2.isOrientCollarSign_pushCollarLeft D b₁.right_orient b₂.left_orient
      b₁.leftCollar hdisj₁ b₁.left_orient
    right_orient := OrientedSmoothManifold2.isOrientCollarSign_pushCollarRight D b₁.right_orient b₂.left_orient
      b₂.rightCollar hdisj₂ b₂.right_orient
    left_spin := ⟨SmoothDoubleCover.isoTrans (SpinStructure2.glue_restrictLeft_iso D b₁.spinW b₂.spinW φ b₁.leftCollar hdisj₁)
      (Classical.choice b₁.left_spin)⟩
    right_spin := ⟨SmoothDoubleCover.isoTrans (SpinStructure2.glue_restrictRight_iso D b₁.spinW b₂.spinW φ b₂.rightCollar hdisj₂)
      (Classical.choice b₂.right_spin)⟩ }

/-- Disjoint union of two 2-dimensional spin bordisms. -/
def sum {s₁ s₂ t₁ t₂ : SpinManifold1} (b₁ : SpinBordism1 s₁ t₁) (b₂ : SpinBordism1 s₂ t₂) :
    SpinBordism1 (s₁.sum s₂) (t₁.sum t₂) where
  W := b₁.W.sum b₂.W
  spinW := b₁.spinW.sum b₂.spinW
  leftCollar := b₁.leftCollar.sum b₂.leftCollar
  rightCollar := b₁.rightCollar.sum b₂.rightCollar
  disjoint_collars := Set.disjoint_left.mpr fun z hzL hzR ↦ by
    rcases b₁.leftCollar.sum_target_subset b₂.leftCollar hzL with ⟨w₁, hw₁L, rfl⟩ | ⟨w₂, hw₂L, rfl⟩
    · rcases b₁.rightCollar.sum_target_subset b₂.rightCollar hzR with ⟨w₁', hw₁R, h⟩ | ⟨_, _, h⟩
      · exact Set.disjoint_left.mp b₁.disjoint_collars hw₁L (Sum.inl_injective h ▸ hw₁R)
      · exact Sum.inr_ne_inl h
    · rcases b₁.rightCollar.sum_target_subset b₂.rightCollar hzR with ⟨_, _, h⟩ | ⟨w₂', hw₂R, h⟩
      · exact Sum.inl_ne_inr h
      · exact Set.disjoint_left.mp b₂.disjoint_collars hw₂L (Sum.inr_injective h ▸ hw₂R)
  boundary_eq := by
    change J2.boundary (b₁.W.W ⊕ b₂.W.W) = _
    rw [ModelWithCorners.boundary_disjointUnion, b₁.boundary_eq, b₂.boundary_eq]; ext z; constructor
    · rintro (⟨w₁, ⟨x, rfl⟩ | ⟨y, rfl⟩, rfl⟩ | ⟨w₂, ⟨x, rfl⟩ | ⟨y, rfl⟩, rfl⟩)
      exacts [Or.inl ⟨.inl x, rfl⟩, Or.inr ⟨.inl y, rfl⟩, Or.inl ⟨.inr x, rfl⟩, Or.inr ⟨.inr y, rfl⟩]
    · rintro (⟨x | x, rfl⟩ | ⟨y | y, rfl⟩)
      exacts [Or.inl ⟨_, Or.inl ⟨x, rfl⟩, rfl⟩, Or.inr ⟨_, Or.inl ⟨x, rfl⟩, rfl⟩,
        Or.inl ⟨_, Or.inr ⟨y, rfl⟩, rfl⟩, Or.inr ⟨_, Or.inr ⟨y, rfl⟩, rfl⟩]
  left_orient := OrientedSmoothManifold2.isOrientCollarSign_sum b₁.left_orient b₂.left_orient
  right_orient := OrientedSmoothManifold2.isOrientCollarSign_sum b₁.right_orient b₂.right_orient
  left_spin := ⟨SmoothDoubleCover.isoTrans (SpinStructure2.sum_restrictLeft_iso b₁.spinW b₂.spinW b₁.leftCollar b₂.leftCollar)
    (isoSum (Classical.choice b₁.left_spin) (Classical.choice b₂.left_spin))⟩
  right_spin := ⟨SmoothDoubleCover.isoTrans (SpinStructure2.sum_restrictRight_iso b₁.spinW b₂.spinW b₁.rightCollar b₂.rightCollar)
    (isoSum (Classical.choice b₁.right_spin) (Classical.choice b₂.right_spin))⟩

/-- Null-bordism of `s ⊔ (-s)` via the cylinder `s × [0, 1]`. -/
def sumReverseNull (s : SpinManifold1) : SpinBordism1 (s.sum s.reverse) SpinManifold1.empty where
  W := orientedCylinder s.base
  spinW := cylinderSpinStructure s.base s.spin
  leftCollar := (cylLeftCollar (𝓡 1) ∞ s.base.M).sumDisjoint (cylRightCollar (𝓡 1) ∞ s.base.M)
    (disjoint_cylCollars (𝓡 1) ∞ s.base.M)
  rightCollar := BoundaryCollar.empty
  disjoint_collars := disjoint_empty _
  boundary_eq := by
    change ((𝓡 1).prod (𝓡∂ 1)).boundary (s.base.M × Icc (0 : ℝ) 1) = _
    rw [boundary_product]; ext ⟨x, r⟩; constructor
    · rintro ⟨_, rfl | rfl⟩
      exacts [Or.inl ⟨.inl x, cylLeftCollar_bdy (𝓡 1) ∞ s.base.M x⟩,
        Or.inl ⟨.inr x, cylRightCollar_bdy (𝓡 1) ∞ s.base.M x⟩]
    · rintro (⟨y | y, hy⟩ | ⟨e, _⟩)
      · change (cylLeftCollar (𝓡 1) ∞ s.base.M).bdy y = (x, r) at hy
        rw [cylLeftCollar_bdy] at hy; cases hy; exact ⟨mem_univ _, Or.inl rfl⟩
      · let y' : s.base.M := y
        have hy' : (cylRightCollar (𝓡 1) ∞ s.base.M).bdy y' = (x, r) := hy
        rw [cylRightCollar_bdy] at hy'
        exact ⟨mem_univ _, Or.inr (congrArg Prod.snd hy').symm⟩
      · exact e.elim
  left_orient := isOrientCollarSign_sumDisjoint (disjoint_cylCollars (𝓡 1) ∞ s.base.M)
    (isOrientPreservingCollar_cylLeftCollar s.base)
    (by simpa [OrientedSmoothManifold2.IsOrientPreservingCollar] using
      isOrientCollarSign_reverse (isOrientReversingCollar_cylRightCollar s.base))
  right_orient := fun _ heM ↦ heM.elim
  left_spin := ⟨SmoothDoubleCover.isoTrans
    ((cylinderSpinStructure s.base s.spin).restrictLeft_sumDisjoint_iso (cylLeftCollar (𝓡 1) ∞ s.base.M)
      (cylRightCollar (𝓡 1) ∞ s.base.M) (disjoint_cylCollars (𝓡 1) ∞ s.base.M))
    (isoSum (cylinderSpinStructure_restrictLeft_iso s.base s.spin)
      (cylinderSpinStructure_restrictLeft_rightCollar_iso s.base s.spin))⟩
  right_spin := ⟨emptySpinIso⟩

/-- Null-bordism of `boundingSpinCircleManifold` via `diskSpinStructure` on `ClosedDiskTwo`. -/
def diskNullBordism : SpinBordism1 SpinManifold1.boundingSpinCircleManifold SpinManifold1.empty where
  W := orientedClosedDiskTwo
  spinW := diskSpinStructure
  leftCollar := diskTwoBoundaryCollar
  rightCollar := BoundaryCollar.empty
  disjoint_collars := disjoint_empty _
  boundary_eq := by
    change ((𝓡 1).prod (𝓡∂ 1)).boundary ClosedDiskTwo = _
    rw [boundary_closedDiskTwo]; ext w; constructor
    · intro h1; refine Or.inl ⟨⟨w.1, by simpa [Metric.mem_sphere, dist_zero_right] using h1⟩, diskTwoBoundaryCollar_bdy _⟩
    · rintro (⟨z, hz⟩ | ⟨e, _⟩)
      · let z' : SmoothSphere 1 := z
        have hz' : diskTwoBoundaryCollar.bdy z' = w := hz
        rw [← hz', diskTwoBoundaryCollar_bdy]; exact norm_eq_of_mem_sphere z'
      · exact e.elim
  left_orient := isOrientPreservingCollar_diskTwoBoundaryCollar
  right_orient := fun _ heM ↦ heM.elim
  left_spin := ⟨diskSpinStructure_restrictLeft_iso⟩
  right_spin := ⟨emptySpinIso⟩

end SpinBordism1

end SymmetryPhysics.Topology.GeometricBordism
