/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.CoverParamLift

/-!
# Seam Double-Cover Matching

For collar-gluing data `D : GluingData (𝓡 1) ∞ N W₁ W₂` and 2-dimensional spin structures `Q₁`,
`Q₂` equipped with a boundary isomorphism
`φ : SpinStructure1Iso (Q₁.restrictRight D.c₁) (Q₂.restrictLeft D.c₂)`, extends `φ` uniquely to
a continuous deck-equivariant bijection `seamMatch : Q₁Seam D Q₁ → Q₂Seam D Q₂` covering the
matching of unit tangent rays along the seam.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

section SeamMatch

variable {N W₁ W₂ : Type u}
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
  [TopologicalSpace W₁] [T2Space W₁] [CompactSpace W₁] [ChartedSpace H2 W₁] [IsManifold J2 ∞ W₁]
  [TopologicalSpace W₂] [T2Space W₂] [CompactSpace W₂] [ChartedSpace H2 W₂] [IsManifold J2 ∞ W₂]
  (D : GluingData (𝓡 1) ∞ N W₁ W₂) (Q₁ : SpinStructure2.{u} W₁) (Q₂ : SpinStructure2.{u} W₂)
  (φ : SpinStructure1Iso (Q₁.restrictRight D.c₁) (Q₂.restrictLeft D.c₂))

private def invUT₁ : Set.range (pushUT D.ι₁) → UnitTangentBundle2 W₁ :=
  (Equiv.ofInjective (pushUT D.ι₁) (injective_pushUT_ι₁ D)).symm

private def invUT₂ : Set.range (pushUT D.ι₂) → UnitTangentBundle2 W₂ :=
  (Equiv.ofInjective (pushUT D.ι₂) (injective_pushUT_ι₂ D)).symm

omit [T2Space N] [CompactSpace W₂] in
private lemma continuous_invUT₁ : Continuous (invUT₁ D) :=
  (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective (pushUT D.ι₁) (injective_pushUT_ι₁ D))
    (Continuous.subtype_mk (continuous_pushUT_ι₁ D) _)).continuous_symm

omit [T2Space N] [CompactSpace W₁] in
private lemma continuous_invUT₂ : Continuous (invUT₂ D) :=
  (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective (pushUT D.ι₂) (injective_pushUT_ι₂ D))
    (Continuous.subtype_mk (continuous_pushUT_ι₂ D) _)).continuous_symm

private def seamFiberMap (x₀ : N) (p : (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source × ℝ) :
    UnitTangentBundle2 D.GluedManifold :=
  pushUT (D.seamInvFun x₀) (((unitTangentCore (N × EuclideanHalfSpace 1)).localTriv
    (achart H2 (x₀, halfOne))).toOpenPartialHomeomorph.symm ((p.1.1, halfOne), seamCircleLoop p.2))

omit [T2Space N] [CompactSpace N] [T2Space W₁] [CompactSpace W₁] [T2Space W₂] [CompactSpace W₂] in
private lemma seamFiberMap_baseProj (x₀ : N) (p : (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source × ℝ) :
    (seamFiberMap D x₀ p).proj = D.ι₁ (D.c₁.bdy p.1.1) := by
  let triv := (unitTangentCore (N × EuclideanHalfSpace 1)).localTriv (achart H2 (x₀, halfOne))
  have hbp : (triv.toOpenPartialHomeomorph.symm ((p.1.1, halfOne), seamCircleLoop p.2)).proj = (p.1.1, halfOne) :=
    triv.proj_symm_apply' ⟨p.1.2, mem_univ _⟩
  change D.seamInvFun x₀ (triv.toOpenPartialHomeomorph.symm ((p.1.1, halfOne), seamCircleLoop p.2)).proj = D.ι₁ (D.c₁.bdy p.1.1)
  rw [hbp]
  rcases D.seamInvFun_of_le x₀ (p := (p.1.1, halfOne)) (by change (0 : ℝ) < 1; norm_num) (le_refl 1) with ⟨hlt, hEq⟩
  rw [hEq]; congr 1; apply congrArg D.c₁.val; apply Subtype.ext; refine Prod.ext rfl ?_
  ext i; rw [Subsingleton.elim i 0]; change max (1 - (1 : ℝ)) 0 = 0; norm_num

omit [T2Space N] [CompactSpace N] [T2Space W₁] [CompactSpace W₁] [T2Space W₂] [CompactSpace W₂] in
private lemma continuous_seamFiberMap (x₀ : N) : Continuous (seamFiberMap D x₀) := by
  let triv := (unitTangentCore (N × EuclideanHalfSpace 1)).localTriv (achart H2 (x₀, halfOne))
  have h1 : Continuous (fun p : (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source × ℝ ↦
      triv.toOpenPartialHomeomorph.symm ((p.1.1, halfOne), seamCircleLoop p.2)) :=
    (continuousOn_iff_continuous_domRestrict.mp triv.continuousOn_invFun).comp
      (Continuous.subtype_mk (((continuous_subtype_val.comp continuous_fst).prodMk continuous_const).prodMk
        (continuous_seamCircleLoop.comp continuous_snd)) fun p ↦ ⟨⟨p.1.2, mem_univ _⟩, mem_univ _⟩)
  exact (continuousOn_iff_continuous_domRestrict.mp (continuousOn_pushUT (isOpen_seamDomain N)
    (contMDiffOn_seamInvFun D x₀) (fun _ hp ↦ mfderiv_seamInvFun_injective D x₀ hp))).comp
    (Continuous.subtype_mk h1 fun p ↦ by
      have hbp : (triv.toOpenPartialHomeomorph.symm ((p.1.1, halfOne), seamCircleLoop p.2)).proj = (p.1.1, halfOne) :=
        triv.proj_symm_apply' ⟨p.1.2, mem_univ _⟩
      change (triv.toOpenPartialHomeomorph.symm ((p.1.1, halfOne), seamCircleLoop p.2)).proj ∈ seamDomain N
      rw [hbp]; exact mem_seamDomain_halfOne p.1.1)

omit [T2Space N] [CompactSpace N] [T2Space W₁] [CompactSpace W₁] [T2Space W₂] [CompactSpace W₂] in
private lemma seamFiberMap_zero (x₀ : N) (x : (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source) :
    seamFiberMap D x₀ (x, 0) = pushUT D.ι₁ (collarInwardSection D.c₁ x.1) := by
  rw [pushUT_ι₁_collarInward D x₀ x.1]; unfold seamFiberMap; congr 1; rw [seamCircleLoop_zero]
  let triv := (unitTangentCore (N × EuclideanHalfSpace 1)).localTriv (achart H2 (x₀, halfOne))
  have hbp : (triv.toOpenPartialHomeomorph.symm ((x.1, halfOne), seamUnitNeg)).proj = (x.1, halfOne) :=
    triv.proj_symm_apply' ⟨x.2, mem_univ _⟩
  refine Bundle.TotalSpace.ext hbp (heq_of_eq ?_)
  change actUnit ((tangentBundleCore J2 (N × EuclideanHalfSpace 1)).coordChange
    (achart H2 (x₀, halfOne)) (achart H2 (x.1, halfOne)) (x.1, halfOne)) seamUnitNeg = seamUnitNeg
  let e0 := chartAt (EuclideanSpace ℝ (Fin 1)) x₀
  let ex := chartAt (EuclideanSpace ℝ (Fin 1)) x.1
  let tr := (e0.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))).symm.trans
    (ex.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)))
  have hch_eq : (J2 ∘ tr ∘ J2.symm) =ᶠ[𝓝[range J2]
      J2 (e0 x.1, halfOne)] fun v : E2 ↦ ((e0.symm.trans ex) v.1, (1 : ℝ) • v.2) := by
    let p0 : H2 := (e0 x.1, halfOne)
    have hp0 : p0 ∈ tr.source :=
      ⟨⟨e0.map_source x.2, mem_univ _⟩,
       ⟨by change e0.symm (e0 x.1) ∈ ex.source; rw [e0.left_inv x.2]; exact mem_chart_source _ _, mem_univ _⟩⟩
    have hO : IsOpen (J2.symm ⁻¹' tr.source) := tr.open_source.preimage J2.continuous_symm
    have hxO : J2 p0 ∈ J2.symm ⁻¹' tr.source := by
      show J2.symm (J2 p0) ∈ tr.source
      rw [J2.left_inv p0]
      exact hp0
    filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds hxO)] with v ⟨hv_rg, _⟩
    obtain ⟨hv1', hv2', _⟩ := J2_symm_eq_of_mem_range hv_rg
    refine Prod.ext (by change ex (e0.symm (J2.symm v).1) = ex (e0.symm v.1); rw [hv1'])
      (by ext i; rw [Subsingleton.elim i 0]; change (J2.symm v).2.1 0 = 1 * v.2 0; rw [hv2', one_mul])
  have hfd := fderivWithin_J2_prod_diag (mem_range_self ((e0 x.1, halfOne) : H2))
    (hasFDerivAt_of_contMDiffOn_1D (e0.symm.trans ex).open_source
      (deriv1_chartTrans_contMDiff (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))
        (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _)))
      ⟨e0.map_source x.2, by change e0.symm (e0 x.1) ∈ ex.source; rw [e0.left_inv x.2]; exact mem_chart_source _ _⟩)
    (hasFDerivAt_smul_fin1 1 _) hch_eq
  have hcc : (tangentBundleCore J2 (N × EuclideanHalfSpace 1)).coordChange
      (achart H2 (x₀, halfOne)) (achart H2 (x.1, halfOne)) (x.1, halfOne) =
      prodMapDiag (deriv1 (e0.symm.trans ex) (e0 x.1)) 1 := hfd
  rw [hcc, actUnit_prodMapDiag]; unfold diagRayAct
  have h0 : seamUnitNeg.1 0 = 0 := by rw [seamUnitNeg_val]; simp
  have h1 : WithLp.toLp 2 ![deriv1 (e0.symm.trans ex) (e0 x.1) * seamUnitNeg.1 0, (1 : ℝ) * seamUnitNeg.1 1] = seamUnitNeg.1 := by
    ext i; fin_cases i <;> simp [h0]
  rw [h1]; exact normalizeR2_unit seamUnitNeg

omit [T2Space N] [CompactSpace N] [T2Space W₁] [CompactSpace W₁] [T2Space W₂] [CompactSpace W₂] in
private lemma seamFiberMap_loop_eq {x₀ : N} {x : (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source}
    {t₁ t₂ : ℝ} (h : seamFiberMap D x₀ (x, t₁) = seamFiberMap D x₀ (x, t₂)) :
    seamCircleLoop t₁ = seamCircleLoop t₂ := by
  let triv := (unitTangentCore (N × EuclideanHalfSpace 1)).localTriv (achart H2 (x₀, halfOne))
  have hbp1 : (triv.toOpenPartialHomeomorph.symm ((x.1, halfOne), seamCircleLoop t₁)).proj = (x.1, halfOne) :=
    triv.proj_symm_apply' ⟨x.2, mem_univ _⟩
  have hbp2 : (triv.toOpenPartialHomeomorph.symm ((x.1, halfOne), seamCircleLoop t₂)).proj = (x.1, halfOne) :=
    triv.proj_symm_apply' ⟨x.2, mem_univ _⟩
  have htr_eq : triv.toOpenPartialHomeomorph.symm ((x.1, halfOne), seamCircleLoop t₁) =
      triv.toOpenPartialHomeomorph.symm ((x.1, halfOne), seamCircleLoop t₂) := by
    have hact : actUnit (mfderiv J2 J2 (D.seamInvFun x₀) (x.1, halfOne) : E2 →L[ℝ] E2)
        (triv.toOpenPartialHomeomorph.symm ((x.1, halfOne), seamCircleLoop t₁)).2 =
        actUnit (mfderiv J2 J2 (D.seamInvFun x₀) (x.1, halfOne) : E2 →L[ℝ] E2)
        (triv.toOpenPartialHomeomorph.symm ((x.1, halfOne), seamCircleLoop t₂)).2 := by
      have hheq := (Bundle.TotalSpace.ext_iff.mp h).2
      have h1 : (seamFiberMap D x₀ (x, t₁)).2 = actUnit (mfderiv J2 J2 (D.seamInvFun x₀) (x.1, halfOne) : E2 →L[ℝ] E2)
          (triv.toOpenPartialHomeomorph.symm ((x.1, halfOne), seamCircleLoop t₁)).2 := by
        change actUnit (mfderiv J2 J2 (D.seamInvFun x₀) (triv.toOpenPartialHomeomorph.symm _).proj : E2 →L[ℝ] E2) _ = _
        rw [hbp1]
      have h2 : (seamFiberMap D x₀ (x, t₂)).2 = actUnit (mfderiv J2 J2 (D.seamInvFun x₀) (x.1, halfOne) : E2 →L[ℝ] E2)
          (triv.toOpenPartialHomeomorph.symm ((x.1, halfOne), seamCircleLoop t₂)).2 := by
        change actUnit (mfderiv J2 J2 (D.seamInvFun x₀) (triv.toOpenPartialHomeomorph.symm _).proj : E2 →L[ℝ] E2) _ = _
        rw [hbp2]
      exact h1.symm.trans ((eq_of_heq hheq).trans h2)
    exact Bundle.TotalSpace.ext (hbp1.trans hbp2.symm)
      (heq_of_eq (actUnit_injective (mfderiv_seamInvFun_injective D x₀ (mem_seamDomain_halfOne x.1)) hact))
  have h1 := congrArg (fun z ↦ (triv.toOpenPartialHomeomorph z).2) htr_eq
  rwa [triv.toOpenPartialHomeomorph.right_inv ⟨⟨x.2, mem_univ _⟩, mem_univ _⟩,
    triv.toOpenPartialHomeomorph.right_inv ⟨⟨x.2, mem_univ _⟩, mem_univ _⟩] at h1

omit [T2Space N] [CompactSpace N] [T2Space W₁] [CompactSpace W₁] [T2Space W₂] [CompactSpace W₂] in
private lemma seamFiberMap_surj_of_base {x₀ : N} {x : (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source}
    {z : UnitTangentBundle2 D.GluedManifold} (hz : z.proj = D.ι₁ (D.c₁.bdy x.1)) :
    ∃ t : Icc (0 : ℝ) (2 * Real.pi), seamFiberMap D x₀ (x, t.1) = z := by
  let triv := (unitTangentCore (N × EuclideanHalfSpace 1)).localTriv (achart H2 (x₀, halfOne))
  have hse : z.proj ∈ D.U_seam := hz ▸ Or.inl ⟨D.c₁.bdy x.1, D.c₁.bdy_mem_target x.1, rfl⟩
  have hz_eq : (pushUT (D.seamToFun x₀) z).proj = (x.1, halfOne) := by
    change D.seamToFun x₀ z.proj = (x.1, halfOne)
    rw [hz]; simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, dif_pos (D.c₁.bdy_mem_target x.1), D.c₁.symmVal_bdy]
    refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]; change max (1 - (0 : ℝ)) 0 = 1; norm_num
  let u : SmoothSphere 1 := (triv (pushUT (D.seamToFun x₀) z)).2
  obtain ⟨t, ht⟩ := (Set.ext_iff.mp seamCircleLoop_surj u).mpr (mem_univ u)
  refine ⟨t, ?_⟩
  have htu : seamCircleLoop t.1 = u := ht
  dsimp only [seamFiberMap]; rw [htu]
  have htr : triv.toOpenPartialHomeomorph.symm ((x.1, halfOne), u) = pushUT (D.seamToFun x₀) z := by
    have h1 : triv (pushUT (D.seamToFun x₀) z) = ((x.1, halfOne), u) := Prod.ext hz_eq rfl
    rw [← h1]
    exact triv.toOpenPartialHomeomorph.left_inv (by
      change (pushUT (D.seamToFun x₀) z).proj ∈ triv.baseSet; rw [hz_eq]; exact ⟨x.2, mem_univ _⟩)
  rw [htr]
  have hz_st : D.seamToFun x₀ z.proj = (x.1, halfOne) := hz_eq
  have h1 := ((contMDiffOn_seamToFun D x₀ _ hse).contMDiffAt (D.isOpen_U_seam.mem_nhds hse)).mdifferentiableAt (by simp)
  have h2 := ((contMDiffOn_seamInvFun D x₀ (D.seamToFun x₀ z.proj) (by rw [hz_st]; exact mem_seamDomain_halfOne x.1)).contMDiffAt
    ((isOpen_seamDomain N).mem_nhds (by rw [hz_st]; exact mem_seamDomain_halfOne x.1))).mdifferentiableAt (by simp)
  have hinv : D.seamInvFun x₀ ∘ D.seamToFun x₀ =ᶠ[𝓝 z.proj] id := by
    filter_upwards [D.isOpen_U_seam.mem_nhds hse] with q hq; exact (D.seamHomeo x₀).left_inv hq
  have hc : (mfderiv J2 J2 (D.seamInvFun x₀) (D.seamToFun x₀ z.proj)).comp (mfderiv J2 J2 (D.seamToFun x₀) z.proj) =
      ContinuousLinearMap.id ℝ (TangentSpace J2 z.proj) := by
    rw [← mfderiv_comp z.proj h2 h1, hinv.mfderiv_eq, mfderiv_id]
  have hinj_st : Injective (mfderiv J2 J2 (D.seamToFun x₀) z.proj) := fun v₁ v₂ h ↦ by
    have hv := fun v : TangentSpace J2 z.proj ↦ congrArg (fun L : TangentSpace J2 z.proj →L[ℝ] _ ↦ L v) hc
    exact (hv v₁).symm.trans ((congrArg (mfderiv J2 J2 (D.seamInvFun x₀) _) h).trans (hv v₂))
  rw [← pushUT_comp (z := z) h1 h2 hinj_st, pushUT_congr hinv, pushUT_id]

private def β₁ (x₀ : N) (p : (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source × ℝ) : UnitTangentBundle2 W₁ :=
  invUT₁ D ⟨seamFiberMap D x₀ p, (range_pushUT_ι₁ D).symm ▸ ⟨D.c₁.bdy p.1.1, (seamFiberMap_baseProj D x₀ p).symm⟩⟩

private def β₂ (x₀ : N) (p : (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source × ℝ) : UnitTangentBundle2 W₂ :=
  invUT₂ D ⟨seamFiberMap D x₀ p, (range_pushUT_ι₂ D).symm ▸ ⟨D.c₂.bdy p.1.1,
    ((seamFiberMap_baseProj D x₀ p).trans (D.ι₁_bdy_eq_ι₂_bdy p.1.1)).symm⟩⟩

omit [T2Space N] [CompactSpace N] [T2Space W₁] [CompactSpace W₁] [T2Space W₂] [CompactSpace W₂] in
private lemma pushUT_β₁ (x₀ : N) (p : (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source × ℝ) :
    pushUT D.ι₁ (β₁ D x₀ p) = seamFiberMap D x₀ p :=
  congrArg Subtype.val ((Equiv.ofInjective (pushUT D.ι₁) (injective_pushUT_ι₁ D)).apply_symm_apply _)

omit [T2Space N] [CompactSpace N] [T2Space W₁] [CompactSpace W₁] [T2Space W₂] [CompactSpace W₂] in
private lemma pushUT_β₂ (x₀ : N) (p : (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source × ℝ) :
    pushUT D.ι₂ (β₂ D x₀ p) = seamFiberMap D x₀ p :=
  congrArg Subtype.val ((Equiv.ofInjective (pushUT D.ι₂) (injective_pushUT_ι₂ D)).apply_symm_apply _)

omit [T2Space N] [CompactSpace N] [T2Space W₁] [CompactSpace W₁] [T2Space W₂] [CompactSpace W₂] in
private lemma β₁_zero (x₀ : N) (x : (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source) :
    β₁ D x₀ (x, 0) = collarInwardSection D.c₁ x.1 :=
  injective_pushUT_ι₁ D ((pushUT_β₁ D x₀ (x, 0)).trans (seamFiberMap_zero D x₀ x))

omit [T2Space N] [CompactSpace N] [T2Space W₁] [CompactSpace W₁] [T2Space W₂] [CompactSpace W₂] in
private lemma β₂_zero (x₀ : N) (x : (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source) :
    β₂ D x₀ (x, 0) = collarOutwardSection D.c₂ x.1 :=
  injective_pushUT_ι₂ D ((pushUT_β₂ D x₀ (x, 0)).trans
    ((seamFiberMap_zero D x₀ x).trans (pushUT_ι₁_collarInward_eq_pushUT_ι₂_collarOutward D x.1)))

private lemma exists_local_seamMatch (x₀ : N) :
    ∃ (U : Set N) (_ : IsOpen U) (_ : x₀ ∈ U)
      (ψ : {q₁ : Q₁.toCover.Total // (Q₁.toCover.proj q₁).proj ∈ D.c₁.bdy '' U} → Q₂.toCover.Total),
      Continuous ψ ∧
      (∀ q, pushUT D.ι₂ (Q₂.toCover.proj (ψ q)) = pushUT D.ι₁ (Q₁.toCover.proj q.1)) ∧
      (∀ (x : N) (hx : x ∈ U) (q₁ : Q₁.toCover.Total) (h : collarInwardSection D.c₁ x = Q₁.toCover.proj q₁),
        ψ ⟨q₁, ⟨x, hx, congrArg Bundle.TotalSpace.proj h⟩⟩ = (φ.toDiffeomorph ⟨(x, q₁), h⟩).1.2) := by
  let e0 := chartAt (EuclideanSpace ℝ (Fin 1)) x₀
  obtain ⟨q₁₀, hq₁₀⟩ := (Q₁.restrictRight D.c₁).proj_surjective x₀
  obtain ⟨_, U₀, s₀, _, _, hU₀o, hx₀U₀, _, _, hU₀, _, hs₀⟩ := (Q₁.restrictRight D.c₁).evenlyCoveredAt q₁₀
  rw [hq₁₀] at hx₀U₀
  let V₀ : Set e0.source := Subtype.val ⁻¹' U₀
  have hV₀o : IsOpen V₀ := hU₀o.preimage continuous_subtype_val
  have hs0_c : Continuous (fun x : V₀ ↦ s₀ x.1.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hs₀.continuousOn).comp
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) fun x ↦ x.2)
  have hβ₁_cont : Continuous (β₁ D x₀) :=
    (continuous_invUT₁ D).comp (Continuous.subtype_mk (continuous_seamFiberMap D x₀) _)
  have hβ₂_cont : Continuous (β₂ D x₀) :=
    (continuous_invUT₂ D).comp (Continuous.subtype_mk (continuous_seamFiberMap D x₀) _)
  obtain ⟨W₁', hW₁o, hx₀W₁, hW₁V, Γ₁, hΓ₁_cont, hΓ₁_0, hΓ₁_proj⟩ :=
    exists_param_path_lift Q₁.toCover hβ₁_cont hV₀o (show (⟨x₀, mem_chart_source _ x₀⟩ : e0.source) ∈ V₀ from hx₀U₀)
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ((continuous_snd.comp continuous_subtype_val).comp hs0_c)
      (fun x ↦ by
        rw [β₁_zero D x₀ x.1]
        have h1 : (s₀ x.1.1).1.1 = x.1.1 := (hU₀ _ x.2).2
        have h2 : collarInwardSection D.c₁ (s₀ x.1.1).1.1 = Q₁.toCover.proj (s₀ x.1.1).1.2 := (s₀ x.1.1).2
        exact h2.symm.trans (congrArg (collarInwardSection D.c₁) h1))
  obtain ⟨W₂', hW₂o, hx₀W₂, hW₂V, Γ₂, hΓ₂_cont, hΓ₂_0, hΓ₂_proj⟩ :=
    exists_param_path_lift Q₂.toCover hβ₂_cont hV₀o (show (⟨x₀, mem_chart_source _ x₀⟩ : e0.source) ∈ V₀ from hx₀U₀)
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      ((continuous_snd.comp continuous_subtype_val).comp (φ.toDiffeomorph.continuous.comp hs0_c))
      (fun x ↦ by
        rw [β₂_zero D x₀ x.1]
        have h1 : (φ.toDiffeomorph (s₀ x.1.1)).1.1 = x.1.1 := (φ.proj_comp (s₀ x.1.1)).trans (hU₀ _ x.2).2
        have h2 : collarOutwardSection D.c₂ (φ.toDiffeomorph (s₀ x.1.1)).1.1 = Q₂.toCover.proj (φ.toDiffeomorph (s₀ x.1.1)).1.2 :=
          (φ.toDiffeomorph (s₀ x.1.1)).2
        exact h2.symm.trans (congrArg (collarOutwardSection D.c₂) h1))
  let Wset : Set N := Subtype.val '' (W₁' ∩ W₂')
  have hWopen : IsOpen Wset := e0.open_source.isOpenMap_subtype_val _ (hW₁o.inter hW₂o)
  obtain ⟨K, hKc, hK_int, hKW⟩ := exists_compact_subset hWopen ⟨⟨x₀, mem_chart_source _ x₀⟩, ⟨hx₀W₁, hx₀W₂⟩, rfl⟩
  have hK_src : ∀ x : K, x.1 ∈ e0.source := fun x ↦ (hKW x.2).choose_spec.2 ▸ (hKW x.2).choose.2
  let toE0 : K → e0.source := fun x ↦ ⟨x.1, hK_src x⟩
  have htoE0_eq : ∀ x : K, toE0 x = (hKW x.2).choose := fun x ↦ Subtype.ext (hKW x.2).choose_spec.2.symm
  have hKW1 : ∀ x : K, toE0 x ∈ W₁' := fun x ↦ (htoE0_eq x).symm ▸ (hKW x.2).choose_spec.1.1
  have hKW2 : ∀ x : K, toE0 x ∈ W₂' := fun x ↦ (htoE0_eq x).symm ▸ (hKW x.2).choose_spec.1.2
  have hmono1 : ∀ x : K, Γ₁ (⟨toE0 x, hKW1 x⟩, ⟨2 * Real.pi, by positivity, le_rfl⟩) =
      Q₁.toCover.deck (Γ₁ (⟨toE0 x, hKW1 x⟩, ⟨0, le_rfl, by positivity⟩)) := fun x ↦ by
    have himg : (fun t ↦ β₁ D x₀ (toE0 x, t)) '' Icc 0 (2 * Real.pi) = {z : UnitTangentBundle2 W₁ | z.proj = D.c₁.bdy x.1} := by
      ext z; constructor
      · rintro ⟨t, _, rfl⟩; exact D.ι₁_injective ((congrArg Bundle.TotalSpace.proj (pushUT_β₁ D x₀ (toE0 x, t))).trans (seamFiberMap_baseProj D x₀ _))
      · intro hz
        obtain ⟨t, ht⟩ := seamFiberMap_surj_of_base D (x₀ := x₀) (x := toE0 x) (z := pushUT D.ι₁ z)
          (by change D.ι₁ z.proj = D.ι₁ (D.c₁.bdy x.1); rw [hz])
        exact ⟨t.1, t.2, injective_pushUT_ι₁ D ((pushUT_β₁ D x₀ _).trans ht)⟩
    have hper : β₁ D x₀ (toE0 x, 2 * Real.pi) = β₁ D x₀ (toE0 x, 0) :=
      injective_pushUT_ι₁ D ((pushUT_β₁ D x₀ _).trans
        ((show seamFiberMap D x₀ (toE0 x, 2 * Real.pi) = seamFiberMap D x₀ (toE0 x, 0) by
          unfold seamFiberMap; rw [seamCircleLoop_two_pi]).trans (pushUT_β₁ D x₀ _).symm))
    refine monodromy_deck_of_connected Q₁.toCover
      (fun t₁ ht₁ t₂ ht₂ h ↦ seamCircleLoop_injOn ht₁ ht₂
        (seamFiberMap_loop_eq D ((pushUT_β₁ D x₀ _).symm.trans ((congrArg (pushUT D.ι₁) h).trans (pushUT_β₁ D x₀ _)))))
      hper (himg.symm ▸ Q₁.fiber_connected (D.c₁.bdy x.1))
      (hΓ₁_cont.comp (continuous_const.prodMk continuous_id)) (fun t ↦ hΓ₁_proj _)
  have hmono2 : ∀ x : K, Γ₂ (⟨toE0 x, hKW2 x⟩, ⟨2 * Real.pi, by positivity, le_rfl⟩) =
      Q₂.toCover.deck (Γ₂ (⟨toE0 x, hKW2 x⟩, ⟨0, le_rfl, by positivity⟩)) := fun x ↦ by
    have himg : (fun t ↦ β₂ D x₀ (toE0 x, t)) '' Icc 0 (2 * Real.pi) = {z : UnitTangentBundle2 W₂ | z.proj = D.c₂.bdy x.1} := by
      ext z; constructor
      · rintro ⟨t, _, rfl⟩
        exact D.ι₂_injective ((congrArg Bundle.TotalSpace.proj (pushUT_β₂ D x₀ (toE0 x, t))).trans
          ((seamFiberMap_baseProj D x₀ _).trans (D.ι₁_bdy_eq_ι₂_bdy x.1)))
      · intro hz
        obtain ⟨t, ht⟩ := seamFiberMap_surj_of_base D (x₀ := x₀) (x := toE0 x) (z := pushUT D.ι₂ z)
          (by change D.ι₂ z.proj = D.ι₁ (D.c₁.bdy x.1); rw [hz, D.ι₁_bdy_eq_ι₂_bdy])
        exact ⟨t.1, t.2, injective_pushUT_ι₂ D ((pushUT_β₂ D x₀ _).trans ht)⟩
    have hper : β₂ D x₀ (toE0 x, 2 * Real.pi) = β₂ D x₀ (toE0 x, 0) :=
      injective_pushUT_ι₂ D ((pushUT_β₂ D x₀ _).trans
        ((show seamFiberMap D x₀ (toE0 x, 2 * Real.pi) = seamFiberMap D x₀ (toE0 x, 0) by
          unfold seamFiberMap; rw [seamCircleLoop_two_pi]).trans (pushUT_β₂ D x₀ _).symm))
    refine monodromy_deck_of_connected Q₂.toCover
      (fun t₁ ht₁ t₂ ht₂ h ↦ seamCircleLoop_injOn ht₁ ht₂
        (seamFiberMap_loop_eq D ((pushUT_β₂ D x₀ _).symm.trans ((congrArg (pushUT D.ι₂) h).trans (pushUT_β₂ D x₀ _)))))
      hper (himg.symm ▸ Q₂.fiber_connected (D.c₂.bdy x.1))
      (hΓ₂_cont.comp (continuous_const.prodMk continuous_id)) (fun t ↦ hΓ₂_proj _)
  let Q1K := {q₁ : Q₁.toCover.Total // (Q₁.toCover.proj q₁).proj ∈ D.c₁.bdy '' K}
  let π₁ : (K × Icc (0 : ℝ) (2 * Real.pi)) × Bool → Q1K := fun ⟨⟨x, t⟩, b⟩ ↦
    ⟨if b then Γ₁ (⟨toE0 x, hKW1 x⟩, t) else Q₁.toCover.deck (Γ₁ (⟨toE0 x, hKW1 x⟩, t)), by
      refine ⟨x.1, x.2, ?_⟩
      have hb : (β₁ D x₀ (toE0 x, t.1)).proj = D.c₁.bdy x.1 :=
        D.ι₁_injective ((congrArg Bundle.TotalSpace.proj (pushUT_β₁ D x₀ _)).trans (seamFiberMap_baseProj D x₀ _))
      split_ifs <;> [rw [hΓ₁_proj, hb]; rw [Q₁.toCover.proj_deck, hΓ₁_proj, hb]]⟩
  let π₂ : (K × Icc (0 : ℝ) (2 * Real.pi)) × Bool → Q₂.toCover.Total := fun ⟨⟨x, t⟩, b⟩ ↦
    if b then Γ₂ (⟨toE0 x, hKW2 x⟩, t) else Q₂.toCover.deck (Γ₂ (⟨toE0 x, hKW2 x⟩, t))
  have hπ₁_proj : ∀ p : (K × Icc (0 : ℝ) (2 * Real.pi)) × Bool,
      pushUT D.ι₁ (Q₁.toCover.proj (π₁ p).1) = seamFiberMap D x₀ (toE0 p.1.1, p.1.2.1) := by
    rintro ⟨⟨x, t⟩, b⟩; dsimp only [π₁]; split_ifs
    · rw [hΓ₁_proj, pushUT_β₁]
    · rw [Q₁.toCover.proj_deck, hΓ₁_proj, pushUT_β₁]
  have hπ₂_proj : ∀ p : (K × Icc (0 : ℝ) (2 * Real.pi)) × Bool,
      pushUT D.ι₂ (Q₂.toCover.proj (π₂ p)) = seamFiberMap D x₀ (toE0 p.1.1, p.1.2.1) := by
    rintro ⟨⟨x, t⟩, b⟩; dsimp only [π₂]; split_ifs
    · rw [hΓ₂_proj, pushUT_β₂]
    · rw [Q₂.toCover.proj_deck, hΓ₂_proj, pushUT_β₂]
  have hπ₁_cont : Continuous π₁ := by
    have hG1 : Continuous (fun p : K × Icc (0 : ℝ) (2 * Real.pi) ↦ Γ₁ (⟨toE0 p.1, hKW1 p.1⟩, p.2)) :=
      hΓ₁_cont.comp (((Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _).comp continuous_fst).prodMk continuous_snd)
    refine Continuous.subtype_mk ?_ _
    exact continuous_prod_of_discrete_right.mpr fun | true => hG1 | false => Q₁.toCover.continuous_deck.comp hG1
  have hπ₂_cont : Continuous π₂ := by
    have hG2 : Continuous (fun p : K × Icc (0 : ℝ) (2 * Real.pi) ↦ Γ₂ (⟨toE0 p.1, hKW2 p.1⟩, p.2)) :=
      hΓ₂_cont.comp (((Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _).comp continuous_fst).prodMk continuous_snd)
    exact continuous_prod_of_discrete_right.mpr fun | true => hG2 | false => Q₂.toCover.continuous_deck.comp hG2
  have hπ₁_surj : Surjective π₁ := fun ⟨q₁, ⟨x, hxK, hxq⟩⟩ ↦ by
    obtain ⟨t, ht⟩ := seamFiberMap_surj_of_base D (x₀ := x₀) (x := toE0 ⟨x, hxK⟩) (z := pushUT D.ι₁ (Q₁.toCover.proj q₁))
      (by change D.ι₁ (Q₁.toCover.proj q₁).proj = D.ι₁ (D.c₁.bdy x); rw [hxq])
    have hβ_eq : β₁ D x₀ (toE0 ⟨x, hxK⟩, t.1) = Q₁.toCover.proj q₁ := injective_pushUT_ι₁ D ((pushUT_β₁ D x₀ _).trans ht)
    rcases Q₁.toCover.fiber_two (Γ₁ (⟨toE0 ⟨x, hxK⟩, hKW1 ⟨x, hxK⟩⟩, t)) q₁ ((hΓ₁_proj _).trans hβ_eq) with hEq | hEq
    · exact ⟨⟨⟨⟨x, hxK⟩, t⟩, true⟩, Subtype.ext (by simpa [π₁] using hEq.symm)⟩
    · exact ⟨⟨⟨⟨x, hxK⟩, t⟩, false⟩, Subtype.ext (by simpa [π₁] using hEq.symm)⟩
  have hrespect : ∀ a b, π₁ a = π₁ b → π₂ a = π₂ b := by
    rintro ⟨⟨x₁, t₁⟩, b₁⟩ ⟨⟨x₂, t₂⟩, b₂⟩ hEq
    have hEq_val := congrArg Subtype.val hEq
    have hx_eq : x₁ = x₂ := Subtype.ext <| D.c₁.bdy_injective <| D.ι₁_injective <| by
      have h1 := (congrArg Bundle.TotalSpace.proj (hπ₁_proj ((x₁, t₁), b₁))).trans (seamFiberMap_baseProj D x₀ _)
      have h2 := (congrArg Bundle.TotalSpace.proj (hπ₁_proj ((x₂, t₂), b₂))).trans (seamFiberMap_baseProj D x₀ _)
      rw [← h1, ← h2, hEq_val]
    subst hx_eq
    have hcl : seamCircleLoop t₁.1 = seamCircleLoop t₂.1 :=
      seamFiberMap_loop_eq D ((hπ₁_proj ((x₁, t₁), b₁)).symm.trans
        ((congrArg (fun p : Q1K ↦ pushUT D.ι₁ (Q₁.toCover.proj p.1)) hEq).trans (hπ₁_proj ((x₁, t₂), b₂))))
    have ht_cases : t₁ = t₂ ∨ (t₁.1 = 0 ∧ t₂.1 = 2 * Real.pi) ∨ (t₁.1 = 2 * Real.pi ∧ t₂.1 = 0) := by
      by_cases h1 : t₁.1 = 2 * Real.pi
      · by_cases h2 : t₂.1 = 2 * Real.pi
        · exact Or.inl (Subtype.ext (h1.trans h2.symm))
        · exact Or.inr (Or.inr ⟨h1, (seamCircleLoop_injOn ⟨le_rfl, by positivity⟩ ⟨t₂.2.1, lt_of_le_of_ne t₂.2.2 h2⟩
            (seamCircleLoop_two_pi.symm.trans ((congrArg seamCircleLoop h1).symm.trans hcl))).symm⟩)
      · by_cases h2 : t₂.1 = 2 * Real.pi
        · exact Or.inr (Or.inl ⟨(seamCircleLoop_injOn ⟨le_rfl, by positivity⟩ ⟨t₁.2.1, lt_of_le_of_ne t₁.2.2 h1⟩
            (seamCircleLoop_two_pi.symm.trans ((congrArg seamCircleLoop h2).symm.trans hcl.symm))).symm, h2⟩)
        · exact Or.inl (Subtype.ext (seamCircleLoop_injOn ⟨t₁.2.1, lt_of_le_of_ne t₁.2.2 h1⟩
            ⟨t₂.2.1, lt_of_le_of_ne t₂.2.2 h2⟩ hcl))
    rcases ht_cases with rfl | ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
    · cases b₁ <;> cases b₂ <;> first | rfl | exact (Q₁.toCover.deck_ne _ hEq_val).elim | exact (Q₁.toCover.deck_ne _ hEq_val.symm).elim
    · have ht1' : t₁ = ⟨0, le_rfl, by positivity⟩ := Subtype.ext ht1
      have ht2' : t₂ = ⟨2 * Real.pi, by positivity, le_rfl⟩ := Subtype.ext ht2
      subst ht1'; subst ht2'; cases b₁ <;> cases b₂
      · simp only [π₁, Bool.false_eq_true, ↓reduceIte, hmono1 x₁, Q₁.toCover.deck_deck] at hEq_val
        exact (Q₁.toCover.deck_ne _ hEq_val).elim
      · simp [π₂, hmono2 x₁]
      · simp [π₂, hmono2 x₁, Q₂.toCover.deck_deck]
      · simp only [π₁, ↓reduceIte, hmono1 x₁] at hEq_val
        exact (Q₁.toCover.deck_ne _ hEq_val.symm).elim
    · have ht1' : t₁ = ⟨2 * Real.pi, by positivity, le_rfl⟩ := Subtype.ext ht1
      have ht2' : t₂ = ⟨0, le_rfl, by positivity⟩ := Subtype.ext ht2
      subst ht1'; subst ht2'; cases b₁ <;> cases b₂
      · simp only [π₁, Bool.false_eq_true, ↓reduceIte, hmono1 x₁, Q₁.toCover.deck_deck] at hEq_val
        exact (Q₁.toCover.deck_ne _ hEq_val.symm).elim
      · simp [π₂, hmono2 x₁, Q₂.toCover.deck_deck]
      · simp [π₂, hmono2 x₁]
      · simp only [π₁, ↓reduceIte, hmono1 x₁] at hEq_val
        exact (Q₁.toCover.deck_ne _ hEq_val).elim
  let ψK : Q1K → Q₂.toCover.Total := fun q ↦ π₂ (hπ₁_surj q).choose
  have hψK_eq : ∀ a, ψK (π₁ a) = π₂ a := fun a ↦ hrespect _ a (hπ₁_surj (π₁ a)).choose_spec
  have hψK_cont : Continuous ψK := by
    have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
    rw [((hπ₁_cont.isClosedMap).isQuotientMap hπ₁_cont hπ₁_surj).continuous_iff]
    exact hπ₂_cont.congr fun a ↦ (hψK_eq a).symm
  let ιU : {q₁ : Q₁.toCover.Total // (Q₁.toCover.proj q₁).proj ∈ D.c₁.bdy '' interior K} → Q1K :=
    fun q ↦ ⟨q.1, image_mono interior_subset q.2⟩
  refine ⟨interior K, isOpen_interior, hK_int, ψK ∘ ιU, hψK_cont.comp (Continuous.subtype_mk continuous_subtype_val _), ?_, ?_⟩
  · intro q
    obtain ⟨p, hp⟩ := hπ₁_surj (ιU q)
    change pushUT D.ι₂ (Q₂.toCover.proj (ψK (ιU q))) = _
    rw [← hp, hψK_eq, hπ₂_proj, ← hπ₁_proj]; exact congrArg (fun a : Q1K ↦ pushUT D.ι₁ (Q₁.toCover.proj a.1)) hp
  · intro x hxU q₁ hq
    let xK : K := ⟨x, interior_subset hxU⟩
    let t0 : Icc (0 : ℝ) (2 * Real.pi) := ⟨0, le_rfl, by positivity⟩
    have hq_eq : (s₀ x).1.1 = x := (hU₀ _ (hW₁V (hKW1 xK))).2
    have h1_0 : Γ₁ (⟨toE0 xK, hKW1 xK⟩, t0) = (s₀ x).1.2 := hΓ₁_0 _
    have h2_0 : Γ₂ (⟨toE0 xK, hKW2 xK⟩, t0) = (φ.toDiffeomorph (s₀ x)).1.2 := hΓ₂_0 _
    rcases (Q₁.restrictRight D.c₁).fiber_two (s₀ x) ⟨(x, q₁), hq⟩ hq_eq with hs_eq | hs_eq
    · have hπ1 : π₁ ((xK, t0), true) = ιU ⟨q₁, ⟨x, hxU, congrArg Bundle.TotalSpace.proj hq⟩⟩ :=
        Subtype.ext (by simp only [π₁, ↓reduceIte, h1_0]; exact (congrArg (fun p ↦ p.1.2) hs_eq).symm)
      exact (congrArg ψK hπ1.symm).trans ((hψK_eq ((xK, t0), true)).trans (by simp only [π₂, ↓reduceIte, h2_0, hs_eq]))
    · have hπ1 : π₁ ((xK, t0), false) = ιU ⟨q₁, ⟨x, hxU, congrArg Bundle.TotalSpace.proj hq⟩⟩ :=
        Subtype.ext (by simp only [π₁, Bool.false_eq_true, ↓reduceIte, h1_0]; exact (congrArg (fun p ↦ p.1.2) hs_eq).symm)
      exact (congrArg ψK hπ1.symm).trans ((hψK_eq ((xK, t0), false)).trans
        (by simp only [π₂, Bool.false_eq_true, ↓reduceIte, h2_0, hs_eq]
            exact (congrArg (fun p : (Q₂.restrictLeft D.c₂).Total ↦ p.1.2) (SmoothDoubleCover.iso_map_deck φ (s₀ x))).symm))

/-- The seam restriction of `Q₁`. -/
abbrev Q₁Seam := {q₁ : Q₁.toCover.Total // (Q₁.toCover.proj q₁).proj ∈ Set.range D.c₁.bdy}
/-- The seam restriction of `Q₂`. -/
abbrev Q₂Seam := {q₂ : Q₂.toCover.Total // (Q₂.toCover.proj q₂).proj ∈ Set.range D.c₂.bdy}

omit [T2Space N] [CompactSpace N] [T2Space W₁] [CompactSpace W₁] [T2Space W₂] [CompactSpace W₂] in
private lemma local_seamMatch_unique {x : N} {f₁ f₂ : {q₁ : Q₁.toCover.Total // (Q₁.toCover.proj q₁).proj = D.c₁.bdy x} → Q₂.toCover.Total}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hp₁ : ∀ q, pushUT D.ι₂ (Q₂.toCover.proj (f₁ q)) = pushUT D.ι₁ (Q₁.toCover.proj q.1))
    (hp₂ : ∀ q, pushUT D.ι₂ (Q₂.toCover.proj (f₂ q)) = pushUT D.ι₁ (Q₁.toCover.proj q.1))
    (h0 : ∀ (q₁ : Q₁.toCover.Total) (h : collarInwardSection D.c₁ x = Q₁.toCover.proj q₁),
      f₁ ⟨q₁, (congrArg Bundle.TotalSpace.proj h).symm⟩ = f₂ ⟨q₁, (congrArg Bundle.TotalSpace.proj h).symm⟩) :
    f₁ = f₂ := by
  have : ConnectedSpace {q₁ : Q₁.toCover.Total // (Q₁.toCover.proj q₁).proj = D.c₁.bdy x} :=
    isConnected_iff_connectedSpace.mp (Q₁.fiber_connected (D.c₁.bdy x))
  obtain ⟨q₀, hq₀⟩ := Q₁.toCover.proj_surjective (collarInwardSection D.c₁ x)
  exact Q₂.toCover.lift_unique_on_connected hf₁ hf₂
    (fun q ↦ injective_pushUT_ι₂ D ((hp₁ q).trans (hp₂ q).symm))
    (x₀ := ⟨q₀, (congrArg Bundle.TotalSpace.proj hq₀.symm).symm⟩) (h0 q₀ hq₀.symm)

/-- Unique continuous deck-equivariant seam matching `Q₁|_{∂₁} → Q₂|_{∂₂}` extending `φ`. -/
def seamMatch (q : Q₁Seam D Q₁) : Q₂Seam D Q₂ :=
  let x := q.2.choose
  let hloc := exists_local_seamMatch D Q₁ Q₂ φ x
  let ψ := hloc.choose_spec.2.2.choose
  ⟨ψ ⟨q.1, ⟨x, hloc.choose_spec.2.1, q.2.choose_spec⟩⟩, by
    have hb := congrArg Bundle.TotalSpace.proj (hloc.choose_spec.2.2.choose_spec.2.1 ⟨q.1, ⟨x, hloc.choose_spec.2.1, q.2.choose_spec⟩⟩)
    have hb' : D.ι₂ (Q₂.toCover.proj (ψ ⟨q.1, ⟨x, hloc.choose_spec.2.1, q.2.choose_spec⟩⟩)).proj = D.ι₂ (D.c₂.bdy x) :=
      hb.trans ((congrArg D.ι₁ q.2.choose_spec.symm).trans (D.ι₁_bdy_eq_ι₂_bdy x))
    exact ⟨x, (D.ι₂_injective hb').symm⟩⟩

lemma seamMatch_eq_local (U : Set N) (ψ : {q₁ : Q₁.toCover.Total // (Q₁.toCover.proj q₁).proj ∈ D.c₁.bdy '' U} → Q₂.toCover.Total)
    (hψ_cont : Continuous ψ)
    (hψ_proj : ∀ q, pushUT D.ι₂ (Q₂.toCover.proj (ψ q)) = pushUT D.ι₁ (Q₁.toCover.proj q.1))
    (hψ_col : ∀ (x : N) (hx : x ∈ U) (q₁ : Q₁.toCover.Total) (h : collarInwardSection D.c₁ x = Q₁.toCover.proj q₁),
      ψ ⟨q₁, ⟨x, hx, congrArg Bundle.TotalSpace.proj h⟩⟩ = (φ.toDiffeomorph ⟨(x, q₁), h⟩).1.2)
    {q : Q₁Seam D Q₁} (hqU : (Q₁.toCover.proj q.1).proj ∈ D.c₁.bdy '' U) :
    (seamMatch D Q₁ Q₂ φ q).1 = ψ ⟨q.1, hqU⟩ := by
  let x := q.2.choose
  have hxq : D.c₁.bdy x = (Q₁.toCover.proj q.1).proj := q.2.choose_spec
  rcases hqU with ⟨y, hyU, hyq⟩
  have hxU : x ∈ U := (D.c₁.bdy_injective (hxq.trans hyq.symm)) ▸ hyU
  let hloc := exists_local_seamMatch D Q₁ Q₂ φ x
  let ψ₀ := hloc.choose_spec.2.2.choose
  have hfn := local_seamMatch_unique D Q₁ Q₂ (x := x)
    (f₁ := fun p ↦ ψ₀ ⟨p.1, ⟨x, hloc.choose_spec.2.1, p.2.symm⟩⟩)
    (f₂ := fun p ↦ ψ ⟨p.1, ⟨x, hxU, p.2.symm⟩⟩)
    (hloc.choose_spec.2.2.choose_spec.1.comp (Continuous.subtype_mk continuous_subtype_val _))
    (hψ_cont.comp (Continuous.subtype_mk continuous_subtype_val _))
    (fun _ ↦ hloc.choose_spec.2.2.choose_spec.2.1 _) (fun _ ↦ hψ_proj _)
    (fun q₁ h ↦ (hloc.choose_spec.2.2.choose_spec.2.2 x hloc.choose_spec.2.1 q₁ h).trans (hψ_col x hxU q₁ h).symm)
  exact congrFun hfn ⟨q.1, hxq.symm⟩

lemma continuous_seamMatch : Continuous (seamMatch D Q₁ Q₂ φ) := by
  refine continuous_iff_continuousAt.mpr fun q ↦ ?_
  let x₀ := q.2.choose
  obtain ⟨U, hUo, hx₀U, ψ, hψ_cont, hψ_proj, hψ_col⟩ := exists_local_seamMatch D Q₁ Q₂ φ x₀
  let O : Set (Q₁Seam D Q₁) := {p | (Q₁.toCover.proj p.1).proj ∈ D.c₁.bdy '' U}
  have hOo : IsOpen O := by
    have heq : O = (fun p : Q₁Seam D Q₁ ↦ (D.c₁.extendSymmVal (x₀, 0) (Q₁.toCover.proj p.1).proj).1) ⁻¹' U := by
      ext p; simp only [mem_preimage, mem_ofPred_eq, O]; rcases p.2 with ⟨x, hxp⟩
      rw [← hxp, D.c₁.extendSymmVal_of_mem _ (D.c₁.bdy_mem_target x), D.c₁.symmVal_bdy]
      exact ⟨fun ⟨y, hyU, hyx⟩ ↦ D.c₁.bdy_injective hyx ▸ hyU, fun hxU ↦ ⟨x, hxU, rfl⟩⟩
    rw [heq]
    exact hUo.preimage (continuous_fst.comp ((continuousOn_iff_continuous_domRestrict.mp
      (D.c₁.contMDiffOn_extendSymmVal (x₀, 0)).continuousOn).comp
      (Continuous.subtype_mk (UnitTangentBundle2.continuous_baseProj.comp
        (Q₁.toCover.continuous_proj.comp continuous_subtype_val)) fun p ↦ by
          rcases p.2 with ⟨x, hxp⟩; change (Q₁.toCover.proj p.1).proj ∈ D.c₁.target; rw [← hxp]; exact D.c₁.bdy_mem_target x)))
  have hqO : q ∈ O := ⟨x₀, hx₀U, q.2.choose_spec⟩
  have hsub_cont : ContinuousOn (seamMatch D Q₁ Q₂ φ) O := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont_rhs : Continuous (fun p : O ↦ (⟨ψ ⟨p.1.1, p.2⟩, by
        have hb := congrArg Bundle.TotalSpace.proj (hψ_proj ⟨p.1.1, p.2⟩)
        rcases p.1.2 with ⟨x, hxp⟩
        change D.ι₂ (Q₂.toCover.proj _).proj = D.ι₁ (Q₁.toCover.proj p.1.1).proj at hb
        rw [← hxp, D.ι₁_bdy_eq_ι₂_bdy] at hb; exact ⟨x, (D.ι₂_injective hb).symm⟩⟩ : Q₂Seam D Q₂)) :=
      Continuous.subtype_mk (hψ_cont.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)) _
    exact hcont_rhs.congr fun p ↦ (Subtype.ext (seamMatch_eq_local D Q₁ Q₂ φ U ψ hψ_cont hψ_proj hψ_col p.2)).symm
  exact hsub_cont.continuousAt (hOo.mem_nhds hqO)

lemma seamMatch_proj (q : Q₁Seam D Q₁) :
    pushUT D.ι₂ (Q₂.toCover.proj (seamMatch D Q₁ Q₂ φ q).1) = pushUT D.ι₁ (Q₁.toCover.proj q.1) := by
  let x₀ := q.2.choose
  obtain ⟨U, _, hx₀U, ψ, hψ_cont, hψ_proj, hψ_col⟩ := exists_local_seamMatch D Q₁ Q₂ φ x₀
  rw [seamMatch_eq_local D Q₁ Q₂ φ U ψ hψ_cont hψ_proj hψ_col ⟨x₀, hx₀U, q.2.choose_spec⟩]; exact hψ_proj _

lemma seamMatch_deck (q : Q₁Seam D Q₁) :
    (seamMatch D Q₁ Q₂ φ ⟨Q₁.toCover.deck q.1, by rw [Q₁.toCover.proj_deck]; exact q.2⟩).1 =
      Q₂.toCover.deck (seamMatch D Q₁ Q₂ φ q).1 := by
  let x := q.2.choose
  have hfn := local_seamMatch_unique D Q₁ Q₂ (x := x)
    (f₁ := fun p ↦ (seamMatch D Q₁ Q₂ φ ⟨Q₁.toCover.deck p.1, ⟨x, by rw [Q₁.toCover.proj_deck]; exact p.2.symm⟩⟩).1)
    (f₂ := fun p ↦ Q₂.toCover.deck (seamMatch D Q₁ Q₂ φ ⟨p.1, ⟨x, p.2.symm⟩⟩).1)
    ((continuous_subtype_val.comp (continuous_seamMatch D Q₁ Q₂ φ)).comp
      (Continuous.subtype_mk (Q₁.toCover.continuous_deck.comp continuous_subtype_val) _))
    (Q₂.toCover.continuous_deck.comp ((continuous_subtype_val.comp (continuous_seamMatch D Q₁ Q₂ φ)).comp
      (Continuous.subtype_mk continuous_subtype_val _)))
    (fun p ↦ by rw [seamMatch_proj, Q₁.toCover.proj_deck])
    (fun p ↦ by rw [Q₂.toCover.proj_deck, seamMatch_proj])
    (fun q₁ h ↦ by
      obtain ⟨U, _, hxU, ψ, hψ_cont, hψ_proj, hψ_col⟩ := exists_local_seamMatch D Q₁ Q₂ φ x
      have h1 := seamMatch_eq_local D Q₁ Q₂ φ U ψ hψ_cont hψ_proj hψ_col
        (q := ⟨Q₁.toCover.deck q₁, ⟨x, by rw [Q₁.toCover.proj_deck]; exact congrArg Bundle.TotalSpace.proj h⟩⟩)
        ⟨x, hxU, by rw [Q₁.toCover.proj_deck]; exact congrArg Bundle.TotalSpace.proj h⟩
      have h2 := seamMatch_eq_local D Q₁ Q₂ φ U ψ hψ_cont hψ_proj hψ_col
        (q := ⟨q₁, ⟨x, congrArg Bundle.TotalSpace.proj h⟩⟩) ⟨x, hxU, congrArg Bundle.TotalSpace.proj h⟩
      change (seamMatch D Q₁ Q₂ φ ⟨Q₁.toCover.deck q₁, _⟩).1 = Q₂.toCover.deck (seamMatch D Q₁ Q₂ φ ⟨q₁, _⟩).1
      rw [h1, h2, hψ_col x hxU (Q₁.toCover.deck q₁) (h.trans (Q₁.toCover.proj_deck q₁).symm), hψ_col x hxU q₁ h]
      exact congrArg (fun p : (Q₂.restrictLeft D.c₂).Total ↦ p.1.2) (SmoothDoubleCover.iso_map_deck φ ⟨(x, q₁), h⟩))
  exact congrFun hfn ⟨q.1, q.2.choose_spec.symm⟩

lemma seamMatch_bijective : Bijective (seamMatch D Q₁ Q₂ φ) := by
  refine ⟨fun q₁ q₂ h ↦ ?_, fun q₂ ↦ ?_⟩
  · have hp : Q₁.toCover.proj q₁.1 = Q₁.toCover.proj q₂.1 :=
      injective_pushUT_ι₁ D ((seamMatch_proj D Q₁ Q₂ φ q₁).symm.trans
        ((congrArg (fun p : Q₂Seam D Q₂ ↦ pushUT D.ι₂ (Q₂.toCover.proj p.1)) h).trans (seamMatch_proj D Q₁ Q₂ φ q₂)))
    rcases Q₁.toCover.fiber_two q₁.1 q₂.1 hp with hEq | hEq
    · exact Subtype.ext hEq.symm
    · exfalso
      have h2 : (seamMatch D Q₁ Q₂ φ q₂).1 = Q₂.toCover.deck (seamMatch D Q₁ Q₂ φ q₁).1 :=
        (congrArg (fun p : Q₁Seam D Q₁ ↦ (seamMatch D Q₁ Q₂ φ p).1)
          (Subtype.ext hEq : q₂ = ⟨Q₁.toCover.deck q₁.1, by rw [Q₁.toCover.proj_deck]; exact q₁.2⟩)).trans
          (seamMatch_deck D Q₁ Q₂ φ q₁)
      exact Q₂.toCover.deck_ne _ (h2.symm.trans (congrArg Subtype.val h.symm))
  · rcases q₂.2 with ⟨x, hxq⟩
    have hmem : pushUT D.ι₂ (Q₂.toCover.proj q₂.1) ∈ Set.range (pushUT D.ι₁) := by
      rw [range_pushUT_ι₁ D]
      exact ⟨D.c₁.bdy x, by change D.ι₁ (D.c₁.bdy x) = D.ι₂ (Q₂.toCover.proj q₂.1).proj; rw [D.ι₁_bdy_eq_ι₂_bdy, hxq]⟩
    rcases hmem with ⟨z₁, hz₁⟩
    obtain ⟨q₁, hq₁⟩ := Q₁.toCover.proj_surjective z₁
    have hq₁_bdy : (Q₁.toCover.proj q₁).proj ∈ Set.range D.c₁.bdy :=
      ⟨x, D.ι₁_injective (by rw [D.ι₁_bdy_eq_ι₂_bdy, hxq]; exact (congrArg Bundle.TotalSpace.proj (hq₁.symm ▸ hz₁)).symm)⟩
    have hp2 : Q₂.toCover.proj (seamMatch D Q₁ Q₂ φ ⟨q₁, hq₁_bdy⟩).1 = Q₂.toCover.proj q₂.1 :=
      injective_pushUT_ι₂ D ((seamMatch_proj D Q₁ Q₂ φ ⟨q₁, hq₁_bdy⟩).trans (hq₁.symm ▸ hz₁))
    rcases Q₂.toCover.fiber_two _ q₂.1 hp2 with hEq | hEq
    · exact ⟨⟨q₁, hq₁_bdy⟩, Subtype.ext hEq.symm⟩
    · exact ⟨⟨Q₁.toCover.deck q₁, by rw [Q₁.toCover.proj_deck]; exact hq₁_bdy⟩,
        Subtype.ext ((seamMatch_deck D Q₁ Q₂ φ ⟨q₁, hq₁_bdy⟩).trans hEq.symm)⟩

end SeamMatch

end SymmetryPhysics.Topology.GeometricBordism
