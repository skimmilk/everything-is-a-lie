/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismSlabSmooth
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.CP2OrientedEmbedding

/-!
# Oriented Smooth Atlas and Boundary Orientation on a 4D `SO`-Bordism Slab

Constructs the oriented smooth atlas on the compact 5-manifold with boundary `SlabMax B`
associated to any oriented 4D `ThetaBordism B` between `s` and `t`, and identifies its induced
boundary orientation:

1. `slabOrientedAtlas B : OrientedAtlas Model5Bdy (SlabMax B)` and
   `slabOrientedManifold B : OrientedCompactManifoldWithBoundary 4`.
2. `slabOrientedAtlas_boundary_orientation`: under `bordismBdyHomeo B : s.M ⊕ t.M ≃ₜ ∂(SlabMax B)`,
   the induced boundary orientation `orientedAtlasToIntManifoldOrientation (boundaryOrientedAtlas ...)`
   agrees with `(thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse` up to
   the global sign `(-1)^(m + 1)`.
3. `cp2_refl_slab_boundary_vanishing_witness`: concrete non-vacuous instantiation of
   `integralForm_firstPontryaginCurvatureForm_eq_zero_of_orientedBoundary` on the `ℂℙ²` cylinder.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix
open scoped Classical ContDiff BigOperators Matrix RealInnerProductSpace

namespace SymmetryPhysics.Topology.GeometricBordism
open PoincareDuality LocalEuclideanHomology IntegralCohomology Tubular PontryaginThom Tangential Theta

section SlabOrientedAtlas

variable {m N : ℕ} {hN : 4 + m ≤ N} {hN1 : 4 + m + 1 ≤ N}
  {s t : ThetaSingularManifold 4 m N hN (orientedStructure m N) PUnit.{1}}

/-- Canonical oriented smooth atlas on `SlabMax B`. -/
def slabOrientedAtlas (B : ThetaBordism hN1 s t) : OrientedAtlas Model5Bdy (SlabMax B) where
  ι := B.Slab
  chart z₀ := (chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) z₀).restr
    (exists_slab_const_sign_nhds B z₀).choose
  mem_atlas z₀ := restr_mem_maximalAtlas_slab B
    (subset_maximalAtlas (I := Model5Bdy) (n := ∞) (M := B.Slab) (chart_mem_atlas _ z₀))
  covers z := ⟨z, (exists_slab_const_sign_nhds B z).choose_spec.2.2.1 (exists_slab_const_sign_nhds B z).choose_spec.2.1,
    by rw [(exists_slab_const_sign_nhds B z).choose_spec.1.interior_eq]
       exact (exists_slab_const_sign_nhds B z).choose_spec.2.1⟩
  sign z₀ := slabDetSign B (chartAt _ z₀) z₀
  oriented z₁ z₂ p hp := by
    let U₁ := (exists_slab_const_sign_nhds B z₁).choose; let hU₁ := (exists_slab_const_sign_nhds B z₁).choose_spec
    let U₂ := (exists_slab_const_sign_nhds B z₂).choose; let hU₂ := (exists_slab_const_sign_nhds B z₂).choose_spec
    let c₁ := (chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) z₁).restr U₁
    let c₂ := (chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) z₂).restr U₂
    have hc₁ : c₁ ∈ maximalAtlas Model5Bdy ∞ B.Slab :=
      restr_mem_maximalAtlas_slab B (U := U₁)
        (subset_maximalAtlas (I := Model5Bdy) (n := ∞) (M := B.Slab) (chart_mem_atlas _ z₁))
    have hc₂ : c₂ ∈ maximalAtlas Model5Bdy ∞ B.Slab :=
      restr_mem_maximalAtlas_slab B (U := U₂)
        (subset_maximalAtlas (I := Model5Bdy) (n := ∞) (M := B.Slab) (chart_mem_atlas _ z₂))
    let z : B.Slab := (c₁.extend Model5Bdy).symm p
    have hz₁ : z ∈ c₁.source := by have h := (c₁.extend Model5Bdy).map_target hp.1; rwa [c₁.extend_source] at h
    have hz₂ : z ∈ c₂.source := by have h := hp.2; change z ∈ (c₂.extend Model5Bdy).source at h; rwa [c₂.extend_source] at h
    have hdet_eq := slabNormalDet_chart_change B hc₁ hc₂ hz₁ hz₂ (Quotient.out (B.lift.lift z.1))
    rw [(c₁.extend Model5Bdy).right_inv hp.1] at hdet_eq
    have hdet_restr : ∀ (z₀ : B.Slab) (U : Set B.Slab),
        slabNormalDet B ((chartAt _ z₀).restr U) z (Quotient.out (B.lift.lift z.1)) =
        slabNormalDet B (chartAt _ z₀) z (Quotient.out (B.lift.lift z.1)) := fun _ _ ↦ rfl
    rw [hdet_restr z₁ U₁, hdet_restr z₂ U₂] at hdet_eq
    have hsq : ((slabDetSign B (chartAt _ z₂) z₂ : ℤ) : ℝ) * ((slabDetSign B (chartAt _ z₂) z₂ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (slabDetSign B (chartAt _ z₂) z₂) with h | h <;> simp [h]
    have hmul : (((slabDetSign B (chartAt _ z₂) z₂ : ℤ) : ℝ) * slabNormalDet B (chartAt _ z₂) z (Quotient.out (B.lift.lift z.1))) *
        (((slabDetSign B (chartAt _ z₁) z₁ : ℤ) : ℝ) * ((slabDetSign B (chartAt _ z₂) z₂ : ℤ) : ℝ) *
          (fderivWithin ℝ (Model5Bdy.extendCoordChange c₁ c₂) (Set.range Model5Bdy) p).det) =
        ((slabDetSign B (chartAt _ z₁) z₁ : ℤ) : ℝ) * slabNormalDet B (chartAt _ z₁) z (Quotient.out (B.lift.lift z.1)) := by
      rw [hdet_eq]
      calc _ = (((slabDetSign B (chartAt _ z₂) z₂ : ℤ) : ℝ) * ((slabDetSign B (chartAt _ z₂) z₂ : ℤ) : ℝ)) *
            (((slabDetSign B (chartAt _ z₁) z₁ : ℤ) : ℝ) *
              (slabNormalDet B (chartAt _ z₂) z (Quotient.out (B.lift.lift z.1)) *
                (fderivWithin ℝ (Model5Bdy.extendCoordChange c₁ c₂) (Set.range Model5Bdy) p).det)) := by ring
        _ = _ := by rw [hsq, one_mul]
    exact pos_of_mul_pos_right (hmul.symm ▸ hU₁.2.2.2 z (hU₁.1.interior_eq ▸ hz₁.2))
      (hU₂.2.2.2 z (hU₂.1.interior_eq ▸ hz₂.2)).le

/-- Bundled compact oriented smooth 5-manifold with boundary associated to any 4D `SO`-bordism `B`. -/
def slabOrientedManifold (B : ThetaBordism hN1 s t) : OrientedCompactManifoldWithBoundary 4 where
  carrier := SlabMax B
  orientedAtlas := slabOrientedAtlas B

/-! ### 2. Boundary Orientation Comparison -/

private lemma stiefelCol_last_eq_zero_of_so {M' : Type} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] [IsManifold (𝓡 4) ∞ M']
    {eM : M' → EuclideanSpace ℝ (Fin (4 + m))} (himm : ∀ x, Function.Injective (mfderiv (𝓡 4) (𝓡 (4 + m)) eM x))
    {hcont : Continuous (normalGaussMap 4 eM himm hN)}
    (L : NormalThetaStructure (orientedStructure m N) ⟨normalGaussMap 4 eM himm hN, hcont⟩)
    (x : M') (a : Fin m) :
    projVec (by omega : 5 + m ≤ N) (stiefelCol (Quotient.out (L.lift x : OrientedGrassmannian m N)) a) =
      bordismEmbedEquiv 4 m (snocVec (4 + m) (projVec hN (stiefelCol (Quotient.out (L.lift x : OrientedGrassmannian m N)) a), 0)) := by
  let F : Stiefel m N := Quotient.out (L.lift x : OrientedGrassmannian m N)
  ext r
  by_cases hr : r.1 < 4 + m
  · change (stiefelCol F a) ⟨r.1, by omega⟩ = _
    rw [bordismEmbedEquiv_apply, show (⟨r.1, by omega⟩ : Fin ((4 + m) + 1)) = (⟨r.1, hr⟩ : Fin (4 + m)).castSucc from Fin.ext rfl, snocVec_castSucc]; rfl
  · have hlast : r.1 = 4 + m := by omega
    have hGr : stiefelToGr F = normalGaussMap 4 eM himm hN x := by
      have h1 := L.map_lift x; rwa [← Quotient.out_eq (L.lift x : OrientedGrassmannian m N)] at h1
    have h1 : (normalGaussMap 4 eM himm hN x).1 *ᵥ stiefelCol F a = (stiefelCol F a : Fin N → ℝ) := by
      rw [← hGr]; change (F.1 * F.1ᵀ) *ᵥ _ = _
      ext i; rw [← Matrix.mulVec_mulVec]
      have h2 : F.1ᵀ *ᵥ (stiefelCol F a : Fin N → ℝ) = Pi.single a 1 := by
        ext b; have h := congrFun (congrFun F.2 b) a
        rw [Matrix.mul_apply, Matrix.one_apply] at h; simpa [stiefelCol, Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using h
      rw [h2]; simp [stiefelCol, Matrix.mulVec, dotProduct, Pi.single_apply]
    have h2 := congrFun h1 ⟨4 + m, by omega⟩
    change (normalProjMatrix 4 eM hN x *ᵥ stiefelCol F a) ⟨4 + m, by omega⟩ = _ at h2
    rw [normalProjMatrix_mulVec] at h2
    change (padVec hN (normalProj 4 eM x (projVec hN (stiefelCol F a)))).ofLp ⟨4 + m, by omega⟩ = _ at h2
    rw [padVec_apply_ge hN _ (le_refl (4 + m))] at h2
    rw [bordismEmbedEquiv_apply, show (⟨r.1, by omega⟩ : Fin ((4 + m) + 1)) = Fin.last (4 + m) from Fin.ext hlast, snocVec_last]
    change (stiefelCol F a) ⟨r.1, by omega⟩ = 0
    rw [show (⟨r.1, by omega⟩ : Fin N) = ⟨4 + m, by omega⟩ from Fin.ext hlast]; exact h2.symm

private lemma collarSide_slabDetSign_eq (B : ThetaBordism hN1 s t) (S : ThetaBordism.Slab.CollarSide B)
    (eM : S.M → EuclideanSpace ℝ (Fin (4 + m))) (heM : ContMDiff (𝓡 4) (𝓡 (4 + m)) ∞ eM)
    (himm : ∀ x, Function.Injective (mfderiv (𝓡 4) (𝓡 (4 + m)) eM x))
    (L : NormalThetaStructure (orientedStructure m N) ⟨normalGaussMap 4 eM himm hN, continuous_normalGaussMap heM himm hN⟩)
    (hcolE : ∀ x r, B.E (S.col (x, r)).1 = snocVec (4 + m) (eM x, r.1))
    (σ' : ℤˣ) (hσ_deriv : ∀ r, HasDerivAt S.σ ((σ' : ℤ) : ℝ) r)
    {x : S.M} {q : B.Slab} (hch : chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) q =
      S.chart B q (chartAt (EuclideanSpace ℝ (Fin 4)) x))
    (hp1 : ((S.chart B q (chartAt _ x)).extend Model5Bdy q).1 = chartAt _ x x)
    (hlift : B.lift.lift q.1 = L.lift x) :
    slabDetSign B (chartAt _ q) q = σ' * (-1 : ℤˣ) ^ m * normalSODetSign hN L (chartAt _ x) x := by
  let cx := chartAt (EuclideanSpace ℝ (Fin 4)) x
  let Fx : Stiefel m N := Quotient.out (L.lift x : OrientedGrassmannian m N)
  have hdet : slabNormalDet B (chartAt _ q) q (Quotient.out (B.lift.lift q.1)) =
      ((σ' : ℤ) : ℝ) * ((-1 : ℝ) ^ m * chartNormalDet hN eM cx x Fx) := by
    rw [hch, slabNormalDet_so_invariant B _ q ((Quotient.out_eq (B.lift.lift q.1)).trans
      (hlift.trans (Quotient.out_eq (L.lift x : OrientedGrassmannian m N)).symm))]
    have hfd := fderivWithin_slabEmbedE_collar B S eM heM hcolE ((σ' : ℤ) : ℝ) hσ_deriv (chart_mem_atlas _ x) (hch ▸ mem_chart_source _ q)
    let T_pos : Fin 5 → EuclideanSpace ℝ (Fin (5 + m)) :=
      Fin.snoc (fun a ↦ bordismEmbedEquiv 4 m (snocVec (4 + m) (chartTangentFrame eM cx x a, 0)))
        (bordismEmbedEquiv 4 m (snocVec (4 + m) (0, 1)))
    let D_s : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal (Function.update (fun _ : Fin 5 ↦ (1 : ℝ)) (Fin.last 4) ((σ' : ℤ) : ℝ))
    have hT_eq : slabTangentFrame B (S.chart B q cx) q = fun k ↦ ∑ l : Fin 5, D_s l k • T_pos l := by
      funext k; unfold slabTangentFrame; rw [hfd, hp1]
      refine Fin.lastCases ?_ (fun a ↦ ?_) k
      · rw [Finset.sum_eq_single (Fin.last 4)]
        · rw [halfSpaceBasis_last]
          have hDs : D_s (Fin.last 4) (Fin.last 4) = ((σ' : ℤ) : ℝ) := by
            simp only [D_s, Matrix.diagonal_apply_eq, Function.update_self]
          have hTlast : T_pos (Fin.last 4) = bordismEmbedEquiv 4 m (snocVec (4 + m) (0, 1)) := Fin.snoc_last _ _
          rw [hDs, hTlast]; simp only [unitVec1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            _root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            EuclideanSpace.proj, PiLp.proj_apply, map_zero, smul_eq_mul, mul_one]
          change bordismEmbedEquiv 4 m (snocVec (4 + m) (0, ((σ' : ℤ) : ℝ))) = _
          rw [← map_smul, ← map_smul]; congr 2; exact Prod.ext (by simp) (by simp)
        · intro l _ hl; rw [show D_s l (Fin.last 4) = 0 from Matrix.diagonal_apply_ne _ hl, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single a.castSucc]
        · rw [halfSpaceBasis_castSucc]
          have hne : a.castSucc ≠ Fin.last 4 := (Fin.castSucc_lt_last a).ne
          have hDs : D_s a.castSucc a.castSucc = 1 := by
            simp only [D_s, Matrix.diagonal_apply_eq, Function.update_of_ne hne]
          have hTa : T_pos a.castSucc = bordismEmbedEquiv 4 m (snocVec (4 + m) (chartTangentFrame eM cx x a, 0)) :=
            Fin.snoc_castSucc _ _ a
          rw [hDs, one_smul, hTa]; simp [chartTangentFrame, cx]
        · intro l _ hl; rw [show D_s l a.castSucc = 0 from Matrix.diagonal_apply_ne _ hl, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hN_eq : (fun a ↦ projVec (by omega : 5 + m ≤ N) (stiefelCol Fx a)) =
        fun b ↦ ∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) j b •
          bordismEmbedEquiv 4 m (snocVec (4 + m) (projVec hN (stiefelCol Fx j), 0)) := by
      funext b
      rw [Finset.sum_eq_single b (fun j _ hj ↦ by simp [Matrix.one_apply_ne hj]) (fun h ↦ absurd (Finset.mem_univ _) h),
        Matrix.one_apply_eq, one_smul]
      exact stiefelCol_last_eq_zero_of_so (hN1 := hN1) himm L x b
    have hmul : frameMatrix (slabTangentFrame B (S.chart B q cx) q) (fun a ↦ projVec (by omega) (stiefelCol Fx a)) =
        frameMatrix T_pos (fun a ↦ bordismEmbedEquiv 4 m (snocVec (4 + m) (projVec hN (stiefelCol Fx a), 0))) *
          blockDiagFin D_s 1 := by
      rw [frameMatrix_mul_blockDiagFin]; exact congrArg₂ frameMatrix hT_eq hN_eq
    have hDdet : D_s.det = ((σ' : ℤ) : ℝ) := by
      rw [Matrix.det_diagonal, Finset.prod_eq_single (Fin.last 4)
        (fun j _ hj ↦ Function.update_of_ne hj _ _) (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact Function.update_self _ _ _
    unfold slabNormalDet chartNormalDet
    rw [hmul, Matrix.det_mul, det_blockDiagFin, hDdet, Matrix.det_one, mul_one, det_frameMatrix_snoc]; ring
  have hne : chartNormalDet hN eM cx x Fx ≠ 0 :=
    chartNormalDet_ne_zero hN heM himm (subset_maximalAtlas (chart_mem_atlas _ x)) (mem_chart_source _ x)
      (by have h1 := L.map_lift x; rwa [← Quotient.out_eq (L.lift x : OrientedGrassmannian m N)] at h1)
  unfold slabDetSign normalSODetSign; rw [hdet]
  change (if 0 < ((σ' : ℤ) : ℝ) * ((-1 : ℝ) ^ m * chartNormalDet hN eM cx x Fx) then (1 : ℤˣ) else -1) =
    σ' * (-1 : ℤˣ) ^ m * (if 0 < chartNormalDet hN eM cx x Fx then 1 else -1)
  by_cases hpos : 0 < chartNormalDet hN eM cx x Fx
  · rw [if_pos hpos, mul_one]
    rcases Int.units_eq_one_or σ' with rfl | rfl <;> by_cases hm : Even m
    · simp only [Units.val_one, Int.cast_one, hm.neg_one_pow, one_mul, if_pos hpos]
    · have ho := Nat.not_even_iff_odd.mp hm
      simp only [Units.val_one, Int.cast_one, ho.neg_one_pow, one_mul, neg_one_mul]
      rw [if_neg (by linarith)]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, hm.neg_one_pow, one_mul, neg_one_mul]
      rw [if_neg (by linarith)]
    · have ho := Nat.not_even_iff_odd.mp hm
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, ho.neg_one_pow, neg_mul, one_mul, neg_neg]
      rw [if_pos hpos]
  · have hneg : chartNormalDet hN eM cx x Fx < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
    rw [if_neg hpos]
    rcases Int.units_eq_one_or σ' with rfl | rfl <;> by_cases hm : Even m
    · simp only [Units.val_one, Int.cast_one, hm.neg_one_pow, one_mul, if_neg hpos]
    · have ho := Nat.not_even_iff_odd.mp hm
      simp only [Units.val_one, Int.cast_one, ho.neg_one_pow, one_mul, neg_one_mul, mul_neg, neg_neg]
      rw [if_pos (by linarith)]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, hm.neg_one_pow, one_mul, neg_one_mul, mul_neg, neg_neg]
      rw [if_pos (by linarith)]
    · have ho := Nat.not_even_iff_odd.mp hm
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, ho.neg_one_pow, neg_mul, one_mul, neg_neg]
      rw [if_neg hpos]

private lemma intChartLocalHomologyEquiv_emb_slab {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁]
    [TopologicalSpace M₂] [T2Space M₂] (ι : C(M₁, M₂)) (hι : Injective ι)
    {x : M₁} (cx : OpenPartialHomeomorph M₁ (EuclideanSpace ℝ (Fin 4)))
    (e₁ : OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 4)))
    (hx : x ∈ cx.source) (hz₁ : ι x ∈ e₁.source)
    (hsrc : ∀ u ∈ cx.source, ι u ∈ e₁.source) (heq : ∀ u ∈ cx.source, e₁ (ι u) = cx u)
    (g : IntTopRelHomology M₁ ({x}ᶜ : Set M₁) 4) :
    intChartLocalHomologyEquiv e₁ hz₁ 4
      (intTopRelHomologyMap (A := ({x}ᶜ : Set M₁)) (B := ({ι x}ᶜ : Set M₂)) ι
        (fun _ h hEq ↦ h (Set.mem_singleton_iff.mpr (hι (Set.mem_singleton_iff.mp hEq)))) 4 g) =
      intChartLocalHomologyEquiv cx hx 4 g := by
  have hExc : (cx.source)ᶜ ⊆ interior ({x}ᶜ : Set M₁) := by
    rw [isOpen_compl_singleton.interior_eq]; intro w hw hEq; exact hw (Set.mem_singleton_iff.mp hEq ▸ hx)
  let w := (intTopRelHomology_excision_open cx.open_source hExc 4).symm g
  have hw : intTopRelHomologyMap (A := Subtype.val ⁻¹' ({x}ᶜ : Set M₁)) (B := ({x}ᶜ : Set M₁))
      ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h ↦ h) 4 w = g :=
    (intTopRelHomology_excision_open cx.open_source hExc 4).apply_symm_apply g
  let ιS : C(↥cx.source, ↥e₁.source) := ⟨fun u ↦ ⟨ι u.1, hsrc u.1 u.2⟩, (ι.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hιS : Set.MapsTo ιS (Subtype.val ⁻¹' ({x}ᶜ : Set M₁)) (Subtype.val ⁻¹' ({ι x}ᶜ : Set M₂)) :=
    fun _ hu hEq ↦ hu (Set.mem_singleton_iff.mpr (hι (Set.mem_singleton_iff.mp hEq)))
  have hfac : intTopRelHomologyMap (A := ({x}ᶜ : Set M₁)) (B := ({ι x}ᶜ : Set M₂)) ι
      (fun _ hu hEq ↦ hu (Set.mem_singleton_iff.mpr (hι (Set.mem_singleton_iff.mp hEq)))) 4 g =
      intTopRelHomologyMap (A := Subtype.val ⁻¹' ({ι x}ᶜ : Set M₂)) (B := ({ι x}ᶜ : Set M₂))
        ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h ↦ h) 4 (intTopRelHomologyMap ιS hιS 4 w) := by
    rw [← hw]
    exact (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' ({x}ᶜ : Set M₁)) (B := ({x}ᶜ : Set M₁)) (C := ({ι x}ᶜ : Set M₂))
        (f := ⟨Subtype.val, continuous_subtype_val⟩) (g := ι) (h := ι.comp ⟨Subtype.val, continuous_subtype_val⟩)
        (hf := fun _ h ↦ h) (hg := fun _ hu hEq ↦ hu (Set.mem_singleton_iff.mpr (hι (Set.mem_singleton_iff.mp hEq))))
        (hh := fun _ hu ↦ hιS hu) (fun _ ↦ rfl) 4 w).trans
      (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' ({x}ᶜ : Set M₁)) (B := Subtype.val ⁻¹' ({ι x}ᶜ : Set M₂)) (C := ({ι x}ᶜ : Set M₂))
        (f := ιS) (g := ⟨Subtype.val, continuous_subtype_val⟩) (h := ι.comp ⟨Subtype.val, continuous_subtype_val⟩)
        (hf := hιS) (hg := fun _ h ↦ h) (hh := fun _ hu ↦ hιS hu) (fun _ ↦ rfl) 4 w).symm
  rw [hfac, ← hw, intChartLocalHomologyEquiv_excision, intChartLocalHomologyEquiv_excision]
  exact intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' ({x}ᶜ : Set M₁))
    (B := Subtype.val ⁻¹' ({ι x}ᶜ : Set M₂)) (C := puncturedEuclid 4) (f := ιS)
    (g := ⟨fun u : ↥e₁.source ↦ e₁ u.1 - e₁ (ι x), (e₁.continuousOn.comp_continuous continuous_subtype_val fun u ↦ u.2).sub continuous_const⟩)
    (h := ⟨fun u : ↥cx.source ↦ cx u.1 - cx x, (cx.continuousOn.comp_continuous continuous_subtype_val fun u ↦ u.2).sub continuous_const⟩)
    (hf := hιS) (hg := fun u hu h0 ↦ hu (Set.mem_singleton_iff.mpr (e₁.injOn u.2 hz₁ (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0)))))
    (hh := fun u hu h0 ↦ hu (Set.mem_singleton_iff.mpr (cx.injOn u.2 hx (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0)))))
    (fun u ↦ by change e₁ (ι u.1) - e₁ (ι x) = cx u.1 - cx x; rw [heq u.1 u.2, heq x hx]) 4 w

private lemma intChartLocalHomologyEquiv_comapHomeo_slab {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁]
    [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₂] (φ : M₁ ≃ₜ M₂) (O : IntManifoldOrientation 4 M₂) (z : M₁) :
    let e₁ := chartAt (EuclideanSpace ℝ (Fin 4)) z; let e₂ := φ.symm.toOpenPartialHomeomorph.trans e₁
    have hz₁ : z ∈ e₁.source := mem_chart_source _ z
    have hz₂ : φ z ∈ e₂.source := ⟨Set.mem_univ _, by simpa using hz₁⟩
    intChartLocalHomologyEquiv e₁ hz₁ 4 ((O.comapHomeo φ).localGen z) = intChartLocalHomologyEquiv e₂ hz₂ 4 (O.localGen (φ z)) := by
  intro e₁ e₂ hz₁ hz₂
  have h := (intChartLocalHomologyEquiv_emb_slab ⟨φ, φ.continuous⟩ φ.injective e₁ e₂ hz₁ hz₂
    (fun u hu ↦ ⟨Set.mem_univ _, by simp [hu]⟩) (fun u _ ↦ by simp [e₂]) ((O.comapHomeo φ).localGen z)).symm
  refine h.trans (congrArg (intChartLocalHomologyEquiv e₂ hz₂ 4) ?_)
  exact (intTopRelHomologyEquivOfPairHomeomorph φ (A := ({z}ᶜ : Set M₁)) (B := ({φ z}ᶜ : Set M₂))
    (fun w ↦ not_congr ⟨fun h ↦ congrArg φ h, fun h ↦ φ.injective h⟩) 4).apply_symm_apply _

private lemma boundary_localGen_of_chart_agree (B : ThetaBordism hN1 s t)
    (p : s.M ⊕ t.M)
    (hagree :
      let W := slabOrientedManifold B; let φ : s.M ⊕ t.M ≃ₜ ↥(Model5Bdy.boundary W.carrier) := bordismBdyHomeo B
      let q : ↥(Model5Bdy.boundary W.carrier) := φ p
      let O_bdy_atlas : OrientedAtlas (𝓡 4) ↥(Model5Bdy.boundary W.carrier) :=
        boundaryOrientedAtlasOf (Classical.choice (⟨q⟩ : Nonempty _)) W.orientedAtlas
      let cb := O_bdy_atlas.chart q.1
      let e₁ := chartAt (EuclideanSpace ℝ (Fin 4)) p
      cb.source ⊆ (φ.symm.toOpenPartialHomeomorph.trans e₁).source ∧
      ∀ w ∈ cb.source, (φ.symm.toOpenPartialHomeomorph.trans e₁) w = cb w) :
    let W := slabOrientedManifold B; let φ : s.M ⊕ t.M ≃ₜ ↥(Model5Bdy.boundary W.carrier) := bordismBdyHomeo B
    let O_bdy := orientedAtlasToIntManifoldOrientation (boundaryOrientedAtlas W.orientedAtlas)
    let e₁ := chartAt (EuclideanSpace ℝ (Fin 4)) p
    intChartLocalHomologyEquiv e₁ (mem_chart_source _ p) 4 ((O_bdy.comapHomeo φ).localGen p) =
      (-(slabDetSign B (chartAt _ (φ p).1) (φ p).1 : ℤ)) • (intEuclidLocalHomologyEquivInt 4).symm 1 := by
  intro W φ O_bdy e₁
  let q : ↥(Model5Bdy.boundary W.carrier) := φ p
  have hne : Nonempty ↥(Model5Bdy.boundary W.carrier) := ⟨q⟩
  let O_bdy_atlas : OrientedAtlas (𝓡 4) ↥(Model5Bdy.boundary W.carrier) :=
    boundaryOrientedAtlasOf (Classical.choice hne) W.orientedAtlas
  have hObdy_eq : boundaryOrientedAtlas W.orientedAtlas = O_bdy_atlas := dif_pos hne
  have hq_mem : q ∈ (O_bdy_atlas.chart q.1).source :=
    ⟨(exists_slab_const_sign_nhds B q.1).choose_spec.2.2.1 (exists_slab_const_sign_nhds B q.1).choose_spec.2.1,
      by rw [(exists_slab_const_sign_nhds B q.1).choose_spec.1.interior_eq]
         exact (exists_slab_const_sign_nhds B q.1).choose_spec.2.1⟩
  have hloc_q : O_bdy.localGen q = (O_bdy_atlas.sign q.1 : ℤ) • intLocalChartGen (O_bdy_atlas.chart q.1) hq_mem := by
    dsimp only [O_bdy]; rw [hObdy_eq]; exact orientedAtlasToIntManifoldOrientation_localGen_eq_chart O_bdy_atlas q.1 hq_mem
  have hsign_bdy : (O_bdy_atlas.sign q.1 : ℤ) = -(slabDetSign B (chartAt _ q.1) q.1 : ℤ) := by
    change (((-1 : ℤˣ) ^ 5 * slabDetSign B (chartAt _ q.1) q.1 : ℤˣ) : ℤ) = _; simp
  rw [intChartLocalHomologyEquiv_comapHomeo_slab φ O_bdy p, hloc_q, hsign_bdy, map_zsmul]
  congr 1
  have h := intChartLocalHomologyEquiv_emb_slab (ContinuousMap.id ↥(Model5Bdy.boundary W.carrier)) injective_id (O_bdy_atlas.chart q.1)
    (φ.symm.toOpenPartialHomeomorph.trans e₁) hq_mem
    ⟨mem_univ _, by change φ.symm (φ p) ∈ e₁.source; rw [φ.symm_apply_apply]; exact mem_chart_source _ p⟩
    hagree.1 hagree.2 (intLocalChartGen (O_bdy_atlas.chart q.1) hq_mem)
  exact ((congrArg (intChartLocalHomologyEquiv (φ.symm.toOpenPartialHomeomorph.trans e₁)
    ⟨mem_univ _, by change φ.symm (φ p) ∈ e₁.source; rw [φ.symm_apply_apply]; exact mem_chart_source _ p⟩ 4)
    (intTopRelHomologyMap_id_apply 4 (intLocalChartGen (O_bdy_atlas.chart q.1) hq_mem)).symm).trans h).trans
    (by rw [intLocalChartGen, LinearEquiv.apply_symm_apply])

/-- Exact comparison of `boundaryOrientedAtlas (slabOrientedAtlas B)` with
`(thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse` under `bordismBdyHomeo B`. -/
theorem slabOrientedAtlas_boundary_orientation (B : ThetaBordism hN1 s t) :
    let W := slabOrientedManifold B
    let O_bdy := orientedAtlasToIntManifoldOrientation (boundaryOrientedAtlas W.orientedAtlas)
    O_bdy.comapHomeo (bordismBdyHomeo B) =
      if Even m then ((thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse).reverse
      else (thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse := by
  intro W O_bdy
  let φ : s.M ⊕ t.M ≃ₜ ↥(Model5Bdy.boundary W.carrier) := bordismBdyHomeo B
  have hgen : (O_bdy.comapHomeo φ).localGen =
      (if Even m then ((thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse).reverse
        else (thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse).localGen := by
    funext p
    have hne : Nonempty ↥(Model5Bdy.boundary W.carrier) := ⟨φ p⟩
    let O_bdy_atlas : OrientedAtlas (𝓡 4) ↥(Model5Bdy.boundary W.carrier) :=
      boundaryOrientedAtlasOf (Classical.choice hne) W.orientedAtlas
    cases p with
    | inl x =>
      let cx := chartAt (EuclideanSpace ℝ (Fin 4)) x; let e₁ := chartAt (EuclideanSpace ℝ (Fin 4)) (Sum.inl x : s.M ⊕ t.M)
      have hc : e₁ = cx.lift_openEmbedding Topology.IsOpenEmbedding.inl := by
        change (ChartedSpace.sum (H := EuclideanSpace ℝ (Fin 4)) (M := s.M) (M' := t.M)).chartAt (Sum.inl x) = _
        unfold ChartedSpace.sum; rw [dif_pos (⟨0⟩ : Nonempty (EuclideanSpace ℝ (Fin 4)))]; rfl
      have he₁_inl : ∀ z : s.M, e₁ (Sum.inl z) = cx z := fun z ↦ by simp [hc]; exact Sum.inl_injective.extend_apply _ _ z
      have hx : x ∈ cx.source := mem_chart_source _ x; have hz₁ : (Sum.inl x : s.M ⊕ t.M) ∈ e₁.source := mem_chart_source _ _
      have hlt_s : ∀ z : s.M, B.E (φ (.inl z)).1.1 (Fin.last (4 + m)) < B.δ := fun z ↦ by
        change B.E (ThetaBordism.Slab.slabLeftCollar B |>.bdy z).1 (Fin.last (4 + m)) < B.δ
        rw [ThetaBordism.Slab.slabLeftCollar_bdy_val, B.leftCollar_E, snocVec_last]; exact B.δ_pos
      have hcs_s : ∀ z : s.M, (B.leftCollar.symm ⟨(φ (.inl z)).1.1, hlt_s z⟩).1 = z := fun z ↦ by
        have h1 : (⟨(φ (.inl z)).1.1, hlt_s z⟩ : _) =
            B.leftCollar (z, ⟨0, by linarith [B.δ_pos], B.δ_pos⟩) := Subtype.ext (ThetaBordism.Slab.slabLeftCollar_bdy_val B z)
        rw [h1, B.leftCollar.symm_apply_apply]
      let q : ↥(Model5Bdy.boundary W.carrier) := φ (.inl x)
      let qS : B.Slab := q.1
      have hch_q : chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) qS =
          (ThetaBordism.Slab.leftSide B).chart B qS cx := by
        change (if hz : B.E qS.1 (Fin.last (4 + m)) < B.δ then
          (ThetaBordism.Slab.leftSide B).chart B qS (chartAt _ (B.leftCollar.symm ⟨qS.1, hz⟩).1) else _) = _
        rw [dif_pos (hlt_s x), hcs_s x]; rfl
      have hchart_inl : ∀ z : s.M, ((ThetaBordism.Slab.leftSide B).chart B qS cx (φ (.inl z)).1).1 = cx z := fun z ↦ by
        let wS : B.Slab := (φ (.inl z)).1
        have hmem : wS.1 ∈ (ThetaBordism.Slab.leftSide B).O := hlt_s z
        change (if hz : wS.1 ∈ (ThetaBordism.Slab.leftSide B).O then
          (cx (B.leftCollar.symm ⟨wS.1, hz⟩).1, _) else (0, 0)).1 = cx z
        rw [dif_pos hmem]; exact congrArg cx (hcs_s z)
      have hp1_q : (((ThetaBordism.Slab.leftSide B).chart B qS cx).extend Model5Bdy qS).1 = cx x := hchart_inl x
      have hsign_eq : slabDetSign B (chartAt _ qS) qS = 1 * (-1 : ℤˣ) ^ m * normalSODetSign hN s.lift cx x :=
        collarSide_slabDetSign_eq B (ThetaBordism.Slab.leftSide B) s.e s.e_smooth s.e_imm s.lift
          B.leftCollar_E 1 (fun r ↦ by simpa [ThetaBordism.Slab.leftSide] using hasDerivAt_id' r) hch_q hp1_q
          (by change B.lift.lift (ThetaBordism.Slab.slabLeftCollar B |>.bdy x).1 = _
              rw [ThetaBordism.Slab.slabLeftCollar_bdy_val]; exact B.leftCollar_lift x ⟨0, by linarith [B.δ_pos], B.δ_pos⟩)
      have hw_inl : ∀ w ∈ (O_bdy_atlas.chart qS).source,
          ∃ z : s.M, w = φ (.inl z) ∧ z ∈ cx.source := fun w hw ↦ by
        have h1 : (w.1 : B.Slab) ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) qS).source :=
          (exists_slab_const_sign_nhds B qS).choose_spec.2.2.1
            ((exists_slab_const_sign_nhds B qS).choose_spec.1.interior_eq ▸ hw.2)
        rw [hch_q] at h1
        obtain ⟨p', rfl⟩ := φ.surjective w
        cases p' with
        | inl z =>
          have hz_src : (B.leftCollar.symm ⟨(φ (.inl z)).1.1, hlt_s z⟩).1 ∈ cx.source := h1.2
          rw [hcs_s z] at hz_src; exact ⟨z, rfl, hz_src⟩
        | inr y =>
          exfalso; have htauL : B.E (φ (.inr y)).1.1 (Fin.last (4 + m)) = B.L := by
            change B.E (ThetaBordism.Slab.slabRightCollar B |>.bdy y).1 (Fin.last (4 + m)) = B.L
            rw [ThetaBordism.Slab.slabRightCollar_bdy_val, B.rightCollar_E, snocVec_last]
          have hlt_y : B.E (φ (.inr y)).1.1 (Fin.last (4 + m)) < B.δ := h1.1; linarith [B.δ_pos, B.δ_lt]
      have hLHS := boundary_localGen_of_chart_agree B (.inl x)
        ⟨fun w hw ↦ ⟨mem_univ _, by
            obtain ⟨z, rfl, hz⟩ := hw_inl w hw
            change φ.symm (φ (.inl z)) ∈ e₁.source; rw [φ.symm_apply_apply, hc]; exact ⟨z, hz, rfl⟩⟩,
         fun w hw ↦ by
          obtain ⟨z, rfl, _⟩ := hw_inl w hw
          change e₁ (φ.symm (φ (.inl z))) = ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) qS (φ (.inl z)).1).1)
          rw [φ.symm_apply_apply, he₁_inl z, hch_q, hchart_inl z]⟩
      apply (intChartLocalHomologyEquiv e₁ hz₁ 4).injective
      rw [hLHS]; change (-(slabDetSign B (chartAt _ qS) qS : ℤ)) • _ = _; rw [hsign_eq]
      have hsum : intChartLocalHomologyEquiv cx hx 4 ((thetaManifoldIntOrientation s).localGen x) =
          (normalSODetSign hN s.lift cx x : ℤ) • (intEuclidLocalHomologyEquivInt 4).symm 1 := by
        have h := congrArg (intChartLocalHomologyEquiv cx hx 4)
          (normalSOToIntManifoldOrientation_localGen_eq_chart hN s.e s.e_smooth s.e_imm s.lift (subset_maximalAtlas (chart_mem_atlas _ x)) hx)
        rwa [map_zsmul, intLocalChartGen, LinearEquiv.apply_symm_apply] at h
      have hsum_emb : intChartLocalHomologyEquiv e₁ hz₁ 4
          (((thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse).localGen (.inl x)) =
          intChartLocalHomologyEquiv cx hx 4 ((thetaManifoldIntOrientation s).localGen x) :=
        intChartLocalHomologyEquiv_emb_slab ⟨Sum.inl, continuous_inl⟩ Sum.inl_injective cx e₁ hx hz₁
          (fun u hu ↦ by rw [hc]; exact ⟨u, hu, rfl⟩) (fun u _ ↦ he₁_inl u) ((thetaManifoldIntOrientation s).localGen x)
      by_cases hm : Even m
      · rw [if_pos hm]; change _ = intChartLocalHomologyEquiv e₁ hz₁ 4 (-(((thetaManifoldIntOrientation s).sum _).localGen (.inl x)))
        rw [map_neg, hsum_emb, hsum, neg_smul, one_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, hm.neg_one_pow, one_mul]
        rfl
      · rw [if_neg hm]; change _ = intChartLocalHomologyEquiv e₁ hz₁ 4 (((thetaManifoldIntOrientation s).sum _).localGen (.inl x))
        rw [hsum_emb, hsum, one_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, (Nat.not_even_iff_odd.mp hm).neg_one_pow, neg_one_mul, neg_neg]
    | inr y =>
      let cy := chartAt (EuclideanSpace ℝ (Fin 4)) y; let e₁ := chartAt (EuclideanSpace ℝ (Fin 4)) (Sum.inr y : s.M ⊕ t.M)
      have hc : e₁ = cy.lift_openEmbedding Topology.IsOpenEmbedding.inr := by
        change (ChartedSpace.sum (H := EuclideanSpace ℝ (Fin 4)) (M := s.M) (M' := t.M)).chartAt (Sum.inr y) = _
        unfold ChartedSpace.sum; rw [dif_pos (⟨0⟩ : Nonempty (EuclideanSpace ℝ (Fin 4)))]; rfl
      have he₁_inr : ∀ z : t.M, e₁ (Sum.inr z) = cy z := fun z ↦ by simp [hc]; exact Sum.inr_injective.extend_apply _ _ z
      have hy : y ∈ cy.source := mem_chart_source _ y; have hz₁ : (Sum.inr y : s.M ⊕ t.M) ∈ e₁.source := mem_chart_source _ _
      have hgt_t : ∀ z : t.M, B.L - B.δ < B.E (φ (.inr z)).1.1 (Fin.last (4 + m)) := fun z ↦ by
        change B.L - B.δ < B.E (ThetaBordism.Slab.slabRightCollar B |>.bdy z).1 (Fin.last (4 + m))
        rw [ThetaBordism.Slab.slabRightCollar_bdy_val, B.rightCollar_E, snocVec_last]; linarith [B.δ_pos]
      have hcs_t : ∀ z : t.M, (B.rightCollar.symm ⟨(φ (.inr z)).1.1, hgt_t z⟩).1 = z := fun z ↦ by
        have h1 : (⟨(φ (.inr z)).1.1, hgt_t z⟩ : _) =
            B.rightCollar (z, ⟨B.L, by linarith [B.δ_pos], by linarith [B.δ_pos]⟩) :=
          Subtype.ext (ThetaBordism.Slab.slabRightCollar_bdy_val B z)
        rw [h1, B.rightCollar.symm_apply_apply]
      let q : ↥(Model5Bdy.boundary W.carrier) := φ (.inr y)
      let qS : B.Slab := q.1
      have hnotlt : ¬ B.E qS.1 (Fin.last (4 + m)) < B.δ := by
        have htauL : B.E qS.1 (Fin.last (4 + m)) = B.L := by
          change B.E (ThetaBordism.Slab.slabRightCollar B |>.bdy y).1 (Fin.last (4 + m)) = B.L
          rw [ThetaBordism.Slab.slabRightCollar_bdy_val, B.rightCollar_E, snocVec_last]
        rw [htauL]; linarith [B.δ_pos, B.δ_lt]
      have hch_q : chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) qS =
          (ThetaBordism.Slab.rightSide B).chart B qS cy := by
        change (if hz : B.E qS.1 (Fin.last (4 + m)) < B.δ then _
          else if hz' : B.L - B.δ < B.E qS.1 (Fin.last (4 + m)) then
            (ThetaBordism.Slab.rightSide B).chart B qS (chartAt _ (B.rightCollar.symm ⟨qS.1, hz'⟩).1) else _) = _
        rw [dif_neg hnotlt, dif_pos (hgt_t y), hcs_t y]; rfl
      have hchart_inr : ∀ z : t.M, ((ThetaBordism.Slab.rightSide B).chart B qS cy (φ (.inr z)).1).1 = cy z := fun z ↦ by
        let wS : B.Slab := (φ (.inr z)).1
        have hmem : wS.1 ∈ (ThetaBordism.Slab.rightSide B).O := hgt_t z
        change (if hz : wS.1 ∈ (ThetaBordism.Slab.rightSide B).O then
          (cy (B.rightCollar.symm ⟨wS.1, hz⟩).1, _) else (0, 0)).1 = cy z
        rw [dif_pos hmem]; exact congrArg cy (hcs_t z)
      have hp1_q : (((ThetaBordism.Slab.rightSide B).chart B qS cy).extend Model5Bdy qS).1 = cy y := hchart_inr y
      have hsign_eq : slabDetSign B (chartAt _ qS) qS = (-1 : ℤˣ) * (-1 : ℤˣ) ^ m * normalSODetSign hN t.lift cy y :=
        collarSide_slabDetSign_eq B (ThetaBordism.Slab.rightSide B) t.e t.e_smooth t.e_imm t.lift
          B.rightCollar_E (-1) (fun r ↦ by simpa [ThetaBordism.Slab.rightSide, Pi.sub_def] using (hasDerivAt_const r B.L).sub (hasDerivAt_id r)) hch_q hp1_q
          (by change B.lift.lift (ThetaBordism.Slab.slabRightCollar B |>.bdy y).1 = _
              rw [ThetaBordism.Slab.slabRightCollar_bdy_val]; exact B.rightCollar_lift y ⟨B.L, by linarith [B.δ_pos], by linarith [B.δ_pos]⟩)
      have hw_inr : ∀ w ∈ (O_bdy_atlas.chart qS).source,
          ∃ z : t.M, w = φ (.inr z) ∧ z ∈ cy.source := fun w hw ↦ by
        have h1 : (w.1 : B.Slab) ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) qS).source :=
          (exists_slab_const_sign_nhds B qS).choose_spec.2.2.1
            ((exists_slab_const_sign_nhds B qS).choose_spec.1.interior_eq ▸ hw.2)
        rw [hch_q] at h1
        obtain ⟨p', rfl⟩ := φ.surjective w
        cases p' with
        | inr z =>
          have hz_src : (B.rightCollar.symm ⟨(φ (.inr z)).1.1, hgt_t z⟩).1 ∈ cy.source := h1.2
          rw [hcs_t z] at hz_src; exact ⟨z, rfl, hz_src⟩
        | inl x =>
          exfalso; have htau0 : B.E (φ (.inl x)).1.1 (Fin.last (4 + m)) = 0 := by
            change B.E (ThetaBordism.Slab.slabLeftCollar B |>.bdy x).1 (Fin.last (4 + m)) = 0
            rw [ThetaBordism.Slab.slabLeftCollar_bdy_val, B.leftCollar_E, snocVec_last]
          have hgt_x : B.L - B.δ < B.E (φ (.inl x)).1.1 (Fin.last (4 + m)) := h1.1; linarith [B.δ_pos, B.δ_lt]
      have hLHS := boundary_localGen_of_chart_agree B (.inr y)
        ⟨fun w hw ↦ ⟨mem_univ _, by
            obtain ⟨z, rfl, hz⟩ := hw_inr w hw
            change φ.symm (φ (.inr z)) ∈ e₁.source; rw [φ.symm_apply_apply, hc]; exact ⟨z, hz, rfl⟩⟩,
         fun w hw ↦ by
          obtain ⟨z, rfl, _⟩ := hw_inr w hw
          change e₁ (φ.symm (φ (.inr z))) = ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) qS (φ (.inr z)).1).1)
          rw [φ.symm_apply_apply, he₁_inr z, hch_q, hchart_inr z]⟩
      apply (intChartLocalHomologyEquiv e₁ hz₁ 4).injective
      rw [hLHS]; change (-(slabDetSign B (chartAt _ qS) qS : ℤ)) • _ = _; rw [hsign_eq]
      have hsum : intChartLocalHomologyEquiv cy hy 4 ((thetaManifoldIntOrientation t).localGen y) =
          (normalSODetSign hN t.lift cy y : ℤ) • (intEuclidLocalHomologyEquivInt 4).symm 1 := by
        have h := congrArg (intChartLocalHomologyEquiv cy hy 4)
          (normalSOToIntManifoldOrientation_localGen_eq_chart hN t.e t.e_smooth t.e_imm t.lift (subset_maximalAtlas (chart_mem_atlas _ y)) hy)
        rwa [map_zsmul, intLocalChartGen, LinearEquiv.apply_symm_apply] at h
      have hsum_emb : intChartLocalHomologyEquiv e₁ hz₁ 4
          (((thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse).localGen (.inr y)) =
          intChartLocalHomologyEquiv cy hy 4 (-((thetaManifoldIntOrientation t).localGen y)) :=
        intChartLocalHomologyEquiv_emb_slab ⟨Sum.inr, continuous_inr⟩ Sum.inr_injective cy e₁ hy hz₁
          (fun u hu ↦ by rw [hc]; exact ⟨u, hu, rfl⟩) (fun u _ ↦ he₁_inr u) (-((thetaManifoldIntOrientation t).localGen y))
      by_cases hm : Even m
      · rw [if_pos hm]; change _ = intChartLocalHomologyEquiv e₁ hz₁ 4 (-(((thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse).localGen (.inr y)))
        rw [map_neg, hsum_emb, map_neg, hsum, neg_neg, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
          Units.val_neg, Units.val_one, hm.neg_one_pow]; simp
      · rw [if_neg hm]; change _ = intChartLocalHomologyEquiv e₁ hz₁ 4 (((thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse).localGen (.inr y))
        rw [hsum_emb, map_neg, hsum, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
          Units.val_neg, Units.val_one, (Nat.not_even_iff_odd.mp hm).neg_one_pow]; simp only [neg_mul, one_mul, neg_neg, neg_smul]
        rfl
  cases h1 : O_bdy.comapHomeo φ
  cases h2 : (if Even m then ((thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse).reverse
    else (thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t).reverse)
  rw [h1, h2] at hgen; simp only at hgen; subst hgen; rfl

/-- Non-vacuous witness instantiating `slabOrientedManifold` and
`integralForm_firstPontryaginCurvatureForm_eq_zero_of_orientedBoundary` on the `ℂℙ²` cylinder. -/
theorem cp2_refl_slab_boundary_vanishing_witness :
    let s := cp2SOThetaManifold 5 11 (by omega) (by omega)
    let B := ThetaBordism.refl (by omega : 4 + 5 + 1 ≤ 11) s
    let W := slabOrientedManifold B
    Nonempty (boundaryOf W).carrier ∧
    ∃ connBdy : SmoothOrthogonalConnection 4 (boundaryOf W).carrier,
      integralForm (𝓡 4) (stdBasis 4) (boundaryOrientedAtlas W.orientedAtlas)
        (firstPontryaginCurvatureForm connBdy) = 0 := by
  let s := cp2SOThetaManifold 5 11 (by omega) (by omega)
  let B := ThetaBordism.refl (by omega : 4 + 5 + 1 ≤ 11) s
  let W := slabOrientedManifold B
  have hne : Nonempty (boundaryOf W).carrier :=
    ⟨bordismBdyHomeo B (Sum.inl (ComplexProj.cpProj 2 (ComplexProj.cpNormLift 2 0 0)))⟩
  obtain ⟨connBdy⟩ := exists_smoothOrthogonalConnection 4 (boundaryOf W).carrier
  exact ⟨hne, connBdy, integralForm_firstPontryaginCurvatureForm_eq_zero_of_orientedBoundary W connBdy⟩

end SlabOrientedAtlas

end SymmetryPhysics.Topology.GeometricBordism
