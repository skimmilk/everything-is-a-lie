/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.CollarCompactCohomology

/-!
# Boundary Fundamental Class Identity `∂_* [W, ∂W] = [∂W]`

For every compact Hausdorff smooth `(d + 1)`-manifold with boundary `W` modelled on
`(𝓡 d).prod (𝓡∂ 1)` and equipped with a `TopologicalBoundaryCollar W ∂W`, this module proves the
boundary fundamental-class identity (`collaredFundRel_boundaryConnect`):
`∂_* (collaredFundRel C) = manifoldFundamentalClass d ↥∂W`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff CategoryTheory
open scoped Classical
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### Boundary Fundamental Class `∂_* [W, ∂W] = [∂W]` -/

section BoundaryFundamentalClass

private lemma quot_relBoundary_injective_of_contractible_triple {X : Type} [TopologicalSpace X]
    {B A : Set X} (hBA : B ⊆ A) (d : ℕ)
    (hX : Subsingleton (Mod2Homology X (d + 1)))
    (hB : Function.Injective (inclHomologyMap X B d))
    (z : Mod2RelHomology X A (d + 1))
    (hz : quotHomologyMap ↥A (Subtype.val ⁻¹' B) d (relBoundaryMap X A d z) = 0) : z = 0 := by
  obtain ⟨b, hb⟩ := (exact_incl_quot_homology ↥A (Subtype.val ⁻¹' B) d).symm ▸
    LinearMap.mem_ker.mpr hz
  let φ : ↥(Subtype.val ⁻¹' B : Set ↥A) ≃ₜ ↥B :=
    { toFun := fun y ↦ ⟨y.1.1, y.2⟩, invFun := fun y ↦ ⟨⟨y.1, hBA y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk (fun y : ↥B ↦ hBA y.2)).subtype_mk
        (fun y : ↥B ↦ y.2) }
  have hcomp : inclHomologyMap X B d (Mod2RelativeHomology.homologyMap ⟨φ, φ.continuous⟩ d b) =
      inclHomologyMap X A d (inclHomologyMap ↥A (Subtype.val ⁻¹' B) d b) := by
    dsimp only [inclHomologyMap]
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← Mod2RelativeHomology.homologyMap_comp, ← Mod2RelativeHomology.homologyMap_comp]; rfl
  have hzero : inclHomologyMap X B d (Mod2RelativeHomology.homologyMap ⟨φ, φ.continuous⟩ d b) = 0 := by
    rw [hcomp, hb]
    exact LinearMap.mem_ker.mp ((exact_relBoundary_incl_homology X A d) ▸ ⟨z, rfl⟩)
  have hb0 : Mod2RelativeHomology.homologyMap ⟨φ, φ.continuous⟩ d b = 0 :=
    hB (hzero.trans (map_zero _).symm)
  have hb' : b = 0 := by
    have hinv : Mod2RelativeHomology.homologyMap ⟨φ.symm, φ.symm.continuous⟩ d
        (Mod2RelativeHomology.homologyMap ⟨φ, φ.continuous⟩ d b) = b := by
      rw [← LinearMap.comp_apply, ← Mod2RelativeHomology.homologyMap_comp]
      change Mod2RelativeHomology.homologyMap (ContinuousMap.id _) d b = b
      rw [Mod2RelativeHomology.homologyMap_id, LinearMap.id_apply]
    rw [← hinv, hb0, map_zero]
  have hbd0 : relBoundaryMap X A d z = 0 := by rw [← hb, hb', map_zero]
  obtain ⟨w, hw⟩ := (exact_quot_relBoundary_homology X A d).symm ▸ LinearMap.mem_ker.mpr hbd0
  rw [← hw, hX.elim w 0, map_zero]

private lemma modelCylinder_triple_hypotheses {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) :
    let X := ↥(Metric.ball c r ×ˢ Set.Ico (0 : ℝ) 1)
    let B : Set X := {p | ¬ (p.1.1 ∈ Metric.closedBall c (r / 2) ∧ p.1.2 ≤ 1 / 2)}
    Subsingleton (Mod2Homology X (d + 1)) ∧ Function.Injective (inclHomologyMap X B d) := by
  intro X B
  let x₀ : X := ⟨(c, 3 / 4), Metric.mem_ball_self hr, by norm_num, by norm_num⟩
  have hx₀B : x₀ ∈ B := fun h ↦ by linarith [h.2]
  have hX_sub : Subsingleton (Mod2Homology X (d + 1)) := by
    let Hx : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀) :=
      { toFun := fun p ↦
          ⟨((1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • c,
            (1 - (p.1 : ℝ)) * p.2.1.2 + (p.1 : ℝ) * (3 / 4)),
            convex_ball c r p.2.2.1 (Metric.mem_ball_self hr)
              (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel 1 (p.1 : ℝ)),
            convex_Ico (0 : ℝ) 1 p.2.2.2 ⟨by norm_num, by norm_num⟩
              (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel 1 (p.1 : ℝ))⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
          · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).add
              ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
          · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).add
              ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
        map_zero_left := fun p ↦ by ext <;> simp
        map_one_left := fun p ↦ by ext <;> simp [x₀] }
    have hPUnit : Subsingleton (Mod2Homology PUnit (d + 1)) := by
      let e0 : PUnit ≃ₜ EuclideanSpace ℝ (Fin 0) :=
        { toFun := fun _ ↦ 0, invFun := fun _ ↦ PUnit.unit
          left_inv := fun _ ↦ rfl, right_inv := fun x ↦ Subsingleton.elim 0 x }
      let eP : Mod2Homology PUnit (d + 1) ≃ₗ[ZMod 2] Mod2Homology (EuclideanSpace ℝ (Fin 0)) (d + 1) :=
        LinearEquiv.ofLinearMap (Mod2RelativeHomology.homologyMap ⟨e0, e0.continuous⟩ (d + 1))
          (Mod2RelativeHomology.homologyMap ⟨e0.symm, e0.symm.continuous⟩ (d + 1))
          (by
            rw [← Mod2RelativeHomology.homologyMap_comp]
            have h1 : (⟨e0, e0.continuous⟩ : C(PUnit, _)).comp ⟨e0.symm, e0.symm.continuous⟩ =
                ContinuousMap.id _ := ContinuousMap.ext fun x ↦ Subsingleton.elim _ _
            rw [h1, Mod2RelativeHomology.homologyMap_id])
          (by
            rw [← Mod2RelativeHomology.homologyMap_comp]
            have h2 : (⟨e0.symm, e0.symm.continuous⟩ : C(_, PUnit)).comp ⟨e0, e0.continuous⟩ =
                ContinuousMap.id _ := ContinuousMap.ext fun _ ↦ rfl
            rw [h2, Mod2RelativeHomology.homologyMap_id])
      exact (eP.trans (mod2HomologyEquivHMod2 (EuclideanSpace ℝ (Fin 0)) (d + 1))).toEquiv.subsingleton_congr.mpr
        (sanity_HMod2_pos_euclidean 0 (Nat.succ_ne_zero d))
    refine ⟨fun a b ↦ ?_⟩
    have h0 : ∀ y : Mod2Homology X (d + 1), y = 0 := fun y ↦ by
      have hid := homologyMap_eq_of_homotopy Hx (d + 1)
      rw [Mod2RelativeHomology.homologyMap_id] at hid
      have hy := LinearMap.congr_fun hid y
      have hfac : ContinuousMap.const X x₀ =
          (ContinuousMap.const PUnit x₀).comp (ContinuousMap.const X PUnit.unit) := rfl
      rw [hfac, Mod2RelativeHomology.homologyMap_comp, LinearMap.comp_apply,
        hPUnit.elim (Mod2RelativeHomology.homologyMap (ContinuousMap.const X PUnit.unit) (d + 1) y) 0,
        map_zero] at hy
      exact hy
    rw [h0 a, h0 b]
  refine ⟨hX_sub, ?_⟩
  let liftTop : C(↥B, ↥B) :=
    ⟨fun p ↦ ⟨⟨(p.1.1.1, 3 / 4), p.1.2.1, by norm_num, by norm_num⟩, fun h ↦ by linarith [h.2]⟩,
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        continuous_const |>.subtype_mk _).subtype_mk _⟩
  let rConst : C(X, ↥B) := ContinuousMap.const X ⟨x₀, hx₀B⟩
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id ↥B) liftTop :=
    { toFun := fun q ↦
        let s : ℝ := q.1
        let t' : ℝ := (1 - s) * q.2.1.1.2 + s * (3 / 4)
        have ht' : t' ∈ Set.Ico (0 : ℝ) 1 :=
          convex_Ico (0 : ℝ) 1 q.2.1.2.2 ⟨by norm_num, by norm_num⟩
            (sub_nonneg.mpr q.1.2.2) q.1.2.1 (sub_add_cancel 1 s)
        ⟨⟨(q.2.1.1.1, t'), q.2.1.2.1, ht'⟩, fun h ↦ by
          have hgt : 1 / 2 < q.2.1.1.2 := lt_of_not_ge fun hle ↦ q.2.2 ⟨h.1, hle⟩
          have hs0 : 0 ≤ s := q.1.2.1; have hs1 : s ≤ 1 := q.1.2.2
          have hle' : (1 - s) * q.2.1.1.2 + s * (3 / 4) ≤ 1 / 2 := h.2
          by_cases hs : s = 0
          · rw [hs] at hle'; linarith
          · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs); nlinarith⟩
      continuous_toFun := by
        refine (Continuous.subtype_mk (Continuous.prodMk
          (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).add
            ((continuous_subtype_val.comp continuous_fst).mul continuous_const))) _).subtype_mk _
      map_zero_left := fun p ↦ by ext <;> simp
      map_one_left := fun p ↦ by ext <;> simp [liftTop] }
  let H₂ : ContinuousMap.Homotopy liftTop (rConst.comp (subspaceInclusion B)) :=
    { toFun := fun q ↦
        ⟨⟨((1 - (q.1 : ℝ)) • q.2.1.1.1 + (q.1 : ℝ) • c, 3 / 4),
          convex_ball c r q.2.1.2.1 (Metric.mem_ball_self hr)
            (sub_nonneg.mpr q.1.2.2) q.1.2.1 (sub_add_cancel 1 (q.1 : ℝ)),
          by norm_num, by norm_num⟩, fun h ↦ by linarith [h.2]⟩
      continuous_toFun := by
        refine (Continuous.subtype_mk (Continuous.prodMk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).add
            ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
          continuous_const) _).subtype_mk _
      map_zero_left := fun p ↦ by ext <;> simp [liftTop]
      map_one_left := fun p ↦ by ext <;> simp [rConst, x₀] }
  have hcomp : (Mod2RelativeHomology.homologyMap rConst d).comp (inclHomologyMap X B d) = LinearMap.id := by
    dsimp only [inclHomologyMap]
    rw [← Mod2RelativeHomology.homologyMap_comp, ← homologyMap_eq_of_homotopy (H₁.trans H₂) d,
      Mod2RelativeHomology.homologyMap_id]
  exact Function.LeftInverse.injective (fun y ↦ LinearMap.congr_fun hcomp y)

private lemma quotHomologyMap_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : PairMap X A Y B) (k : ℕ) (x : Mod2Homology X k) :
    relHomologyMap f k (quotHomologyMap X A k x) =
      quotHomologyMap Y B k (Mod2RelativeHomology.homologyMap f.toContinuousMap k x) := by
  obtain ⟨z, rfl⟩ := homologyMk_surjective X k x
  rfl

private lemma relHomologyMap_congr_pairMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f g : PairMap X A Y B}
    (h : ∀ x, f.toContinuousMap x = g.toContinuousMap x) (k : ℕ) :
    relHomologyMap f k = relHomologyMap g k := by
  have hfg : f = g := by
    cases f; cases g; congr 1; exact ContinuousMap.ext h
  rw [hfg]

private lemma collaredFundRel_local_ne_zero {d : ℕ} {W : Type} [TopologicalSpace W] [T2Space W]
    [CompactSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {p : ↥((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W)} (hp : p.1 ∉ collarNbhd C ε) :
    relHomologyMap (relInclPairMap (A := ((𝓡 d).prod (𝓡∂ 1)).boundary W) (B := ({p.1}ᶜ : Set W))
      fun _ hw hEq ↦ p.2 (Set.mem_singleton_iff.mp hEq ▸ hw)) (d + 1)
      (topRelHomologyEquivMod2 W (((𝓡 d).prod (𝓡∂ 1)).boundary W) (d + 1) (collaredFundRel C)) ≠ 0 := by
  let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary W
  let intW := ↥(bdyᶜ : Set W)
  have hfund := congrArg (topRelHomologyEquivMod2 W (collarNbhd C ε) (d + 1))
    (congrArg (collarRetractHomologyEquiv C hε hε1 (d + 1)) (collaredFundRel_eq_of_eps C hε hε1))
  dsimp only [collarLevelHomologyEquiv, LinearEquiv.trans_apply] at hfund
  rw [LinearEquiv.apply_symm_apply, collarRetractHomologyEquiv_apply] at hfund
  have hmaps : Set.MapsTo (ContinuousMap.id W) bdy (collarNbhd C ε) :=
    fun _ hw ↦ bdy_subset_collarNbhd C hε hw
  have hfund' : relHomologyMap (relInclPairMap (bdy_subset_collarNbhd C hε)) (d + 1)
      (topRelHomologyEquivMod2 W bdy (d + 1) (collaredFundRel C)) =
      topRelHomologyEquivMod2 W (collarNbhd C ε) (d + 1)
        (collarExcisionHomologyEquiv C hε (d + 1)
          (collarUnivHomologyEquiv C hε (d + 1)
            ((interiorOrientationSystem d W).fundClass Set.univ isOpen_univ (collarCompact C hε)))) := by
    rw [← hfund]
    exact (topRelHomologyEquivMod2_natural (ContinuousMap.id W) hmaps (d + 1) (collaredFundRel C)).symm
  have hN_pt : collarNbhd C ε ⊆ ({p.1}ᶜ : Set W) :=
    fun _ hw hEq ↦ hp (Set.mem_singleton_iff.mp hEq ▸ hw)
  have hp_K : (⟨p, trivial⟩ : ↥(Set.univ : Set intW)).1 ∈ (collarCompact C hε).1 := hp
  let pExc := mod2RelHomology_excision_open C.isOpen_bdyCompl (by
    rw [isOpen_compl_singleton.interior_eq]; intro _ hw hEq
    exact hw (Set.mem_singleton_iff.mp hEq ▸ p.2)) (d + 1)
  let eUniv := relHomologyEquivOfPairHomeomorph
    (A := ({(⟨p, trivial⟩ : ↥(Set.univ : Set intW))}ᶜ : Set ↥(Set.univ : Set intW)))
    (B := (Subtype.val ⁻¹' ({p.1}ᶜ : Set W) : Set intW))
    (Homeomorph.Set.univ intW) (fun u ↦ by
      change u ≠ ⟨p, trivial⟩ ↔ u.1.1 ≠ p.1
      exact not_congr ⟨fun h ↦ congrArg (fun z : ↥(Set.univ : Set intW) ↦ z.1.1) h,
        fun h ↦ Subtype.ext (Subtype.ext h)⟩) (d + 1)
  let μ₀ := manifoldLocalFundMod2 (d := d + 1) intW Set.univ isOpen_univ (collarCompact C hε)
  have hEq : relHomologyMap (relInclPairMap (A := bdy) (B := ({p.1}ᶜ : Set W))
      fun _ hw hEq ↦ p.2 (Set.mem_singleton_iff.mp hEq ▸ hw)) (d + 1)
      (topRelHomologyEquivMod2 W bdy (d + 1) (collaredFundRel C)) =
      pExc (eUniv (localRestrictFromUCompl (collarCompact C hε) ⟨p, trivial⟩ hp_K (d + 1) μ₀)) := by
    let pInclN : PairMap intW (Subtype.val ⁻¹' collarNbhd C ε) W (collarNbhd C ε) :=
      ⟨subspaceInclusion (bdyᶜ : Set W), fun _ h ↦ h⟩
    let pUnivN : PairMap ↥(Set.univ : Set intW) (uCompl Set.univ (collarCompact C hε))
        intW (Subtype.val ⁻¹' collarNbhd C ε) :=
      ⟨univValC (bdy := bdy), univVal_mapsTo C hε⟩
    let pInclPt : PairMap intW (Subtype.val ⁻¹' ({p.1}ᶜ : Set W)) W ({p.1}ᶜ : Set W) :=
      ⟨subspaceInclusion (bdyᶜ : Set W), fun _ h ↦ h⟩
    let pUnivPt : PairMap ↥(Set.univ : Set intW) ({⟨p, trivial⟩}ᶜ) intW (Subtype.val ⁻¹' ({p.1}ᶜ : Set W)) :=
      ⟨⟨Homeomorph.Set.univ intW, (Homeomorph.Set.univ intW).continuous⟩,
        fun u hu hEq ↦ hu (Set.mem_singleton_iff.mpr (Subtype.ext (Subtype.ext hEq)))⟩
    let pLoc : PairMap ↥(Set.univ : Set intW) (uCompl Set.univ (collarCompact C hε))
        ↥(Set.univ : Set intW) ({⟨p, trivial⟩}ᶜ) :=
      relInclPairMap fun _ hy hEq ↦ hy (Set.mem_singleton_iff.mp hEq ▸ hp_K)
    have hfac : relHomologyMap (relInclPairMap (A := bdy) (B := ({p.1}ᶜ : Set W))
        fun _ hw hEq ↦ p.2 (Set.mem_singleton_iff.mp hEq ▸ hw)) (d + 1)
        (topRelHomologyEquivMod2 W bdy (d + 1) (collaredFundRel C)) =
        relHomologyMap (relInclPairMap hN_pt) (d + 1)
          (relHomologyMap (relInclPairMap (bdy_subset_collarNbhd C hε)) (d + 1)
            (topRelHomologyEquivMod2 W bdy (d + 1) (collaredFundRel C))) := by
      rw [← LinearMap.comp_apply, ← relHomologyMap_comp]
      exact LinearMap.congr_fun (relHomologyMap_congr_pairMap (fun _ ↦ rfl) (d + 1)) _
    have h1 : topRelHomologyEquivMod2 W (collarNbhd C ε) (d + 1)
        (collarExcisionHomologyEquiv C hε (d + 1) (collarUnivHomologyEquiv C hε (d + 1)
          ((interiorOrientationSystem d W).fundClass Set.univ isOpen_univ (collarCompact C hε)))) =
        relHomologyMap pInclN (d + 1) (relHomologyMap pUnivN (d + 1) μ₀) := by
      have hExc : ∀ z, collarExcisionHomologyEquiv C hε (d + 1) z =
          topRelHomologyMap pInclN.toContinuousMap pInclN.mapsTo (d + 1) z := fun _ ↦ rfl
      have hUniv : ∀ z, collarUnivHomologyEquiv C hε (d + 1) z =
          topRelHomologyMap pUnivN.toContinuousMap pUnivN.mapsTo (d + 1) z := fun _ ↦ rfl
      have hFund : (interiorOrientationSystem d W).fundClass Set.univ isOpen_univ (collarCompact C hε) =
          (topRelHomologyEquivMod2 ↥(Set.univ : Set intW)
            (uCompl Set.univ (collarCompact C hε)) (d + 1)).symm μ₀ := rfl
      rw [hExc, hUniv, hFund, topRelHomologyEquivMod2_natural, topRelHomologyEquivMod2_natural,
        LinearEquiv.apply_symm_apply]
    have hMid : relHomologyMap (relInclPairMap hN_pt) (d + 1)
          (relHomologyMap pInclN (d + 1) (relHomologyMap pUnivN (d + 1) μ₀)) =
        relHomologyMap pInclPt (d + 1)
          (relHomologyMap pUnivPt (d + 1) (relHomologyMap pLoc (d + 1) μ₀)) := by
      have hL : relHomologyMap (relInclPairMap hN_pt) (d + 1)
            (relHomologyMap pInclN (d + 1) (relHomologyMap pUnivN (d + 1) μ₀)) =
          relHomologyMap (((relInclPairMap hN_pt).comp pInclN).comp pUnivN) (d + 1) μ₀ := by
        rw [relHomologyMap_comp, relHomologyMap_comp]; rfl
      have hR : relHomologyMap pInclPt (d + 1)
            (relHomologyMap pUnivPt (d + 1) (relHomologyMap pLoc (d + 1) μ₀)) =
          relHomologyMap ((pInclPt.comp pUnivPt).comp pLoc) (d + 1) μ₀ := by
        rw [relHomologyMap_comp, relHomologyMap_comp]; rfl
      rw [hL, hR]
      exact LinearMap.congr_fun (relHomologyMap_congr_pairMap (fun _ ↦ rfl) (d + 1)) μ₀
    have hR : pExc (eUniv (localRestrictFromUCompl (collarCompact C hε) ⟨p, trivial⟩ hp_K (d + 1) μ₀)) =
        relHomologyMap pInclPt (d + 1) (relHomologyMap pUnivPt (d + 1) (relHomologyMap pLoc (d + 1) μ₀)) := by
      have hpExc : ∀ z, pExc z = relHomologyMap pInclPt (d + 1) z := fun z ↦
        mod2RelHomology_excision_open_apply C.isOpen_bdyCompl _ (d + 1) z
      rw [hpExc]; rfl
    exact hfac.trans ((congrArg (relHomologyMap (relInclPairMap hN_pt) (d + 1)) (hfund'.trans h1)).trans
      (hMid.trans hR.symm))
  rw [hEq]; intro h0
  exact manifoldLocalFundMod2_ne_zero isOpen_univ (collarCompact C hε) ⟨p, trivial⟩ hp_K
    (eUniv.injective ((pExc.injective (h0.trans (map_zero pExc).symm)).trans (map_zero eUniv).symm))

/-- **Boundary Fundamental Class Theorem:** for every compact Hausdorff smooth `(d + 1)`-manifold
with boundary `W` equipped with a `TopologicalBoundaryCollar`, the connecting map `∂_*` sends
`collaredFundRel C` to `manifoldFundamentalClass d ↥∂W`. -/
theorem collaredFundRel_boundaryConnect {d : ℕ} {W : Type} [TopologicalSpace W] [T2Space W]
    [CompactSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W)) :
    topHomologyEquivMod2 ↥(((𝓡 d).prod (𝓡∂ 1)).boundary W) d
        (Mod2CapProduct.homologyMap (subspaceSSetIso W (((𝓡 d).prod (𝓡∂ 1)).boundary W)).inv d
          (Mod2CapProduct.boundaryConnect (topSSet W)
            (subspaceSubcomplex W (((𝓡 d).prod (𝓡∂ 1)).boundary W)) d (collaredFundRel C))) =
      manifoldFundamentalClass d ↥(((𝓡 d).prod (𝓡∂ 1)).boundary W) := by
  let bdy := ((𝓡 d).prod (𝓡∂ 1)).boundary W
  let intW := ↥(bdyᶜ : Set W)
  rw [topRelHomologyEquivMod2_boundaryConnect]
  refine manifoldFundamentalClass_unique fun x ↦ ?_
  intro hzero
  let μW := topRelHomologyEquivMod2 W bdy (d + 1) (collaredFundRel C)
  let e := chartAt (EuclideanSpace ℝ (Fin d)) x
  let c := e x
  have hxS : x ∈ e.source := mem_chart_source _ x
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp e.open_target c (e.map_source hxS)
  let Ux : Set ↥bdy := e.source ∩ e ⁻¹' Metric.ball c r
  let Dx : Set ↥bdy := e.symm '' Metric.closedBall c (r / 2)
  have hDx_sub_target : Metric.closedBall c (r / 2) ⊆ e.target :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hDx_comp : IsCompact Dx :=
    (isCompact_closedBall c (r / 2)).image_of_continuousOn (e.continuousOn_symm.mono hDx_sub_target)
  have hDx_sub_src : Dx ⊆ e.source := (e.mapsTo_symm.mono_left hDx_sub_target).image_subset
  have hDx_img : e '' Dx = Metric.closedBall c (r / 2) := by
    ext y; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [e.right_inv (hDx_sub_target hz)]
    · intro hy; exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.right_inv (hDx_sub_target hy)⟩
  have hDx_conv : Convex ℝ (e '' Dx) := hDx_img ▸ convex_closedBall c (r / 2)
  have hx_mem_Dx : x ∈ Dx := ⟨c, Metric.mem_closedBall_self (half_pos hr_pos).le, e.left_inv hxS⟩
  have hDx_sub_Ux : Dx ⊆ Ux := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨e.map_target (hDx_sub_target hz), ?_⟩
    change e (e.symm z) ∈ Metric.ball c r
    rw [e.right_inv (hDx_sub_target hz)]; exact Metric.closedBall_subset_ball (half_lt_self hr_pos) hz
  have hDx_zero : quotHomologyMap ↥bdy (Dxᶜ : Set ↥bdy) d (relBoundaryMap W bdy d μW) = 0 := by
    have hbij := relHomology_chart_convex_iso_point e hDx_comp hDx_sub_src hDx_conv hx_mem_Dx d
    apply hbij.1; rw [map_zero]
    have hcomp : localRestrictMap x hx_mem_Dx d
        (quotHomologyMap ↥bdy (Dxᶜ : Set ↥bdy) d (relBoundaryMap W bdy d μW)) =
        localHomologyMap ↥bdy x d (relBoundaryMap W bdy d μW) := by
      dsimp only [localRestrictMap, localHomologyMap]
      rw [quotHomologyMap_natural]
      change quotHomologyMap ↥bdy ({x}ᶜ : Set ↥bdy) d
        (Mod2RelativeHomology.homologyMap (ContinuousMap.id ↥bdy) d (relBoundaryMap W bdy d μW)) = _
      rw [Mod2RelativeHomology.homologyMap_id, LinearMap.id_apply]
    rw [hcomp]; exact hzero
  let ψ : (↥bdy × Set.Ico (0 : ℝ) 1) ≃ₜ C.collarSet :=
    ((collarBaseHomeo C).symm.prodCongr (Homeomorph.refl _)).trans C.collarHomeo
  have hψ0 : ∀ y : ↥bdy, (ψ (y, ⟨0, le_rfl, zero_lt_one⟩) : W) = y.1 := fun y ↦ by
    change (C.collarHomeo ((collarBaseHomeo C).symm y, ⟨0, le_rfl, zero_lt_one⟩) : W) = y.1
    exact congrArg Subtype.val ((collarBaseHomeo C).apply_symm_apply y)
  have hψ_bdy : ∀ p : ↥bdy × Set.Ico (0 : ℝ) 1, (ψ p : W) ∈ bdy ↔ p.2.1 = 0 :=
    fun p ↦ C.mem_bdy_iff ((collarBaseHomeo C).symm p.1, p.2)
  have hψ_N : ∀ (ε : ℝ) (p : ↥bdy × Set.Ico (0 : ℝ) 1),
      (ψ p : W) ∈ collarNbhd C ε ↔ p.2.1 < ε := fun ε p ↦ by
    constructor
    · rintro ⟨q, hq, hEq⟩
      have hqp : q = ((collarBaseHomeo C).symm p.1, p.2) := C.collarHomeo.injective (Subtype.ext hEq)
      rw [hqp] at hq; exact hq
    · intro hp; exact ⟨((collarBaseHomeo C).symm p.1, p.2), hp, rfl⟩
  let N : Set W := collarNbhd C (1 / 4)
  have hN_open : IsOpen N := isOpen_collarNbhd C (1 / 4)
  have hqpos : (0 : ℝ) < 1 / 4 := by norm_num
  have hq1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  let halfIco : Set (Set.Ico (0 : ℝ) 1) := {t | t.1 ≤ 1 / 2}
  have hHalfComp : IsCompact halfIco := by
    have himg : halfIco = (fun y : Set.Icc (0 : ℝ) (1 / 2) ↦
        (⟨y.1, y.2.1, lt_of_le_of_lt y.2.2 (by norm_num)⟩ : Set.Ico (0 : ℝ) 1)) '' Set.univ := by
      ext t; exact ⟨fun ht ↦ ⟨⟨t.1, t.2.1, ht⟩, trivial, rfl⟩, by rintro ⟨y, _, rfl⟩; exact y.2.2⟩
    rw [himg]; exact isCompact_univ.image (continuous_subtype_val.subtype_mk _)
  let Qx : Set W := (fun p : ↥bdy × Set.Ico (0 : ℝ) 1 ↦ (ψ p : W)) '' (Dx ×ˢ halfIco)
  have hQx_closed : IsClosed Qx :=
    ((hDx_comp.prod hHalfComp).image (continuous_subtype_val.comp ψ.continuous)).isClosed
  let Bout : Set W := Qxᶜ
  have hBout_open : IsOpen Bout := hQx_closed.isOpen_compl
  let A : Set W := N ∪ Bout
  have hA_open : IsOpen A := hN_open.union hBout_open
  have hbdy_A : bdy ⊆ A := (bdy_subset_collarNbhd C hqpos).trans Set.subset_union_left
  let zx : Mod2RelHomology W A (d + 1) := relHomologyMap (relInclPairMap hbdy_A) (d + 1) μW
  have hDxC_Bout : ∀ y : ↥bdy, y ∈ (Dxᶜ : Set ↥bdy) → y.1 ∈ Bout := fun y hy hQ ↦ by
    rcases hQ with ⟨p, ⟨hpD, _⟩, hpy⟩
    have hpy' : (ψ p : W) = y.1 := hpy
    have hp0 : p.2.1 = 0 := (hψ_bdy p).mp (hpy'.symm ▸ y.2)
    have hpEq : p = (p.1, ⟨0, le_rfl, zero_lt_one⟩) := Prod.ext rfl (Subtype.ext hp0)
    have hyEq : p.1 = y := Subtype.ext (by rw [← hψ0 p.1, ← hpEq, hpy'])
    exact hy (hyEq ▸ hpD)
  let ιBA : PairMap ↥bdy (Dxᶜ : Set ↥bdy) ↥A (Subtype.val ⁻¹' Bout) :=
    ⟨subsetIncl hbdy_A, fun y hy ↦ hDxC_Bout y hy⟩
  have hA_zero : quotHomologyMap ↥A (Subtype.val ⁻¹' Bout) d (relBoundaryMap W A d zx) = 0 := by
    have hcomm : quotHomologyMap ↥A (Subtype.val ⁻¹' Bout) d (relBoundaryMap W A d zx) =
        relHomologyMap ιBA d (quotHomologyMap ↥bdy (Dxᶜ : Set ↥bdy) d (relBoundaryMap W bdy d μW)) := by
      rw [quotHomologyMap_natural]
      congr 1
      exact (LinearMap.congr_fun (relBoundaryMap_natural (relInclPairMap hbdy_A) d) μW).symm
    rw [hcomm, hDx_zero, map_zero]
  let Ex : Set W := (fun p : ↥bdy × Set.Ico (0 : ℝ) 1 ↦ (ψ p : W)) '' (Ux ×ˢ Set.univ)
  have hUx_open : IsOpen Ux := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hEx_open : IsOpen Ex := by
    have hEq : Ex = Subtype.val '' (ψ '' (Ux ×ˢ Set.univ)) := Set.image_comp Subtype.val ψ _
    rw [hEq]
    exact C.isOpen_collarSet.isOpenMap_subtype_val _ (ψ.isOpenMap _ (hUx_open.prod isOpen_univ))
  have hExC_Bout : Exᶜ ⊆ Bout := fun w hw hQ ↦ hw <| by
    rcases hQ with ⟨p, ⟨hpD, _⟩, rfl⟩; exact ⟨p, ⟨hDx_sub_Ux hpD, trivial⟩, rfl⟩
  have hExC_A : Exᶜ ⊆ interior A := by
    rw [hA_open.interior_eq]; exact hExC_Bout.trans Set.subset_union_right
  let eExc1 := mod2RelHomology_excision_open hEx_open hExC_A (d + 1)
  let zE := eExc1.symm zx
  let Φ : ↥Ex ≃ₜ ↥(Metric.ball c r ×ˢ Set.Ico (0 : ℝ) 1) :=
    { toFun := fun w ↦
        have hwC : w.1 ∈ C.collarSet := by rcases w.2 with ⟨p, _, hp⟩; rw [← hp]; exact (ψ p).2
        let q := ψ.symm ⟨w.1, hwC⟩
        have hqU : q.1 ∈ Ux := by
          rcases w.2 with ⟨p, hp, hpw⟩
          have hqp : q = p := by
            have hEq : ψ p = ⟨w.1, hwC⟩ := Subtype.ext hpw
            change ψ.symm ⟨w.1, hwC⟩ = p; rw [← hEq, ψ.symm_apply_apply]
          rw [hqp]; exact hp.1
        ⟨(e q.1, q.2.1), hqU.2, q.2.2⟩
      invFun := fun v ↦
        let y : ↥bdy := e.symm v.1.1
        have hyU : y ∈ Ux := ⟨e.map_target (hr_sub v.2.1), by
          change e (e.symm v.1.1) ∈ Metric.ball c r; rw [e.right_inv (hr_sub v.2.1)]; exact v.2.1⟩
        ⟨(ψ (y, ⟨v.1.2, v.2.2⟩) : W), ⟨(y, ⟨v.1.2, v.2.2⟩), ⟨hyU, trivial⟩, rfl⟩⟩
      left_inv := fun w ↦ by
        ext1
        have hwC : w.1 ∈ C.collarSet := by rcases w.2 with ⟨p, _, hp⟩; rw [← hp]; exact (ψ p).2
        let q := ψ.symm ⟨w.1, hwC⟩
        have hqU : q.1 ∈ Ux := by
          rcases w.2 with ⟨p, hp, hpw⟩
          have hqp : q = p := by
            have hEq : ψ p = ⟨w.1, hwC⟩ := Subtype.ext hpw
            change ψ.symm ⟨w.1, hwC⟩ = p; rw [← hEq, ψ.symm_apply_apply]
          rw [hqp]; exact hp.1
        have hqEq : (e.symm (e q.1), (⟨q.2.1, q.2.2⟩ : Set.Ico (0 : ℝ) 1)) = q :=
          Prod.ext (e.left_inv hqU.1) rfl
        change (ψ (e.symm (e q.1), ⟨q.2.1, q.2.2⟩) : W) = w.1
        rw [hqEq]; exact congrArg Subtype.val (ψ.apply_symm_apply ⟨w.1, hwC⟩)
      right_inv := fun v ↦ by
        ext1; refine Prod.ext ?_ ?_
        · change e (ψ.symm (ψ (e.symm v.1.1, ⟨v.1.2, v.2.2⟩))).1 = v.1.1
          rw [ψ.symm_apply_apply, e.right_inv (hr_sub v.2.1)]
        · change (ψ.symm (ψ (e.symm v.1.1, ⟨v.1.2, v.2.2⟩))).2.1 = v.1.2
          rw [ψ.symm_apply_apply]
      continuous_toFun := by
        have hq : Continuous (fun w : ↥Ex ↦
            ψ.symm ⟨w.1, by rcases w.2 with ⟨p, _, hp⟩; rw [← hp]; exact (ψ p).2⟩) :=
          ψ.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
        have hqS : ∀ w : ↥Ex, (ψ.symm ⟨w.1, by rcases w.2 with ⟨p, _, hp⟩; rw [← hp]; exact (ψ p).2⟩).1 ∈ e.source :=
          fun w ↦ by
            rcases w.2 with ⟨p, hp, hpw⟩
            have hwC : w.1 ∈ C.collarSet := by rw [← hpw]; exact (ψ p).2
            have hEq : ψ p = ⟨w.1, hwC⟩ := Subtype.ext hpw
            have hqp : ψ.symm ⟨w.1, hwC⟩ = p := by rw [← hEq, ψ.symm_apply_apply]
            rw [hqp]; exact hp.1.1
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact e.continuousOn.comp_continuous (continuous_fst.comp hq) hqS
        · exact continuous_subtype_val.comp (continuous_snd.comp hq)
      continuous_invFun := by
        have heS : Continuous (fun v : ↥(Metric.ball c r ×ˢ Set.Ico (0 : ℝ) 1) ↦ e.symm v.1.1) :=
          e.continuousOn_symm.comp_continuous (continuous_fst.comp continuous_subtype_val)
            (fun v ↦ hr_sub v.2.1)
        refine (continuous_subtype_val.comp (ψ.continuous.comp
          (heS.prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun v ↦ v.2.2))))).subtype_mk _ }
  let UA : Set ↥A := Subtype.val ⁻¹' Ex
  have hUA_open : IsOpen UA := hEx_open.preimage continuous_subtype_val
  have hUAC_Bout : UAᶜ ⊆ interior (Subtype.val ⁻¹' Bout : Set ↥A) := by
    rw [(hBout_open.preimage continuous_subtype_val).interior_eq]; intro a ha; exact hExC_Bout ha
  let eExcA := mod2RelHomology_excision_open hUA_open hUAC_Bout d
  let AE : Set ↥Ex := Subtype.val ⁻¹' A
  let BE : Set ↥Ex := Subtype.val ⁻¹' Bout
  let φAE : ↥AE ≃ₜ ↥UA :=
    { toFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, y.1.2⟩, invFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, y.1.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have hE_zero : quotHomologyMap ↥AE (Subtype.val ⁻¹' BE) d (relBoundaryMap ↥Ex AE d zE) = 0 := by
    let eHomeoAE := relHomologyEquivOfPairHomeomorph (A := (Subtype.val ⁻¹' BE : Set ↥AE))
      (B := (Subtype.val ⁻¹' (Subtype.val ⁻¹' Bout : Set ↥A) : Set ↥UA)) φAE (fun _ ↦ Iff.rfl) d
    apply eHomeoAE.injective; apply eExcA.injective; rw [map_zero, map_zero]
    have hcomm : eExcA (eHomeoAE (quotHomologyMap ↥AE (Subtype.val ⁻¹' BE) d (relBoundaryMap ↥Ex AE d zE))) =
        quotHomologyMap ↥A (Subtype.val ⁻¹' Bout) d (relBoundaryMap W A d (eExc1 zE)) := by
      have hExc_eq : eExcA (eHomeoAE (quotHomologyMap ↥AE (Subtype.val ⁻¹' BE) d (relBoundaryMap ↥Ex AE d zE))) =
          relHomologyMap (⟨subspaceInclusion UA, fun _ h ↦ h⟩ :
            PairMap ↥UA (Subtype.val ⁻¹' (Subtype.val ⁻¹' Bout : Set ↥A)) ↥A (Subtype.val ⁻¹' Bout)) d
            (relHomologyMap (⟨⟨φAE, φAE.continuous⟩, fun _ h ↦ h⟩ :
              PairMap ↥AE (Subtype.val ⁻¹' BE) ↥UA (Subtype.val ⁻¹' (Subtype.val ⁻¹' Bout : Set ↥A))) d
              (quotHomologyMap ↥AE (Subtype.val ⁻¹' BE) d (relBoundaryMap ↥Ex AE d zE))) := by
        dsimp only [eExcA, eHomeoAE, relHomologyEquivOfPairHomeomorph]
        rw [mod2RelHomology_excision_open_apply]; rfl
      rw [hExc_eq, ← LinearMap.comp_apply, ← relHomologyMap_comp, quotHomologyMap_natural]
      congr 1
      have hbd := LinearMap.congr_fun (relBoundaryMap_natural
        (⟨subspaceInclusion Ex, fun _ h ↦ h⟩ : PairMap ↥Ex (Subtype.val ⁻¹' A) W A) d) zE
      dsimp only [LinearMap.comp_apply] at hbd
      have hExc1_eq : relHomologyMap
          (⟨subspaceInclusion Ex, fun _ h ↦ h⟩ : PairMap ↥Ex (Subtype.val ⁻¹' A) W A) (d + 1) zE =
          eExc1 zE := (mod2RelHomology_excision_open_apply hEx_open hExC_A (d + 1) zE).symm
      rw [hExc1_eq] at hbd
      exact hbd
    rw [hcomm, LinearEquiv.apply_symm_apply]; exact hA_zero
  let Xm := ↥(Metric.ball c r ×ˢ Set.Ico (0 : ℝ) 1)
  let Bm : Set Xm := {p | ¬ (p.1.1 ∈ Metric.closedBall c (r / 2) ∧ p.1.2 ≤ 1 / 2)}
  let Am : Set Xm := {p | p.1.2 < 1 / 4 ∨ ¬ (p.1.1 ∈ Metric.closedBall c (r / 2) ∧ p.1.2 ≤ 1 / 2)}
  have hBm_Am : Bm ⊆ Am := fun _ hp ↦ Or.inr hp
  have hΦ_B : ∀ w : ↥Ex, w ∈ BE ↔ Φ w ∈ Bm := fun w ↦ by
    have hwC : w.1 ∈ C.collarSet := by rcases w.2 with ⟨p, _, hp⟩; rw [← hp]; exact (ψ p).2
    let q := ψ.symm ⟨w.1, hwC⟩
    have hqU : q.1 ∈ Ux := by
      rcases w.2 with ⟨p, hp, hpw⟩
      have hqp : q = p := by
        have hEq : ψ p = ⟨w.1, hwC⟩ := Subtype.ext hpw
        change ψ.symm ⟨w.1, hwC⟩ = p; rw [← hEq, ψ.symm_apply_apply]
      rw [hqp]; exact hp.1
    change ¬ w.1 ∈ Qx ↔ ¬ (e q.1 ∈ Metric.closedBall c (r / 2) ∧ q.2.1 ≤ 1 / 2)
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨p, ⟨hpD, hpH⟩, hpw⟩
      have hqp : q = p := by
        have hEq : ψ p = ⟨w.1, hwC⟩ := Subtype.ext hpw
        change ψ.symm ⟨w.1, hwC⟩ = p; rw [← hEq, ψ.symm_apply_apply]
      rw [hqp]; exact ⟨hDx_img ▸ Set.mem_image_of_mem e hpD, hpH⟩
    · rintro ⟨hqB, hqH⟩
      exact ⟨q, ⟨⟨e q.1, hqB, e.left_inv hqU.1⟩, hqH⟩, congrArg Subtype.val (ψ.apply_symm_apply ⟨w.1, hwC⟩)⟩
  have hΦ_A : ∀ w : ↥Ex, w ∈ AE ↔ Φ w ∈ Am := fun w ↦ by
    have hwC : w.1 ∈ C.collarSet := by rcases w.2 with ⟨p, _, hp⟩; rw [← hp]; exact (ψ p).2
    let q := ψ.symm ⟨w.1, hwC⟩
    have hNiff : w.1 ∈ N ↔ q.2.1 < 1 / 4 := by
      have hEq : (ψ q : W) = w.1 := congrArg Subtype.val (ψ.apply_symm_apply ⟨w.1, hwC⟩)
      rw [← hEq]; exact hψ_N (1 / 4) q
    exact or_congr hNiff (hΦ_B w)
  let eΦ := relHomologyEquivOfPairHomeomorph Φ hΦ_A (d + 1)
  have hzE_zero : zE = 0 := by
    apply eΦ.injective; rw [map_zero]
    have ⟨hXm, hBm⟩ := modelCylinder_triple_hypotheses c hr_pos
    refine quot_relBoundary_injective_of_contractible_triple hBm_Am d hXm hBm (eΦ zE) ?_
    let fΦ : PairMap ↥Ex AE Xm Am := ⟨⟨Φ, Φ.continuous⟩, fun w hw ↦ (hΦ_A w).mp hw⟩
    let fΦA : PairMap ↥AE (Subtype.val ⁻¹' BE) ↥Am (Subtype.val ⁻¹' Bm) :=
      ⟨fΦ.restrictSubspace, fun y hy ↦ (hΦ_B y.1).mp hy⟩
    have hcomm : quotHomologyMap ↥Am (Subtype.val ⁻¹' Bm) d (relBoundaryMap Xm Am d (eΦ zE)) =
        relHomologyMap fΦA d (quotHomologyMap ↥AE (Subtype.val ⁻¹' BE) d (relBoundaryMap ↥Ex AE d zE)) := by
      rw [quotHomologyMap_natural]
      exact congrArg (quotHomologyMap ↥Am (Subtype.val ⁻¹' Bm) d)
        (LinearMap.congr_fun (relBoundaryMap_natural fΦ d) zE).symm
    rw [hcomm, hE_zero, map_zero]
  have hzx_zero : zx = 0 := by
    rw [← eExc1.apply_symm_apply zx]; change eExc1 zE = 0; rw [hzE_zero, map_zero]
  let tInt : Set.Ico (0 : ℝ) 1 := ⟨3 / 8, by norm_num, by norm_num⟩
  have hpInt_bdyC : (ψ (x, tInt) : W) ∈ bdyᶜ := by
    change ¬ (ψ (x, tInt) : W) ∈ bdy; rw [hψ_bdy]; norm_num [tInt]
  let pInt : intW := ⟨(ψ (x, tInt) : W), hpInt_bdyC⟩
  have hpInt_notN : pInt.1 ∉ N := by rw [hψ_N]; norm_num [tInt]
  have hpInt_notBout : pInt.1 ∉ Bout :=
    fun h ↦ h ⟨(x, tInt), ⟨hx_mem_Dx, show tInt.1 ≤ 1 / 2 by norm_num [tInt]⟩, rfl⟩
  have hA_sub_pt : A ⊆ ({pInt.1}ᶜ : Set W) := fun w hw hEq ↦ by
    rw [Set.mem_singleton_iff.mp hEq] at hw; exact hw.elim hpInt_notN hpInt_notBout
  have hpt_zero : relHomologyMap (relInclPairMap hA_sub_pt) (d + 1) zx = 0 := by
    rw [hzx_zero, map_zero]
  have hpt_eq : relHomologyMap (relInclPairMap hA_sub_pt) (d + 1) zx =
      relHomologyMap (relInclPairMap (A := bdy) (B := ({pInt.1}ᶜ : Set W))
        fun _ hw hEq ↦ pInt.2 (Set.mem_singleton_iff.mp hEq ▸ hw)) (d + 1) μW := by
    dsimp only [zx]; rw [← LinearMap.comp_apply, ← relHomologyMap_comp]; rfl
  rw [hpt_eq] at hpt_zero
  exact collaredFundRel_local_ne_zero C hqpos hq1 hpInt_notN hpt_zero

end BoundaryFundamentalClass

end SymmetryPhysics.Topology.GeometricBordism
