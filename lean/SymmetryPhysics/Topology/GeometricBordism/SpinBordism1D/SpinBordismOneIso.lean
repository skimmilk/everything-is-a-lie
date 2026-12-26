/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinBordismGroupOne
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.DoubleCoverCohomology
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.AbsoluteCohomologyMV
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.ClosedOrientedSurfaceRayBundle
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinBordismOneCapFraming
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.PontryaginBordismInvariance

/-!
# Isomorphism `Ω₁^Spin ≃+ ZMod 2`

Completes the classification of the 1-dimensional Spin bordism group `SpinBordismGroup1`:

1. **Mod-2 cohomology on `S¹` and boundary pairing vanishing (`sphere1_cohomology1_eq_of_ne_zero`,
   `boundary_evalM_eq_zero`):** `H¹(S¹; 𝔽₂)` has a unique nonzero class (by Poincaré duality), and
   every class pulled back from a compact collared 2-manifold `W` with `∂W = S¹` pairs to `0`
   against `[S¹]` (by `collaredFundRel_boundaryConnect` and exactness of `(W, ∂W)`).
2. **Non-null-bordance of the Lie-framed circle (`spinBordism1Class_lie_ne_zero`):** closing a
   hypothetical spin null-bordism `W` of `lieSpinCircle` with `D²` yields a closed oriented surface
   `Σ = W ∪_{S¹} D²`. Comparing `doubleCoverClass` of `spinW` on `U_W` and `boundingSpinCircle` on
   `U_D` via Mayer–Vietoris and `ClosedSurface2.unitTangentBundle2_baseProj_injective` produces a
   class on `W` whose restriction to `∂W = S¹` is nonzero, contradicting `boundary_evalM_eq_zero`.
3. **Group isomorphism (`spinBordism1ParityHom`, `omegaSpin1_iso_zmod2`):** establishes the
   bijective group homomorphism `SpinBordismGroup1 →+ ZMod 2` sending `[boundingSpinCircle] ↦ 0`
   and `[lieSpinCircle] ↦ 1`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Metric Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace SymmetryPhysics.Topology.GeometricBordism

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.WuTheorem
open SymmetryPhysics.Topology.GeometricBordism.Generators

local instance : ChartedSpace H2 ClosedDiskTwo := instChartedSpaceClosedDiskTwo
local instance : IsManifold J2 ∞ ClosedDiskTwo := instIsManifoldClosedDiskTwo

/-! ### 1. Mod-2 Cohomology of `S¹`, Antipodal Homotopy, and Boundary Pairing Vanishing -/

private lemma zmod2_cases (r : ZMod 2) : r = 0 ∨ r = 1 := by revert r; decide

private lemma cup_one_zero_zero {S : SSet.{0}} (x : Mod2CapProduct.Cohomology S 1)
    (y : Mod2CapProduct.Cohomology S (1 - 1)) (hy : y = 0) :
    cohomologyCast S (Nat.add_sub_of_le (le_refl 1)) (cup S x y) = 0 := by rw [hy, map_zero, map_zero]

private lemma cup_one_zero_const {S : SSet.{0}} (x : Mod2CapProduct.Cohomology S 1)
    (y : Mod2CapProduct.Cohomology S (1 - 1)) (hy : y = cohomologyOne S) :
    cohomologyCast S (Nat.add_sub_of_le (le_refl 1)) (cup S x y) = x := by rw [hy]; exact cup_one_right S x

private lemma absCohMVDiff_apply {X : Type} [TopologicalSpace X] (U V : Set X) (k : ℕ)
    (a : topCohomology ↥U k) (b : topCohomology ↥V k) :
    absCohMVDiff U V k (a, b) =
      Mod2CapProduct.cohomologyMap (topSSetMap (topSubsetIncl inter_subset_left)) k a +
      Mod2CapProduct.cohomologyMap (topSSetMap (topSubsetIncl inter_subset_right)) k b := rfl

private lemma topCohomologyMap_comp3 {X₁ X₂ X₃ X₄ : Type}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X₃] [TopologicalSpace X₄]
    (f₁ : C(X₁, X₂)) (f₂ : C(X₂, X₃)) (f₃ : C(X₃, X₄))
    (h : C(X₁, X₄)) (hh : ∀ x, f₃ (f₂ (f₁ x)) = h x) (k : ℕ) (c : topCohomology X₄ k) :
    Mod2CapProduct.cohomologyMap (topSSetMap f₁) k (Mod2CapProduct.cohomologyMap (topSSetMap f₂) k
        (Mod2CapProduct.cohomologyMap (topSSetMap f₃) k c)) =
      Mod2CapProduct.cohomologyMap (topSSetMap h) k c := by
  rw [topCohomologyMap_comp_eq (f := f₂) (g := f₃) (h := f₃.comp f₂) (fun _ ↦ rfl) k,
    topCohomologyMap_comp_eq (f := f₁) (g := f₃.comp f₂) (h := h) hh k]

private lemma topCohomologyMap_comp4 {X₁ X₂ X₃ X₄ X₅ : Type}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X₃]
    [TopologicalSpace X₄] [TopologicalSpace X₅]
    (f₁ : C(X₁, X₂)) (f₂ : C(X₂, X₃)) (f₃ : C(X₃, X₄)) (f₄ : C(X₄, X₅))
    (h : C(X₁, X₅)) (hh : ∀ x, f₄ (f₃ (f₂ (f₁ x))) = h x) (k : ℕ) (c : topCohomology X₅ k) :
    Mod2CapProduct.cohomologyMap (topSSetMap f₁) k (Mod2CapProduct.cohomologyMap (topSSetMap f₂) k
        (Mod2CapProduct.cohomologyMap (topSSetMap f₃) k (Mod2CapProduct.cohomologyMap (topSSetMap f₄) k c))) =
      Mod2CapProduct.cohomologyMap (topSSetMap h) k c := by
  rw [topCohomologyMap_comp_eq (f := f₃) (g := f₄) (h := f₄.comp f₃) (fun _ ↦ rfl) k,
    topCohomologyMap_comp3 f₁ f₂ (f₄.comp f₃) h hh k]

private lemma negSphere1_homotopic_id :
    ContinuousMap.Homotopic (ContinuousMap.id (SmoothSphere 1)) negSphere1 := by
  have hmem : ∀ p : unitInterval × SmoothSphere 1,
      let θ := p.1.1 * Real.pi
      WithLp.toLp 2 ![Real.cos θ * p.2.1 0 - Real.sin θ * p.2.1 1,
                      Real.sin θ * p.2.1 0 + Real.cos θ * p.2.1 1] ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun p ↦ by
    intro θ; rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hz : p.2.1 0 ^ 2 + p.2.1 1 ^ 2 = 1 := sphere1_sq_sum p.2
    have hsc := Real.sin_sq_add_cos_sq θ
    have hsum : (Real.cos θ * p.2.1 0 - Real.sin θ * p.2.1 1) ^ 2 +
        (Real.sin θ * p.2.1 0 + Real.cos θ * p.2.1 1) ^ 2 = 1 := by nlinarith
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hsum]
  refine ⟨{
    toFun := fun p ↦ ⟨WithLp.toLp 2 ![Real.cos (p.1.1 * Real.pi) * p.2.1 0 - Real.sin (p.1.1 * Real.pi) * p.2.1 1,
      Real.sin (p.1.1 * Real.pi) * p.2.1 0 + Real.cos (p.1.1 * Real.pi) * p.2.1 1], hmem p⟩
    continuous_toFun := by
      have hθ : Continuous (fun p : unitInterval × SmoothSphere 1 ↦ p.1.1 * Real.pi) :=
        (continuous_subtype_val.comp continuous_fst).mul continuous_const
      have hz : ∀ i : Fin 2, Continuous (fun p : unitInterval × SmoothSphere 1 ↦ p.2.1 i) := fun i ↦
        (EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp continuous_snd)
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) hmem
      fin_cases i
      · exact ((Real.continuous_cos.comp hθ).mul (hz 0)).sub ((Real.continuous_sin.comp hθ).mul (hz 1))
      · exact ((Real.continuous_sin.comp hθ).mul (hz 0)).add ((Real.continuous_cos.comp hθ).mul (hz 1))
    map_zero_left := fun z ↦ Subtype.ext <| by ext i; fin_cases i <;> simp
    map_one_left := fun z ↦ Subtype.ext <| by ext i; fin_cases i <;> simp [negSphere1] }⟩

private lemma sphere1_eq_zero_of_evalM_eq_zero {x : topCohomology (SmoothSphere 1) 1}
    (hx : evalM 1 (SmoothSphere 1) x = 0) : x = 0 := by
  have _ : PathConnectedSpace (SmoothSphere 1) :=
    (show Surjective spinCircleParam from fun z ↦
      let ⟨θ, _, h⟩ := spinCircleParam_surj_Icc z; ⟨θ, h⟩).pathConnectedSpace continuous_spinCircleParam
  refine evalM_poincare_nondeg 1 (SmoothSphere 1) (le_refl 1) x fun y ↦ ?_
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  set v₀ : (topSSet (SmoothSphere 1)).obj (op ⦋0⦌) :=
    ((TopCat.of (SmoothSphere 1)).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ (smoothSphereBasepoint 1))
  set r : ZMod 2 := α.1 v₀
  have hconst : ∀ v : (topSSet (SmoothSphere 1)).obj (op ⦋0⦌), α.1 v = r := fun v ↦ by
    have hv : v = ((TopCat.of (SmoothSphere 1)).toSSetObjEquiv (op ⦋0⦌)).symm
        (ContinuousMap.const _ (((TopCat.of (SmoothSphere 1)).toSSetObjEquiv (op ⦋0⦌) v) (stdSimplex.vertex 0))) := by
      apply ((TopCat.of (SmoothSphere 1)).toSSetObjEquiv (op ⦋0⦌)).injective
      apply ContinuousMap.ext; intro t
      have ht : t = stdSimplex.vertex 0 := Subtype.ext <| funext fun i ↦ by
        rw [Fin.eq_zero i]; simpa [stdSimplex.vertex] using t.2.2
      rw [ht]; simp
    rw [hv]; exact cocycle_zero_const_of_pathConnected α.2 _ (smoothSphereBasepoint 1)
  rcases zmod2_cases r with hr0 | hr1
  · have hy0 : (Submodule.Quotient.mk α : topCohomology (SmoothSphere 1) (1 - 1)) = 0 := by
      have hα0 : α = 0 := Subtype.ext (funext fun v ↦ (hconst v).trans hr0)
      rw [hα0]; rfl
    rw [cup_one_zero_zero x (Submodule.Quotient.mk α) hy0, map_zero]
  · have hy1 : (Submodule.Quotient.mk α : topCohomology (SmoothSphere 1) (1 - 1)) =
        cohomologyOne (topSSet (SmoothSphere 1)) :=
      congrArg (cohomologyMk (topSSet (SmoothSphere 1)) 0)
        (Subtype.ext (funext fun v ↦ (hconst v).trans hr1))
    rw [cup_one_zero_const x (Submodule.Quotient.mk α) hy1]; exact hx

private lemma sphere1_cohomology1_eq_of_ne_zero {x y : topCohomology (SmoothSphere 1) 1}
    (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
  have hx1 : evalM 1 (SmoothSphere 1) x = 1 :=
    (zmod2_cases (evalM 1 (SmoothSphere 1) x)).resolve_left fun h0 ↦ hx (sphere1_eq_zero_of_evalM_eq_zero h0)
  have hy1 : evalM 1 (SmoothSphere 1) y = 1 :=
    (zmod2_cases (evalM 1 (SmoothSphere 1) y)).resolve_left fun h0 ↦ hy (sphere1_eq_zero_of_evalM_eq_zero h0)
  have hsum : x + y = 0 := sphere1_eq_zero_of_evalM_eq_zero (by rw [map_add, hx1, hy1]; decide)
  have hadd := congrArg (· + y) hsum
  have hy2 : y + y = 0 := by
    have : ((1 : ZMod 2) + 1) • y = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
    rwa [add_smul, one_smul] at this
  rwa [add_assoc, hy2, add_zero, zero_add] at hadd

private lemma homologyKronecker_cohomologyMap {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ)
    (α : Mod2CapProduct.Cohomology T n) (z : Mod2CapProduct.Homology S n) :
    homologyKronecker S n (Mod2CapProduct.cohomologyMap f n α) z =
      homologyKronecker T n α (Mod2CapProduct.homologyMap f n z) :=
  Quotient.inductionOn' α fun a ↦ Quotient.inductionOn' z fun c ↦
    (kronecker_chainMap f n a.1 c.1).symm

private lemma boundary_evalM_eq_zero {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    (c : BoundaryCollar (𝓡 1) ∞ (SmoothSphere 1) W) (hbdy : J2.boundary W = Set.range c.bdy)
    (a' : topCohomology W 1) :
    evalM 1 (SmoothSphere 1)
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨c.bdy, c.continuous_bdy⟩) 1 a') = 0 := by
  let bdy := J2.boundary W
  let C : TopologicalBoundaryCollar W bdy := topologicalBoundaryCollarOfCollar c hbdy.symm
  have hmem_bdy : ∀ z : SmoothSphere 1, c.bdy z ∈ bdy := fun z ↦ by
    change c.bdy z ∈ J2.boundary W; rw [hbdy]; exact ⟨z, rfl⟩
  have hmem_tgt : ∀ w : ↥bdy, w.1 ∈ c.target := fun w ↦ by
    have hw : w.1 ∈ Set.range c.bdy := by rw [← hbdy]; exact w.2
    rcases hw with ⟨z, hz⟩; rw [← hz]; exact c.bdy_mem_target z
  let eBdy : SmoothSphere 1 ≃ₜ ↥bdy :=
    { toFun := fun z ↦ ⟨c.bdy z, hmem_bdy z⟩
      invFun := fun w ↦ (c.symmVal ⟨w.1, hmem_tgt w⟩).1
      left_inv := fun z ↦ by simp [c.symmVal_bdy]
      right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <| by
        have hw' : w ∈ Set.range c.bdy := by rw [← hbdy]; exact hw
        rcases hw' with ⟨z, rfl⟩; simp [c.symmVal_bdy]
      continuous_toFun := c.continuous_bdy.subtype_mk hmem_bdy
      continuous_invFun := continuous_fst.comp ((continuous_subtype_val.comp c.toDiffeomorph.symm.continuous).comp
        (continuous_subtype_val.subtype_mk hmem_tgt)) }
  have hfund_eq := homologyMap_manifoldFundamentalClass_of_homeomorph (d := 1) eBdy
  have hbd := collaredFundRel_boundaryConnect C
  rw [topRelHomologyEquivMod2_boundaryConnect] at hbd
  have hpush_zero : Mod2CapProduct.homologyMap (topSSetMap ⟨c.bdy, c.continuous_bdy⟩) 1
      (globalFundClass (manifoldOrientationSystem 1 (SmoothSphere 1))) = 0 := by
    apply (topHomologyEquivMod2 W 1).injective
    rw [map_zero, topHomologyEquivMod2_natural, topHomologyEquivMod2_globalFundClass (SmoothSphere 1)]
    have hcomp : (⟨c.bdy, c.continuous_bdy⟩ : C(SmoothSphere 1, W)) =
        (subspaceInclusion bdy).comp ⟨eBdy, eBdy.continuous⟩ := ContinuousMap.ext fun _ ↦ rfl
    rw [hcomp, Mod2RelativeHomology.homologyMap_comp, LinearMap.comp_apply]
    change inclHomologyMap W bdy 1 (Mod2RelativeHomology.homologyMap ⟨eBdy, eBdy.continuous⟩ 1
      (manifoldFundamentalClass 1 (SmoothSphere 1))) = 0
    rw [show Mod2RelativeHomology.homologyMap ⟨eBdy, eBdy.continuous⟩ 1 (manifoldFundamentalClass 1 (SmoothSphere 1)) =
      manifoldFundamentalClass 1 ↥bdy from hfund_eq, ← hbd]
    exact LinearMap.mem_ker.mp ((exact_relBoundary_incl_homology W bdy 1) ▸ ⟨_, rfl⟩)
  change homologyKronecker (topSSet (SmoothSphere 1)) 1
    (Mod2CapProduct.cohomologyMap (topSSetMap ⟨c.bdy, c.continuous_bdy⟩) 1 a')
    (globalFundClass (manifoldOrientationSystem 1 (SmoothSphere 1))) = 0
  rw [homologyKronecker_cohomologyMap, hpush_zero, map_zero]

/-! ### 2. Inward Collar Push `W → U₁` and Non-Null-Bordance of `lieSpinCircle` -/

private def inwardCollarPush {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    (c : BoundaryCollar (𝓡 1) ∞ (SmoothSphere 1) W) : C(W, ↥(capGluingData c).U₁) := by
  let D := capGluingData c
  have hval_cont : Continuous c.val := continuous_subtype_val.comp c.toDiffeomorph.continuous
  have hsymm_cont : Continuous c.symmVal := continuous_subtype_val.comp c.toDiffeomorph.symm.continuous
  let f : W → W := fun w ↦
    if hw : w ∈ c.target then
      let p := c.symmVal ⟨w, hw⟩
      c.val ⟨(p.1, mkHalf (max (1 / 2) (p.2.1 0)) (le_trans (by norm_num) (le_max_left _ _))),
        max_lt (by norm_num) (c.symmVal_mem_collar ⟨w, hw⟩)⟩
    else w
  have hf_notbdy : ∀ w : W, f w ∉ Set.range c.bdy := fun w ↦ by
    dsimp only [f]; split_ifs with hw
    · rintro ⟨z, hz⟩
      have h0 := congrArg (fun q : SmoothSphere 1 × EuclideanHalfSpace 1 ↦ q.2.1 0)
        ((c.symmVal_bdy z).symm.trans ((congrArg (fun u : c.targetOpen ↦ c.symmVal u) (Subtype.ext hz)).trans
          (c.symmVal_val _)))
      change (0 : ℝ) = max (1 / 2) ((c.symmVal ⟨w, hw⟩).2.1 0) at h0
      linarith [le_max_left (1 / 2 : ℝ) ((c.symmVal ⟨w, hw⟩).2.1 0)]
    · rintro ⟨z, rfl⟩; exact hw (c.bdy_mem_target z)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]; intro w₀
    let K : Set W := (fun p : SmoothSphere 1 × Set.Icc (0 : ℝ) (1 / 2) ↦
      c.val ⟨(p.1, mkHalf p.2.1 p.2.2.1), lt_of_le_of_lt p.2.2.2 (by norm_num)⟩) '' Set.univ
    have hK_closed : IsClosed K := by
      have hcK : Continuous (fun p : SmoothSphere 1 × Set.Icc (0 : ℝ) (1 / 2) ↦
          c.val ⟨(p.1, mkHalf p.2.1 p.2.2.1), lt_of_le_of_lt p.2.2.2 (by norm_num)⟩) :=
        hval_cont.comp (Continuous.subtype_mk (continuous_fst.prodMk
          ((continuous_mkHalfClamped.comp (continuous_subtype_val.comp continuous_snd)).congr fun p ↦
            mkHalfClamped_eq_mkHalf p.2.2.1)) _)
      exact (isCompact_univ.image hcK).isClosed
    by_cases hw₀ : w₀ ∈ c.target
    · let g : c.targetOpen → W := fun u ↦
        let p := c.symmVal u
        c.val ⟨(p.1, mkHalf (max (1 / 2) (p.2.1 0)) (le_trans (by norm_num) (le_max_left _ _))),
          max_lt (by norm_num) (c.symmVal_mem_collar u)⟩
      have hg_cont : Continuous g := hval_cont.comp (Continuous.subtype_mk
        ((continuous_fst.comp hsymm_cont).prodMk
          ((continuous_mkHalfClamped.comp (continuous_const.max
            ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_subtype_val.comp
              (continuous_snd.comp hsymm_cont))))).congr fun u ↦
            mkHalfClamped_eq_mkHalf (le_trans (by norm_num) (le_max_left _ _)))) _)
      have hg_on : ContinuousOn f c.target :=
        continuousOn_iff_continuous_domRestrict.mpr (hg_cont.congr fun u ↦ by
          have hu : u.1 ∈ c.target := u.2
          change g u = if hw : u.1 ∈ c.target then _ else u.1
          rw [dif_pos hu])
      exact hg_on.continuousAt (c.isOpen_target.mem_nhds hw₀)
    · have hw₀K : w₀ ∈ Kᶜ := fun ⟨p, _, hp⟩ ↦ hw₀ (hp ▸ c.val_mem_target _)
      refine continuousAt_id.congr ?_
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hw₀K] with w hw
      change w = f w; dsimp only [f]; split_ifs with hwt
      · have hgt : 1 / 2 < (c.symmVal ⟨w, hwt⟩).2.1 0 := by
          by_contra hle; push Not at hle
          refine hw ⟨((c.symmVal ⟨w, hwt⟩).1, ⟨(c.symmVal ⟨w, hwt⟩).2.1 0, (c.symmVal ⟨w, hwt⟩).2.2, hle⟩), trivial, ?_⟩
          have hpair : (⟨((c.symmVal ⟨w, hwt⟩).1, mkHalf ((c.symmVal ⟨w, hwt⟩).2.1 0) (c.symmVal ⟨w, hwt⟩).2.2),
              lt_of_le_of_lt hle (by norm_num)⟩ : collarOpen (SmoothSphere 1)) =
              ⟨c.symmVal ⟨w, hwt⟩, c.symmVal_mem_collar ⟨w, hwt⟩⟩ :=
            Subtype.ext (Prod.ext rfl (by ext i; fin_cases i; rfl))
          change c.val _ = w; rw [hpair]; exact c.val_symmVal ⟨w, hwt⟩
        have hpair : (⟨((c.symmVal ⟨w, hwt⟩).1, mkHalf (max (1 / 2) ((c.symmVal ⟨w, hwt⟩).2.1 0))
              (le_trans (by norm_num) (le_max_left _ _))), max_lt (by norm_num) (c.symmVal_mem_collar ⟨w, hwt⟩)⟩ :
            collarOpen (SmoothSphere 1)) = ⟨c.symmVal ⟨w, hwt⟩, c.symmVal_mem_collar ⟨w, hwt⟩⟩ :=
          Subtype.ext (Prod.ext rfl (by ext i; fin_cases i; change max (1 / 2) ((c.symmVal ⟨w, hwt⟩).2.1 0) = _; exact max_eq_right hgt.le))
        change w = c.val _; rw [hpair]; exact (c.val_symmVal ⟨w, hwt⟩).symm
      · rfl
  exact ⟨fun w ↦ ⟨D.ι₁ (f w), ⟨f w, hf_notbdy w, rfl⟩⟩, (D.continuous_ι₁.comp hf_cont).subtype_mk _⟩

private lemma inwardCollarPush_bdy {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace H2 W] [IsManifold J2 ∞ W]
    (c : BoundaryCollar (𝓡 1) ∞ (SmoothSphere 1) W) (z : SmoothSphere 1) :
    (inwardCollarPush c (c.bdy z)).1 = (capGluingData c).ι₁ (collarOutwardHalf c z).proj := by
  change (capGluingData c).ι₁ (if hw : c.bdy z ∈ c.target then _ else _) = _
  rw [dif_pos (c.bdy_mem_target z)]
  congr 1
  have hlt : (mkHalf (1 / 2) (by norm_num)).1 0 < 1 := by norm_num [mkHalf]
  rw [show (collarOutwardHalf c z).proj = c.val ⟨(z, mkHalf (1 / 2) (by norm_num)), hlt⟩ from c.extendVal_of_lt _ hlt]
  dsimp only; congr 1; apply Subtype.ext; refine Prod.ext (by simp [c.symmVal_bdy]) ?_
  ext i; fin_cases i
  change max (1 / 2 : ℝ) ((c.symmVal ⟨c.bdy z, c.bdy_mem_target z⟩).2.1 0) = 1 / 2
  rw [c.symmVal_bdy]; norm_num

/-- **Non-null-bordance of the Lie-framed circle:** `lieSpinCircleManifold` does not bound any
compact collared 2-dimensional spin manifold. -/
theorem spinBordism1Class_lie_ne_zero :
    spinBordism1Class SpinManifold1.lieSpinCircleManifold ≠ 0 := by
  intro h0
  obtain ⟨B⟩ : Nonempty (SpinBordism1 SpinManifold1.lieSpinCircleManifold SpinManifold1.empty) :=
    Quotient.exact h0
  have hbdyW : J2.boundary B.W.W = Set.range B.leftCollar.bdy := by
    rw [B.boundary_eq]; ext w; simp only [mem_union, mem_range]
    exact ⟨fun h ↦ h.resolve_right fun ⟨e, _⟩ ↦ e.elim, Or.inl⟩
  let D := capGluingData B.leftCollar
  let S : OrientedSmoothManifold2.{0} :=
    OrientedSmoothManifold2.glue orientedSmoothSphere1 B.W.reverse orientedClosedDiskTwo D
      (OrientedSmoothManifold2.isOrientCollarSign_reverseW B.left_orient)
      isOrientPreservingCollar_diskTwoBoundaryCollar
  have hbdyS : J2.boundary S.W = ∅ := by
    change J2.boundary D.GluedManifold = ∅
    rw [D.boundary_gluedManifold (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)]
    have hdisk : J2.boundary ClosedDiskTwo = Set.range diskTwoBoundaryCollar.bdy := by
      ext p; rw [boundary_closedDiskTwo]; constructor
      · intro h1; refine ⟨⟨p.1, by simpa [Metric.mem_sphere] using h1⟩, Subtype.ext ?_⟩
        rw [diskTwoBoundaryCollar_bdy]
      · rintro ⟨z, rfl⟩; rw [diskTwoBoundaryCollar_bdy]; exact norm_eq_of_mem_sphere z
    simp [D, capGluingData, hbdyW, hdisk]
    exact union_self ∅
  let U_W : Set S.W := D.U₁
  let U_D : Set S.W := capOpen B.leftCollar
  have hUo_W : IsOpen U_W := D.isOpen_U₁
  have hUo_D : IsOpen U_D := isOpen_capOpen B.leftCollar
  have hU_cov : U_W ∪ U_D = Set.univ := union_U₁_capOpen B.leftCollar
  let π : C(UnitTangentBundle2 S.W, S.W) := ⟨UnitTangentBundle2.baseProj, UnitTangentBundle2.continuous_baseProj⟩
  -- Pull back `B.spinW` to `π ⁻¹' U_W` via `pushUTOpenHomeo`
  let w₀ : B.W.W := B.leftCollar.bdy (smoothSphereBasepoint 1)
  let g_inv : S.W → B.W.W := fun z ↦ (D.openEmbedLeft w₀).symm z
  have hg_inv : ∀ z : D.U₁Open, g_inv z.1 = (D.openEmbedLeftDiffeo.symm z).1 := fun ⟨z, hz⟩ ↦ by
    rcases hz with ⟨w, hw, rfl⟩
    change (D.openEmbedLeft w₀).symm (D.ι₁ w) = (D.openEmbedLeftDiffeo.symm ⟨D.ι₁ w, ⟨w, hw, rfl⟩⟩).1
    rw [D.openEmbedLeft_symm_ι₁ w₀ w hw]
    exact (congrArg (fun u : D.complBdy₁Open ↦ u.1)
      (D.openEmbedLeftDiffeo.symm_apply_apply ⟨w, hw⟩)).symm
  let φUT := pushUTOpenHomeo D.openEmbedLeftDiffeo D.ι₁ g_inv (fun _ ↦ rfl) hg_inv
  let jL : C(↥(π ⁻¹' U_W), UnitTangentBundle2 B.W.W) :=
    ⟨fun z ↦ φUT.symm z.1, continuousOn_iff_continuous_domRestrict.mp φUT.continuousOn_invFun⟩
  let jD : C(↥(π ⁻¹' U_D), SmoothSphere 1) := capRayProj B.leftCollar
  let α_W : topCohomology ↥(π ⁻¹' U_W) 1 :=
    Mod2CapProduct.cohomologyMap (topSSetMap jL) 1 (doubleCoverClass B.spinW.toCover.toTopDoubleCover)
  let α_D : topCohomology ↥(π ⁻¹' U_D) 1 :=
    Mod2CapProduct.cohomologyMap (topSSetMap jD) 1 (doubleCoverClass boundingSpinCircle.toTopDoubleCover)
  -- Compare `α_W` and `α_D` on the trivialized overlap `π ⁻¹' (U_W ∩ U_D) ≃ₜ (U_W ∩ U_D) × S¹`
  let eOv := capOverlapTriv B.leftCollar
  let β_ov : topCohomology ↥(π ⁻¹' U_W ∩ π ⁻¹' U_D) 1 := absCohMVDiff (π ⁻¹' U_W) (π ⁻¹' U_D) 1 (α_W, α_D)
  let eInt : ↥(π ⁻¹' (U_W ∩ U_D)) ≃ₜ ↥(π ⁻¹' U_W ∩ π ⁻¹' U_D) := Homeomorph.refl _
  let eOvInv : C(↥(U_W ∩ U_D) × SmoothSphere 1, ↥(π ⁻¹' U_W ∩ π ⁻¹' U_D)) :=
    ⟨eInt ∘ eOv.symm, eInt.continuous.comp eOv.symm.continuous⟩
  let β' : topCohomology (↥(U_W ∩ U_D) × SmoothSphere 1) 1 :=
    Mod2CapProduct.cohomologyMap (topSSetMap eOvInv) 1 β_ov
  let x₀ : ↥(U_W ∩ U_D) :=
    ⟨D.ι₁ (collarOutwardHalf B.leftCollar (smoothSphereBasepoint 1)).proj,
      collarOutwardHalf_proj_mem_overlap B.leftCollar (smoothSphereBasepoint 1)⟩
  let u₀ : SmoothSphere 1 := smoothSphereBasepoint 1
  let iF : C(SmoothSphere 1, ↥(U_W ∩ U_D) × SmoothSphere 1) :=
    ⟨fun u ↦ (x₀, u), continuous_const.prodMk continuous_id⟩
  have hfib_zero : Mod2CapProduct.cohomologyMap (topSSetMap iF) 1 β' = 0 := by
    let fibMap : C(SmoothSphere 1, UnitTangentBundle2 B.W.W) :=
      (jL.comp (topSubsetIncl inter_subset_left)).comp (eOvInv.comp iF)
    let rayFib : C(SmoothSphere 1, SmoothSphere 1) :=
      (jD.comp (topSubsetIncl inter_subset_right)).comp (eOvInv.comp iF)
    have h1 : Mod2CapProduct.cohomologyMap (topSSetMap iF) 1 β' =
        Mod2CapProduct.cohomologyMap (topSSetMap fibMap) 1 (doubleCoverClass B.spinW.toCover.toTopDoubleCover) +
        Mod2CapProduct.cohomologyMap (topSSetMap rayFib) 1 (doubleCoverClass boundingSpinCircle.toTopDoubleCover) := by
      dsimp only [β', β_ov]; rw [absCohMVDiff_apply, map_add, map_add]
      exact congrArg₂ (· + ·)
        (topCohomologyMap_comp4 iF eOvInv (topSubsetIncl inter_subset_left) jL fibMap (fun _ ↦ rfl) 1 _)
        (topCohomologyMap_comp4 iF eOvInv (topSubsetIncl inter_subset_right) jD rayFib (fun _ ↦ rfl) 1 _)
    rw [h1]
    have hD_ne : Mod2CapProduct.cohomologyMap (topSSetMap rayFib) 1
        (doubleCoverClass boundingSpinCircle.toTopDoubleCover) ≠ 0 := by
      have hid : rayFib = ContinuousMap.id _ :=
        ContinuousMap.ext fun u ↦ congrArg Prod.snd (eOv.apply_symm_apply (x₀, u))
      rw [hid, topCohomologyMap_id_eq (fun _ ↦ rfl) 1]
      exact doubleCoverClass_lie_ne_bounding.2
    have hW_ne : Mod2CapProduct.cohomologyMap (topSSetMap fibMap) 1
        (doubleCoverClass B.spinW.toCover.toTopDoubleCover) ≠ 0 := by
      rw [← doubleCoverClass_pullback B.spinW.toCover.toTopDoubleCover fibMap]
      let w₁ : B.W.W := (collarOutwardHalf B.leftCollar (smoothSphereBasepoint 1)).proj
      have hw₁_nb : w₁ ∉ Set.range B.leftCollar.bdy := by
        rcases x₀.2.1 with ⟨w', hw', hEq⟩
        have hEq' : w' = w₁ := D.ι₁_injective hEq
        rwa [← hEq']
      have hfib_proj : ∀ u : SmoothSphere 1, (fibMap u).proj = w₁ := fun u ↦ by
        have hx : (eOv.symm (x₀, u)).1.proj = D.ι₁ w₁ :=
          congrArg (fun p : ↥(U_W ∩ U_D) × SmoothSphere 1 ↦ p.1.1) (eOv.apply_symm_apply (x₀, u))
        change g_inv (eOv.symm (x₀, u)).1.proj = w₁
        rw [hx]; exact D.openEmbedLeft_symm_ι₁ w₀ w₁ hw₁_nb
      have hfib_bij : Bijective (fun u : SmoothSphere 1 ↦
          (⟨fibMap u, hfib_proj u⟩ : {z : UnitTangentBundle2 B.W.W // z.proj = w₁})) := by
        constructor
        · intro u₁ u₂ hEq
          have h1 : φUT.symm (eOv.symm (x₀, u₁)).1 = φUT.symm (eOv.symm (x₀, u₂)).1 := congrArg Subtype.val hEq
          have h2 : (eOv.symm (x₀, u₁)).1 = (eOv.symm (x₀, u₂)).1 := by
            have := congrArg φUT h1
            rwa [φUT.right_inv (eOv.symm (x₀, u₁)).2.1, φUT.right_inv (eOv.symm (x₀, u₂)).2.1] at this
          exact congrArg Prod.snd (eOv.symm.injective (Subtype.ext h2))
        · rintro ⟨z, hz⟩
          have hz_src : z ∈ φUT.source := by change z.proj ∉ Set.range B.leftCollar.bdy; rwa [hz]
          have hmem : (φUT z).proj ∈ U_W ∩ U_D := by
            change D.ι₁ z.proj ∈ U_W ∩ U_D; rw [hz]; exact x₀.2
          refine ⟨(eOv ⟨φUT z, hmem⟩).2, Subtype.ext ?_⟩
          have hp : (eOv ⟨φUT z, hmem⟩).1 = x₀ := Subtype.ext (by change D.ι₁ z.proj = D.ι₁ w₁; rw [hz])
          have hinv : eOv.symm (x₀, (eOv ⟨φUT z, hmem⟩).2) = ⟨φUT z, hmem⟩ := by
            rw [← hp]; exact eOv.symm_apply_apply ⟨φUT z, hmem⟩
          change φUT.symm (eOv.symm (x₀, (eOv ⟨φUT z, hmem⟩).2)).1 = z
          rw [hinv]; exact φUT.left_inv hz_src
      let fibS : Set (UnitTangentBundle2 B.W.W) := {z | z.proj = w₁}
      have hconn_fib : IsConnected (B.spinW.toCover.proj ⁻¹' fibS) := B.spinW.fiber_connected w₁
      have hconn_pb : ConnectedSpace (B.spinW.toCover.toTopDoubleCover.pullback fibMap).Total := by
        let toFib : (B.spinW.toCover.toTopDoubleCover.pullback fibMap).Total → ↥(B.spinW.toCover.proj ⁻¹' fibS) :=
          fun p ↦ ⟨p.1.2, by
            have hp2 : B.spinW.toCover.proj p.1.2 = fibMap p.1.1 := p.2.symm
            change B.spinW.toCover.proj p.1.2 ∈ fibS; rw [hp2]; exact hfib_proj p.1.1⟩
        have htoFib_cont : Continuous toFib := (continuous_snd.comp continuous_subtype_val).subtype_mk _
        have htoFib_bij : Bijective toFib := by
          constructor
          · rintro ⟨⟨u₁, q₁⟩, h₁⟩ ⟨⟨u₂, q₂⟩, h₂⟩ hq
            have hq' : q₁ = q₂ := congrArg Subtype.val hq; subst hq'
            have hu : u₁ = u₂ := hfib_bij.1 (Subtype.ext (h₁.trans h₂.symm)); subst hu; rfl
          · rintro ⟨q, hq⟩
            obtain ⟨u, hu⟩ := hfib_bij.2 ⟨B.spinW.toCover.proj q, hq⟩
            exact ⟨⟨(u, q), congrArg Subtype.val hu⟩, rfl⟩
        have _ : CompactSpace (B.spinW.toCover.toTopDoubleCover.pullback fibMap).Total := by
          have hcl : IsClosed (Set.ofPred fun p : SmoothSphere 1 × B.spinW.toCover.Total ↦
              fibMap p.1 = B.spinW.toCover.proj p.2) :=
            isClosed_eq (fibMap.continuous.comp continuous_fst) (B.spinW.toCover.continuous_proj.comp continuous_snd)
          exact isCompact_iff_compactSpace.mp hcl.isCompact
        have eFib : (B.spinW.toCover.toTopDoubleCover.pullback fibMap).Total ≃ₜ ↥(B.spinW.toCover.proj ⁻¹' fibS) :=
          Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFib htoFib_bij) htoFib_cont
        have _ : ConnectedSpace ↥(B.spinW.toCover.proj ⁻¹' fibS) := isConnected_iff_connectedSpace.mp hconn_fib
        exact eFib.symm.surjective.connectedSpace eFib.symm.continuous
      intro h0
      have hev := doubleCoverClass_connected_sphere1_eval (B.spinW.toCover.toTopDoubleCover.pullback fibMap)
      rw [h0, map_zero, LinearMap.zero_apply] at hev; exact zero_ne_one hev
    rw [sphere1_cohomology1_eq_of_ne_zero hW_ne hD_ne]
    have : ((1 : ZMod 2) + 1) • Mod2CapProduct.cohomologyMap (topSSetMap rayFib) 1
        (doubleCoverClass boundingSpinCircle.toTopDoubleCover) = 0 := by
      rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
    rwa [add_smul, one_smul] at this
  have _ : PathConnectedSpace ↥(U_W ∩ U_D) := capOverlap_pathConnected B.leftCollar
  have hβ'_pull := cohomology_one_prod_circle_eq_pullback x₀ u₀ β' hfib_zero
  let s : C(↥(U_W ∩ U_D), ↥(U_W ∩ U_D) × SmoothSphere 1) := ⟨fun x ↦ (x, u₀), continuous_id.prodMk continuous_const⟩
  let u : topCohomology ↥(U_W ∩ U_D) 1 := Mod2CapProduct.cohomologyMap (topSSetMap s) 1 β'
  let π_ov : C(↥(π ⁻¹' U_W ∩ π ⁻¹' U_D), ↥(U_W ∩ U_D)) :=
    ⟨fun z ↦ ⟨z.1.proj, z.2⟩, (UnitTangentBundle2.continuous_baseProj.comp continuous_subtype_val).subtype_mk _⟩
  let eOvFwd : C(↥(π ⁻¹' U_W ∩ π ⁻¹' U_D), ↥(U_W ∩ U_D) × SmoothSphere 1) :=
    ⟨eOv ∘ eInt.symm, eOv.continuous.comp eInt.symm.continuous⟩
  have hπ_ov_u : Mod2CapProduct.cohomologyMap (topSSetMap π_ov) 1 u = β_ov := by
    have h1 := congrArg (Mod2CapProduct.cohomologyMap (topSSetMap eOvFwd) 1) hβ'_pull
    have hL : Mod2CapProduct.cohomologyMap (topSSetMap eOvFwd) 1 β' = β_ov := by
      dsimp only [β']
      rw [topCohomologyMap_comp_eq (f := eOvFwd) (g := eOvInv) (h := ContinuousMap.id _)
        (fun z ↦ Subtype.ext (congrArg Subtype.val (eOv.symm_apply_apply (eInt.symm z)))) 1,
        topCohomologyMap_id_eq (fun _ ↦ rfl) 1]
    have hR : Mod2CapProduct.cohomologyMap (topSSetMap eOvFwd) 1
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) 1 u) =
        Mod2CapProduct.cohomologyMap (topSSetMap π_ov) 1 u :=
      topCohomologyMap_comp_eq (g := ⟨Prod.fst, continuous_fst⟩) (f := eOvFwd) (h := π_ov) (fun _ ↦ rfl) 1 u
    exact hR.symm.trans (h1.symm.trans hL)
  -- Naturality of Mayer–Vietoris + `unitTangentBundle2_baseProj_injective` forces `absCohMVDelta u = 0`
  have hδu_zero : absCohMVDelta hUo_W hUo_D hU_cov 1 u = 0 := by
    apply ClosedSurface2.unitTangentBundle2_baseProj_injective S hbdyS
    rw [map_zero, absCohMVDelta_natural hUo_W hUo_D hU_cov π 1 u]
    have hπ_eq : Mod2CapProduct.cohomologyMap (topSSetMap (⟨fun z ↦ ⟨π z.1, z.2⟩,
        (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
          C(↥(π ⁻¹' U_W ∩ π ⁻¹' U_D), ↥(U_W ∩ U_D)))) 1 u = β_ov := hπ_ov_u
    rw [hπ_eq]
    have hmem : β_ov ∈ LinearMap.range (absCohMVDiff (π ⁻¹' U_W) (π ⁻¹' U_D) 1) := ⟨(α_W, α_D), rfl⟩
    rw [← exact_absCohMV_at_inter (hUo_W.preimage π.continuous) (hUo_D.preimage π.continuous)
      (by rw [← Set.preimage_union, hU_cov, Set.preimage_univ]) 1] at hmem
    exact hmem
  -- Exactness of MV on `S` + contractibility of `U_D` lifts `u` to `a ∈ H¹(U_W; 𝔽₂)`
  have hu_range : u ∈ LinearMap.range (absCohMVDiff U_W U_D 1) := by
    rw [← exact_absCohMV_at_inter hUo_W hUo_D hU_cov 1]; exact hδu_zero
  rcases hu_range with ⟨⟨a, b⟩, hab⟩
  have _ : ContractibleSpace ↥U_D := capOpen_contractible B.leftCollar
  have hb0 : b = 0 := topCohomology_one_eq_zero_of_contractible b
  have hu_eq_a : u = Mod2CapProduct.cohomologyMap (topSSetMap (topSubsetIncl inter_subset_left)) 1 a := by
    rw [← hab]; change Mod2CapProduct.cohomologyMap _ 1 a + Mod2CapProduct.cohomologyMap _ 1 b = _
    rw [hb0, map_zero, add_zero]
  -- Evaluate `u` along `γ_half : S¹ → U_W ∩ U_D` via its lift `γ_out : S¹ → π ⁻¹' (U_W ∩ U_D)`
  let γ_half : C(SmoothSphere 1, ↥(U_W ∩ U_D)) :=
    ⟨fun z ↦ ⟨D.ι₁ (collarOutwardHalf B.leftCollar z).proj, collarOutwardHalf_proj_mem_overlap B.leftCollar z⟩,
      (D.continuous_ι₁.comp (UnitTangentBundle2.continuous_baseProj.comp (collarOutwardHalf B.leftCollar).continuous)).subtype_mk _⟩
  let γ_out : C(SmoothSphere 1, ↥(π ⁻¹' U_W ∩ π ⁻¹' U_D)) :=
    ⟨fun z ↦ ⟨pushUT D.ι₁ (collarOutwardHalf B.leftCollar z), collarOutwardHalf_proj_mem_overlap B.leftCollar z⟩,
      ((continuousOn_pushUT D.complBdy₁Open.isOpen
        (fun w hw ↦ ((contMDiffAt_subtype_iff (U := D.complBdy₁Open) (f := D.ι₁) (x := ⟨w, hw⟩)).mp
          ((contMDiff_subtype_val.comp D.openEmbedLeftDiffeo.contMDiff).contMDiffAt)).contMDiffWithinAt)
        (fun w hw ↦ by
          have h1 := ((contMDiffAt_subtype_iff (U := D.complBdy₁Open) (f := D.ι₁) (x := ⟨w, hw⟩)).mp
            ((contMDiff_subtype_val.comp D.openEmbedLeftDiffeo.contMDiff).contMDiffAt)).mdifferentiableAt (by simp)
          have h2 := ((contMDiffAt_subtype_iff (U := D.U₁Open) (f := g_inv) (x := ⟨D.ι₁ w, ⟨w, hw, rfl⟩⟩)).mp
            ((contMDiff_subtype_val.comp D.openEmbedLeftDiffeo.symm.contMDiff).contMDiffAt.congr_of_eventuallyEq
              (Eventually.of_forall hg_inv))).mdifferentiableAt (by simp)
          have hgf : g_inv ∘ D.ι₁ =ᶠ[𝓝 w] id := by
            filter_upwards [D.complBdy₁Open.isOpen.mem_nhds hw] with y hy
            exact D.openEmbedLeft_symm_ι₁ w₀ y hy
          have hc := (mfderiv_comp (I := J2) (I' := J2) (I'' := J2) w h2 h1).symm.trans (hgf.mfderiv_eq.trans mfderiv_id)
          intro v₁ v₂ hv
          have h₁ := congrArg (fun L : E2 →L[ℝ] E2 ↦ L v₁) hc
          have h₂ := congrArg (fun L : E2 →L[ℝ] E2 ↦ L v₂) hc
          change (mfderiv J2 J2 g_inv (D.ι₁ w)) (mfderiv J2 J2 D.ι₁ w v₁) = v₁ at h₁
          change (mfderiv J2 J2 g_inv (D.ι₁ w)) (mfderiv J2 J2 D.ι₁ w v₂) = v₂ at h₂
          rw [← h₁, ← h₂, hv])).comp_continuous (collarOutwardHalf B.leftCollar).continuous
            (fun z ↦ by
              rcases (collarOutwardHalf_proj_mem_overlap B.leftCollar z).1 with ⟨w', hw', hEq⟩
              have hEq' : w' = (collarOutwardHalf B.leftCollar z).proj := D.ι₁_injective hEq
              change (collarOutwardHalf B.leftCollar z).proj ∉ Set.range B.leftCollar.bdy
              rwa [← hEq'])).subtype_mk _⟩
  have hγ_ne : Mod2CapProduct.cohomologyMap (topSSetMap γ_half) 1 u ≠ 0 := by
    have hfac : Mod2CapProduct.cohomologyMap (topSSetMap γ_half) 1 u =
        Mod2CapProduct.cohomologyMap (topSSetMap γ_out) 1 β_ov := by
      rw [← hπ_ov_u, topCohomologyMap_comp_eq (h := γ_half) (fun _ ↦ rfl) 1]
    rw [hfac]; dsimp only [β_ov]
    rw [absCohMVDiff_apply, map_add]
    have hW_eq : Mod2CapProduct.cohomologyMap (topSSetMap γ_out) 1
        (Mod2CapProduct.cohomologyMap (topSSetMap (topSubsetIncl inter_subset_left)) 1 α_W) = 0 := by
      dsimp only [α_W]
      rw [topCohomologyMap_comp3 γ_out (topSubsetIncl inter_subset_left) jL (collarOutwardHalf B.leftCollar)
        (fun z ↦ by
          change φUT.symm (φUT (collarOutwardHalf B.leftCollar z)) = collarOutwardHalf B.leftCollar z
          refine φUT.left_inv ?_
          rcases (collarOutwardHalf_proj_mem_overlap B.leftCollar z).1 with ⟨w', hw', hEq⟩
          have hEq' : w' = (collarOutwardHalf B.leftCollar z).proj := D.ι₁_injective hEq
          change (collarOutwardHalf B.leftCollar z).proj ∉ Set.range B.leftCollar.bdy; rwa [← hEq']) 1,
        ← LinearMap.congr_fun (ThomCohomology.topCohomologyMap_eq_of_homotopy
          (collarOutwardHalf_homotopic B.leftCollar).some 1) _,
        ← doubleCoverClass_pullback B.spinW.toCover.toTopDoubleCover _]
      obtain ⟨eSpin⟩ := B.left_spin
      exact (doubleCoverClass_eq_of_iso eSpin.toTopDoubleCoverIso).trans doubleCoverClass_lieSpinCircle
    have hD_eq : Mod2CapProduct.cohomologyMap (topSSetMap γ_out) 1
        (Mod2CapProduct.cohomologyMap (topSSetMap (topSubsetIncl inter_subset_right)) 1 α_D) =
        doubleCoverClass boundingSpinCircle.toTopDoubleCover := by
      dsimp only [α_D]
      rw [topCohomologyMap_comp3 γ_out (topSubsetIncl inter_subset_right) jD negSphere1
        (fun z ↦ capRayProj_pushUT_collarOutwardHalf B.leftCollar z) 1,
        ← LinearMap.congr_fun (ThomCohomology.topCohomologyMap_eq_of_homotopy negSphere1_homotopic_id.some 1) _,
        topCohomologyMap_id_eq (fun _ ↦ rfl) 1]
    rw [hW_eq, hD_eq, zero_add]; exact doubleCoverClass_lie_ne_bounding.2
  -- Pull `a` back to `W` along `inwardCollarPush`, contradicting `boundary_evalM_eq_zero`
  let iPush : C(B.W.W, ↥U_W) := inwardCollarPush B.leftCollar
  let a' : topCohomology B.W.W 1 := Mod2CapProduct.cohomologyMap (topSSetMap iPush) 1 a
  have hbdy_eq : Mod2CapProduct.cohomologyMap (topSSetMap ⟨B.leftCollar.bdy, B.leftCollar.continuous_bdy⟩) 1 a' =
      Mod2CapProduct.cohomologyMap (topSSetMap γ_half) 1 u := by
    have h1 := topCohomologyMap_comp_eq (f := ⟨B.leftCollar.bdy, B.leftCollar.continuous_bdy⟩)
      (g := iPush) (h := (topSubsetIncl inter_subset_left).comp γ_half)
      (fun z ↦ Subtype.ext (inwardCollarPush_bdy B.leftCollar z)) 1 a
    have h2 := topCohomologyMap_comp_eq (f := γ_half) (g := topSubsetIncl inter_subset_left)
      (h := (topSubsetIncl inter_subset_left).comp γ_half) (fun _ ↦ rfl) 1 a
    dsimp only [a']; rw [hu_eq_a]; exact h1.trans h2.symm
  have hev0 := boundary_evalM_eq_zero B.leftCollar hbdyW a'
  rw [hbdy_eq] at hev0; exact hγ_ne (sphere1_eq_zero_of_evalM_eq_zero hev0)

/-! ### 3. The Group Isomorphism `Ω₁^Spin ≃+ ZMod 2` -/

/-- The canonical parity group homomorphism `Ω₁^Spin →+ ZMod 2` sending `0 ↦ 0` and
`[lieSpinCircle] ↦ 1`. -/
def spinBordism1ParityHom : SpinBordismGroup1 →+ ZMod 2 where
  toFun x := if x = 0 then 0 else 1
  map_zero' := by simp
  map_add' x y := by
    rcases spinBordism1_eq_zero_or_lie x with rfl | rfl <;>
      rcases spinBordism1_eq_zero_or_lie y with rfl | rfl
    · simp
    · simp [spinBordism1Class_lie_ne_zero]
    · simp [spinBordism1Class_lie_ne_zero]
    · simp only [spinBordism1_lieSpinCircle_add_self, ↓reduceIte, if_neg spinBordism1Class_lie_ne_zero]
      decide

/-- **Classification of 1-dimensional Spin bordism (`Ω₁^Spin ≃+ ZMod 2`):**
`spinBordism1ParityHom : SpinBordismGroup1 →+ ZMod 2` is bijective, `[boundingSpinCircle] = 0`,
and `[lieSpinCircle] ≠ 0`. -/
theorem omegaSpin1_iso_zmod2 :
    Function.Bijective spinBordism1ParityHom ∧
    spinBordism1Class SpinManifold1.boundingSpinCircleManifold = 0 ∧
    spinBordism1Class SpinManifold1.lieSpinCircleManifold ≠ 0 := by
  refine ⟨⟨?_, ?_⟩, spinBordism1_boundingSpinCircle_eq_zero, spinBordism1Class_lie_ne_zero⟩
  · intro x y hxy
    rcases spinBordism1_eq_zero_or_lie x with rfl | rfl <;>
      rcases spinBordism1_eq_zero_or_lie y with rfl | rfl
    · rfl
    · simp [spinBordism1ParityHom, spinBordism1Class_lie_ne_zero] at hxy
    · simp [spinBordism1ParityHom, spinBordism1Class_lie_ne_zero] at hxy
    · rfl
  · intro r
    rcases zmod2_cases r with rfl | rfl
    · exact ⟨0, map_zero spinBordism1ParityHom⟩
    · exact ⟨spinBordism1Class SpinManifold1.lieSpinCircleManifold, by
        simp [spinBordism1ParityHom, spinBordism1Class_lie_ne_zero]⟩

/-! ### 4. Concrete Non-Vacuous Sanity Checks -/

theorem spinBordism1ParityHom_sanity :
    spinBordism1ParityHom (spinBordism1Class SpinManifold1.boundingSpinCircleManifold) = 0 ∧
    spinBordism1ParityHom (spinBordism1Class SpinManifold1.lieSpinCircleManifold) = 1 :=
  ⟨by rw [spinBordism1_boundingSpinCircle_eq_zero, map_zero],
   by simp [spinBordism1ParityHom, spinBordism1Class_lie_ne_zero]⟩

end SymmetryPhysics.Topology.GeometricBordism
