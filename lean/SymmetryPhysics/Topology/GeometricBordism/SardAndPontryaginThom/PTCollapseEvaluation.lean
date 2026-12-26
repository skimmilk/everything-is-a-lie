/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PTCollapseSetup

/-!
# Pontryagin–Thom Collapse Evaluation in Terms of Stiefel–Whitney Numbers

Evaluates the pullback of Thom-space cohomology classes along the Pontryagin–Thom sphere collapse
map `ptSphereCollapse T hN : S^{n+k} →* MO(k, N)` of any closed smooth `n`-manifold `M` embedded
in `ℝ^{n+k}` (`n + k ≤ N`):

1. **Collapse-to-tubular reduction (`ptCollapse_eq_ptThomEquiv`):** connects
   `relToAbs ((ptSphereCollapse T hN)^* (Φ(y)))` to `relToAbs (ptThomEquiv (thomCupEquiv (g^* y)))`.
2. **Tubular evaluation (`ptThomEquiv_eval_eq_evalM`, `ptSphereCollapse_thomIso_eval`):** proves
   `⟨c_M^*(Φ(y)), [S^{n+k}]⟩ = ⟨g^* y, [M]⟩` for every `y ∈ H^n(Gr_k(ℝ^N); 𝔽₂)`.
3. **Stiefel–Whitney number evaluation (`ptSphereCollapse_swPoly_eval_eq_sum_swNumber`,
   `ptSphereCollapse_swPoly_eval_eq_zero_of_swNumber_zero`):** expresses
   `⟨c_M^*(Φ(P(w(γ_k)))), [S^{n+k}]⟩` for any `P ∈ 𝔽₂[w₁, …, w_k]_n` as an explicit `𝔽₂`-linear
   combination of `SmoothWuAndStiefelWhitney.swNumber n M I`, vanishing whenever all
   Stiefel–Whitney numbers of `M` vanish.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology Metric Set Function Matrix
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Classical

namespace SymmetryPhysics.Topology.GeometricBordism.PTCollapseEval

open SymmetryPhysics.Topology.GeometricBordism.DiagonalTubular
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianFull
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.Kunneth
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.NormalBundleWhitney
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitney
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.WuTheorem

section CollapseEval

variable {n k N : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {e : M → EuclideanSpace ℝ (Fin (n + k))}
  {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
  {himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}

/-! ### 1. Reduction from `ptSphereCollapse` to `ptThomEquiv` -/

private lemma pullback_thomClass_eq {k : ℕ} {B₁ B₂ : Type} [TopologicalSpace B₁] [CompactSpace B₁]
    [TopologicalSpace B₂] [CompactSpace B₂]
    (E₁ : B₁ → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E₁)]
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)]
    [FiberBundle (EuclideanSpace ℝ (Fin k)) E₁] [VectorBundle ℝ (EuclideanSpace ℝ (Fin k)) E₁]
    (E₂ : B₂ → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E₂)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)]
    [FiberBundle (EuclideanSpace ℝ (Fin k)) E₂] [VectorBundle ℝ (EuclideanSpace ℝ (Fin k)) E₂]
    (g : C(B₁, B₂))
    (φ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E₁, Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E₂))
    (hφ_nz : Set.MapsTo φ (nonzeroSet (EuclideanSpace ℝ (Fin k)) E₁) (nonzeroSet (EuclideanSpace ℝ (Fin k)) E₂))
    (hfib : ∀ x : B₁, ∃ pE : E₁ x ≃ₜ E₂ (g x),
      (∀ v, φ (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) x v) =
        Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) (g x) (pE v)) ∧
      (∀ v, v ≠ 0 ↔ pE v ≠ 0)) :
    topRelCohomologyMap (A := nonzeroSet (EuclideanSpace ℝ (Fin k)) E₁)
      (B := nonzeroSet (EuclideanSpace ℝ (Fin k)) E₂) φ hφ_nz k (thomClass k E₂) = thomClass k E₁ := by
  let F := EuclideanSpace ℝ (Fin k)
  refine thomClassGen_unique (eucEquivFin k) (eucEquivFin_nonzero k) _ fun x => ?_
  obtain ⟨pE, hpE_eq, hpE_nz⟩ := hfib x
  have hc : ∀ w : topRelCohomology (Bundle.TotalSpace F E₂) (nonzeroSet F E₂) k,
      fiberRestrict E₁ x (topRelCohomologyMap (A := nonzeroSet F E₁) (B := nonzeroSet F E₂) φ hφ_nz k w) =
      topPairHomeomorphEquiv pE hpE_nz k (fiberRestrict E₂ (g x) w) := fun w =>
    topRelCohomologyMap_comp_congr (fiberIncl F E₁ x) φ ⟨pE, pE.continuous⟩ (fiberIncl F E₂ (g x))
      (fun _ h => h) hφ_nz (fun v hv => (hpE_nz v).mp hv) (fun _ h => h) hpE_eq k w
  rw [hc]; intro h0
  exact thomClassGen_fiber_ne_zero (eucEquivFin k) (eucEquivFin_nonzero k) (g x)
    ((topPairHomeomorphEquiv pE hpE_nz k).injective (h0.trans (map_zero _).symm))

private lemma openRelCup_forget_left_pull {U M : Type} [TopologicalSpace U] [TopologicalSpace M]
    {P Q : Set U} {B : Set M} (hP : IsOpen P) (hQ : IsOpen Q)
    (ret : C(U, M)) (hret : Set.MapsTo ret P B) {p q : ℕ}
    (α : topRelCohomology M B p) (y : topRelCohomology U Q q) :
    topRelCohomologyMap (A := Q) (B := P ∪ Q) (ContinuousMap.id U) (fun _ h => Or.inr h) (p + q)
        (openRelCup hP hQ (topRelCohomologyMap (A := P) (B := B) ret hret p α) y) =
      cupRelRight (topSSet U) (subspaceSubcomplex U Q)
        (Mod2CapProduct.cohomologyMap (topSSetMap ret) p (relToAbs (topSSet M) (subspaceSubcomplex M B) p α)) y := by
  rw [openRelCup_forget_left]; congr 1
  exact Quotient.inductionOn' α fun _ => rfl

private lemma ptCollapse_eq_ptThomEquiv (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (y : topCohomology (Grassmannian k N) n) :
    relToAbs (topSSet (SmoothSphere (n + k)))
        (subspaceSubcomplex (SmoothSphere (n + k)) {smoothSphereBasepoint (n + k)}) (n + k)
        (topRelCohomologyMap (ptSphereCollapse T hN).toContinuousMap
          (by rintro _ rfl; exact (ptSphereCollapse T hN).map_base) (n + k)
          (thomSpaceIso (TautFiber k N) (continuous_tautFiber_norm k N) n y)) =
      relToAbs (topSSet (SmoothSphere (n + k)))
        (subspaceSubcomplex (SmoothSphere (n + k)) (((sphereEucIncl (n + k) ∘ e) '' Set.univ)ᶜ : Set (SmoothSphere (n + k)))) (n + k)
        (ptThomEquiv T hN (n + k) (thomCupEquiv k (NormalPullback he himm hN) n
          (Mod2CapProduct.cohomologyMap (topSSetMap (normalGaussCont he himm hN)) n y))) := by
  let g := normalGaussCont he himm hN; let E := NormalPullback he himm hN; let F := EuclideanSpace ℝ (Fin k)
  let cM := ptSphereCollapse T hN; let iEuc := sphereEucIncl (n + k)
  let U_T : Set (SmoothSphere (n + k)) := iEuc '' (T.nbhd : Set (EuclideanSpace ℝ (Fin (n + k))))
  let M_compl : Set (SmoothSphere (n + k)) := ((iEuc ∘ e) '' Set.univ)ᶜ
  let W := normalOpenUnitDisk he himm hN; let hT := tubularSphereHomeo T hN
  have hU_open : IsOpen U_T := (isOpenEmbedding_sphereEucIncl (n + k)).isOpenMap _ T.nbhd.isOpen
  have hM_open : IsOpen M_compl := (isCompact_univ.image (iEuc.continuous.comp he.continuous)).isClosed.isOpen_compl
  have hU_exc : U_Tᶜ ⊆ interior M_compl := by rw [hM_open.interior_eq]; rintro z hz ⟨x, _, rfl⟩; exact hz ⟨e x, T.mem_nbhd_of_mem_range x, rfl⟩
  let eExcU := topRelCohomology_excision_open hU_open hU_exc (n + k)
  obtain ⟨z', hz'_base, hz'_disk⟩ := exists_moZeroCompl_lift k N (n + k) (thomCupEquiv k (TautFiber k N) n y)
  have hcM_compl : Set.MapsTo cM.toContinuousMap M_compl (PontryaginThom.zeroSection k N)ᶜ := fun z hz => by
    change cM z ∈ (PontryaginThom.zeroSection k N)ᶜ
    by_cases hU : z ∈ U_T
    · let y0 := Classical.choose hU; have hy0 := (Classical.choose_spec hU).1; have hyz := (Classical.choose_spec hU).2
      have hval : cM z = thomMk (mkTautDiskPoint (himm := himm) hN T.radius_pos
          (T.fiberVec_mem_normal ⟨y0, hy0⟩) (T.fiberVec_norm_lt ⟨y0, hy0⟩)) := by
        rw [← hyz]; change extendOfBallSupport (ptCollapseMap T hN) _ _ _ (onePointEuclideanHomeoSphere (n + k) y0) = _
        rw [extendOfBallSupport, extendOfCompactSupport_apply_coe]
        exact ptCollapseFunAt_of_mem T hN T.radius_pos hy0 (T.fiberVec_norm_lt ⟨y0, hy0⟩)
      rw [hval]
      exact thomMk_mem_zeroSection_compl ((tubularSphereHomeo_nonzero T hN ⟨z, hU⟩).mp hz)
    · have hval : cM z = moBase k N := by
        by_cases hzb : z = smoothSphereBasepoint (n + k)
        · rw [hzb]; exact cM.map_base
        · let y0 := puncturedSphereHomeoEuclidean (n + k) ⟨z, hzb⟩
          have hyz : iEuc y0 = z := congrArg Subtype.val ((puncturedSphereHomeoEuclidean (n + k)).symm_apply_apply ⟨z, hzb⟩)
          rw [← hyz]; change extendOfBallSupport (ptCollapseMap T hN) _ _ _ (onePointEuclideanHomeoSphere (n + k) y0) = _
          rw [extendOfBallSupport, extendOfCompactSupport_apply_coe]
          exact ptCollapseFunAt_of_not_mem T hN T.radius_pos fun h => hU ⟨y0, h, hyz⟩
      rw [hval]; exact moBase_mem_zeroSection_compl k N
  have hL_eq : relToAbs (topSSet (SmoothSphere (n + k)))
        (subspaceSubcomplex (SmoothSphere (n + k)) {smoothSphereBasepoint (n + k)}) (n + k)
        (topRelCohomologyMap cM.toContinuousMap (by rintro _ rfl; exact cM.map_base) (n + k)
          (thomSpaceIso (TautFiber k N) (continuous_tautFiber_norm k N) n y)) =
      relToAbs (topSSet (SmoothSphere (n + k))) (subspaceSubcomplex (SmoothSphere (n + k)) M_compl) (n + k)
        (topRelCohomologyMap cM.toContinuousMap hcM_compl (n + k) z') := by
    have hth : thomSpaceIso (TautFiber k N) (continuous_tautFiber_norm k N) n y =
        topRelCohomologyMap (ContinuousMap.id (MO k N))
          (fun _ hx => by rw [Set.mem_singleton_iff.mp hx]; exact moBase_mem_zeroSection_compl k N) (n + k) z' :=
      hz'_base.symm
    rw [hth]; exact Quotient.inductionOn' z' fun _ => rfl
  rw [hL_eq]; congr 1
  apply eExcU.injective
  rw [show eExcU (ptThomEquiv T hN (n + k) _) =
      topPairHomeomorphEquiv hT (tubularSphereHomeo_nonzero T hN) (n + k) _ from eExcU.apply_symm_apply _]
  let liftD : C(↥W, DiskBundle F (TautFiber k N)) :=
    ⟨fun p => ⟨Bundle.Pullback.lift g p.1, p.2.le⟩,
      ((Pullback.continuous_lift F (TautFiber k N) g).comp continuous_subtype_val).subtype_mk _⟩
  have hliftD_nz : Set.MapsTo liftD (Subtype.val ⁻¹' nonzeroSet F E) (diskNonzeroSet F (TautFiber k N)) := fun _ h => h
  have hcM_on_U : ∀ z : ↥U_T, cM z.1 = thomMk (liftD (hT z)) := fun z => by
    let y0 := Classical.choose z.2; have hy0 := (Classical.choose_spec z.2).1; have hyz := (Classical.choose_spec z.2).2
    rw [← hyz]; change extendOfBallSupport (ptCollapseMap T hN) _ _ _ (onePointEuclideanHomeoSphere (n + k) y0) = _
    rw [extendOfBallSupport, extendOfCompactSupport_apply_coe]
    exact ptCollapseFunAt_of_mem T hN T.radius_pos hy0 (T.fiberVec_norm_lt ⟨y0, hy0⟩)
  have h1 : eExcU (topRelCohomologyMap cM.toContinuousMap hcM_compl (n + k) z') =
      topPairHomeomorphEquiv hT (tubularSphereHomeo_nonzero T hN) (n + k)
        (topRelCohomologyMap liftD hliftD_nz (n + k)
          (diskBundleRelEquiv (TautFiber k N) (continuous_tautFiber_norm k N) (n + k)
            (thomCupEquiv k (TautFiber k N) n y))) := by
    rw [← hz'_disk, topRelCohomology_excision_open_apply]
    have hL : topRelCohomologyMap (subspaceInclusion U_T) (fun _ h => h) (n + k)
        (topRelCohomologyMap cM.toContinuousMap hcM_compl (n + k) z') =
        topRelCohomologyMap (cM.toContinuousMap.comp (subspaceInclusion U_T)) (fun _ h => hcM_compl h) (n + k) z' :=
      Quotient.inductionOn' z' fun _ => rfl
    have hR : topPairHomeomorphEquiv hT (tubularSphereHomeo_nonzero T hN) (n + k)
        (topRelCohomologyMap liftD hliftD_nz (n + k)
          (topRelCohomologyMap ⟨thomMk, continuous_thomMk⟩ (fun _ hp => thomMk_mem_zeroSection_compl hp) (n + k) z')) =
        topRelCohomologyMap (((⟨thomMk, continuous_thomMk⟩ : C(DiskBundle F (TautFiber k N), MO k N)).comp liftD).comp
            ⟨hT, hT.continuous⟩)
          (fun z hz => thomMk_mem_zeroSection_compl (hliftD_nz ((tubularSphereHomeo_nonzero T hN z).mp hz))) (n + k) z' :=
      Quotient.inductionOn' z' fun _ => rfl
    exact hL.trans ((topRelCohomologyMap_congr_fun hcM_on_U _ _ (n + k) z').trans hR.symm)
  rw [h1]; congr 1
  have hpull_U : topRelCohomologyMap (A := nonzeroSet F E) (B := nonzeroSet F (TautFiber k N))
      ⟨Bundle.Pullback.lift g, Pullback.continuous_lift F (TautFiber k N) g⟩
      (fun _ h => h) k (thomClass k (TautFiber k N)) = thomClass k E :=
    pullback_thomClass_eq E (TautFiber k N) g ⟨Bundle.Pullback.lift g, Pullback.continuous_lift F (TautFiber k N) g⟩
      (fun _ h => h) fun x =>
        ⟨Homeomorph.mk (Equiv.refl _) continuous_id continuous_id, fun _ => rfl, fun _ => Iff.rfl⟩
  have hpull_cup : topRelCohomologyMap (A := nonzeroSet F E) (B := nonzeroSet F (TautFiber k N))
      ⟨Bundle.Pullback.lift g, Pullback.continuous_lift F (TautFiber k N) g⟩
      (fun _ h => h) (n + k) (thomCupEquiv k (TautFiber k N) n y) =
      thomCupEquiv k E n (Mod2CapProduct.cohomologyMap (topSSetMap g) n y) := by
    have hcup := topRelCohomologyMap_cupRelRight (A := nonzeroSet F E) (B := nonzeroSet F (TautFiber k N))
      ⟨Bundle.Pullback.lift g, Pullback.continuous_lift F (TautFiber k N) g⟩ (fun _ h => h)
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F (TautFiber k N)⟩) n y)
      (thomClass k (TautFiber k N))
    change topRelCohomologyMap _ _ (n + k) (cupRelRight _ _ _ (thomClass k (TautFiber k N))) = _
    rw [hcup, hpull_U]
    congr 1; exact Quotient.inductionOn' y fun _ => rfl
  rw [← hpull_cup]
  have haux : ∀ w : topRelCohomology (Bundle.TotalSpace F (TautFiber k N)) (nonzeroSet F (TautFiber k N)) (n + k),
      topRelCohomologyMap liftD hliftD_nz (n + k) (diskBundleRelEquiv (TautFiber k N) (continuous_tautFiber_norm k N) (n + k) w) =
      topRelCohomology_excision_open (isOpen_normalOpenUnitDisk (he := he) (himm := himm) hN)
        (by rw [isOpen_nonzeroSet.interior_eq]; intro p hp h0; apply hp
            change ‖(p.2 : TautFiber k N (g p.1)).1‖ < 1
            rw [show (p.2 : TautFiber k N (g p.1)).1 = 0 from congrArg Subtype.val h0, norm_zero]; exact zero_lt_one) (n + k)
        (topRelCohomologyMap (A := nonzeroSet F E) (B := nonzeroSet F (TautFiber k N))
          ⟨Bundle.Pullback.lift g, Pullback.continuous_lift F (TautFiber k N) g⟩ (fun _ h => h) (n + k) w) := by
    intro w; rw [diskBundleRelEquiv_apply, topRelCohomology_excision_open_apply]
    exact Quotient.inductionOn' w fun _ => rfl
  exact haux (thomCupEquiv k (TautFiber k N) n y)

/-! ### 2. Local Product Class Nonvanishing and Fundamental-Class Identification -/

private lemma exists_localSphereClass_of_baseClass
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (x₀ : M) (α : topRelCohomology M ({x₀}ᶜ : Set M) n) (hα_ne : α ≠ 0) :
    let p₀ : SmoothSphere (n + k) := sphereEucIncl (n + k) (e x₀)
    ∃ γ : topRelCohomology (SmoothSphere (n + k)) ({p₀}ᶜ : Set (SmoothSphere (n + k))) (n + k),
      γ ≠ 0 ∧
      relToAbs (topSSet (SmoothSphere (n + k)))
          (subspaceSubcomplex (SmoothSphere (n + k)) ({p₀}ᶜ : Set (SmoothSphere (n + k)))) (n + k) γ =
        relToAbs (topSSet (SmoothSphere (n + k)))
          (subspaceSubcomplex (SmoothSphere (n + k)) (((sphereEucIncl (n + k) ∘ e) '' Set.univ)ᶜ : Set (SmoothSphere (n + k)))) (n + k)
          (ptThomEquiv T hN (n + k) (thomCupEquiv k (NormalPullback he himm hN) n
            (relToAbs (topSSet M) (subspaceSubcomplex M ({x₀}ᶜ : Set M)) n α))) := by
  dsimp only
  let g := normalGaussCont he himm hN; let E := NormalPullback he himm hN; let F := EuclideanSpace ℝ (Fin k)
  let iEuc := sphereEucIncl (n + k); let p₀ : SmoothSphere (n + k) := iEuc (e x₀)
  let U_T : Set (SmoothSphere (n + k)) := iEuc '' (T.nbhd : Set (EuclideanSpace ℝ (Fin (n + k))))
  let M_compl : Set (SmoothSphere (n + k)) := ((iEuc ∘ e) '' Set.univ)ᶜ
  let W := normalOpenUnitDisk he himm hN; let hT := tubularSphereHomeo T hN
  have hU_open : IsOpen U_T := (isOpenEmbedding_sphereEucIncl (n + k)).isOpenMap _ T.nbhd.isOpen
  have hM_open : IsOpen M_compl := (isCompact_univ.image (iEuc.continuous.comp he.continuous)).isClosed.isOpen_compl
  have hU_exc : U_Tᶜ ⊆ interior M_compl := by rw [hM_open.interior_eq]; rintro z hz ⟨x, _, rfl⟩; exact hz ⟨e x, T.mem_nbhd_of_mem_range x, rfl⟩
  have hW_open : IsOpen W := isOpen_normalOpenUnitDisk (he := he) (himm := himm) hN
  have hW_exc : Wᶜ ⊆ interior (nonzeroSet F E) := by
    rw [isOpen_nonzeroSet.interior_eq]; intro p hp h0; apply hp
    change ‖(p.2 : TautFiber k N (g p.1)).1‖ < 1
    rw [show (p.2 : TautFiber k N (g p.1)).1 = 0 from congrArg Subtype.val h0, norm_zero]; exact zero_lt_one
  let eExcU := topRelCohomology_excision_open hU_open hU_exc
  let eExcW := topRelCohomology_excision_open hW_open hW_exc
  let eHomeo := topPairHomeomorphEquiv hT (tubularSphereHomeo_nonzero T hN)
  have hp₀_mem : p₀ ∈ U_T := ⟨e x₀, T.mem_nbhd_of_mem_range x₀, rfl⟩
  let retU : C(↥U_T, M) := ⟨fun z => (hT z).1.1, (Pullback.continuous_proj F (TautFiber k N) g).comp (continuous_subtype_val.comp hT.continuous)⟩
  let P_U : Set ↥U_T := retU ⁻¹' ({x₀}ᶜ : Set M); let Q_U : Set ↥U_T := Subtype.val ⁻¹' M_compl
  have hP_U : IsOpen P_U := isOpen_compl_singleton.preimage retU.continuous
  have hQ_U : IsOpen Q_U := hM_open.preimage continuous_subtype_val
  have h0W : ∀ b : M, Bundle.TotalSpace.mk b (0 : E b) ∈ W := fun b => by
    change ‖((0 : E b) : TautFiber k N (g b)).1‖ < 1
    rw [show ((0 : E b) : TautFiber k N (g b)).1 = 0 from rfl, norm_zero]; exact zero_lt_one
  have hPQ_eq : P_U ∪ Q_U = Subtype.val ⁻¹' ({p₀}ᶜ : Set (SmoothSphere (n + k))) := by
    ext z; simp only [P_U, Q_U, M_compl, Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    rw [show z.1 ∉ (iEuc ∘ e) '' Set.univ ↔ (hT z).1 ∈ nonzeroSet F E from tubularSphereHomeo_nonzero T hN z]
    have hsym0 := tubularSphereHomeo_symm_zero T hN x₀ (h0W x₀)
    constructor
    · rintro (h1 | h2) hz0
      · apply h1; change (hT z).1.1 = x₀
        rw [show z = hT.symm ⟨Bundle.TotalSpace.mk x₀ 0, h0W x₀⟩ from Subtype.ext (hz0.trans hsym0.symm), hT.apply_symm_apply]
      · apply h2; change (hT z).1.2 = 0
        rw [show z = hT.symm ⟨Bundle.TotalSpace.mk x₀ 0, h0W x₀⟩ from Subtype.ext (hz0.trans hsym0.symm), hT.apply_symm_apply]
    · intro hne; by_contra hnot; push Not at hnot
      apply hne; rcases hnot with ⟨hx, hv⟩
      have hx' : (hT z).1.1 = x₀ := hx
      have hv0 : (hT z).1.2 = 0 := not_not.mp hv
      have hz_eq : hT z = ⟨Bundle.TotalSpace.mk x₀ 0, h0W x₀⟩ := Subtype.ext (Bundle.TotalSpace.ext hx'
        ((Subtype.heq_iff_coe_eq (fun _ => by rw [hx'])).mpr (by rw [hv0]; rfl)))
      rw [congrArg Subtype.val (hT.injective (hz_eq.trans (hT.apply_symm_apply _).symm)), hsym0]
  have hretP : Set.MapsTo retU P_U ({x₀}ᶜ : Set M) := fun _ h => h
  let γ_U0 := openRelCup hP_U hQ_U (topRelCohomologyMap (A := P_U) (B := ({x₀}ᶜ : Set M)) retU hretP n α)
    (eHomeo k (eExcW k (thomClass k E)))
  let γ_U : topRelCohomology ↥U_T (Subtype.val ⁻¹' ({p₀}ᶜ : Set (SmoothSphere (n + k)))) (n + k) :=
    topRelCohomologyCastSet (X := ↥U_T) hPQ_eq (n + k) γ_U0
  have hU_exc_pt : U_Tᶜ ⊆ interior ({p₀}ᶜ : Set (SmoothSphere (n + k))) := by
    rw [isOpen_compl_singleton.interior_eq]; intro z hz hzp; apply hz; rw [Set.mem_singleton_iff.mp hzp]; exact hp₀_mem
  let eExcPt := topRelCohomology_excision_open hU_open hU_exc_pt (n + k)
  let γ : topRelCohomology (SmoothSphere (n + k)) ({p₀}ᶜ : Set (SmoothSphere (n + k))) (n + k) := eExcPt.symm γ_U
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have hγU0 : γ_U0 = 0 := (topRelCohomologyCastSet (X := ↥U_T) hPQ_eq (n + k)).injective (by
      rw [map_zero]; exact eExcPt.symm.injective (h0.trans (map_zero _).symm))
    obtain ⟨ψ₁, F_W, hψ₁_zero, hF_proj, hF_nz, hα_pull_ne, hfib_pull_ne⟩ :=
      exists_localBundleChartNM (n := n) (k := k) E hW_open h0W x₀
    let F_U : C((Fin n → ℝ) × (Fin k → ℝ), ↥U_T) := (⟨hT.symm, hT.symm.continuous⟩ : C(↥W, ↥U_T)).comp F_W
    have hFU_ret : ∀ p, retU (F_U p) = ψ₁ p.1 := fun p => by
      change (hT (hT.symm (F_W p))).1.1 = ψ₁ p.1; rw [hT.apply_symm_apply]; exact hF_proj p
    have hFU_P : Set.MapsTo F_U (finNonzero n ×ˢ Set.univ) P_U := fun p hp => by
      change retU (F_U p) ≠ x₀; rw [hFU_ret p]; exact fun h => hp.1 ((hψ₁_zero p.1).mp h)
    have hFU_Q : Set.MapsTo F_U (Set.univ ×ˢ finNonzero k) Q_U := fun p hp =>
      (tubularSphereHomeo_nonzero T hN (F_U p)).mpr (by
        change (hT (hT.symm (F_W p))).1 ∈ nonzeroSet F E; rw [hT.apply_symm_apply]; exact (hF_nz p).mpr hp.2)
    have hpull_α : topRelCohomologyMap (A := finNonzero n) (B := ({x₀}ᶜ : Set M)) ψ₁
        (fun u hu h => hu ((hψ₁_zero u).mp h)) n α = finRealThomClass n :=
      finRealThomClass_unique n _ (hα_pull_ne α hα_ne)
    have hpull_U : topRelCohomologyMap (A := Set.univ ×ˢ finNonzero k) (B := Q_U) F_U hFU_Q k
        (eHomeo k (eExcW k (thomClass k E))) =
        topRelCohomologyMap (A := Set.univ ×ˢ finNonzero k) (B := finNonzero k) ⟨Prod.snd, continuous_snd⟩
          (fun _ h => h.2) k (finRealThomClass k) := by
      let G : C((Fin n → ℝ) × (Fin k → ℝ), Bundle.TotalSpace F E) := (subspaceInclusion W).comp F_W
      have hG_nz : Set.MapsTo G (Set.univ ×ˢ finNonzero k) (nonzeroSet F E) := fun p hp => (hF_nz p).mpr hp.2
      have hGeq : topRelCohomologyMap F_U hFU_Q k (eHomeo k (eExcW k (thomClass k E))) =
          topRelCohomologyMap G hG_nz k (thomClass k E) := by
        rw [topRelCohomology_excision_open_apply]
        have hL : topRelCohomologyMap F_U hFU_Q k
            (eHomeo k (topRelCohomologyMap (subspaceInclusion W) (fun _ h => h) k (thomClass k E))) =
            topRelCohomologyMap (((subspaceInclusion W).comp ⟨hT, hT.continuous⟩).comp F_U)
              (fun p hp => (tubularSphereHomeo_nonzero T hN (F_U p)).mp (hFU_Q hp)) k (thomClass k E) :=
          Quotient.inductionOn' (thomClass k E) fun _ => rfl
        exact hL.trans (topRelCohomologyMap_congr_fun (fun p => congrArg Subtype.val (hT.apply_symm_apply (F_W p))) _ _ k _)
      rw [hGeq]
      let eDim := ((trivialBundleThomIso (Fin n → ℝ) k 0).trans (relCohomologyCastEquiv (Nat.zero_add k))).symm.trans
        (finRealCohomologyZeroEquiv n)
      let i₀ : C(Fin k → ℝ, (Fin n → ℝ) × (Fin k → ℝ)) := ⟨fun v => (0, v), continuous_const.prodMk continuous_id⟩
      have hLHS_ne : topRelCohomologyMap (A := Set.univ ×ˢ finNonzero k) (B := nonzeroSet F E) G hG_nz k (thomClass k E) ≠ 0 :=
        fun h0 => hfib_pull_ne <|
          (DiagonalTubular.topRelCohomologyMap_comp (A := finNonzero k) (B := Set.univ ×ˢ finNonzero k)
            (C := nonzeroSet F E) i₀ G (fun _ h => ⟨trivial, h⟩) hG_nz k (thomClass k E)).trans (by rw [h0, map_zero])
      have hRHS_ne : topRelCohomologyMap (A := Set.univ ×ˢ finNonzero k) (B := finNonzero k)
          ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) k (finRealThomClass k) ≠ 0 := fun h0 => by
        have h1 : topRelCohomologyMap (A := finNonzero k) (B := Set.univ ×ˢ finNonzero k) i₀ (fun _ h => ⟨trivial, h⟩) k
            (topRelCohomologyMap (A := Set.univ ×ˢ finNonzero k) (B := finNonzero k)
              ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) k (finRealThomClass k)) =
            finRealThomClass k := Quotient.inductionOn' (finRealThomClass k) fun _ => rfl
        rw [h0, map_zero] at h1; exact finRealThomClass_ne_zero k h1.symm
      exact eDim.injective (zmod2_eq_of_ne_zero
        (fun h => hLHS_ne (eDim.injective (h.trans (map_zero eDim).symm)))
        (fun h => hRHS_ne (eDim.injective (h.trans (map_zero eDim).symm))))
    have hF_nat := openRelCup_natural ((isOpen_finNonzero n).prod isOpen_univ) (isOpen_univ.prod (isOpen_finNonzero k))
      hP_U hQ_U F_U hFU_P hFU_Q (topRelCohomologyMap (A := P_U) (B := ({x₀}ᶜ : Set M)) retU hretP n α)
      (eHomeo k (eExcW k (thomClass k E)))
    have hF_fst_pull : topRelCohomologyMap (A := finNonzero n ×ˢ Set.univ) (B := P_U) F_U hFU_P n
        (topRelCohomologyMap (A := P_U) (B := ({x₀}ᶜ : Set M)) retU hretP n α) =
        topRelCohomologyMap (A := finNonzero n ×ˢ Set.univ) (B := finNonzero n) ⟨Prod.fst, continuous_fst⟩
          (fun _ h => h.1) n (finRealThomClass n) := by
      rw [← hpull_α]; exact topRelCohomologyMap_comp_congr (A := finNonzero n ×ˢ Set.univ) (B₁ := P_U)
        (B₂ := finNonzero n) (C := ({x₀}ᶜ : Set M)) F_U retU ⟨Prod.fst, continuous_fst⟩ ψ₁
        hFU_P hretP (fun _ h => h.1) (fun u hu h => hu ((hψ₁_zero u).mp h)) hFU_ret n α
    change topRelCohomologyMap F_U _ (n + k) γ_U0 = _ at hF_nat
    rw [hF_fst_pull, hpull_U, ← finRealThomClass_prod n k, hγU0, map_zero] at hF_nat
    exact finRealThomClass_ne_zero (n + k)
      ((topPairHomeomorphEquiv (finAddHomeomorph n k) (finAddHomeomorph_nonzero n k) (n + k)).injective
        (hF_nat.symm.trans (map_zero _).symm))
  have hM_to_p0 : Set.MapsTo (ContinuousMap.id (SmoothSphere (n + k))) M_compl ({p₀}ᶜ : Set (SmoothSphere (n + k))) :=
    fun _ hz hzp => hz ⟨x₀, trivial, (Set.mem_singleton_iff.mp hzp).symm⟩
  have hγ_to_Mcompl : topRelCohomologyMap (A := M_compl) (B := ({p₀}ᶜ : Set (SmoothSphere (n + k))))
      (ContinuousMap.id (SmoothSphere (n + k))) hM_to_p0
      (n + k) γ = ptThomEquiv T hN (n + k) (thomCupEquiv k E n (relToAbs (topSSet M) (subspaceSubcomplex M ({x₀}ᶜ : Set M)) n α)) := by
    apply (eExcU (n + k)).injective
    rw [show eExcU (n + k) (ptThomEquiv T hN (n + k) _) = eHomeo (n + k) (eExcW (n + k) _) from (eExcU (n + k)).apply_symm_apply _]
    have hL : eExcU (n + k) (topRelCohomologyMap (ContinuousMap.id _) hM_to_p0 (n + k) γ) =
        topRelCohomologyMap (A := Q_U) (B := P_U ∪ Q_U) (ContinuousMap.id ↥U_T) (fun _ h => Or.inr h) (n + k) γ_U0 := by
      have h1 : ∀ w : topRelCohomology (SmoothSphere (n + k)) ({p₀}ᶜ : Set (SmoothSphere (n + k))) (n + k),
          eExcU (n + k) (topRelCohomologyMap (ContinuousMap.id _) hM_to_p0 (n + k) w) =
          topRelCohomologyMap (A := Q_U) (B := Subtype.val ⁻¹' ({p₀}ᶜ : Set (SmoothSphere (n + k))))
            (ContinuousMap.id ↥U_T) (fun _ hz hzp => hz ⟨x₀, trivial, (Set.mem_singleton_iff.mp hzp).symm⟩) (n + k) (eExcPt w) := by
        intro w; rw [topRelCohomology_excision_open_apply, topRelCohomology_excision_open_apply]
        exact Quotient.inductionOn' w fun _ => rfl
      rw [h1 γ, LinearEquiv.apply_symm_apply]
      have haux : ∀ {A₁ A₂ : Set ↥U_T} (hA : A₁ = A₂) (h1 : Set.MapsTo (ContinuousMap.id ↥U_T) Q_U A₁)
          (h2 : Set.MapsTo (ContinuousMap.id ↥U_T) Q_U A₂) (w : topRelCohomology ↥U_T A₁ (n + k)),
          topRelCohomologyMap (ContinuousMap.id ↥U_T) h2 (n + k) (topRelCohomologyCastSet (X := ↥U_T) hA (n + k) w) =
            topRelCohomologyMap (ContinuousMap.id ↥U_T) h1 (n + k) w := by rintro _ _ rfl _ _ _; rfl
      exact haux hPQ_eq _ _ γ_U0
    rw [hL, openRelCup_forget_left_pull]
    change cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap retU) n (relToAbs _ _ n α)) (eHomeo k (eExcW k (thomClass k E))) =
      eHomeo (n + k) (eExcW (n + k) (cupRelRight _ _ (Mod2CapProduct.cohomologyMap
        (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩) n (relToAbs _ _ n α)) (thomClass k E)))
    have hE1 : eExcW (n + k) (cupRelRight (topSSet (Bundle.TotalSpace F E)) (subspaceSubcomplex (Bundle.TotalSpace F E) (nonzeroSet F E))
          (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩) n
            (relToAbs (topSSet M) (subspaceSubcomplex M ({x₀}ᶜ : Set M)) n α)) (thomClass k E)) =
        cupRelRight (topSSet ↥W) (subspaceSubcomplex ↥W (Subtype.val ⁻¹' nonzeroSet F E))
          (Mod2CapProduct.cohomologyMap (topSSetMap (subspaceInclusion W)) n
            (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩) n
              (relToAbs (topSSet M) (subspaceSubcomplex M ({x₀}ᶜ : Set M)) n α))) (eExcW k (thomClass k E)) :=
      excision_cupRelRight hW_open hW_exc _ _
    have hE2 := topRelCohomologyMap_cupRelRight (A := Subtype.val ⁻¹' M_compl)
      (B := Subtype.val ⁻¹' nonzeroSet F E) ⟨hT, hT.continuous⟩
      (fun z hz => (tubularSphereHomeo_nonzero T hN z).mp hz)
      (Mod2CapProduct.cohomologyMap (topSSetMap (subspaceInclusion W)) n
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩) n
          (relToAbs (topSSet M) (subspaceSubcomplex M ({x₀}ᶜ : Set M)) n α)))
      (eExcW k (thomClass k E))
    have hcomp_a : Mod2CapProduct.cohomologyMap (topSSetMap retU) n
          (relToAbs (topSSet M) (subspaceSubcomplex M ({x₀}ᶜ : Set M)) n α) =
        Mod2CapProduct.cohomologyMap (topSSetMap ⟨hT, hT.continuous⟩) n
          (Mod2CapProduct.cohomologyMap (topSSetMap (subspaceInclusion W)) n
            (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩) n
              (relToAbs (topSSet M) (subspaceSubcomplex M ({x₀}ᶜ : Set M)) n α))) := by
      generalize relToAbs (topSSet M) (subspaceSubcomplex M ({x₀}ᶜ : Set M)) n α = a
      exact (topCohomologyMap_comp_eq_t (f := (subspaceInclusion W).comp ⟨hT, hT.continuous⟩)
        (g := ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩) (h := retU) (fun _ => rfl) n a).symm.trans
        (topCohomologyMap_comp_eq_t (f := ⟨hT, hT.continuous⟩) (g := subspaceInclusion W)
          (h := (subspaceInclusion W).comp ⟨hT, hT.continuous⟩) (fun _ => rfl) n _).symm
    exact (congrArg (fun u => cupRelRight (topSSet ↥U_T) (subspaceSubcomplex ↥U_T (Subtype.val ⁻¹' M_compl)) u
      (eHomeo k (eExcW k (thomClass k E)))) hcomp_a).trans (hE2.symm.trans (congrArg (eHomeo (n + k)) hE1.symm))
  refine ⟨γ, hγ_ne, ?_⟩
  rw [← hγ_to_Mcompl]; generalize γ = γ'; exact Quotient.inductionOn' γ' fun _ => rfl

private lemma ptThomEquiv_eval_eq_evalM (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (x_cls : topCohomology M n) :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + k + 1))) = n + k + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    evalM (n + k) (SmoothSphere (n + k))
      (relToAbs (topSSet (SmoothSphere (n + k)))
        (subspaceSubcomplex (SmoothSphere (n + k)) (((sphereEucIncl (n + k) ∘ e) '' Set.univ)ᶜ : Set (SmoothSphere (n + k)))) (n + k)
        (ptThomEquiv T hN (n + k) (thomCupEquiv k (NormalPullback he himm hN) n x_cls))) =
      evalM n M x_cls := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + k + 1))) = n + k + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let M_compl : Set (SmoothSphere (n + k)) := ((sphereEucIncl (n + k) ∘ e) '' Set.univ)ᶜ
  let ψ : topCohomology M n →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => evalM (n + k) (SmoothSphere (n + k))
        (relToAbs (topSSet (SmoothSphere (n + k))) (subspaceSubcomplex (SmoothSphere (n + k)) M_compl) (n + k)
          (ptThomEquiv T hN (n + k) (thomCupEquiv k (NormalPullback he himm hN) n x)))
      map_add' := fun a b => by simp [map_add]
      map_smul' := fun r a => by simp [map_smul] }
  obtain ⟨z₀, hz₀⟩ := exists_homology_of_functional (X := M) n (manifold_homology_finite n (M := M) n) ψ
  have hz₀_eq : z₀ = manifoldFundamentalClass n M := by
    refine manifoldFundamentalClass_unique fun x₀ => ?_
    obtain ⟨α, hα⟩ := exists_local_relClass_eval_one (d := n) M x₀
    have hα_ne : α ≠ 0 := fun h0 => by rw [h0, map_zero, map_zero, LinearMap.zero_apply] at hα; exact zero_ne_one hα
    obtain ⟨γ, hγ_ne, htoAbs_γ⟩ := exists_localSphereClass_of_baseClass T hN x₀ α hα_ne
    let p₀ : SmoothSphere (n + k) := sphereEucIncl (n + k) (e x₀)
    have hψ_ne : ψ (relToAbs (topSSet M) (subspaceSubcomplex M ({x₀}ᶜ : Set M)) n α) ≠ 0 := by
      change evalM (n + k) (SmoothSphere (n + k)) _ ≠ 0
      rw [← htoAbs_γ, evalM, LinearMap.coe_mk, AddHom.coe_mk,
        ← relKroneckerEval_quotHomologyMap ({p₀}ᶜ : Set (SmoothSphere (n + k))) (n + k) γ,
        topHomologyEquivMod2_globalFundClass (SmoothSphere (n + k))]
      let f := Mod2RelativeHomology.relUniversalCoeffEquiv (SmoothSphere (n + k)) ({p₀}ᶜ) (n + k)
        (topRelCohomologyEquivMod2 (SmoothSphere (n + k)) ({p₀}ᶜ) (n + k) γ)
      have hf_ne : f ≠ 0 := fun h0 => hγ_ne <| (topRelCohomologyEquivMod2 _ _ _).injective
        ((Mod2RelativeHomology.relUniversalCoeffEquiv _ _ _).injective (h0.trans (by simp)))
      have hloc_ne := localHomologyMap_manifoldFundamentalClass_ne_zero (d := n + k) (M := SmoothSphere (n + k)) p₀
      let eZ := localHomologyEquivZMod2 (d := n + k) (M := SmoothSphere (n + k)) p₀
      intro h0; apply hf_ne; refine LinearMap.ext fun z => ?_
      by_cases hz : eZ z = 0
      · rw [eZ.injective (hz.trans (map_zero eZ).symm), map_zero, LinearMap.zero_apply]
      · rw [eZ.injective (zmod2_eq_of_ne_zero hz fun h => hloc_ne (eZ.injective (h.trans (map_zero eZ).symm)))]; exact h0
    intro hz0_loc
    have hev0 : Mod2RelativeHomology.relKroneckerEval M ({x₀}ᶜ : Set M) n
        (topRelCohomologyEquivMod2 M ({x₀}ᶜ : Set M) n α) (localHomologyMap M x₀ n z₀) = 0 := by rw [hz0_loc, map_zero]
    rw [← (topHomologyEquivMod2 M n).apply_symm_apply z₀] at hev0
    change Mod2RelativeHomology.relKroneckerEval M ({x₀}ᶜ : Set M) n (topRelCohomologyEquivMod2 M ({x₀}ᶜ : Set M) n α)
      (Mod2RelativeHomology.quotHomologyMap M ({x₀}ᶜ : Set M) n
        (topHomologyEquivMod2 M n ((topHomologyEquivMod2 M n).symm z₀))) = 0 at hev0
    rw [relKroneckerEval_quotHomologyMap, hz₀] at hev0; exact hψ_ne hev0
  have hfund : (topHomologyEquivMod2 M n).symm z₀ = globalFundClass (manifoldOrientationSystem n M) := by
    rw [hz₀_eq, ← topHomologyEquivMod2_globalFundClass M, LinearEquiv.symm_apply_apply]
  exact (hz₀ x_cls).symm.trans (by rw [hfund]; rfl)

/-! ### 3. Master Pontryagin–Thom Collapse Evaluation Theorems -/

/-- **Pontryagin–Thom Collapse Evaluation Theorem:**
for any closed smooth `n`-manifold `M` embedded in `ℝ^{n+k}` with tubular neighborhood `T` and
`n + k ≤ N`, evaluating the pullback along `ptSphereCollapse T hN : S^{n+k} →* MO(k, N)` of any
Thom-isomorphism class `Φ(y)` on `[S^{n+k}]` equals `⟨g^*(y), [M]⟩`. -/
theorem ptSphereCollapse_thomIso_eval
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (y : topCohomology (Grassmannian k N) n) :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + k + 1))) = n + k + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    evalM (n + k) (SmoothSphere (n + k))
      (relToAbs (topSSet (SmoothSphere (n + k)))
        (subspaceSubcomplex (SmoothSphere (n + k)) {smoothSphereBasepoint (n + k)}) (n + k)
        (topRelCohomologyMap (ptSphereCollapse T hN).toContinuousMap
          (by rintro _ rfl; exact (ptSphereCollapse T hN).map_base) (n + k)
          (thomSpaceIso (TautFiber k N) (continuous_tautFiber_norm k N) n y))) =
      evalM n M (Mod2CapProduct.cohomologyMap (topSSetMap (normalGaussCont he himm hN)) n y) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + k + 1))) = n + k + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  rw [ptCollapse_eq_ptThomEquiv T hN y]
  exact ptThomEquiv_eval_eq_evalM T hN _

/-- **Master Pontryagin–Thom Collapse Evaluation in Terms of Stiefel–Whitney Numbers:**
for any closed smooth `n`-manifold `M` embedded in `ℝ^{n+k}` (`n + k ≤ N`) and any weighted-degree-`n`
polynomial `P ∈ swPolyDeg k n`, evaluating `c_M^*(Φ(P(w(γ_k))))` on `[S^{n+k}]` equals the explicit
`𝔽₂`-linear combination of Stiefel–Whitney numbers of `M`. -/
theorem ptSphereCollapse_swPoly_eval_eq_sum_swNumber [BoundarylessManifold (𝓡 n) M]
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (P : swPolyDeg k n) :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + k + 1))) = n + k + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    evalM (n + k) (SmoothSphere (n + k))
      (relToAbs (topSSet (SmoothSphere (n + k)))
        (subspaceSubcomplex (SmoothSphere (n + k)) {smoothSphereBasepoint (n + k)}) (n + k)
        (topRelCohomologyMap (ptSphereCollapse T hN).toContinuousMap
          (by rintro _ rfl; exact (ptSphereCollapse T hN).map_base) (n + k)
          (thomSpaceIso (TautFiber k N) (continuous_tautFiber_norm k N) n (swPolyMapDeg k N n P)))) =
      ∑ f ∈ (normalToTangentPoly n k P.1).support, swNumber n M (swPartitionOfExp f) :=
  (ptSphereCollapse_thomIso_eval T hN (swPolyMapDeg k N n P)).trans
    (swPoly_normalGauss_eval_eq_sum_swNumber he himm hN P)

/-- Vanishing criterion: if all Stiefel–Whitney numbers of `M` of degree `n` vanish, then every
weighted-degree-`n` Thom-space class evaluates to `0` on `[S^{n+k}]` after pullback along
`ptSphereCollapse T hN`. -/
theorem ptSphereCollapse_swPoly_eval_eq_zero_of_swNumber_zero [BoundarylessManifold (𝓡 n) M]
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (P : swPolyDeg k n) (hsw : ∀ I : List ℕ, I.sum = n → swNumber n M I = 0) :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + k + 1))) = n + k + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    evalM (n + k) (SmoothSphere (n + k))
      (relToAbs (topSSet (SmoothSphere (n + k)))
        (subspaceSubcomplex (SmoothSphere (n + k)) {smoothSphereBasepoint (n + k)}) (n + k)
        (topRelCohomologyMap (ptSphereCollapse T hN).toContinuousMap
          (by rintro _ rfl; exact (ptSphereCollapse T hN).map_base) (n + k)
          (thomSpaceIso (TautFiber k N) (continuous_tautFiber_norm k N) n (swPolyMapDeg k N n P)))) = 0 := by
  rw [ptSphereCollapse_swPoly_eval_eq_sum_swNumber T hN P]
  exact Finset.sum_eq_zero fun f hf =>
    hsw (swPartitionOfExp f) ((swPartitionOfExp_sum f).trans (normalToTangentPoly_weightedHomog P f hf))

end CollapseEval

/-! ### 4. Concrete Non-Vacuous Sanity Check (`M = ℝ⁰` Embedded in `ℝ¹`) -/

/-- Non-vacuous witness: collapsing a single point `M = ℝ⁰` embedded at `0 ∈ ℝ¹` gives a map
`S¹ →* MO(1, 1)` pulling the Thom class `Φ(1)` back to a class evaluating to `1` on `[S¹]`. -/
theorem ptCollapseEval_point_sanity :
    let e : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin (0 + 1)) := fun _ => 0
    have he : ContMDiff (𝓡 0) (𝓡 (0 + 1)) ∞ e := contMDiff_const
    have himm : ∀ x : EuclideanSpace ℝ (Fin 0), Injective (mfderiv (𝓡 0) (𝓡 (0 + 1)) e x) :=
      fun _ _ _ _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (0 + 1 + 1))) = 0 + 1 + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    ∃ T : TubularNeighborhood (Nat.le_add_right 0 1) he himm,
      evalM (0 + 1) (SmoothSphere (0 + 1))
        (relToAbs (topSSet (SmoothSphere (0 + 1)))
          (subspaceSubcomplex (SmoothSphere (0 + 1)) {smoothSphereBasepoint (0 + 1)}) (0 + 1)
          (topRelCohomologyMap (ptSphereCollapse T le_rfl).toContinuousMap
            (by rintro _ rfl; exact (ptSphereCollapse T le_rfl).map_base) (0 + 1)
            (thomSpaceIso (TautFiber 1 1) (continuous_tautFiber_norm 1 1) 0
              (cohomologyOne (topSSet (Grassmannian 1 1)))))) = 1 := by
  let e : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin (0 + 1)) := fun _ => 0
  have he : ContMDiff (𝓡 0) (𝓡 (0 + 1)) ∞ e := contMDiff_const
  have himm : ∀ x : EuclideanSpace ℝ (Fin 0), Injective (mfderiv (𝓡 0) (𝓡 (0 + 1)) e x) :=
    fun _ _ _ _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  obtain ⟨T⟩ := compactSubmanifold_tubularNeighborhood (Nat.le_add_right 0 1) he himm
    (fun _ _ _ => Subsingleton.elim _ _)
  refine ⟨T, ?_⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (0 + 1 + 1))) = 0 + 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  rw [ptSphereCollapse_thomIso_eval T le_rfl (cohomologyOne (topSSet (Grassmannian 1 1))),
    show Mod2CapProduct.cohomologyMap (topSSetMap (normalGaussCont he himm le_rfl)) 0
      (cohomologyOne (topSSet (Grassmannian 1 1))) = cohomologyOne (topSSet (EuclideanSpace ℝ (Fin 0))) from rfl,
    evalM_eq_manifoldEval]
  have hne : manifoldEval 0 (EuclideanSpace ℝ (Fin 0))
      (topCohomologyEquivSingular (EuclideanSpace ℝ (Fin 0)) 0
        (cohomologyOne (topSSet (EuclideanSpace ℝ (Fin 0))))) ≠ 0 := by
    intro h0
    apply manifoldEval_ne_zero 0 (EuclideanSpace ℝ (Fin 0))
    refine LinearMap.ext fun c => ?_
    obtain ⟨x, rfl⟩ := (topCohomologyEquivSingular (EuclideanSpace ℝ (Fin 0)) 0).surjective c
    refine Quotient.inductionOn' x fun ⟨α, hα⟩ => ?_
    let σ₀ : (topSSet (EuclideanSpace ℝ (Fin 0))) _⦋0⦌ :=
      ((TopCat.of (EuclideanSpace ℝ (Fin 0))).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => 0, continuous_const⟩
    have hα_eq : (⟨α, hα⟩ : cocycles (topSSet (EuclideanSpace ℝ (Fin 0))) 0) =
        α σ₀ • ⟨cochainOne (topSSet (EuclideanSpace ℝ (Fin 0))), coboundary_cochainOne (topSSet (EuclideanSpace ℝ (Fin 0)))⟩ := by
      apply Subtype.ext; funext τ
      have hτσ : τ = σ₀ := ((TopCat.of (EuclideanSpace ℝ (Fin 0))).toSSetObjEquiv (op ⦋0⦌)).injective
        (by ext t i; exact Fin.elim0 i)
      rw [hτσ]; simp [cochainOne]
    have hx_eq : (Quotient.mk'' ⟨α, hα⟩ : topCohomology (EuclideanSpace ℝ (Fin 0)) 0) =
        α σ₀ • cohomologyOne (topSSet (EuclideanSpace ℝ (Fin 0))) := by
      change Submodule.Quotient.mk (⟨α, hα⟩ : cocycles (topSSet (EuclideanSpace ℝ (Fin 0))) 0) = _
      rw [hα_eq, Submodule.Quotient.mk_smul]; rfl
    rw [hx_eq, map_smul, map_smul, h0, smul_zero, LinearMap.zero_apply]
  generalize manifoldEval 0 (EuclideanSpace ℝ (Fin 0))
    (topCohomologyEquivSingular (EuclideanSpace ℝ (Fin 0)) 0
      (cohomologyOne (topSSet (EuclideanSpace ℝ (Fin 0))))) = v at hne ⊢
  revert v hne; decide

end SymmetryPhysics.Topology.GeometricBordism.PTCollapseEval
