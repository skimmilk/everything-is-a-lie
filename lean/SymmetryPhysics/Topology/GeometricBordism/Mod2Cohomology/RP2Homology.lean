/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2ExcisionMayerVietoris
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RP2AttachingZero
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SingularCohomology

/-!
# Exact Mod-2 Singular Homology and Cohomology of `RealProjManifold 2`

Building on `RP2Cover`, `RP2AttachingZero`, and `Mod2ExcisionMayerVietoris`, this module proves
unconditionally:
1. **Unconditional sphere homology & attaching map vanishing:** instantiating
   `PoincareDuality.mayerVietorisDataOfOpenCover`, we deduce unconditional mod-2 homology of every
   sphere `S^d` (`d ≥ 1`) (`HMod2_sphere`, `HMod2_sphere1`) and unconditional vanishing of the
   degree-2 attaching map (`HMod2_map_sqSphere1Hom_eq_zero`, `mvIncl_rp2_one_eq_zero`).
2. **Exact mod-2 singular homology of `RealProjManifold 2`:**
   - `H_k(RealProjManifold 2; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂` (`finrank = 1`) for `k = 0, 1, 2`,
   - `Subsingleton (H_k(RealProjManifold 2; 𝔽₂))` (`finrank = 0`) for `k ≥ 3`,
   both for Mathlib's `HMod2 k` and `Mod2RelativeHomology.Mod2Homology`.
3. **Exact mod-2 singular cohomology of `RealProjManifold 2`:** via universal coefficients
   (`Mod2RelativeHomology.universalCoeffEquiv`) and the natural identification
   `mod2CohomologyEquivSingularCohomology`,
   - `H^k(RealProjManifold 2; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂` (`finrank = 1`) for `k = 0, 1, 2`,
   - `Subsingleton (H^k(RealProjManifold 2; 𝔽₂))` (`finrank = 0`) for `k ≥ 3`,
   both for `Mod2RelativeHomology.Mod2Cohomology` and `SingularCohomology.mod2SingularCohomology`.
-/

noncomputable section

open CategoryTheory Limits Opposite Set Topology
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularCohomology
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision

namespace SymmetryPhysics.Topology.GeometricBordism.RP2Cohomology

/-! ### 1. Unconditional Sphere Homology and Attaching Map Vanishing -/

/-- Unconditional mod-2 singular homology of every sphere `S^d` (`d ≥ 1`). -/
theorem HMod2_sphere (d : ℕ) (hd : 1 ≤ d) :
    Nonempty ((HMod2 0).obj (TopCat.of (Sphere d)) ≃ₗ[F2] F2) ∧
    (∀ k : ℕ, k ≠ 0 →
      (k = d → Nonempty ((HMod2 k).obj (TopCat.of (Sphere d)) ≃ₗ[F2] F2)) ∧
      (k ≠ d → Subsingleton ((HMod2 k).obj (TopCat.of (Sphere d))))) :=
  HMod2_sphere_of_mv
    (fun n => mayerVietorisDataOfOpenCover (isOpen_upperHemi n) (isOpen_lowerHemi n)
      (upperHemi_union_lowerHemi n)) d hd

/-- Unconditional mod-2 singular homology of `SmoothSphere 1`. -/
theorem HMod2_sphere1 :
    Nonempty ((HMod2 0).obj (TopCat.of (SmoothSphere 1)) ≃ₗ[F2] F2) ∧
    Nonempty ((HMod2 1).obj (TopCat.of (SmoothSphere 1)) ≃ₗ[F2] F2) ∧
    (∀ k : ℕ, 2 ≤ k → Subsingleton ((HMod2 k).obj (TopCat.of (SmoothSphere 1)))) := by
  have h := HMod2_sphere 1 le_rfl
  exact ⟨h.1, (h.2 1 one_ne_zero).1 rfl, fun k hk => (h.2 k (by omega)).2 (by omega)⟩

/-- Unconditional vanishing of `sqSphere1` on `H_1(S¹; 𝔽₂)`. -/
theorem HMod2_map_sqSphere1Hom_eq_zero : (HMod2 1).map sqSphere1Hom = 0 := by
  rcases HMod2_sphere1.2.1 with ⟨e1⟩
  exact HMod2_map_sqSphere1Hom_eq_zero_of_equiv e1

/-- Unconditional vanishing of `mvIncl rp2U rp2V 1`. -/
theorem mvIncl_rp2_one_eq_zero : mvIncl rp2U rp2V 1 = 0 := by
  rcases HMod2_sphere1.2.1 with ⟨e1⟩
  exact mvIncl_rp2_one_eq_zero_of_equiv e1

/-! ### 2. Exact Mod-2 Singular Homology of `RealProjManifold 2` -/

private lemma finrank_eq_one_equiv {M : Type} [AddCommGroup M] [Module F2 M] [Module.Finite F2 M]
    (h : Module.finrank F2 M = 1) : Nonempty (M ≃ₗ[F2] F2) :=
  ⟨LinearEquiv.ofFinrankEq M F2 (by rw [h, Module.finrank_self])⟩

/-- Helper extracting `H_0(ℝℙ²) ≃ₗ F2` and injectivity of `mvIncl rp2U rp2V 0` simultaneously via
rank-nullity over `𝔽₂`. -/
private lemma rp2_degree_zero_and_incl_inj :
    Nonempty ((HMod2 0).obj (TopCat.of (RealProjManifold 2)) ≃ₗ[F2] F2) ∧
    Function.Injective (mvIncl rp2U rp2V 0) := by
  let mv := mayerVietorisDataOfOpenCover isOpen_rp2U isOpen_rp2V rp2U_union_rp2V
  rcases HMod2_sphere1.1 with ⟨eS0⟩
  let eU0 : (HMod2 0).obj (TopCat.of ↥rp2U) ≃ₗ[F2] F2 :=
    HMod2ZeroEquivOfContractible rp2U_isContractible
  let eV0 : (HMod2 0).obj (TopCat.of ↥rp2V) ≃ₗ[F2] F2 :=
    (isoToLinearEquiv (HMod2RP2VIsoSphere1 0)).trans eS0
  let eI0 : (HMod2 0).obj (TopCat.of ↥(rp2U ∩ rp2V)) ≃ₗ[F2] F2 :=
    (isoToLinearEquiv (HMod2RP2InterIsoSphere1 0)).trans eS0
  let eProd0 : ModuleCat.of F2 ((HMod2 0).obj (TopCat.of ↥rp2U) ×
      (HMod2 0).obj (TopCat.of ↥rp2V)) ≃ₗ[F2] F2 × F2 :=
    LinearEquiv.prodCongr eU0 eV0
  have : FiniteDimensional F2 (ModuleCat.of F2 ((HMod2 0).obj (TopCat.of ↥rp2U) ×
      (HMod2 0).obj (TopCat.of ↥rp2V))) := Module.Finite.equiv eProd0.symm
  have : FiniteDimensional F2 ((HMod2 0).obj (TopCat.of ↥(rp2U ∩ rp2V))) :=
    Module.Finite.equiv eI0.symm
  have hfinProd : Module.finrank F2 (ModuleCat.of F2 ((HMod2 0).obj (TopCat.of ↥rp2U) ×
      (HMod2 0).obj (TopCat.of ↥rp2V))) = 2 := by
    rw [eProd0.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hfinI : Module.finrank F2 ((HMod2 0).obj (TopCat.of ↥(rp2U ∩ rp2V))) = 1 := by
    rw [eI0.finrank_eq, Module.finrank_self]
  have hrnSum := LinearMap.finrank_range_add_finrank_ker (mvSum rp2U rp2V 0).hom
  rw [hfinProd] at hrnSum
  have hrangeSum : LinearMap.range (mvSum rp2U rp2V 0).hom = ⊤ :=
    LinearMap.range_eq_top.mpr mv.surj_mvSum_zero
  have hfinRangeSum : Module.finrank F2 (LinearMap.range (mvSum rp2U rp2V 0).hom) =
      Module.finrank F2 ((HMod2 0).obj (TopCat.of (RealProjManifold 2))) := by
    rw [hrangeSum, finrank_top]
  -- `H_0(ℝℙ²)` is nontrivial and finite-dimensional
  have : FiniteDimensional F2 ((HMod2 0).obj (TopCat.of (RealProjManifold 2))) :=
    Module.Finite.of_surjective (mvSum rp2U rp2V 0).hom mv.surj_mvSum_zero
  rcases nontrivial_HMod2_zero_of_nonempty (rpBasepoint 2) with ⟨c₀, hc₀⟩
  have hX_pos : 1 ≤ Module.finrank F2 ((HMod2 0).obj (TopCat.of (RealProjManifold 2))) := by
    have : Nontrivial ((HMod2 0).obj (TopCat.of (RealProjManifold 2))) := ⟨⟨c₀, 0, hc₀⟩⟩
    exact Module.finrank_pos
  -- `mvIncl 0` is nonzero because `U ∩ V` is nonempty and `U` is contractible
  have hpt : ↥(rp2U ∩ rp2V) := sphere1ToInter ⟨WithLp.toLp 2 ![1, 0], by
    rw [Metric.mem_sphere, dist_zero_right]
    have : ‖WithLp.toLp 2 ![(1 : ℝ), 0]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0])]⟩
  have hsurjLeft := surjective_HMod2_zero_of_nonempty_contractible hpt rp2U_isContractible
    (interInclLeft rp2U rp2V)
  rcases hsurjLeft (eU0.symm 1) with ⟨a₀, ha₀⟩
  have hmv0_ne : mvIncl rp2U rp2V 0 a₀ ≠ 0 := fun h0 => by
    have hfst : ((HMod2 0).map (interInclLeft rp2U rp2V)) a₀ = 0 := congrArg Prod.fst h0
    rw [hfst] at ha₀
    exact zero_ne_one (by simpa using congrArg eU0 ha₀ : (0 : F2) = 1)
  have hkerSum_eq : LinearMap.ker (mvSum rp2U rp2V 0).hom =
      LinearMap.range (mvIncl rp2U rp2V 0).hom :=
    (mv.exact_at_prod 0).moduleCat_range_eq_ker.symm
  have hker_pos : 1 ≤ Module.finrank F2 (LinearMap.ker (mvSum rp2U rp2V 0).hom) := by
    have hmem : mvIncl rp2U rp2V 0 a₀ ∈ LinearMap.ker (mvSum rp2U rp2V 0).hom := by
      rw [hkerSum_eq]; exact ⟨a₀, rfl⟩
    have : Nontrivial (LinearMap.ker (mvSum rp2U rp2V 0).hom) :=
      ⟨⟨⟨mvIncl rp2U rp2V 0 a₀, hmem⟩, 0, fun h => hmv0_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hfinX : Module.finrank F2 ((HMod2 0).obj (TopCat.of (RealProjManifold 2))) = 1 := by omega
  have hfinKerSum : Module.finrank F2 (LinearMap.ker (mvSum rp2U rp2V 0).hom) = 1 := by omega
  have hrnIncl := LinearMap.finrank_range_add_finrank_ker (mvIncl rp2U rp2V 0).hom
  rw [hfinI, ← hkerSum_eq, hfinKerSum] at hrnIncl
  have hkerIncl0 : Module.finrank F2 (LinearMap.ker (mvIncl rp2U rp2V 0).hom) = 0 := by omega
  have hinj : Function.Injective (mvIncl rp2U rp2V 0) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    have : Subsingleton (LinearMap.ker (mvIncl rp2U rp2V 0).hom) :=
      Module.finrank_zero_iff.mp hkerIncl0
    intro x hx; exact congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ (0 : LinearMap.ker _))
  exact ⟨finrank_eq_one_equiv hfinX, hinj⟩

/-- Exact mod-2 homology in degree 0: `H_0(RealProjManifold 2; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂`. -/
theorem HMod2_rp2_zero :
    Nonempty ((HMod2 0).obj (TopCat.of (RealProjManifold 2)) ≃ₗ[F2] F2) :=
  rp2_degree_zero_and_incl_inj.1

/-- Exact mod-2 homology in degree 1: `H_1(RealProjManifold 2; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂`. -/
theorem HMod2_rp2_one :
    Nonempty ((HMod2 1).obj (TopCat.of (RealProjManifold 2)) ≃ₗ[F2] F2) := by
  let mv := mayerVietorisDataOfOpenCover isOpen_rp2U isOpen_rp2V rp2U_union_rp2V
  have hinj0 : Function.Injective (mvIncl rp2U rp2V 0) := rp2_degree_zero_and_incl_inj.2
  have hδ0_zero : mv.connecting 0 = 0 := by
    apply ModuleCat.hom_ext; refine LinearMap.ext fun x => hinj0 ?_
    have h := ConcreteCategory.congr_hom (mv.connecting_comp_mvIncl 0) x
    simpa using h
  have hSum1_surj : Function.Surjective (mvSum rp2U rp2V 1).hom := by
    rw [← LinearMap.range_eq_top, (mv.exact_at_X 0).moduleCat_range_eq_ker]
    change LinearMap.ker (mv.connecting 0).hom = ⊤
    rw [hδ0_zero]; exact LinearMap.ker_zero
  have hSum1_inj : Function.Injective (mvSum rp2U rp2V 1).hom := by
    rw [← LinearMap.ker_eq_bot, ← (mv.exact_at_prod 1).moduleCat_range_eq_ker]
    change LinearMap.range (mvIncl rp2U rp2V 1).hom = ⊥
    rw [mvIncl_rp2_one_eq_zero]; exact LinearMap.range_zero
  let eSum1 : ModuleCat.of F2 ((HMod2 1).obj (TopCat.of ↥rp2U) ×
      (HMod2 1).obj (TopCat.of ↥rp2V)) ≃ₗ[F2] (HMod2 1).obj (TopCat.of (RealProjManifold 2)) :=
    LinearEquiv.ofBijective (mvSum rp2U rp2V 1).hom ⟨hSum1_inj, hSum1_surj⟩
  have : Subsingleton ((HMod2 1).obj (TopCat.of ↥rp2U)) :=
    HMod2SubsingletonOfContractible rp2U_isContractible one_ne_zero
  let eProdV : ModuleCat.of F2 ((HMod2 1).obj (TopCat.of ↥rp2U) ×
      (HMod2 1).obj (TopCat.of ↥rp2V)) ≃ₗ[F2] (HMod2 1).obj (TopCat.of ↥rp2V) :=
    { toFun := Prod.snd
      invFun := fun y => (0, y)
      left_inv := fun ⟨x, y⟩ => Prod.ext (Subsingleton.elim 0 x) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rcases HMod2_sphere1.2.1 with ⟨eS1⟩
  exact ⟨eSum1.symm.trans (eProdV.trans ((isoToLinearEquiv (HMod2RP2VIsoSphere1 1)).trans eS1))⟩

/-- Exact mod-2 homology in degree 2: `H_2(RealProjManifold 2; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂`. -/
theorem HMod2_rp2_two :
    Nonempty ((HMod2 2).obj (TopCat.of (RealProjManifold 2)) ≃ₗ[F2] F2) := by
  let mv := mayerVietorisDataOfOpenCover isOpen_rp2U isOpen_rp2V rp2U_union_rp2V
  have : Subsingleton ((HMod2 2).obj (TopCat.of ↥rp2U)) :=
    HMod2SubsingletonOfContractible rp2U_isContractible (by omega)
  have : Subsingleton ((HMod2 2).obj (TopCat.of (SmoothSphere 1))) :=
    HMod2_sphere1.2.2 2 le_rfl
  have : Subsingleton ((HMod2 2).obj (TopCat.of ↥rp2V)) :=
    (isoToLinearEquiv (HMod2RP2VIsoSphere1 2)).toEquiv.subsingleton
  have hδ1_inj : Function.Injective (mv.connecting 1).hom := by
    rw [← LinearMap.ker_eq_bot, ← (mv.exact_at_X 1).moduleCat_range_eq_ker]
    ext x; simp only [LinearMap.mem_range, Submodule.mem_bot]
    exact ⟨fun ⟨a, ha⟩ => by rw [← ha, Subsingleton.elim a 0, map_zero],
      fun hx => ⟨0, by rw [hx, map_zero]⟩⟩
  have hδ1_surj : Function.Surjective (mv.connecting 1).hom := by
    rw [← LinearMap.range_eq_top, (mv.exact_at_inter 1).moduleCat_range_eq_ker]
    change LinearMap.ker (mvIncl rp2U rp2V 1).hom = ⊤
    rw [mvIncl_rp2_one_eq_zero]; exact LinearMap.ker_zero
  let eδ1 : (HMod2 2).obj (TopCat.of (RealProjManifold 2)) ≃ₗ[F2]
      (HMod2 1).obj (TopCat.of ↥(rp2U ∩ rp2V)) :=
    LinearEquiv.ofBijective (mv.connecting 1).hom ⟨hδ1_inj, hδ1_surj⟩
  rcases HMod2_sphere1.2.1 with ⟨eS1⟩
  exact ⟨eδ1.trans ((isoToLinearEquiv (HMod2RP2InterIsoSphere1 1)).trans eS1)⟩

/-- Exact mod-2 homology in degrees `k ≥ 3`: `H_k(RealProjManifold 2; 𝔽₂) = 0`. -/
theorem HMod2_rp2_ge_three (k : ℕ) (hk : 3 ≤ k) :
    Subsingleton ((HMod2 k).obj (TopCat.of (RealProjManifold 2))) := by
  let mv := mayerVietorisDataOfOpenCover isOpen_rp2U isOpen_rp2V rp2U_union_rp2V
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have : Subsingleton ((HMod2 (m + 1)).obj (TopCat.of ↥rp2U)) :=
    HMod2SubsingletonOfContractible rp2U_isContractible (by omega)
  have : Subsingleton ((HMod2 (m + 1)).obj (TopCat.of (SmoothSphere 1))) :=
    HMod2_sphere1.2.2 (m + 1) (by omega)
  have : Subsingleton ((HMod2 (m + 1)).obj (TopCat.of ↥rp2V)) :=
    (isoToLinearEquiv (HMod2RP2VIsoSphere1 (m + 1))).toEquiv.subsingleton
  have : Subsingleton ((HMod2 m).obj (TopCat.of (SmoothSphere 1))) :=
    HMod2_sphere1.2.2 m (by omega)
  have : Subsingleton ((HMod2 m).obj (TopCat.of ↥(rp2U ∩ rp2V))) :=
    (isoToLinearEquiv (HMod2RP2InterIsoSphere1 m)).toEquiv.subsingleton
  have hδ_inj : Function.Injective (mv.connecting m).hom := by
    rw [← LinearMap.ker_eq_bot, ← (mv.exact_at_X m).moduleCat_range_eq_ker]
    ext x; simp only [LinearMap.mem_range, Submodule.mem_bot]
    exact ⟨fun ⟨a, ha⟩ => by rw [← ha, Subsingleton.elim a 0, map_zero],
      fun hx => ⟨0, by rw [hx, map_zero]⟩⟩
  exact hδ_inj.subsingleton

/-! ### 3. Exact Mod-2 Singular Cohomology and `finrank` of `RealProjManifold 2` -/

private lemma upNat_prev (k : ℕ) : (ComplexShape.up ℕ).prev k = k - 1 := by
  cases k with
  | zero => exact ComplexShape.prev_eq_self (ComplexShape.up ℕ) 0 (by simp)
  | succ m => exact ComplexShape.prev_eq' (ComplexShape.up ℕ) rfl

private lemma upNat_next (k : ℕ) : (ComplexShape.up ℕ).next k = k + 1 :=
  ComplexShape.next_eq' (ComplexShape.up ℕ) rfl

/-- Linear equivalence identifying `Mod2RelativeHomology.Mod2Cohomology X k` with
`SingularCohomology.mod2SingularCohomology k`. -/
def mod2CohomologyEquivSingularCohomology (X : Type) [TopologicalSpace X] (k : ℕ) :
    Mod2Cohomology X k ≃ₗ[ZMod 2]
      (mod2SingularCohomology k).obj (op (TopCat.of X)) := by
  let C := mod2SingularCochainComplex.obj (op (TopCat.of X))
  let S := C.sc' (k - 1) k (k + 1)
  let iso : (mod2SingularCohomology k).obj (op (TopCat.of X)) ≅
      S.moduleCatLeftHomologyData.H :=
    C.homologyIsoSc' (k - 1) k (k + 1) (upNat_prev k) (upNat_next k) ≪≫
      S.moduleCatLeftHomologyData.homologyIso
  let eCat : (mod2SingularCohomology k).obj (op (TopCat.of X)) ≃ₗ[ZMod 2]
      (LinearMap.ker S.g.hom ⧸ S.moduleCatToCycles.range) := isoToLinearEquiv iso
  let eHom (n : ℕ) : Mod2Cochain X n ≃ₗ[ZMod 2] C.X n :=
    { toFun := ModuleCat.ofHom
      invFun := fun f => f.hom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hd_compat (n : ℕ) (α : Mod2Cochain X n) :
      (C.d n (n + 1)).hom (eHom n α) = eHom (n + 1) (coboundary X n α) := rfl
  let eCyc : Mod2Cocycles X k ≃ₗ[ZMod 2] LinearMap.ker S.g.hom :=
    (eHom k).ofSubmodules (Mod2Cocycles X k) (LinearMap.ker S.g.hom) (by
      ext φ; simp only [Submodule.mem_map]
      constructor
      · rintro ⟨α, hα, rfl⟩
        change (C.d k (k + 1)).hom (eHom k α) = 0
        rw [hd_compat k α, show coboundary X k α = 0 from hα, map_zero]
      · intro hφ
        refine ⟨(eHom k).symm φ, ?_, (eHom k).apply_symm_apply φ⟩
        change coboundary X k ((eHom k).symm φ) = 0
        apply (eHom (k + 1)).injective
        rw [← hd_compat k, (eHom k).apply_symm_apply φ, map_zero]
        exact hφ)
  have hsub : (gradedCoboundariesInCocycles (boundary X) k).map eCyc.toLinearMap =
      S.moduleCatToCycles.range := by
    ext ⟨φ, hφ⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, LinearMap.mem_range, Subtype.exists]
    cases k with
    | zero =>
      have hf0 : S.f = 0 := C.shape 0 0 (by simp)
      constructor
      · rintro ⟨α, _, hα0, hEq⟩
        have hαz : α = 0 := hα0
        refine ⟨0, Subtype.ext ?_⟩
        change (S.f.hom 0) = φ
        rw [map_zero]
        have := congrArg Subtype.val hEq
        change eHom 0 α = φ at this
        rw [← this, hαz, map_zero]; rfl
      · rintro ⟨β, hβ⟩
        have hφ0 : φ = 0 := by
          have := congrArg Subtype.val hβ
          change S.f.hom β = φ at this
          rw [hf0] at this; exact this.symm
        refine ⟨0, by simp [Mod2Cocycles, gradedCocycles], rfl, Subtype.ext ?_⟩
        change eHom 0 0 = φ; rw [map_zero, hφ0]; rfl
    | succ m =>
      constructor
      · rintro ⟨α, _, ⟨β, hβ⟩, hEq⟩
        refine ⟨eHom m β, Subtype.ext ?_⟩
        change (C.d m (m + 1)).hom (eHom m β) = φ
        rw [hd_compat m β, hβ]
        exact congrArg Subtype.val hEq
      · rintro ⟨β, hβ⟩
        have hbd : coboundary X m ((eHom m).symm β) = (eHom (m + 1)).symm φ := by
          apply (eHom (m + 1)).injective
          rw [← hd_compat m, (eHom m).apply_symm_apply β, (eHom (m + 1)).apply_symm_apply φ]
          exact congrArg Subtype.val hβ
        refine ⟨(eHom (m + 1)).symm φ, ?_, ⟨(eHom m).symm β, hbd⟩,
          Subtype.ext ((eHom (m + 1)).apply_symm_apply φ)⟩
        change coboundary X (m + 1) ((eHom (m + 1)).symm φ) = 0
        rw [← hbd, coboundary_coboundary]
  exact (Submodule.Quotient.equiv _ _ eCyc hsub).trans eCat.symm

private def dual_f2_equiv : Module.Dual F2 F2 ≃ₗ[F2] F2 :=
  LinearMap.ringLmapEquivSelf F2 F2 F2

/-- Exact mod-2 singular cohomology of `RealProjManifold 2` (`Mod2Cohomology`):
`H^k(ℝℙ²; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂` for `k = 0, 1, 2` and `Subsingleton` for `k ≥ 3`. -/
theorem mod2Cohomology_rp2 :
    Nonempty (Mod2Cohomology (RealProjManifold 2) 0 ≃ₗ[ZMod 2] ZMod 2) ∧
    Nonempty (Mod2Cohomology (RealProjManifold 2) 1 ≃ₗ[ZMod 2] ZMod 2) ∧
    Nonempty (Mod2Cohomology (RealProjManifold 2) 2 ≃ₗ[ZMod 2] ZMod 2) ∧
    (∀ k : ℕ, 3 ≤ k → Subsingleton (Mod2Cohomology (RealProjManifold 2) k)) := by
  have hDualOfEquiv : ∀ (k : ℕ),
      Nonempty ((HMod2 k).obj (TopCat.of (RealProjManifold 2)) ≃ₗ[F2] F2) →
      Nonempty (Mod2Cohomology (RealProjManifold 2) k ≃ₗ[ZMod 2] ZMod 2) := fun k ⟨e⟩ => by
    let eH : Mod2Homology (RealProjManifold 2) k ≃ₗ[ZMod 2] ZMod 2 :=
      (mod2HomologyEquivHMod2 (RealProjManifold 2) k).trans e
    exact ⟨(universalCoeffEquiv (RealProjManifold 2) k).trans
      (eH.symm.dualMap.trans dual_f2_equiv)⟩
  refine ⟨hDualOfEquiv 0 HMod2_rp2_zero, hDualOfEquiv 1 HMod2_rp2_one,
    hDualOfEquiv 2 HMod2_rp2_two, fun k hk => ?_⟩
  have : Subsingleton ((HMod2 k).obj (TopCat.of (RealProjManifold 2))) := HMod2_rp2_ge_three k hk
  have : Subsingleton (Mod2Homology (RealProjManifold 2) k) :=
    (mod2HomologyEquivHMod2 (RealProjManifold 2) k).toEquiv.subsingleton
  have : Subsingleton (Module.Dual (ZMod 2) (Mod2Homology (RealProjManifold 2) k)) :=
    ⟨fun f g => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  exact (universalCoeffEquiv (RealProjManifold 2) k).toEquiv.subsingleton

/-- Exact mod-2 singular cohomology of `RealProjManifold 2` (`SingularCohomology.mod2SingularCohomology`):
`finrank = 1` for `k = 0, 1, 2` and `finrank = 0` (`Subsingleton`) for `k ≥ 3`. -/
theorem mod2SingularCohomology_rp2_finrank :
    Module.finrank (ZMod 2) ((mod2SingularCohomology 0).obj (op (TopCat.of (RealProjManifold 2)))) = 1 ∧
    Module.finrank (ZMod 2) ((mod2SingularCohomology 1).obj (op (TopCat.of (RealProjManifold 2)))) = 1 ∧
    Module.finrank (ZMod 2) ((mod2SingularCohomology 2).obj (op (TopCat.of (RealProjManifold 2)))) = 1 ∧
    (∀ k : ℕ, 3 ≤ k →
      Subsingleton ((mod2SingularCohomology k).obj (op (TopCat.of (RealProjManifold 2)))) ∧
      Module.finrank (ZMod 2) ((mod2SingularCohomology k).obj (op (TopCat.of (RealProjManifold 2)))) = 0) := by
  rcases mod2Cohomology_rp2 with ⟨⟨e0⟩, ⟨e1⟩, ⟨e2⟩, hge⟩
  have hfin : ∀ {k : ℕ}, (Mod2Cohomology (RealProjManifold 2) k ≃ₗ[ZMod 2] ZMod 2) →
      Module.finrank (ZMod 2) ((mod2SingularCohomology k).obj (op (TopCat.of (RealProjManifold 2)))) = 1 :=
    fun e => by
      rw [((mod2CohomologyEquivSingularCohomology (RealProjManifold 2) _).symm.trans e).finrank_eq,
        Module.finrank_self]
  refine ⟨hfin e0, hfin e1, hfin e2, fun k hk => ?_⟩
  have : Subsingleton (Mod2Cohomology (RealProjManifold 2) k) := hge k hk
  have hsub : Subsingleton ((mod2SingularCohomology k).obj (op (TopCat.of (RealProjManifold 2)))) :=
    (mod2CohomologyEquivSingularCohomology (RealProjManifold 2) k).symm.toEquiv.subsingleton
  exact ⟨hsub, Module.finrank_zero_of_subsingleton⟩

/-- Summary theorem collecting exact mod-2 homology and cohomology Betti numbers of
`RealProjManifold 2` together with non-vacuity of the generator 1-cycle on `SmoothSphere 1`. -/
theorem rp2_mod2_betti_numbers :
    (Module.finrank F2 ((HMod2 0).obj (TopCat.of (RealProjManifold 2))) = 1) ∧
    (Module.finrank F2 ((HMod2 1).obj (TopCat.of (RealProjManifold 2))) = 1) ∧
    (Module.finrank F2 ((HMod2 2).obj (TopCat.of (RealProjManifold 2))) = 1) ∧
    (∀ k : ℕ, 3 ≤ k → Module.finrank F2 ((HMod2 k).obj (TopCat.of (RealProjManifold 2))) = 0) ∧
    (Module.finrank (ZMod 2) (Mod2Cohomology (RealProjManifold 2) 0) = 1) ∧
    (Module.finrank (ZMod 2) (Mod2Cohomology (RealProjManifold 2) 1) = 1) ∧
    (Module.finrank (ZMod 2) (Mod2Cohomology (RealProjManifold 2) 2) = 1) ∧
    (∀ k : ℕ, 3 ≤ k → Module.finrank (ZMod 2) (Mod2Cohomology (RealProjManifold 2) k) = 0) ∧
    (homologyMk (SmoothSphere 1) 1 sphere1GenCycle ≠ 0) := by
  rcases HMod2_rp2_zero with ⟨h0⟩
  rcases HMod2_rp2_one with ⟨h1⟩
  rcases HMod2_rp2_two with ⟨h2⟩
  rcases mod2Cohomology_rp2 with ⟨⟨c0⟩, ⟨c1⟩, ⟨c2⟩, hcge⟩
  refine ⟨by rw [h0.finrank_eq, Module.finrank_self],
    by rw [h1.finrank_eq, Module.finrank_self],
    by rw [h2.finrank_eq, Module.finrank_self],
    fun k hk => by have := HMod2_rp2_ge_three k hk; exact Module.finrank_zero_of_subsingleton,
    by rw [c0.finrank_eq, Module.finrank_self],
    by rw [c1.finrank_eq, Module.finrank_self],
    by rw [c2.finrank_eq, Module.finrank_self],
    fun k hk => by have := hcge k hk; exact Module.finrank_zero_of_subsingleton,
    sphere1GenCycle_ne_zero⟩

end SymmetryPhysics.Topology.GeometricBordism.RP2Cohomology
