/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.MOConnectivityAndSplittingCohomology
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.Mod2WhiteheadTwoTorsion
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.ThomGeneratorIndependence

/-!
# Thom's Complete Unoriented Bordism Theorem (`𝔑_* ≃ₐ 𝔽₂[x_i : i ≠ 2^j - 1]`)

Combines the Pontryagin–Thom isomorphism (`PontryaginThomIsomorphism`), connectivity, 2-torsion,
and cohomology equivalence of the splitting map (`MOConnectivityAndSplittingCohomology`), the
unconditional 2-torsion mod-2 Whitehead theorem (`Mod2WhiteheadTwoTorsion`), Stiefel–Whitney
evaluation on the collapse map (`MOSplittingMap`), and geometric generator independence
(`ThomGeneratorIndependence`) to prove both halves of Thom's 1954 theorem:

1. **Splitting equivalence on `π_{n+k}` (`moSplittingMap_kanPi_bijective`):** for every `n : ℕ`,
   `moSplittingMap (n + 3) (2 * n + 8) (n + 1)` induces a bijection on `π_{n + (n + 3)}`.
2. **Thom's Theorem, Part 1 (`thom_sw_numbers_determine_bordism`):** if every Stiefel–Whitney
   number `swNumberHom n I hI x` vanishes (`I.sum = n`), then `x = 0` in `𝔑_n`.
3. **Dimension formula (`finrank_unorientedBordismGroup`):** for every `n : ℕ`,
   `Module.finrank (ZMod 2) (UnorientedBordismGroup n PUnit.{1}) = Fintype.card (NonDyadicMonoOfDeg n)`.
4. **Thom's Theorem, Part 2 (`thomGeneratorRingHom_bijective`, `thomGeneratorRingEquiv`):**
   `thomGeneratorRingHom : MvPolynomial ThomGenIdx (ZMod 2) →ₐ[ZMod 2] UnorientedBordismRing` is
   bijective, giving an `𝔽₂`-algebra isomorphism `𝔽₂[x_i : i ≠ 2^j - 1] ≃ₐ[𝔽₂] 𝔑_*`.
5. **Concrete low-degree witnesses (`thomUnorientedRing_lowDim_finrank`):**
   `dim 𝔑_d = 1, 0, 1, 0, 2, 1` for `d = 0, 1, 2, 3, 4, 5`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial DirectSum Topology
open scoped BigOperators Classical Manifold ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2Whitehead
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.PTCollapseEval
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
open SymmetryPhysics.Topology.GeometricBordism.SingKan
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitney
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomGenerators
open SymmetryPhysics.Topology.GeometricBordism.Tubular

/-! ### 1. Homotopy Equivalence of `moSplittingMap` on `π_{n+k}` via Mod-2 Whitehead -/

section SplittingHomotopyEquiv

private lemma moSplittingTarget_kanPi_subsingleton_of_lt {k M j : ℕ} (hjk : j < k) :
    Subsingleton (kanPi (moSplittingTarget k M) (moSplittingTargetBase k M) j) := by
  have _ : ∀ ν : NonDyadicMonoLe M,
      Subsingleton (kanPi (simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1))
        (simplicialEMBase (ZMod 2) (k + nonDyadicMonoDeg ν.1)) j) :=
    fun ν => simplicialHomotopyGroup_simplicialEM_ne (ZMod 2) j (k + nonDyadicMonoDeg ν.1) (by omega)
  exact (moSplittingTarget_kanPiEquiv k M j).subsingleton

private lemma moSplittingTarget_kanPi_two_torsion (k M m : ℕ)
    (y : kanPi (moSplittingTarget k M) (moSplittingTargetBase k M) (m + 1)) :
    y * y = 1 := by
  apply (moSplittingTarget_kanPiEquiv k M (m + 1)).injective
  funext ν
  change kanPiMonoidHom (moSplittingProj k M ν) rfl m (y * y) =
    kanPiMonoidHom (moSplittingProj k M ν) rfl m 1
  rw [map_mul, map_one]
  let z := kanPiMonoidHom (moSplittingProj k M ν) rfl m y
  by_cases hdeg : m + 1 = k + nonDyadicMonoDeg ν.1
  · have h2 : ∀ {a : ℕ} (_ : m + 1 = a)
        (w : kanPi (simplicialEM (ZMod 2) a) (simplicialEMBase (ZMod 2) a) (m + 1)), w * w = 1 := by
      rintro _ rfl w
      let e := kanPi_simplicialEM_self_succ (ZMod 2) m
      have h0 : e (Additive.ofMul (w * w)) = 0 := by rw [ofMul_mul, map_add]; exact CharTwo.add_self_eq_zero _
      exact congrArg Additive.toMul (e.injective (h0.trans (map_zero e).symm))
    exact h2 hdeg z
  · exact (simplicialHomotopyGroup_simplicialEM_ne (ZMod 2) (m + 1) (k + nonDyadicMonoDeg ν.1) hdeg).elim _ _

/-- **Splitting Homotopy Isomorphism:** for every `n : ℕ`, `moSplittingMap (n + 3) (2 * n + 8) (n + 1)`
induces a bijection on `π_{n + (n + 3)}`. -/
theorem moSplittingMap_kanPi_bijective (n : ℕ) :
    Function.Bijective
      (kanPiMap (moSplittingMap (n + 3) (2 * n + 8) (n + 1))
        (moSplittingMap_base (n + 3) (2 * n + 8) (n + 1)) (n + (n + 3))) := by
  have _ : SSet.KanComplex (topSSet (MO (n + 3) (2 * n + 8))) :=
    topCat_toSSet_kanComplex (TopCat.of (MO (n + 3) (2 * n + 8)))
  exact mod2_whitehead_two_torsion
    (moSplittingMap (n + 3) (2 * n + 8) (n + 1))
    (moSplittingMap_base (n + 3) (2 * n + 8) (n + 1))
    (k := n + 3) (N := n + (n + 3)) (by omega)
    (fun j hj => mo_kanPi_subsingleton_of_lt hj)
    (fun j hj => moSplittingTarget_kanPi_subsingleton_of_lt hj)
    (by omega)
    (fun m hm x => mo_kanPi_two_torsion (by omega) (by omega) x)
    (fun m _ y => moSplittingTarget_kanPi_two_torsion (n + 3) (n + 1) (m + 1) y)
    (fun d _ hd => moSplittingMap_cohomologyMap_bijective (by omega) (by omega) d (by omega))
    (n + (n + 3)) le_rfl

end SplittingHomotopyEquiv

/-! ### 2. Thom's Theorem (Part 1): Stiefel–Whitney Numbers Determine Unoriented Bordism -/

section SWNumbersDetermineBordism

private lemma ptHomotopyClass_eq_induced_ptSphereCollapse {n k N : ℕ} (hpos : 0 < n + k)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))}
    {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
    {himm : ∀ x : M, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N) :
    have _ : Nonempty (Fin (n + k)) := fin_nonempty_of_one_le hpos
    ptHomotopyClass T hN =
      inducedAddHom (n + k) (ptSphereCollapse T hN).toContinuousMap (ptSphereCollapse T hN).map_base
        (spherePointedHomotopyClassEquivPointedHomotopyGroup (n + k) (smoothSphereBasepoint (n + k))
          (PointedHomotopyClass.mk (PointedMap.id (smoothSphereBasepoint (n + k))))) := by
  have _ : Nonempty (Fin (n + k)) := fin_nonempty_of_one_le hpos
  have hpost : PointedHomotopyClass.mk (ptSphereCollapse T hN) =
      PointedHomotopyClass.postcomp (ptSphereCollapse T hN)
        (PointedHomotopyClass.mk (PointedMap.id (smoothSphereBasepoint (n + k)))) := rfl
  change Additive.ofMul (spherePointedHomotopyClassEquivPi (n + k) (moBase k N)
      (PointedHomotopyClass.mk (ptSphereCollapse T hN))) =
    Additive.ofMul (inducedMap (n + k) (ptSphereCollapse T hN).toContinuousMap (ptSphereCollapse T hN).map_base
      (spherePointedHomotopyClassEquivPi (n + k) (smoothSphereBasepoint (n + k))
        (PointedHomotopyClass.mk (PointedMap.id (smoothSphereBasepoint (n + k))))))
  rw [hpost, spherePointedHomotopyClassEquivPi_postcomp]

/-- **Thom's Theorem (Part 1):** Stiefel–Whitney numbers determine the unoriented bordism class:
if every Stiefel–Whitney number `swNumberHom n I hI x` vanishes (`I.sum = n`), then `x = 0`. -/
theorem thom_sw_numbers_determine_bordism (n : ℕ) (x : UnorientedBordismGroup n PUnit.{1})
    (h : ∀ (I : List ℕ) (hI : I.sum = n), swNumberHom n I hI x = 0) :
    x = 0 := by
  let k := n + 3; let M := n + 1; let N := 2 * n + 8
  have hk : n + 1 < k := by omega
  have hN : n + k + 2 ≤ N := by omega
  have hN0 : n + k ≤ N := by omega
  have _ : Nonempty (Fin (n + k)) := fin_nonempty_of_one_le (by omega)
  have _ : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le (by omega)
  have _ : SSet.KanComplex (topSSet (MO k N)) := topCat_toSSet_kanComplex (TopCat.of (MO k N))
  obtain ⟨s, rfl⟩ := Quotient.exists_rep x
  have hsw : ∀ I : List ℕ, I.sum = n → swNumber n s.M I = 0 := fun I hI => h I hI
  let hEmb := exists_weak_whitney_embedding (n := n) (d := n + k) (M := s.M) (by omega)
  have hSpec := hEmb.choose_spec
  let T := (compactSubmanifold_tubularNeighborhood (Nat.le_add_right n k) hSpec.1 hSpec.2.2 hSpec.2.1).some
  have hpt : pontryaginThomHom.{0} n k N hk hN (UnorientedBordismGroupK.mk s) = ptHomotopyClass T hN0 :=
    pontryaginThomClass_eq_ptHomotopyClass hk hN hSpec.1 hSpec.2.1 hSpec.2.2 T
  let d := n + k - 1
  have hd : d + 1 = n + k := by omega
  let cM := ptSphereCollapse T hN0
  let ι_top : PointedHomotopyGroup (n + k) (SmoothSphere (n + k)) (smoothSphereBasepoint (n + k)) :=
    spherePointedHomotopyClassEquivPointedHomotopyGroup (n + k) (smoothSphereBasepoint (n + k))
      (PointedHomotopyClass.mk (PointedMap.id (smoothSphereBasepoint (n + k))))
  have hnat_top : ∀ {a : ℕ} [Nonempty (Fin a)] (_ : d + 1 = a)
      (g : PointedMap (smoothSphereBasepoint a) (moBasePoint k N))
      (ι : PointedHomotopyGroup a (SmoothSphere a) (smoothSphereBasepoint a)),
      ∃ α : kanPi (topSSet (SmoothSphere a)) (topSSetPoint (smoothSphereBasepoint a)) a,
        (kanPiMap (topSSetMap g.toContinuousMap)
            (by rw [topSSetMap_point, g.map_base]) a α = kanPiMk SSet.RelativeMorphism.const) →
          inducedAddHom a g.toContinuousMap g.map_base ι = 0 := by
    rintro _ _ rfl g ι
    have heqS := topSSetPoint_eq_toSSetObj₀Equiv_symm (smoothSphereBasepoint (d + 1))
    have heqMO := topSSetPoint_eq_toSSetObj₀Equiv_symm (moBasePoint k N)
    let cS : Additive (kanPi (topSSet (SmoothSphere (d + 1)))
        (TopCat.toSSetObj₀Equiv.symm (smoothSphereBasepoint (d + 1))) (d + 1)) :=
      (singPiAddEquiv d (SmoothSphere (d + 1)) (smoothSphereBasepoint (d + 1))).symm ι
    have hnat := singPiAddEquiv_natural d g.toContinuousMap g.map_base cS
    rw [AddEquiv.apply_symm_apply] at hnat
    have htrans : ∀ (b₁ : (topSSet (SmoothSphere (d + 1))) _⦋0⦌) (b₂ : (topSSet (MO k N)) _⦋0⦌)
        (_ : b₁ = TopCat.toSSetObj₀Equiv.symm (smoothSphereBasepoint (d + 1)))
        (_ : b₂ = TopCat.toSSetObj₀Equiv.symm (moBasePoint k N))
        (hg : (topSSetMap g.toContinuousMap).app (op ⦋0⦌) b₁ = b₂),
        ∃ α : kanPi (topSSet (SmoothSphere (d + 1))) b₁ (d + 1),
          (kanPiMap (topSSetMap g.toContinuousMap) hg (d + 1) α = kanPiMk SSet.RelativeMorphism.const) →
            inducedAddHom (d + 1) g.toContinuousMap g.map_base ι = 0 := by
      rintro _ _ rfl rfl hg
      refine ⟨Additive.toMul cS, fun htriv => ?_⟩
      rw [← hnat, htriv]
      exact map_zero (singPiAddEquiv d (MO k N) (moBasePoint k N))
    exact htrans _ _ heqS heqMO (by rw [topSSetMap_point, g.map_base])
  obtain ⟨ι_S, hι_S⟩ := hnat_top hd cM ι_top
  have hvan : kanPiMap (moSplittingMap k N M) (moSplittingMap_base k N M) (n + k)
      (kanPiMap (topSSetMap cM.toContinuousMap) (by rw [topSSetMap_point, cM.map_base]) (n + k) ι_S) =
      kanPiMap (moSplittingMap k N M) (moSplittingMap_base k N M) (n + k) (kanPiMk SSet.RelativeMorphism.const) := by
    rw [← kanPiMap_comp]
    have h1 := ptSphereCollapse_moSplitting_kanPi_eq_one_of_swNumber_zero (M := M) T hN0 (by omega) hsw ι_S
    have h2 : kanPiMap (moSplittingMap k N M) (moSplittingMap_base k N M) (n + k) (kanPiMk SSet.RelativeMorphism.const) =
        kanPiMk SSet.RelativeMorphism.const := by
      apply congrArg kanPiMk; apply SSet.RelativeMorphism.ext; ext ⟨⟨q⟩⟩ _
      have hnat := congrArg (fun g => g (topSSetPoint (moBasePoint k N)))
        ((moSplittingMap k N M).naturality (⦋q⦌.const ⦋0⦌ 0).op)
      exact hnat.trans (congrArg ((moSplittingTarget k M).map (⦋q⦌.const ⦋0⦌ 0).op) (moSplittingMap_base k N M))
    exact h1.trans h2.symm
  have hα1 : kanPiMap (topSSetMap cM.toContinuousMap) (by rw [topSSetMap_point, cM.map_base]) (n + k) ι_S =
      kanPiMk SSet.RelativeMorphism.const :=
    (moSplittingMap_kanPi_bijective n).1 hvan
  have hpt0 : pontryaginThomHom.{0} n k N hk hN (UnorientedBordismGroupK.mk s) = 0 := by
    rw [hpt, ptHomotopyClass_eq_induced_ptSphereCollapse (by omega) T hN0]
    exact hι_S hα1
  exact (pontryaginThomHom_injective.{0} n k N hk hN) (hpt0.trans (map_zero _).symm)

end SWNumbersDetermineBordism

/-! ### 3. Dimension Formula and Bijectivity of `thomGeneratorRingHom` -/

section BordismRingIsomorphism

/-- Equivalence between `UnorientedBordismGroup n PUnit` and `NonDyadicMonoOfDeg n → ZMod 2`. -/
def unorientedBordismGroupEquivFun (n : ℕ) :
    UnorientedBordismGroup n PUnit.{1} ≃ (NonDyadicMonoOfDeg n → ZMod 2) := by
  let k := n + 3; let M := n + 1; let N := 2 * n + 8
  have _ : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le (by omega)
  let e1 : UnorientedBordismGroup n PUnit.{1} ≃ PointedHomotopyGroup (n + k) (MO k N) (moBasePoint k N) :=
    (pontryaginThomEquiv.{0} n k N (by omega) (by omega)).toEquiv
  let d := n + k - 1
  have hd : d + 1 = n + k := by omega
  let e2 : PointedHomotopyGroup (n + k) (MO k N) (moBasePoint k N) ≃
      kanPi (topSSet (MO k N)) (topSSetPoint (moBasePoint k N)) (n + k) := by
    have hEq := topSSetPoint_eq_toSSetObj₀Equiv_symm (moBasePoint k N)
    let f : ∀ (a : ℕ) (_ : d + 1 = a) (b₀ : (topSSet (MO k N)) _⦋0⦌)
        (_ : b₀ = TopCat.toSSetObj₀Equiv.symm (moBasePoint k N)),
        PointedHomotopyGroup a (MO k N) (moBasePoint k N) ≃ kanPi (topSSet (MO k N)) b₀ a := by
      rintro _ rfl _ rfl
      exact (singPiAddEquiv d (MO k N) (moBasePoint k N)).symm.toEquiv.trans Additive.toMul
    exact f (n + k) hd (topSSetPoint (moBasePoint k N)) hEq
  let e3 : kanPi (topSSet (MO k N)) (topSSetPoint (moBasePoint k N)) (n + k) ≃
      kanPi (moSplittingTarget k M) (moSplittingTargetBase k M) (n + k) :=
    Equiv.ofBijective _ (moSplittingMap_kanPi_bijective n)
  let e4 := moSplittingTarget_kanPiEquiv k M (n + k)
  let eSelf : ∀ ν : NonDyadicMonoOfDeg n,
      kanPi (simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1))
        (simplicialEMBase (ZMod 2) (k + nonDyadicMonoDeg ν.1)) (n + k) ≃ ZMod 2 := fun ν => by
    have hdeg : k + nonDyadicMonoDeg ν.1 = n + k := by have := ν.2; omega
    exact (show ∀ {a : ℕ} (_ : a = n + k),
        kanPi (simplicialEM (ZMod 2) a) (simplicialEMBase (ZMod 2) a) (n + k) ≃ ZMod 2 by
      rintro _ rfl; exact (simplicialHomotopyGroup_simplicialEM_self (ZMod 2) (n + k)).toEquiv) hdeg
  let e5 : (∀ ν : NonDyadicMonoLe M,
      kanPi (simplicialEM (ZMod 2) (k + nonDyadicMonoDeg ν.1))
        (simplicialEMBase (ZMod 2) (k + nonDyadicMonoDeg ν.1)) (n + k)) ≃
      (NonDyadicMonoOfDeg n → ZMod 2) :=
    { toFun := fun g ν => eSelf ν (g ⟨ν.1, by have := ν.2; omega⟩)
      invFun := fun h ν =>
        if hdeg : nonDyadicMonoDeg ν.1 = n then (eSelf ⟨ν.1, hdeg⟩).symm (h ⟨ν.1, hdeg⟩)
        else kanPiMk SSet.RelativeMorphism.const
      left_inv := fun g => funext fun ν => by
        by_cases hdeg : nonDyadicMonoDeg ν.1 = n
        · simp only [dif_pos hdeg, Equiv.symm_apply_apply]
        · exact (simplicialHomotopyGroup_simplicialEM_ne (ZMod 2) (n + k) (k + nonDyadicMonoDeg ν.1) (by omega)).elim _ _
      right_inv := fun h => funext fun ν => by simp only [dif_pos ν.2, Equiv.apply_symm_apply] }
  exact e1.trans (e2.trans (e3.trans (e4.trans e5)))

instance fintype_nonDyadicMonoOfDeg (n : ℕ) : Fintype (NonDyadicMonoOfDeg n) :=
  let f : NonDyadicMonoOfDeg n → NonDyadicMonoLe n := fun e => ⟨e.1, le_of_eq e.2⟩
  have _ : Finite (NonDyadicMonoOfDeg n) :=
    Finite.of_injective f fun _ _ h => Subtype.ext (congrArg (Subtype.val : NonDyadicMonoLe n → _) h)
  Fintype.ofFinite _

instance fintype_unorientedBordismGroup (n : ℕ) : Fintype (UnorientedBordismGroup n PUnit.{1}) :=
  Fintype.ofEquiv (NonDyadicMonoOfDeg n → ZMod 2) (unorientedBordismGroupEquivFun n).symm

/-- **Dimension Formula for Unoriented Bordism:** for every `n : ℕ`,
`dim_{𝔽₂} 𝔑_n` equals the number of non-dyadic partitions (monomials) of degree `n`. -/
theorem finrank_unorientedBordismGroup (n : ℕ) :
    Module.finrank (ZMod 2) (UnorientedBordismGroup n PUnit.{1}) =
      Fintype.card (NonDyadicMonoOfDeg n) := by
  have _ : Module.Finite (ZMod 2) (UnorientedBordismGroup n PUnit.{1}) :=
    ⟨⟨Finset.univ, eq_top_iff.mpr fun x _ => Submodule.subset_span (Finset.mem_univ x)⟩⟩
  have hcard1 : Nat.card (UnorientedBordismGroup n PUnit.{1}) =
      2 ^ Module.finrank (ZMod 2) (UnorientedBordismGroup n PUnit.{1}) := by
    simpa [Nat.card_eq_fintype_card, ZMod.card] using
      Module.card_eq_pow_finrank (K := ZMod 2) (V := UnorientedBordismGroup n PUnit.{1})
  have hcard2 : Nat.card (UnorientedBordismGroup n PUnit.{1}) = 2 ^ Fintype.card (NonDyadicMonoOfDeg n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (unorientedBordismGroupEquivFun n),
      Fintype.card_fun, ZMod.card]
  exact Nat.pow_right_injective (by omega : 2 ≤ 2) (hcard1.symm.trans hcard2)

private def nonDyadicIdxEquivThomGenIdx : NonDyadicIdx ≃ ThomGenIdx where
  toFun k := ⟨k.1 + 1, fun ⟨j, hj⟩ => k.2 ((isDyadic_iff (k.1 + 1)).mpr (by
    have hj1 : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      rw [hj0, pow_zero] at hj; omega
    exact ⟨j, hj1, by omega⟩))⟩
  invFun i := ⟨i.1 - 1, fun hdy => by
    rcases (isDyadic_iff (i.1 - 1 + 1)).mp hdy with ⟨r, hr, hrEq⟩
    have hi1 : 1 ≤ i.1 := by by_contra h0; exact i.2 ⟨0, by omega⟩
    have h2r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    exact i.2 ⟨r, by omega⟩⟩
  left_inv k := Subtype.ext (by simp)
  right_inv i := Subtype.ext (by
    have hi1 : 1 ≤ i.1 := by by_contra h0; exact i.2 ⟨0, by omega⟩
    dsimp only; omega)

private def thomGenMonoDeg (f : ThomGenIdx →₀ ℕ) : ℕ := f.sum fun i c => c * i.1

private lemma thomGenMonoDeg_mapDomain (e : NonDyadicIdx →₀ ℕ) :
    thomGenMonoDeg (e.mapDomain nonDyadicIdxEquivThomGenIdx) = nonDyadicMonoDeg e := by
  unfold thomGenMonoDeg nonDyadicMonoDeg
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  rfl

private abbrev thomGenPolyDeg (n : ℕ) : Submodule (ZMod 2) (MvPolynomial ThomGenIdx (ZMod 2)) where
  carrier := { p | ∀ f ∈ p.support, thomGenMonoDeg f = n }
  zero_mem' := by simp
  add_mem' := fun hp hq f hf => (Finset.mem_union.mp (MvPolynomial.support_add hf)).elim (hp f) (hq f)
  smul_mem' := fun _ _ hp f hf => hp f (MvPolynomial.support_smul hf)

private def thomGenPolyDegEquivFun (n : ℕ) : thomGenPolyDeg n ≃ (NonDyadicMonoOfDeg n → ZMod 2) where
  toFun p e := p.1.coeff (e.1.mapDomain nonDyadicIdxEquivThomGenIdx)
  invFun g := ⟨∑ e : NonDyadicMonoOfDeg n, MvPolynomial.monomial (e.1.mapDomain nonDyadicIdxEquivThomGenIdx) (g e),
    fun f hf => by
      have hmem := Finset.mem_biUnion.mp (MvPolynomial.support_sum hf)
      rcases hmem with ⟨e, _, hfe⟩
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hfe
      split_ifs at hfe with h
      · rw [← h, thomGenMonoDeg_mapDomain, e.2]
      · exact absurd rfl hfe⟩
  left_inv p := Subtype.ext <| MvPolynomial.ext _ _ fun f => by
    dsimp only
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hf : thomGenMonoDeg f = n
    · let e₀ : NonDyadicMonoOfDeg n := ⟨f.mapDomain nonDyadicIdxEquivThomGenIdx.symm, by
        rw [← thomGenMonoDeg_mapDomain, ← Finsupp.mapDomain_comp,
          show nonDyadicIdxEquivThomGenIdx ∘ nonDyadicIdxEquivThomGenIdx.symm = id from
            funext nonDyadicIdxEquivThomGenIdx.apply_symm_apply, Finsupp.mapDomain_id]; exact hf⟩
      have he₀ : e₀.1.mapDomain nonDyadicIdxEquivThomGenIdx = f := by
        dsimp only [e₀]; rw [← Finsupp.mapDomain_comp,
          show nonDyadicIdxEquivThomGenIdx ∘ nonDyadicIdxEquivThomGenIdx.symm = id from
            funext nonDyadicIdxEquivThomGenIdx.apply_symm_apply, Finsupp.mapDomain_id]
      rw [Finset.sum_eq_single e₀ (fun e _ he => if_neg fun heq => he (Subtype.ext <|
          Finsupp.mapDomain_injective nonDyadicIdxEquivThomGenIdx.injective (heq.trans he₀.symm)))
        (fun h => absurd (Finset.mem_univ e₀) h), if_pos he₀, he₀]
    · rw [Finset.sum_eq_zero fun e _ => if_neg fun heq => hf (by rw [← heq, thomGenMonoDeg_mapDomain, e.2])]
      exact (MvPolynomial.notMem_support_iff.mp fun hmem => hf (p.2 f hmem)).symm
  right_inv g := funext fun e => by
    dsimp only
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single e (fun e' _ he' => if_neg fun heq => he' (Subtype.ext <|
        Finsupp.mapDomain_injective nonDyadicIdxEquivThomGenIdx.injective heq))
      (fun h => absurd (Finset.mem_univ e) h), if_pos rfl]

private lemma thomGeneratorRingHom_monomial_deg (f : ThomGenIdx →₀ ℕ) :
    ∃ x : UnorientedBordismGroup (thomGenMonoDeg f) PUnit.{1},
      thomGeneratorRingHom (MvPolynomial.monomial f (1 : ZMod 2)) =
        DirectSum.of (fun d => UnorientedBordismGroup d PUnit.{1}) (thomGenMonoDeg f) x := by
  have hgen : ∀ i : ThomGenIdx, ∃ x : UnorientedBordismGroup i.1 PUnit.{1},
      thomGenerator i = DirectSum.of (fun d => UnorientedBordismGroup d PUnit.{1}) i.1 x := fun i => by
    unfold thomGenerator; split_ifs with hev
    · exact ⟨UnorientedBordismGroupK.mk (rpHausdorffManifold i.1), rfl⟩
    · let r := (i.1 + 1).factorization 2
      let q := (i.1 + 1) / 2 ^ r
      let s := (q - 1) / 2
      have hdim : (2 ^ r - 1) + 2 * (2 ^ r * s) = i.1 := by
        have hpos : i.1 + 1 ≠ 0 := by omega
        have hdvd : 2 ^ r ∣ i.1 + 1 := Nat.ordProj_dvd (i.1 + 1) 2
        have hmul : 2 ^ r * q = i.1 + 1 := Nat.mul_div_cancel' hdvd
        have hq_odd : ¬ 2 ∣ q := fun ⟨t, ht⟩ => by
          have hdvd2 : 2 ^ (r + 1) ∣ i.1 + 1 := ⟨t, by rw [← hmul, ht]; ring⟩
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos).mp hdvd2; omega
        have hq_mod : q % 2 = 1 :=
          (Nat.mod_two_eq_zero_or_one q).resolve_left fun h0 => hq_odd (Nat.dvd_of_mod_eq_zero h0)
        have hq_pos : 0 < q := by
          by_contra h0
          have hz : q = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz, mul_zero] at hmul
          omega
        have hq_eq : 2 * s + 1 = q := by
          dsimp only [s]
          generalize q = m at hq_mod hq_pos ⊢
          omega
        have hmul_eq : 2 * (2 ^ r * s) + 2 ^ r = i.1 + 1 := by
          calc 2 * (2 ^ r * s) + 2 ^ r = 2 ^ r * (2 * s + 1) := by ring
            _ = 2 ^ r * q := by rw [hq_eq]
            _ = i.1 + 1 := hmul
        have h2r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        omega
      exact ⟨bordismCast hdim (UnorientedBordismGroupK.mk (doldHausdorffManifold (2 ^ r - 1) (2 ^ r * s))),
        (of_bordismCast hdim _).symm⟩
  have hmul_of : ∀ {d₁ d₂ : ℕ} (x₁ : UnorientedBordismGroup d₁ PUnit.{1}) (x₂ : UnorientedBordismGroup d₂ PUnit.{1}),
      ∃ y : UnorientedBordismGroup (d₁ + d₂) PUnit.{1},
        DirectSum.of (fun d => UnorientedBordismGroup d PUnit.{1}) d₁ x₁ *
          DirectSum.of (fun d => UnorientedBordismGroup d PUnit.{1}) d₂ x₂ =
          DirectSum.of (fun d => UnorientedBordismGroup d PUnit.{1}) (d₁ + d₂) y := fun x₁ x₂ =>
    ⟨bordismProd x₁ x₂, of_mul_of x₁ x₂⟩
  have hpow_of : ∀ (d c : ℕ) (x : UnorientedBordismGroup d PUnit.{1}),
      ∃ y : UnorientedBordismGroup (c * d) PUnit.{1},
        (DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{1}) d x) ^ c =
          DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{1}) (c * d) y := fun d c x => by
    induction c with
    | zero =>
      exact ⟨bordismCast (zero_mul d).symm (UnorientedBordismGroupK.mk pointSingularManifold),
        (of_bordismCast (zero_mul d).symm _).symm⟩
    | succ c ih =>
      rcases ih with ⟨yc, hyc⟩
      rw [pow_succ, hyc]
      rcases hmul_of yc x with ⟨y', hy'⟩
      have hdeg : c * d + d = (c + 1) * d := by ring
      exact ⟨bordismCast hdeg y', hy'.trans (of_bordismCast hdeg y').symm⟩
  rw [thomGeneratorRingHom, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
  unfold thomGenMonoDeg Finsupp.sum
  induction f.support using Finset.induction_on with
  | empty => exact ⟨UnorientedBordismGroupK.mk pointSingularManifold, rfl⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    rcases hgen a with ⟨xa, hxa⟩
    rcases hpow_of a.1 (f a) xa with ⟨yp, hyp⟩
    rcases ih with ⟨ys, hys⟩
    rw [hxa, hyp, hys]
    exact hmul_of yp ys

private lemma thomGeneratorRingHom_deg_mem (n : ℕ) (p : thomGenPolyDeg n) :
    thomGeneratorRingHom p.1 =
      DirectSum.of (fun d => UnorientedBordismGroup d PUnit.{1}) n (thomGeneratorRingHom p.1 n) := by
  have hex : ∃ x : UnorientedBordismGroup n PUnit.{1},
      thomGeneratorRingHom p.1 = DirectSum.of (fun d => UnorientedBordismGroup d PUnit.{1}) n x := by
    rw [p.1.as_sum, map_sum]
    have hterm : ∀ f ∈ p.1.support, ∃ x : UnorientedBordismGroup n PUnit.{1},
        thomGeneratorRingHom (MvPolynomial.monomial f (p.1.coeff f)) =
          DirectSum.of (fun d => UnorientedBordismGroup d PUnit.{1}) n x := fun f hf => by
      have hc1 : p.1.coeff f = 1 := by
        have h0 := MvPolynomial.mem_support_iff.mp hf
        generalize p.1.coeff f = c at h0 ⊢; revert c h0; decide
      rw [hc1]
      rcases thomGeneratorRingHom_monomial_deg f with ⟨xf, hxf⟩
      have hfn : thomGenMonoDeg f = n := p.2 f hf
      exact ⟨bordismCast hfn xf, hxf.trans (of_bordismCast hfn xf).symm⟩
    choose xf hxf using hterm
    refine ⟨∑ f ∈ p.1.support.attach, xf f.1 f.2, ?_⟩
    rw [map_sum, ← Finset.sum_attach p.1.support]
    exact Finset.sum_congr rfl fun f _ => hxf f.1 f.2
  rcases hex with ⟨x, hx⟩
  rw [hx, DirectSum.of_eq_same]

/-- **Thom's Theorem (Part 2):** The graded unoriented bordism ring `𝔑_*` is isomorphic as an
`𝔽₂`-algebra to the polynomial ring `𝔽₂[x_i : i ≠ 2^j - 1]` on the concrete manifold generators
`thomGenerator i`. -/
theorem thomGeneratorRingHom_bijective : Function.Bijective thomGeneratorRingHom := by
  refine ⟨thomGeneratorRingHom_injective, fun z => ?_⟩
  have hsurj_deg : ∀ n : ℕ, Function.Surjective (fun p : thomGenPolyDeg n => thomGeneratorRingHom p.1 n) := fun n => by
    let _ : Fintype (thomGenPolyDeg n) := Fintype.ofEquiv _ (thomGenPolyDegEquivFun n).symm
    have hinj : Function.Injective (fun p : thomGenPolyDeg n => thomGeneratorRingHom p.1 n) := fun p₁ p₂ h => by
      dsimp only at h
      apply Subtype.ext; apply thomGeneratorRingHom_injective
      rw [thomGeneratorRingHom_deg_mem n p₁, thomGeneratorRingHom_deg_mem n p₂, h]
    have hcard : Fintype.card (thomGenPolyDeg n) = Fintype.card (UnorientedBordismGroup n PUnit.{1}) := by
      rw [Fintype.card_congr (thomGenPolyDegEquivFun n),
        Fintype.card_congr (unorientedBordismGroupEquivFun n)]
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩ |>.2
  have hex : ∀ n : ℕ, ∃ p : thomGenPolyDeg n, thomGeneratorRingHom p.1 =
      DirectSum.of (fun d => UnorientedBordismGroup d PUnit.{1}) n (z n) := fun n => by
    obtain ⟨p, hp⟩ := hsurj_deg n (z n)
    exact ⟨p, (thomGeneratorRingHom_deg_mem n p).trans (congrArg _ hp)⟩
  choose pn hpn using hex
  refine ⟨∑ n ∈ z.support, (pn n).1, ?_⟩
  rw [map_sum, Finset.sum_congr rfl fun n _ => hpn n]
  exact DirectSum.sum_support_of z

/-- Explicit `𝔽₂`-algebra isomorphism `𝔽₂[x_i : i ≠ 2^j - 1] ≃ₐ[𝔽₂] 𝔑_*`. -/
def thomGeneratorRingEquiv :
    MvPolynomial ThomGenIdx (ZMod 2) ≃ₐ[ZMod 2] UnorientedBordismRing :=
  AlgEquiv.ofBijective thomGeneratorRingHom thomGeneratorRingHom_bijective

end BordismRingIsomorphism

/-! ### 4. Concrete Low-Degree Dimension Witnesses (`dim 𝔑_d = 1, 0, 1, 0, 2, 1` for `d = 0..5`) -/

section LowDimWitnesses

private def ndIdx2 : NonDyadicIdx := nonDyadicIdxEquivThomGenIdx.symm ⟨2, fun ⟨j, hj⟩ => by
  have : j ≤ 2 := by by_contra h; have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 3 ≤ j by omega); omega
  interval_cases j <;> omega⟩

private def ndIdx4 : NonDyadicIdx := nonDyadicIdxEquivThomGenIdx.symm ⟨4, fun ⟨j, hj⟩ => by
  have : j ≤ 3 := by by_contra h; have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 4 ≤ j by omega); omega
  interval_cases j <;> omega⟩

private def ndIdx5 : NonDyadicIdx := nonDyadicIdxEquivThomGenIdx.symm ⟨5, fun ⟨j, hj⟩ => by
  have : j ≤ 3 := by by_contra h; have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 4 ≤ j by omega); omega
  interval_cases j <;> omega⟩

private lemma nonDyadic_eq_of_le_five {e : NonDyadicIdx →₀ ℕ} (hd : nonDyadicMonoDeg e ≤ 5) :
    e = Finsupp.single ndIdx2 (e ndIdx2) + Finsupp.single ndIdx4 (e ndIdx4) + Finsupp.single ndIdx5 (e ndIdx5) := by
  have h12 : ndIdx2 ≠ ndIdx4 := fun h => by have := congrArg Subtype.val h; exact absurd this (by decide)
  have h15 : ndIdx2 ≠ ndIdx5 := fun h => by have := congrArg Subtype.val h; exact absurd this (by decide)
  have h45 : ndIdx4 ≠ ndIdx5 := fun h => by have := congrArg Subtype.val h; exact absurd this (by decide)
  ext k
  by_cases h2 : k = ndIdx2
  · subst h2; simp [h12.symm, h15.symm]
  · by_cases h4 : k = ndIdx4
    · subst h4; simp [h12, h45.symm]
    · by_cases h5 : k = ndIdx5
      · subst h5; simp [h15, h45]
      · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne h2,
          Finsupp.single_eq_of_ne h4, Finsupp.single_eq_of_ne h5, add_zero]
        by_contra hnz
        have hmem : k ∈ e.support := Finsupp.mem_support_iff.mpr hnz
        have hle : e k * (k.1 + 1) ≤ 5 :=
          (Finset.single_le_sum (f := fun j : NonDyadicIdx => e j * (j.1 + 1)) (fun _ _ => Nat.zero_le _) hmem).trans hd
        have hkpos : 1 ≤ e k := Nat.pos_of_ne_zero hnz
        have hk2 : 2 ≤ k.1 + 1 := by
          by_contra h; exact k.2 ((isDyadic_iff (k.1 + 1)).mpr ⟨1, le_rfl, by omega⟩)
        have hk3 : k.1 + 1 ≠ 3 := fun h3 => k.2 ((isDyadic_iff (k.1 + 1)).mpr ⟨2, by omega, by omega⟩)
        have hmul : k.1 + 1 ≤ 5 := le_trans (by nlinarith) hle
        have hcases : k.1 = 1 ∨ k.1 = 3 ∨ k.1 = 4 := by omega
        rcases hcases with h | h | h
        · exact h2 (Subtype.ext h)
        · exact h4 (Subtype.ext h)
        · exact h5 (Subtype.ext h)

private lemma nonDyadic_deg_le_five_formula {e : NonDyadicIdx →₀ ℕ} (hd : nonDyadicMonoDeg e ≤ 5) :
    nonDyadicMonoDeg e = 2 * e ndIdx2 + 4 * e ndIdx4 + 5 * e ndIdx5 := by
  conv_lhs => rw [nonDyadic_eq_of_le_five hd]
  rw [nonDyadicMonoDeg_add, nonDyadicMonoDeg_add, nonDyadicMonoDeg_single, nonDyadicMonoDeg_single,
    nonDyadicMonoDeg_single]
  change e ndIdx2 * (1 + 1) + e ndIdx4 * (3 + 1) + e ndIdx5 * (4 + 1) = _
  ring

private def nonDyadicMonoLe5Equiv (d : ℕ) (hd : d ≤ 5) :
    NonDyadicMonoOfDeg d ≃ { t : Fin 3 × Fin 2 × Fin 2 // 2 * t.1.1 + 4 * t.2.1.1 + 5 * t.2.2.1 = d } where
  toFun e :=
    have h := nonDyadic_deg_le_five_formula (show nonDyadicMonoDeg e.1 ≤ 5 by omega)
    ⟨(⟨e.1 ndIdx2, by omega⟩, ⟨e.1 ndIdx4, by omega⟩, ⟨e.1 ndIdx5, by omega⟩), by dsimp only; omega⟩
  invFun t :=
    ⟨Finsupp.single ndIdx2 t.1.1.1 + Finsupp.single ndIdx4 t.1.2.1.1 + Finsupp.single ndIdx5 t.1.2.2.1, by
      rw [nonDyadicMonoDeg_add, nonDyadicMonoDeg_add, nonDyadicMonoDeg_single,
        nonDyadicMonoDeg_single, nonDyadicMonoDeg_single]
      change t.1.1.1 * (1 + 1) + t.1.2.1.1 * (3 + 1) + t.1.2.2.1 * (4 + 1) = d
      have := t.2; omega⟩
  left_inv e := Subtype.ext (nonDyadic_eq_of_le_five (show nonDyadicMonoDeg e.1 ≤ 5 by omega)).symm
  right_inv t := by
    have h12 : ndIdx2 ≠ ndIdx4 := fun h => absurd (congrArg Subtype.val h) (by decide)
    have h15 : ndIdx2 ≠ ndIdx5 := fun h => absurd (congrArg Subtype.val h) (by decide)
    have h45 : ndIdx4 ≠ ndIdx5 := fun h => absurd (congrArg Subtype.val h) (by decide)
    apply Subtype.ext; ext <;> simp [h12, h15, h45, h12.symm, h15.symm, h45.symm]

/-- **Concrete Low-Degree Dimensions of `𝔑_*`:**
`dim 𝔑_0 = 1`, `dim 𝔑_1 = 0`, `dim 𝔑_2 = 1`, `dim 𝔑_3 = 0`, `dim 𝔑_4 = 2`, `dim 𝔑_5 = 1`. -/
theorem thomUnorientedRing_lowDim_finrank :
    Module.finrank (ZMod 2) (UnorientedBordismGroup 0 PUnit.{1}) = 1 ∧
    Module.finrank (ZMod 2) (UnorientedBordismGroup 1 PUnit.{1}) = 0 ∧
    Module.finrank (ZMod 2) (UnorientedBordismGroup 2 PUnit.{1}) = 1 ∧
    Module.finrank (ZMod 2) (UnorientedBordismGroup 3 PUnit.{1}) = 0 ∧
    Module.finrank (ZMod 2) (UnorientedBordismGroup 4 PUnit.{1}) = 2 ∧
    Module.finrank (ZMod 2) (UnorientedBordismGroup 5 PUnit.{1}) = 1 := by
  simp only [finrank_unorientedBordismGroup]
  exact ⟨(Fintype.card_congr (nonDyadicMonoLe5Equiv 0 (by omega))).trans (by decide),
         (Fintype.card_congr (nonDyadicMonoLe5Equiv 1 (by omega))).trans (by decide),
         (Fintype.card_congr (nonDyadicMonoLe5Equiv 2 (by omega))).trans (by decide),
         (Fintype.card_congr (nonDyadicMonoLe5Equiv 3 (by omega))).trans (by decide),
         (Fintype.card_congr (nonDyadicMonoLe5Equiv 4 (by omega))).trans (by decide),
         (Fintype.card_congr (nonDyadicMonoLe5Equiv 5 (by omega))).trans (by decide)⟩

end LowDimWitnesses

end SymmetryPhysics.Topology.GeometricBordism
