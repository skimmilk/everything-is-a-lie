/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.DetTautLineBundle

/-!
# Full Mod-2 Cohomology of Oriented Real Grassmannians below `N - k - 1`

Applies `Mod2GysinSequence` to the orientation determinant line bundle `DetTautFiber k N`
(`DetTautLineBundle`) together with `GrassmannianFullCohomology` and `GrassmannianWuStiefel`:

1. **Connectedness & Euler class (`orientedGrassmannian_cohomology_zero_bijective`,
   `detTautFiber_w1_eq`):** `H^0(Gr̃_k(ℝ^N); 𝔽₂) ≃ 𝔽₂` (`k < N`) and
   `w₁(DetTautFiber k N) = w₁(γ_k)` (`1 ≤ k`, `1 < N - k`).
2. **Full cohomology below `N - k - 1` (`orientedGrassmannian_swPoly_bijective`):**
   `orientedSWPolyMapDeg k N t : orientedSWPolyDeg k t →ₗ[ZMod 2] H^t(Gr̃_k(ℝ^N); 𝔽₂)`
   is bijective for every `t < N - k - 1`.
3. **Vanishing of `w₁` and oriented Wu formulas (`orientedGrassmannian_w1_eq_zero`,
   `orientedGrassmannian_wu_sq1_w2_sq2_w3`):** `w₁ = 0`, `Sq¹ w₂ = w₃`, and
   `Sq² w₃ = w₅ + w₂ w₃` in `H^*(Gr̃_k(ℝ^N); 𝔽₂)`.
-/

noncomputable section

open CategoryTheory Matrix Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.OrientedGrassmannianCohomology

open SymmetryPhysics.Topology.GeometricBordism.FlagCohomology
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianFull
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianWuStiefel
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Connectedness and Identification `w₁(DetTautFiber k N) = w₁(γ_k)` -/

private lemma cohomologyMap_zero_injective_of_surjective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hf : Function.Surjective f) :
    Function.Injective (Mod2CapProduct.cohomologyMap (topSSetMap f) 0) := by
  rw [injective_iff_map_eq_zero]; intro y hy
  refine Quotient.inductionOn' y (fun α h => ?_) hy
  have h0 : cochainMap (topSSetMap f) 0 α.1 = 0 := by
    have := (Submodule.Quotient.mk_eq_zero _).mp h; simp only [coboundaries, Submodule.mem_bot] at this
    exact congrArg Subtype.val this
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  simp only [coboundaries, Submodule.mem_bot]; apply Subtype.ext; funext σ
  obtain ⟨x, hx⟩ := hf (((TopCat.of Y).toSSetObjEquiv (op ⦋0⦌) σ) default)
  let τ : (topSSet X) _⦋0⦌ := ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => x, continuous_const⟩
  have hmap : (topSSetMap f).app (op ⦋0⦌) τ = σ := by
    apply ((TopCat.of Y).toSSetObjEquiv (op ⦋0⦌)).injective
    ext t; have ht : t = default := Subsingleton.elim _ _; subst ht; exact hx
  have hval := congrFun h0 τ; change α.1 ((topSSetMap f).app (op ⦋0⦌) τ) = 0 at hval; rwa [hmap] at hval

/-- `H^0(Gr̃_k(ℝ^N); 𝔽₂) ≃ 𝔽₂` for all `k < N` (`OrientedGrassmannian k N` is connected). -/
theorem orientedGrassmannian_cohomology_zero_bijective (k N : ℕ) (hk : k < N) :
    Function.Bijective (fun c : ZMod 2 => c • cohomologyOne (topSSet (OrientedGrassmannian k N))) := by
  let qMap : C(Stiefel k N, OrientedGrassmannian k N) := ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hinj := cohomologyMap_zero_injective_of_surjective qMap Quotient.mk_surjective
  have hst := stiefel_cohomology_zero_bijective k N hk
  have hcomm : ∀ c : ZMod 2, Mod2CapProduct.cohomologyMap (topSSetMap qMap) 0 (c • cohomologyOne (topSSet (OrientedGrassmannian k N))) =
      c • cohomologyOne (topSSet (Stiefel k N)) := fun c => by rw [map_smul]; rfl
  refine ⟨fun c₁ c₂ h => hst.1 (by dsimp only at h ⊢; rw [← hcomm c₁, ← hcomm c₂, h]), fun y => ?_⟩
  obtain ⟨c, hc⟩ := hst.2 (Mod2CapProduct.cohomologyMap (topSSetMap qMap) 0 y)
  exact ⟨c, hinj (by dsimp only at hc ⊢; rw [hcomm c, hc])⟩

lemma detTautFiber_w1_eq {k N : ℕ} (hk : 1 ≤ k) (hN : 1 < N - k) :
    bundleSWClass 1 (DetTautFiber k N) 1 = bundleSWClass k (TautFiber k N) 1 := by
  let e := orientedGrHomeoDetSphere (N := N) hk
  have hnorm := continuous_detTautFiber_norm k N
  have hsurj0 : Function.Surjective (gysinPullback 1 (DetTautFiber k N) 0) := fun y => by
    obtain ⟨c, hc⟩ := (orientedGrassmannian_cohomology_zero_bijective k N (by omega)).2 (topCohomologyHomeoEquiv e 0 y)
    refine ⟨c • cohomologyOne (topSSet (Grassmannian k N)), (topCohomologyHomeoEquiv e 0).injective ?_⟩
    rw [← hc]
    have hcomp := topCohomologyMap_comp_eq_t (f := ⟨e, e.continuous⟩) (g := sphereBundleProj 1 (DetTautFiber k N))
      (h := orientedGrProj k N) (sphereBundleProj_orientedGrHomeo hk) 0 (c • cohomologyOne (topSSet (Grassmannian k N)))
    change Mod2CapProduct.cohomologyMap (topSSetMap ⟨e, e.continuous⟩) 0
      (Mod2CapProduct.cohomologyMap (topSSetMap (sphereBundleProj 1 (DetTautFiber k N))) 0 _) = _
    rw [hcomp, map_smul]; rfl
  have hpush0 : ∀ y, gysinPush 0 (DetTautFiber k N) hnorm 0 y = 0 := fun y => by
    obtain ⟨x, rfl⟩ := hsurj0 y
    exact LinearMap.mem_ker.mp ((gysin_exact_at_sphere 0 (DetTautFiber k N) hnorm 0).symm ▸ ⟨x, rfl⟩)
  have hker0 : LinearMap.ker (gysinCup 1 (DetTautFiber k N) 0) = ⊥ := by
    rw [← gysin_exact_at_cup 0 (DetTautFiber k N) hnorm 0]; ext x; simp [LinearMap.mem_range, hpush0, eq_comm]
  have hne0 : cohomologyOne (topSSet (Grassmannian k N)) ≠ 0 := fun h0 => by
    have h1 : Mod2CapProduct.cohomologyMap (topSSetMap (orientedGrProj k N)) 0 (cohomologyOne (topSSet (Grassmannian k N))) = 0 := by
      rw [h0, map_zero]
    have h1' : (1 : ZMod 2) • cohomologyOne (topSSet (OrientedGrassmannian k N)) = (0 : ZMod 2) • cohomologyOne _ := by
      rw [one_smul, zero_smul]; exact h1
    exact one_ne_zero ((orientedGrassmannian_cohomology_zero_bijective k N (by omega)).1 h1')
  have hw_ne0 : bundleSWClass 1 (DetTautFiber k N) 1 ≠ 0 := fun hw0 => by
    have hmem : cohomologyOne (topSSet (Grassmannian k N)) ∈ LinearMap.ker (gysinCup 1 (DetTautFiber k N) 0) := by
      rw [LinearMap.mem_ker]; change cup (topSSet _) (cohomologyOne _) (bundleSWClass 1 (DetTautFiber k N) 1) = 0
      rw [hw0, map_zero]
    rw [hker0, Submodule.mem_bot] at hmem; exact hne0 hmem
  obtain ⟨P, hP⟩ := (grassmannian_swPoly_bijective k N 1 hN).2 (bundleSWClass 1 (DetTautFiber k N) 1)
  have hP_eq : P.1 = MvPolynomial.C (MvPolynomial.coeff (Finsupp.single ⟨0, hk⟩ 1) P.1) * MvPolynomial.X ⟨0, hk⟩ := by
    have hdeg1 : ∀ d ∈ P.1.support, d = Finsupp.single ⟨0, hk⟩ 1 := fun d hmem => by
      have hsum := P.2 d hmem
      have hrest : ∀ j : Fin k, j ≠ ⟨0, hk⟩ → d j = 0 := fun j hj => by
        have hj1 : 2 ≤ j.1 + 1 := by have : j.1 ≠ 0 := fun h0 => hj (Fin.ext h0); omega
        have h2 := Finset.single_le_sum (f := fun a : Fin k => (a.1 + 1) * d a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        by_contra hdj; have : 1 ≤ d j := Nat.pos_of_ne_zero hdj; nlinarith
      ext j; by_cases hj : j = ⟨0, hk⟩
      · subst hj; rw [Finsupp.single_eq_same]
        rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k) (fun a _ ha => by rw [hrest a ha, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)] at hsum
        simpa using hsum
      · rw [Finsupp.single_apply, if_neg (Ne.symm hj)]; exact hrest j hj
    ext d; rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases hd : d = Finsupp.single ⟨0, hk⟩ 1
    · subst hd; simp
    · rw [MvPolynomial.notMem_support_iff.mp (fun hm => hd (hdeg1 d hm)), if_neg (Ne.symm hd), mul_zero]
  have hc : MvPolynomial.coeff (Finsupp.single ⟨0, hk⟩ 1) P.1 = 1 := by
    have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases hz2 (MvPolynomial.coeff (Finsupp.single ⟨0, hk⟩ 1) P.1) with h0 | h1
    · exfalso; apply hw_ne0; rw [← hP, show P = 0 from Subtype.ext (by rw [hP_eq, h0, map_zero, zero_mul]; rfl), map_zero]
    · exact h1
  exact topToRing_injective _ 1 (by rw [← hP, topToRing_swPolyMapDeg, hP_eq, hc, map_one, one_mul, swRingMap, MvPolynomial.aeval_X])

/-! ### 2. Full Cohomology of `OrientedGrassmannian k N` below `N - k - 1` -/

/-- Weighted-degree-`t` polynomials in `𝔽₂[w₂, …, w_k]` (`X j` has weight `j + 2`). -/
def orientedSWPolyDeg (k t : ℕ) : Submodule (ZMod 2) (MvPolynomial (Fin (k - 1)) (ZMod 2)) where
  carrier := Set.ofPred fun P => ∀ d ∈ P.support, ∑ j : Fin (k - 1), (j.1 + 2) * d j = t
  add_mem' {P Q} hP hQ d hd := (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim (hP d) (hQ d)
  zero_mem' d hd := by simp at hd
  smul_mem' c {P} hP d hd := hP d (MvPolynomial.support_smul hd)

/-- Ring homomorphism `𝔽₂[w₂, …, w_k] →ₐ[ZMod 2] H^*(Gr̃_k(ℝ^N); 𝔽₂)` sending `X j ↦ w_{j+2}`. -/
def orientedSWRingMap (k N : ℕ) :
    MvPolynomial (Fin (k - 1)) (ZMod 2) →ₐ[ZMod 2] Mod2CohomologyRing (TopCat.of (OrientedGrassmannian k N)) :=
  MvPolynomial.aeval fun j : Fin (k - 1) =>
    pullbackAlgHom (TopCat.ofHom (orientedGrProj k N))
      (topToRing (Grassmannian k N) (j.1 + 2) (bundleSWClass k (TautFiber k N) (j.1 + 2)))

/-- Degree-`t` evaluation `orientedSWPolyDeg k t →ₗ[ZMod 2] H^t(Gr̃_k(ℝ^N); 𝔽₂)`. -/
def orientedSWPolyMapDeg (k N t : ℕ) :
    orientedSWPolyDeg k t →ₗ[ZMod 2] topCohomology (OrientedGrassmannian k N) t where
  toFun P := (topCohomologyEquivSingular (OrientedGrassmannian k N) t).symm (orientedSWRingMap k N P.1 t)
  map_add' P Q := by simp [map_add, DirectSum.add_apply]
  map_smul' c P := by simp [map_smul, DirectSum.smul_apply]

private def shiftVarEmb {k : ℕ} (hk : 1 ≤ k) : Fin (k - 1) ↪ Fin k :=
  ⟨fun j => ⟨j.1 + 1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

private lemma shiftVarEmb_val {k : ℕ} (hk : 1 ≤ k) (j : Fin (k - 1)) : (shiftVarEmb hk j).1 = j.1 + 1 := rfl

private lemma univ_erase_zero_eq_map {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ : Finset (Fin k)).erase ⟨0, hk⟩ = Finset.univ.map (shiftVarEmb hk) := by
  ext a; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, shiftVarEmb]
  exact ⟨fun ha => ⟨⟨a.1 - 1, by omega⟩, trivial, Fin.ext (by change (a.1 - 1) + 1 = a.1; have : a.1 ≠ 0 := fun h => ha (Fin.ext h); omega)⟩,
    fun ⟨j, _, hj⟩ h0 => Nat.succ_ne_zero j.1 (congrArg Fin.val (hj.trans h0))⟩

private def liftOrientedPoly {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    orientedSWPolyDeg k t →ₗ[ZMod 2] swPolyDeg k t where
  toFun P := ⟨MvPolynomial.rename (shiftVarEmb hk) P.1, fun d hd => by
    rw [MvPolynomial.support_rename_of_injective (shiftVarEmb hk).injective] at hd
    rcases Finset.mem_image.mp hd with ⟨e, he, rfl⟩
    have h0 : (Finsupp.mapDomain (shiftVarEmb hk) e) (⟨0, hk⟩ : Fin k) = 0 :=
      Finsupp.mapDomain_of_notMem_range e (⟨0, hk⟩ : Fin k) (by rintro ⟨j, hj⟩; exact Nat.succ_ne_zero j.1 (congrArg Fin.val hj))
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hk⟩ : Fin k)), h0, mul_zero, zero_add,
      univ_erase_zero_eq_map hk, Finset.sum_map]
    exact (Finset.sum_congr rfl fun j _ => by rw [shiftVarEmb_val, Finsupp.mapDomain_apply (shiftVarEmb hk).injective]).trans (P.2 e he)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private lemma orientedSWPolyMapDeg_eq_comp {k N : ℕ} (hk : 1 ≤ k) (t : ℕ) (P : orientedSWPolyDeg k t) :
    orientedSWPolyMapDeg k N t P =
      Mod2CapProduct.cohomologyMap (topSSetMap (orientedGrProj k N)) t (swPolyMapDeg k N t (liftOrientedPoly hk t P)) := by
  have hring : ∀ R : MvPolynomial (Fin (k - 1)) (ZMod 2), orientedSWRingMap k N R =
      pullbackAlgHom (TopCat.ofHom (orientedGrProj k N)) (swRingMap k N (MvPolynomial.rename (shiftVarEmb hk) R)) := fun R => by
    induction R using MvPolynomial.induction_on with
    | C r => simp [orientedSWRingMap, swRingMap]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a j ha =>
      rw [map_mul, map_mul, map_mul, map_mul, ha, MvPolynomial.rename_X]; congr 1
      simp only [orientedSWRingMap, swRingMap, MvPolynomial.aeval_X, shiftVarEmb_val]; rfl
  have hP : orientedSWRingMap k N P.1 =
      pullbackAlgHom (TopCat.ofHom (orientedGrProj k N)) (swRingMap k N (liftOrientedPoly hk t P).1) := hring P.1
  apply topToRing_injective _ t
  have h1 : topToRing (OrientedGrassmannian k N) t (orientedSWPolyMapDeg k N t P) = orientedSWRingMap k N P.1 := by
    rw [hP, ← topToRing_swPolyMapDeg k N t (liftOrientedPoly hk t P), topToRing_pullback]
    apply congrArg (topToRing _ t)
    change (topCohomologyEquivSingular _ t).symm ((orientedSWRingMap k N P.1) t) = _
    rw [hP, ← topToRing_swPolyMapDeg k N t (liftOrientedPoly hk t P), topToRing_pullback, topToRing_apply,
      DirectSum.of_eq_same, LinearEquiv.symm_apply_apply]
  rw [h1, hP, ← topToRing_swPolyMapDeg k N t (liftOrientedPoly hk t P), topToRing_pullback]

private lemma swPoly_split_X0 {k t : ℕ} (hk : 1 ≤ k) (P : swPolyDeg k t) :
    ∃ (P₀ : orientedSWPolyDeg k t) (Q : MvPolynomial (Fin k) (ZMod 2)),
      P.1 = (liftOrientedPoly hk t P₀).1 + MvPolynomial.X ⟨0, hk⟩ * Q ∧
      (∀ d ∈ Q.support, ∑ j : Fin k, (j.1 + 1) * d j + 1 = t) := by
  let z0 : Fin k := ⟨0, hk⟩
  let S0 := P.1.support.filter (fun d => d z0 = 0)
  let S1 := P.1.support.filter (fun d => d z0 ≠ 0)
  let P₀_raw : MvPolynomial (Fin (k - 1)) (ZMod 2) :=
    ∑ d ∈ S0, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j : Fin (k - 1) => d (shiftVarEmb hk j)) (MvPolynomial.coeff d P.1)
  let Q_raw : MvPolynomial (Fin k) (ZMod 2) :=
    ∑ d ∈ S1, MvPolynomial.monomial (d - Finsupp.single z0 1) (MvPolynomial.coeff d P.1)
  have hP₀_mem : P₀_raw ∈ orientedSWPolyDeg k t := fun e he => by
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum he) with ⟨d, hd, hed⟩
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hed)]
    have hd' := Finset.mem_filter.mp hd; have hsum := P.2 d hd'.1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0), hd'.2, mul_zero, zero_add,
      univ_erase_zero_eq_map hk, Finset.sum_map] at hsum
    exact hsum
  have hQ_deg : ∀ e ∈ Q_raw.support, ∑ j : Fin k, (j.1 + 1) * e j + 1 = t := fun e he => by
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum he) with ⟨d, hd, hed⟩
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hed)]
    have hd' := Finset.mem_filter.mp hd; have hsum := P.2 d hd'.1; have h0 : 1 ≤ d z0 := Nat.pos_of_ne_zero hd'.2
    let ds : Fin k →₀ ℕ := d - Finsupp.single z0 1
    have hdiff : ∑ j : Fin k, (j.1 + 1) * ds j + 1 = ∑ j : Fin k, (j.1 + 1) * d j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j : Fin k => (j.1 + 1) * ds j) (Finset.mem_univ z0),
        ← Finset.add_sum_erase Finset.univ (fun j : Fin k => (j.1 + 1) * d j) (Finset.mem_univ z0)]
      have htail : ∑ j ∈ Finset.univ.erase z0, (j.1 + 1) * ds j = ∑ j ∈ Finset.univ.erase z0, (j.1 + 1) * d j :=
        Finset.sum_congr rfl fun j hj => by
          simp only [ds, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, if_neg (Ne.symm (Finset.mem_erase.mp hj).1), Nat.sub_zero]
      have hz : ds z0 = d z0 - 1 := by simp [ds]
      rw [htail, hz]; change (0 + 1) * (d z0 - 1) + _ + 1 = (0 + 1) * d z0 + _; omega
    exact hdiff.trans hsum
  refine ⟨⟨P₀_raw, hP₀_mem⟩, Q_raw, ?_, hQ_deg⟩
  have hsplitP : P.1 = (∑ d ∈ S0, MvPolynomial.monomial d (MvPolynomial.coeff d P.1)) +
      ∑ d ∈ S1, MvPolynomial.monomial d (MvPolynomial.coeff d P.1) := by
    conv_lhs => rw [P.1.as_sum]
    exact (Finset.sum_filter_add_sum_filter_not P.1.support (fun d => d z0 = 0) _).symm
  rw [hsplitP]; congr 1
  · change _ = MvPolynomial.rename (shiftVarEmb hk) P₀_raw
    rw [map_sum]; refine Finset.sum_congr rfl fun d hd => ?_
    rw [MvPolynomial.rename_monomial]
    refine congrArg (fun e => MvPolynomial.monomial e (MvPolynomial.coeff d P.1)) (Finsupp.ext fun a => ?_)
    have hd0 := (Finset.mem_filter.mp hd).2
    by_cases ha : a = z0
    · subst ha; rw [hd0]
      exact (Finsupp.mapDomain_of_notMem_range _ z0 (by rintro ⟨j, hj⟩; exact Nat.succ_ne_zero j.1 (congrArg Fin.val hj))).symm
    · have ha' : a = shiftVarEmb hk ⟨a.1 - 1, by omega⟩ := Fin.ext (by change a.1 = (a.1 - 1) + 1; have : a.1 ≠ 0 := fun h => ha (Fin.ext h); omega)
      conv_rhs => rw [ha']
      rw [Finsupp.mapDomain_apply (shiftVarEmb hk).injective]; simp [ha'.symm]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd => ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    refine congrArg (fun e => MvPolynomial.monomial e (MvPolynomial.coeff d P.1)) (Finsupp.ext fun a => ?_)
    have hd1 : 1 ≤ d z0 := Nat.pos_of_ne_zero (Finset.mem_filter.mp hd).2
    by_cases ha : a = z0
    · subst ha; dsimp only [z0] at hd1 ⊢; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same]; omega
    · have ha' : (⟨0, hk⟩ : Fin k) ≠ a := fun h => ha h.symm
      dsimp only [z0]; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply, if_neg ha']; omega

private lemma swPoly_mulX0_mem {k m : ℕ} (hk : 1 ≤ k) (Q : swPolyDeg k m) :
    MvPolynomial.X (⟨0, hk⟩ : Fin k) * Q.1 ∈ swPolyDeg k (m + 1) := fun d hd => by
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hd₁; subst hd₁
  simp only [Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, Q.2 d₂ hd₂]
  rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k) (fun a _ ha => by rw [Finsupp.single_apply, if_neg (Ne.symm ha), mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), Finsupp.single_eq_same]; simp [Nat.add_comm]

private def swPolyMulX0 {k m : ℕ} (hk : 1 ≤ k) (Q : swPolyDeg k m) : swPolyDeg k (m + 1) :=
  ⟨MvPolynomial.X (⟨0, hk⟩ : Fin k) * Q.1, swPoly_mulX0_mem hk Q⟩

private lemma gysinCup_det_eq_mulX0 {k N m : ℕ} (hk : 1 ≤ k) (hN : 1 < N - k) (Q : swPolyDeg k m) :
    gysinCup 1 (DetTautFiber k N) m (swPolyMapDeg k N m Q) =
      swPolyMapDeg k N (m + 1) (swPolyMulX0 hk Q) := by
  apply topToRing_injective _ (m + 1)
  have hm := (topToRing_mul (Grassmannian k N) (p := m) (q := 1) (swPolyMapDeg k N m Q) (bundleSWClass k (TautFiber k N) 1)).symm
  have h1 := topToRing_swPolyMapDeg k N m Q
  have h2 := topToRing_swPolyMapDeg k N (m + 1) (swPolyMulX0 hk Q)
  change topToRing _ (m + 1) (cup (topSSet _) (swPolyMapDeg k N m Q) (bundleSWClass 1 (DetTautFiber k N) 1)) = _
  rw [detTautFiber_w1_eq hk hN, hm, h1, h2]
  change swRingMap k N Q.1 * topToRing (Grassmannian k N) 1 (bundleSWClass k (TautFiber k N) 1) =
    swRingMap k N (MvPolynomial.X (⟨0, hk⟩ : Fin k) * Q.1)
  rw [map_mul]
  have hx : swRingMap k N (MvPolynomial.X (⟨0, hk⟩ : Fin k)) = topToRing (Grassmannian k N) 1 (bundleSWClass k (TautFiber k N) 1) := by
    simp [swRingMap]
  rw [hx, mul_comm]

private lemma orientedGr_pullback_surj {k N t : ℕ} (hk : 1 ≤ k) (ht : t < N - k - 1) :
    Function.Surjective (Mod2CapProduct.cohomologyMap (topSSetMap (orientedGrProj k N)) t) := fun y => by
  have hN : 1 < N - k := by omega
  let e := orientedGrHomeoDetSphere (N := N) hk
  have hnorm := continuous_detTautFiber_norm k N
  have hcup_inj : Function.Injective (gysinCup 1 (DetTautFiber k N) t) := fun x₁ x₂ hxy => by
    obtain ⟨P, rfl⟩ := (grassmannian_swPoly_bijective k N t (by omega)).2 x₁
    obtain ⟨Q, rfl⟩ := (grassmannian_swPoly_bijective k N t (by omega)).2 x₂
    rw [gysinCup_det_eq_mulX0 hk hN P, gysinCup_det_eq_mulX0 hk hN Q] at hxy
    have hPQ := congrArg Subtype.val ((grassmannian_swPoly_bijective k N (t + 1) (by omega)).1 hxy)
    exact congrArg (swPolyMapDeg k N t) (Subtype.ext (mul_left_cancel₀ (MvPolynomial.X_ne_zero _) hPQ))
  have hpush0 : ∀ z, gysinPush 0 (DetTautFiber k N) hnorm t z = 0 := fun z => by
    have hmem : gysinPush 0 (DetTautFiber k N) hnorm t z ∈ LinearMap.ker (gysinCup 1 (DetTautFiber k N) t) := by
      rw [← gysin_exact_at_cup 0 (DetTautFiber k N) hnorm t]; exact ⟨z, rfl⟩
    exact hcup_inj ((LinearMap.mem_ker.mp hmem).trans (map_zero _).symm)
  have hmem : (topCohomologyHomeoEquiv e t).symm y ∈ LinearMap.range (gysinPullback (0 + 1) (DetTautFiber k N) (t + 0)) := by
    rw [gysin_exact_at_sphere 0 (DetTautFiber k N) hnorm t, LinearMap.mem_ker]; exact hpush0 _
  rcases hmem with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  rw [(topCohomologyMap_comp_eq_t (f := ⟨e, e.continuous⟩) (g := sphereBundleProj 1 (DetTautFiber k N))
    (h := orientedGrProj k N) (sphereBundleProj_orientedGrHomeo hk) t x).symm]
  exact (congrArg (topCohomologyHomeoEquiv e t) hx).trans (LinearEquiv.apply_symm_apply _ y)

private lemma swPoly_cancel_X0_rename {k : ℕ} (hk : 1 ≤ k) (Q : MvPolynomial (Fin k) (ZMod 2))
    (P : MvPolynomial (Fin (k - 1)) (ZMod 2))
    (h : MvPolynomial.X (⟨0, hk⟩ : Fin k) * Q = MvPolynomial.rename (shiftVarEmb hk) P) :
    P = 0 := by
  ext e'
  have hval := congrArg (MvPolynomial.coeff (Finsupp.mapDomain (shiftVarEmb hk) e')) h
  rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_rename_mapDomain _ (shiftVarEmb hk).injective,
    if_neg (fun hle => Finsupp.mem_support_iff.mp hle (Finsupp.mapDomain_of_notMem_range e' (⟨0, hk⟩ : Fin k)
      (by rintro ⟨j, hj⟩; exact Nat.succ_ne_zero j.1 (congrArg Fin.val hj))))] at hval
  rw [MvPolynomial.coeff_zero]; exact hval.symm

/-- **Full Mod-2 Cohomology of Oriented Real Grassmannians below `N - k - 1`:**
for `1 ≤ k` and `t < N - k - 1`, `orientedSWPolyMapDeg k N t : (𝔽₂[w₂, …, w_k])_t →ₗ H^t(Gr̃_k(ℝ^N); 𝔽₂)`
is bijective. -/
theorem orientedGrassmannian_swPoly_bijective {k N t : ℕ} (hk : 1 ≤ k) (ht : t < N - k - 1) :
    Function.Bijective (orientedSWPolyMapDeg k N t) := by
  have hN : 1 < N - k := by omega
  let e := orientedGrHomeoDetSphere (N := N) hk
  have hnorm := continuous_detTautFiber_norm k N
  have hpull_eq : ∀ m x, Mod2CapProduct.cohomologyMap (topSSetMap (orientedGrProj k N)) m x =
      topCohomologyHomeoEquiv e m (gysinPullback 1 (DetTautFiber k N) m x) := fun m x =>
    (topCohomologyMap_comp_eq_t (f := ⟨e, e.continuous⟩) (g := sphereBundleProj 1 (DetTautFiber k N))
      (h := orientedGrProj k N) (sphereBundleProj_orientedGrHomeo hk) m x).symm
  refine ⟨fun P₁ P₂ hP => ?_, fun y => ?_⟩
  · have hdiff : orientedSWPolyMapDeg k N t (P₁ - P₂) = 0 := by rw [map_sub, hP, sub_self]
    rw [orientedSWPolyMapDeg_eq_comp hk t] at hdiff
    cases t with
    | zero =>
      have h1 : gysinPullback 1 (DetTautFiber k N) 0 (swPolyMapDeg k N 0 (liftOrientedPoly hk 0 (P₁ - P₂))) = 0 :=
        (topCohomologyHomeoEquiv e 0).injective (by rw [← hpull_eq 0, hdiff, map_zero])
      have h0 := gysinPullback_injective_of_lt 1 (DetTautFiber k N) hnorm (by omega : 0 < 1) (h1.trans (map_zero _).symm)
      have hP0 := congrArg Subtype.val ((grassmannian_swPoly_bijective k N 0 (by omega)).1 (h0.trans (map_zero _).symm))
      exact sub_eq_zero.mp (Subtype.ext (MvPolynomial.rename_injective _ (shiftVarEmb hk).injective hP0))
    | succ t' =>
      have hmem : swPolyMapDeg k N (t' + 1) (liftOrientedPoly hk (t' + 1) (P₁ - P₂)) ∈
          LinearMap.range (gysinCup (0 + 1) (DetTautFiber k N) t') := by
        rw [gysin_exact_at_base 0 (DetTautFiber k N) hnorm t', LinearMap.mem_ker]
        exact (topCohomologyHomeoEquiv e (t' + 1)).injective (by rw [← hpull_eq (t' + 1), hdiff, map_zero])
      rcases hmem with ⟨z, hz⟩
      obtain ⟨Q, rfl⟩ := (grassmannian_swPoly_bijective k N t' (by omega)).2 z
      have hz1 : gysinCup 1 (DetTautFiber k N) t' (swPolyMapDeg k N t' Q) =
          swPolyMapDeg k N (t' + 1) (liftOrientedPoly hk (t' + 1) (P₁ - P₂)) := hz
      rw [gysinCup_det_eq_mulX0 hk hN Q] at hz1
      have hEq : MvPolynomial.X (⟨0, hk⟩ : Fin k) * Q.1 = MvPolynomial.rename (shiftVarEmb hk) (P₁ - P₂).1 :=
        congrArg Subtype.val ((grassmannian_swPoly_bijective k N (t' + 1) (by omega)).1 hz1)
      exact sub_eq_zero.mp (Subtype.ext (swPoly_cancel_X0_rename hk Q.1 (P₁ - P₂).1 hEq))
  · obtain ⟨x, rfl⟩ := orientedGr_pullback_surj hk ht y
    obtain ⟨P, rfl⟩ := (grassmannian_swPoly_bijective k N t (by omega)).2 x
    obtain ⟨P₀, Q, hPQ, hQdeg⟩ := swPoly_split_X0 hk P
    refine ⟨P₀, ?_⟩
    rw [orientedSWPolyMapDeg_eq_comp hk t]
    cases t with
    | zero =>
      have hQ0 : Q = 0 := by ext d; by_contra h; have := hQdeg d (MvPolynomial.mem_support_iff.mpr h); omega
      rw [hQ0, mul_zero, add_zero] at hPQ; rw [show P = liftOrientedPoly hk 0 P₀ from Subtype.ext hPQ]
    | succ t' =>
      have hQmem : Q ∈ swPolyDeg k t' := fun d hd => by have := hQdeg d hd; omega
      have hPeq : P = liftOrientedPoly hk (t' + 1) P₀ + swPolyMulX0 hk ⟨Q, hQmem⟩ := Subtype.ext hPQ
      rw [hPeq, map_add, map_add, ← gysinCup_det_eq_mulX0 hk hN ⟨Q, hQmem⟩]
      have hmem : gysinCup 1 (DetTautFiber k N) t' (swPolyMapDeg k N t' ⟨Q, hQmem⟩) ∈
          LinearMap.ker (gysinPullback (0 + 1) (DetTautFiber k N) (t' + (0 + 1))) := by
        rw [← gysin_exact_at_base 0 (DetTautFiber k N) hnorm t']; exact ⟨_, rfl⟩
      have hker0 : gysinPullback 1 (DetTautFiber k N) (t' + 1) (gysinCup 1 (DetTautFiber k N) t' (swPolyMapDeg k N t' ⟨Q, hQmem⟩)) = 0 :=
        LinearMap.mem_ker.mp hmem
      have hvan : Mod2CapProduct.cohomologyMap (topSSetMap (orientedGrProj k N)) (t' + 1)
          (gysinCup 1 (DetTautFiber k N) t' (swPolyMapDeg k N t' ⟨Q, hQmem⟩)) = 0 := by
        rw [hpull_eq (t' + 1), hker0, map_zero]
      rw [hvan, add_zero]

/-! ### 3. Vanishing of `w₁` and Oriented Wu Formulas -/

/-- On `OrientedGrassmannian k N`, `w₁(γ_k) = 0` (`1 ≤ k`, `1 < N - k`). -/
theorem orientedGrassmannian_w1_eq_zero {k N : ℕ} (hk : 1 ≤ k) (hN : 1 < N - k) :
    Mod2CapProduct.cohomologyMap (topSSetMap (orientedGrProj k N)) 1 (bundleSWClass k (TautFiber k N) 1) = 0 := by
  let e := orientedGrHomeoDetSphere (N := N) hk
  have hnorm := continuous_detTautFiber_norm k N
  have hmem : gysinCup 1 (DetTautFiber k N) 0 (cohomologyOne (topSSet (Grassmannian k N))) ∈
      LinearMap.ker (gysinPullback (0 + 1) (DetTautFiber k N) (0 + (0 + 1))) := by
    rw [← gysin_exact_at_base 0 (DetTautFiber k N) hnorm 0]; exact ⟨_, rfl⟩
  have hker0 : gysinPullback 1 (DetTautFiber k N) 1 (gysinCup 1 (DetTautFiber k N) 0 (cohomologyOne (topSSet (Grassmannian k N)))) = 0 :=
    LinearMap.mem_ker.mp hmem
  have hw : gysinCup 1 (DetTautFiber k N) 0 (cohomologyOne (topSSet (Grassmannian k N))) = bundleSWClass k (TautFiber k N) 1 := by
    change cup (topSSet _) (cohomologyOne _) (bundleSWClass 1 (DetTautFiber k N) 1) = _
    rw [detTautFiber_w1_eq hk hN]
    have hm := (topToRing_mul (Grassmannian k N) (p := 0) (q := 1) (cohomologyOne _) (bundleSWClass k (TautFiber k N) 1)).symm
    rw [topToRing_one, one_mul] at hm; exact topToRing_injective _ 1 hm
  rw [← hw, (topCohomologyMap_comp_eq_t (f := ⟨e, e.continuous⟩) (g := sphereBundleProj 1 (DetTautFiber k N))
    (h := orientedGrProj k N) (sphereBundleProj_orientedGrHomeo hk) 1 _).symm]
  exact (congrArg (topCohomologyHomeoEquiv e 1) hker0).trans (map_zero _)

/-- Wu formulas on `Gr̃_k(ℝ^N)`: `Sq¹ w₂ = w₃` and `Sq² w₃ = w₅ + w₂ w₃` (`1 ≤ k`, `1 < N - k`). -/
theorem orientedGrassmannian_wu_sq1_w2_sq2_w3 {k N : ℕ} (hk : 1 ≤ k) (hN : 1 < N - k) :
    let w := fun n => pullbackAlgHom (TopCat.ofHom (orientedGrProj k N))
      (topToRing (Grassmannian k N) n (bundleSWClass k (TautFiber k N) n))
    ringSq (TopCat.of (OrientedGrassmannian k N)) 1 (w 2) = w 3 ∧
    ringSq (TopCat.of (OrientedGrassmannian k N)) 2 (w 3) = w 5 + w 2 * w 3 := by
  intro w
  have hw1 : w 1 = 0 := by dsimp only [w]; rw [topToRing_pullback, orientedGrassmannian_w1_eq_zero hk hN, map_zero]
  have h1 := congrArg (pullbackAlgHom (TopCat.ofHom (orientedGrProj k N))) (grassmannian_sq1_w2 k N)
  have h2 := congrArg (pullbackAlgHom (TopCat.ofHom (orientedGrProj k N))) (grassmannian_sq2_w3 k N)
  rw [pullbackAlgHom_ringSq, map_add, map_mul] at h1
  rw [pullbackAlgHom_ringSq, map_add, map_add, map_mul, map_mul] at h2
  exact ⟨by simpa [w, hw1] using h1, by simpa [w, hw1] using h2⟩

/-- Concrete non-vacuous sanity check: `H^2(Gr̃_2(ℝ^6); 𝔽₂) ≃ 𝔽₂[w₂]_2` and `w₁ = 0`. -/
theorem orientedGrassmannian_gr26_sanity :
    Function.Bijective (orientedSWPolyMapDeg 2 6 2) ∧
    Mod2CapProduct.cohomologyMap (topSSetMap (orientedGrProj 2 6)) 1 (bundleSWClass 2 (TautFiber 2 6) 1) = 0 :=
  ⟨orientedGrassmannian_swPoly_bijective (k := 2) (N := 6) (t := 2) (by omega) (by omega),
   orientedGrassmannian_w1_eq_zero (k := 2) (N := 6) (by omega) (by omega)⟩

end SymmetryPhysics.Topology.GeometricBordism.OrientedGrassmannianCohomology
