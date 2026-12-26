/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RealProjProdLerayHirsch

/-!
# Global Mod-2 Real Projective Bundle Leray–Hirsch Theorem

Glues the product case `realLerayHirschProd_bijective` via the absolute mod-2 Mayer–Vietoris
sequence to prove `realLerayHirsch_bijective`: for any continuous map `π : C(Y, B)` over a
compact base `B` and global degree-1 class `ξ ∈ H¹(Y; 𝔽₂)` that locally trivializes to
`(U × ℝℙ^n, pr₂^*(rpGen n))`, the Leray–Hirsch map `realLerayHirschMap π ξ (n + 1) m` is
bijective in every degree `m : ℕ`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology Set Function
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.Thom

/-! ### 1. Absolute Mod-2 Mayer–Vietoris Sequence -/

private def mod2AbsMvRestr {Z : Type} [TopologicalSpace Z] (U V : Set Z) (k : ℕ) :
    topCohomology Z k →ₗ[ZMod 2] topCohomology ↥U k × topCohomology ↥V k :=
  LinearMap.prod (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := U))) k)
    (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclQ (Q := V))) k)

private def mod2AbsMvDiff {Z : Type} [TopologicalSpace Z] (U V : Set Z) (k : ℕ) :
    topCohomology ↥U k × topCohomology ↥V k →ₗ[ZMod 2] topCohomology ↥(U ∩ V) k where
  toFun xy := Mod2CapProduct.cohomologyMap (topSSetMap (mvInterP (P := U) (Q := V))) k xy.1 +
    Mod2CapProduct.cohomologyMap (topSSetMap (mvInterQ (P := U) (Q := V))) k xy.2
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' _ _ := by simp [smul_add]

private def mod2AbsMvDelta {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ) :
    topCohomology ↥(U ∩ V) k →ₗ[ZMod 2] topCohomology Z (k + 1) :=
  (topRelCohomologyEmptyEquiv Z (k + 1)).toLinearMap.comp
    ((mvDelta hU hV hUV ∅ k).comp (topRelCohomologyEmptyEquiv ↥(U ∩ V) k).symm.toLinearMap)

private lemma mod2EmptyEquiv_nat {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (k : ℕ) (u : topRelCohomology Y ∅ k) :
    Mod2CapProduct.cohomologyMap (topSSetMap f) k (topRelCohomologyEmptyEquiv Y k u) =
      topRelCohomologyEmptyEquiv X k (topRelCohomologyMap (A := ∅) (B := ∅) f (fun _ h => h) k u) :=
  Quotient.inductionOn' u fun _ => rfl

private lemma mod2EmptyEquiv_cup {Z : Type} [TopologicalSpace Z] {a b : ℕ}
    (x : topCohomology Z a) (y : topCohomology Z b) :
    topRelCohomologyEmptyEquiv Z (a + b) (cupRelRight (topSSet Z) (subspaceSubcomplex Z ∅) x ((topRelCohomologyEmptyEquiv Z b).symm y)) =
      cup (topSSet Z) x y := by
  rw [← (topRelCohomologyEmptyEquiv Z b).apply_symm_apply y]; generalize (topRelCohomologyEmptyEquiv Z b).symm y = u
  rw [(topRelCohomologyEmptyEquiv Z b).symm_apply_apply]
  exact Quotient.inductionOn₂' x u fun _ _ => rfl

private lemma mod2AbsMv_exact {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    Function.Injective (mod2AbsMvRestr U V 0) ∧
    (∀ k, LinearMap.ker (mod2AbsMvDiff U V k) = LinearMap.range (mod2AbsMvRestr U V k)) ∧
    (∀ k, LinearMap.ker (mod2AbsMvDelta hU hV hUV k) = LinearMap.range (mod2AbsMvDiff U V k)) ∧
    (∀ k, LinearMap.ker (mod2AbsMvRestr U V (k + 1)) = LinearMap.range (mod2AbsMvDelta hU hV hUV k)) := by
  let eZ (k : ℕ) := topRelCohomologyEmptyEquiv Z k
  let eU (k : ℕ) : topRelCohomology ↥U (Subtype.val ⁻¹' (∅ : Set Z)) k ≃ₗ[ZMod 2] topCohomology ↥U k := topRelCohomologyEmptyEquiv ↥U k
  let eV (k : ℕ) : topRelCohomology ↥V (Subtype.val ⁻¹' (∅ : Set Z)) k ≃ₗ[ZMod 2] topCohomology ↥V k := topRelCohomologyEmptyEquiv ↥V k
  let eI (k : ℕ) : topRelCohomology ↥(U ∩ V) (Subtype.val ⁻¹' (∅ : Set Z)) k ≃ₗ[ZMod 2] topCohomology ↥(U ∩ V) k := topRelCohomologyEmptyEquiv ↥(U ∩ V) k
  have hR : ∀ k x, mod2AbsMvRestr U V k x =
      (eU k (mvRestr (P := U) (Q := V) ∅ k ((eZ k).symm x)).1, eV k (mvRestr (P := U) (Q := V) ∅ k ((eZ k).symm x)).2) := fun k x => by
    conv_lhs => rw [← (eZ k).apply_symm_apply x]
    exact Prod.ext (mod2EmptyEquiv_nat (mvInclP (P := U)) k _) (mod2EmptyEquiv_nat (mvInclQ (Q := V)) k _)
  have hD : ∀ k a b, mod2AbsMvDiff U V k (a, b) = eI k (mvDiff (P := U) (Q := V) ∅ k ((eU k).symm a, (eV k).symm b)) := fun k a b => by
    conv_lhs => rw [← (eU k).apply_symm_apply a, ← (eV k).apply_symm_apply b]
    change Mod2CapProduct.cohomologyMap (topSSetMap (mvInterP (P := U) (Q := V))) k (eU k ((eU k).symm a)) +
      Mod2CapProduct.cohomologyMap (topSSetMap (mvInterQ (P := U) (Q := V))) k (eV k ((eV k).symm b)) = _
    rw [mod2EmptyEquiv_nat (mvInterP (P := U) (Q := V)) k, mod2EmptyEquiv_nat (mvInterQ (P := U) (Q := V)) k, ← map_add]; rfl
  refine ⟨fun a b hab => (eZ 0).symm.injective (mvRestr_zero_inj hU hV hUV ∅ <| by
      have ha := hR 0 a; have hb := hR 0 b; rw [hab] at ha
      exact Prod.ext ((eU 0).injective (congrArg Prod.fst (ha.symm.trans hb))) ((eV 0).injective (congrArg Prod.snd (ha.symm.trans hb)))),
    fun k => ?_, fun k => ?_, fun k => ?_⟩
  · ext ⟨a, b⟩; rw [LinearMap.mem_ker, LinearMap.mem_range, hD, (eI k).map_eq_zero_iff]
    change ((eU k).symm a, (eV k).symm b) ∈ LinearMap.ker (mvDiff (P := U) (Q := V) ∅ k) ↔ _
    rw [mv_exact_at_prod hU hV hUV ∅ k, LinearMap.mem_range]
    exact ⟨fun ⟨u, hu⟩ => ⟨eZ k u, by rw [hR, (eZ k).symm_apply_apply, hu]; exact Prod.ext ((eU k).apply_symm_apply a) ((eV k).apply_symm_apply b)⟩,
      fun ⟨x, hx⟩ => ⟨(eZ k).symm x, by
        have h := hR k x; rw [hx] at h
        exact Prod.ext ((eU k).injective ((congrArg Prod.fst h).symm.trans ((eU k).apply_symm_apply a).symm))
          ((eV k).injective ((congrArg Prod.snd h).symm.trans ((eV k).apply_symm_apply b).symm))⟩⟩
  · ext z; rw [LinearMap.mem_ker, LinearMap.mem_range]
    change eZ (k + 1) (mvDelta hU hV hUV ∅ k ((eI k).symm z)) = 0 ↔ _
    rw [(eZ (k + 1)).map_eq_zero_iff]
    change (eI k).symm z ∈ LinearMap.ker (mvDelta hU hV hUV ∅ k) ↔ _
    rw [mv_exact_at_inter hU hV hUV ∅ k, LinearMap.mem_range]
    exact ⟨fun ⟨⟨u, v⟩, huv⟩ => ⟨(eU k u, eV k v), by rw [hD, (eU k).symm_apply_apply, (eV k).symm_apply_apply, huv, (eI k).apply_symm_apply]⟩,
      fun ⟨⟨a, b⟩, hab⟩ => ⟨((eU k).symm a, (eV k).symm b), (eI k).injective (by rw [(eI k).apply_symm_apply, ← hD]; exact hab)⟩⟩
  · ext y; rw [LinearMap.mem_ker, LinearMap.mem_range]
    have hker : mod2AbsMvRestr U V (k + 1) y = 0 ↔ (eZ (k + 1)).symm y ∈ LinearMap.ker (mvRestr (P := U) (Q := V) ∅ (k + 1)) := by
      rw [LinearMap.mem_ker, hR]
      exact ⟨fun h => Prod.ext ((eU (k + 1)).injective ((congrArg Prod.fst h).trans (map_zero _).symm))
          ((eV (k + 1)).injective ((congrArg Prod.snd h).trans (map_zero _).symm)),
        fun h => by rw [h, Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]; rfl⟩
    rw [hker, mv_exact_at_union hU hV hUV ∅ k, LinearMap.mem_range]
    exact ⟨fun ⟨w, hw⟩ => ⟨eI k w, by change eZ (k + 1) (mvDelta hU hV hUV ∅ k ((eI k).symm (eI k w))) = y; rw [(eI k).symm_apply_apply, hw, (eZ (k + 1)).apply_symm_apply]⟩,
      fun ⟨z, hz⟩ => ⟨(eI k).symm z, (eZ (k + 1)).injective (by rw [(eZ (k + 1)).apply_symm_apply]; exact hz)⟩⟩

private lemma mod2AbsMv_delta_cup {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY]
    {P Q : Set Y} (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (π : C(EY, Y))
    {m r : ℕ} (x : topCohomology ↥(P ∩ Q) m) (y : topCohomology EY r) :
    topCohomologyCast (by omega : (m + r) + 1 = (m + 1) + r)
      (mod2AbsMvDelta (hP.preimage π.continuous) (hQ.preimage π.continuous)
        (by rw [← Set.preimage_union, hPQ, Set.preimage_univ]) (m + r)
        (cup (topSSet ↥(π ⁻¹' P ∩ π ⁻¹' Q))
          (Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩) m x)
          (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) r y))) =
      cup (topSSet EY) (Mod2CapProduct.cohomologyMap (topSSetMap π) (m + 1) (mod2AbsMvDelta hP hQ hPQ m x)) y := by
  let PE := π ⁻¹' P; let QE := π ⁻¹' Q
  let eEI : topRelCohomology ↥(PE ∩ QE) (Subtype.val ⁻¹' (∅ : Set EY)) r ≃ₗ[ZMod 2] topCohomology ↥(PE ∩ QE) r := topRelCohomologyEmptyEquiv _ r
  let eEImr : topRelCohomology ↥(PE ∩ QE) (Subtype.val ⁻¹' (∅ : Set EY)) (m + r) ≃ₗ[ZMod 2] topCohomology ↥(PE ∩ QE) (m + r) := topRelCohomologyEmptyEquiv _ (m + r)
  let ePI : topRelCohomology ↥(P ∩ Q) (Subtype.val ⁻¹' (∅ : Set Y)) m ≃ₗ[ZMod 2] topCohomology ↥(P ∩ Q) m := topRelCohomologyEmptyEquiv _ m
  have hd := congrArg (topRelCohomologyEmptyEquiv EY ((m + 1) + r))
    (mvDelta_cupRelRight hP hQ hPQ π ∅ ((topRelCohomologyEmptyEquiv EY r).symm y) (ePI.symm x))
  have hcast_e : ∀ {a b : ℕ} (h : a = b) (u : topRelCohomology EY ∅ a),
      topRelCohomologyEmptyEquiv EY b (relCohomologyCast (topSSet EY) (subspaceSubcomplex EY ∅) h u) =
        topCohomologyCast h (topRelCohomologyEmptyEquiv EY a u) := by rintro _ _ rfl _; rfl
  rw [hcast_e, mod2EmptyEquiv_cup, ePI.apply_symm_apply] at hd
  have hyI : topRelCohomologyMap (A := Subtype.val ⁻¹' (∅ : Set EY)) (B := ∅) ⟨Subtype.val, continuous_subtype_val⟩
      (fun _ h => Set.mem_preimage.mp h) r ((topRelCohomologyEmptyEquiv EY r).symm y) =
      eEI.symm (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) r y) := by
    apply eEI.injective; rw [eEI.apply_symm_apply]
    exact (mod2EmptyEquiv_nat (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(PE ∩ QE), EY)) r _).symm.trans
      (congrArg _ ((topRelCohomologyEmptyEquiv EY r).apply_symm_apply y))
  rw [hyI] at hd
  have hcupL : cupRelRight (topSSet ↥(PE ∩ QE)) (subspaceSubcomplex _ (Subtype.val ⁻¹' (∅ : Set EY)))
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩) m x)
      (eEI.symm (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) r y)) =
      eEImr.symm (cup (topSSet ↥(PE ∩ QE))
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩) m x)
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) r y)) :=
    eEImr.injective ((mod2EmptyEquiv_cup _ _).trans (eEImr.apply_symm_apply _).symm)
  rw [hcupL] at hd; exact hd

/-! ### 2. Mayer–Vietoris Gluing and Global Real Projective Leray–Hirsch Theorem -/

private def rlhSubProj {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY] (π : C(EY, Y)) (U : Set Y) :
    C(↥(π ⁻¹' U), ↥U) :=
  ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩

private lemma realLerayHirsch_bijective_of_homeo {X₁ E₁ X₂ E₂ : Type}
    [TopologicalSpace X₁] [TopologicalSpace E₁] [TopologicalSpace X₂] [TopologicalSpace E₂]
    (π₁ : C(E₁, X₁)) (π₂ : C(E₂, X₂)) (t₁ : topCohomology E₁ 1) (t₂ : topCohomology E₂ 1)
    (eX : X₁ ≃ₜ X₂) (eE : E₁ ≃ₜ E₂) (hπ : ∀ p, π₂ (eE p) = eX (π₁ p))
    (ht : t₁ = Mod2CapProduct.cohomologyMap (topSSetMap ⟨eE, eE.continuous⟩) 1 t₂) (r m : ℕ)
    (h₂ : Function.Bijective (realLerayHirschMap π₂ t₂ r m)) :
    Function.Bijective (realLerayHirschMap π₁ t₁ r m) := by
  let eDom : RealLerayHirschDom X₁ r m ≃ₗ[ZMod 2] RealLerayHirschDom X₂ r m :=
    LinearEquiv.piCongrRight fun i => (topCohomologyHomeomorphEquiv eX (m - i.1.1)).symm
  have hcomp : (realLerayHirschMap π₁ t₁ r m : _ → _) =
      topCohomologyHomeomorphEquiv eE m ∘ realLerayHirschMap π₂ t₂ r m ∘ eDom := by
    funext c; simp only [Function.comp_apply, realLerayHirschMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = Mod2CapProduct.cohomologyMap (topSSetMap ⟨eE, eE.continuous⟩) m (topCohomologyCast _ _)
    rw [topCohomologyCast_natural, topCohomologyMap_cup_t, topCohomologyMap_cupPow1, ht]
    congr 2
    have h1 := topCohomologyMap_comp_eq_t (f := ⟨eE, eE.continuous⟩) (g := π₂)
      (h := π₂.comp ⟨eE, eE.continuous⟩) (fun _ => rfl) (m - i.1.1) (eDom c i)
    have h2 := topCohomologyMap_comp_eq_t (f := π₂.comp ⟨eE, eE.continuous⟩) (g := ⟨eX.symm, eX.symm.continuous⟩)
      (h := π₁) (fun p => by change eX.symm (π₂ (eE p)) = π₁ p; rw [hπ p, eX.symm_apply_apply]) (m - i.1.1) (c i)
    exact congrArg (cup (topSSet E₁)) (h1.trans h2).symm
  rw [hcomp]; exact (topCohomologyHomeomorphEquiv eE m).bijective.comp (h₂.comp eDom.bijective)

private lemma topCohomologyCast_injective {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b) :
    Function.Injective (topCohomologyCast (X := X) h) := by subst h; exact Function.injective_id

private lemma rlhMv_delta_term {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY]
    {P Q : Set Y} (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ)
    (π : C(EY, Y)) (ξ : topCohomology EY 1) {k j : ℕ} (hle : j ≤ k) (x : topCohomology ↥(P ∩ Q) (k - j)) :
    topCohomologyCast (Nat.sub_add_cancel (Nat.le_succ_of_le hle))
      (cup (topSSet EY) (Mod2CapProduct.cohomologyMap (topSSetMap π) (k + 1 - j)
        (topCohomologyCast (by omega : k - j + 1 = k + 1 - j) (mod2AbsMvDelta hP hQ hPQ (k - j) x))) (cupPow1 ξ j)) =
    mod2AbsMvDelta (hP.preimage π.continuous) (hQ.preimage π.continuous)
      (by rw [← Set.preimage_union, hPQ, Set.preimage_univ]) k
      (topCohomologyCast (Nat.sub_add_cancel hle)
        (cup (topSSet ↥(π ⁻¹' P ∩ π ⁻¹' Q))
          (Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩) (k - j) x)
          (cupPow1 (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) 1 ξ) j))) := by
  have hδ_cast : ∀ {a b : ℕ} (h : a = b) (u : topCohomology ↥(π ⁻¹' P ∩ π ⁻¹' Q) a),
      mod2AbsMvDelta (hP.preimage π.continuous) (hQ.preimage π.continuous) (by rw [← Set.preimage_union, hPQ, Set.preimage_univ]) b (topCohomologyCast h u) =
      topCohomologyCast (congrArg (· + 1) h) (mod2AbsMvDelta (hP.preimage π.continuous) (hQ.preimage π.continuous) (by rw [← Set.preimage_union, hPQ, Set.preimage_univ]) a u) := by
    rintro _ _ rfl _; rfl
  have hcast_comp : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (u : topCohomology EY a),
      topCohomologyCast h2 (topCohomologyCast h1 u) = topCohomologyCast (h1.trans h2) u := by rintro _ _ _ rfl rfl _; rfl
  have hcup_cast : ∀ {a b : ℕ} (h : a = b) (u : topCohomology EY a) (y : topCohomology EY j),
      cup (topSSet EY) (topCohomologyCast h u) y = topCohomologyCast (congrArg (· + j) h) (cup (topSSet EY) u y) := by rintro _ _ rfl _ _; rfl
  rw [topCohomologyCast_natural, hcup_cast, hcast_comp, ← mod2AbsMv_delta_cup hP hQ hPQ π x (cupPow1 ξ j),
    hcast_comp, ← hδ_cast (Nat.sub_add_cancel hle), topCohomologyMap_cupPow1]

private lemma rlhMv_delta_comm {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY]
    {P Q : Set Y} (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ)
    (π : C(EY, Y)) (ξ : topCohomology EY 1) (r k : ℕ) (z : RealLerayHirschDom ↥(P ∩ Q) r k) :
    mod2AbsMvDelta (hP.preimage π.continuous) (hQ.preimage π.continuous)
      (by rw [← Set.preimage_union, hPQ, Set.preimage_univ]) k
      (realLerayHirschMap
        (⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥(π ⁻¹' P ∩ π ⁻¹' Q), ↥(P ∩ Q)))
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) 1 ξ) r k z) =
    realLerayHirschMap π ξ r (k + 1)
      (fun i => if hle : i.1.1 ≤ k then
        topCohomologyCast (by omega : k - i.1.1 + 1 = k + 1 - i.1.1) (mod2AbsMvDelta hP hQ hPQ (k - i.1.1) (z ⟨i.1, hle⟩)) else 0) := by
  let PE := π ⁻¹' P; let QE := π ⁻¹' Q
  have hPE : IsOpen PE := hP.preimage π.continuous; have hQE : IsOpen QE := hQ.preimage π.continuous
  have hPQE : PE ∪ QE = Set.univ := by rw [← Set.preimage_union, hPQ, Set.preimage_univ]
  let πI : C(↥(PE ∩ QE), ↥(P ∩ Q)) := ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let fR : {i : Fin r // i.1 ≤ k + 1} → topCohomology EY (k + 1) := fun i =>
    topCohomologyCast (Nat.sub_add_cancel i.2) (cup (topSSet EY) (Mod2CapProduct.cohomologyMap (topSSetMap π) (k + 1 - i.1.1)
      (if hle : i.1.1 ≤ k then topCohomologyCast (by omega : k - i.1.1 + 1 = k + 1 - i.1.1) (mod2AbsMvDelta hP hQ hPQ (k - i.1.1) (z ⟨i.1, hle⟩)) else 0)) (cupPow1 ξ i.1.1))
  have hL : mod2AbsMvDelta hPE hQE hPQE k (realLerayHirschMap πI (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) 1 ξ) r k z) =
      ∑ b : {i : Fin r // i.1 ≤ k}, mod2AbsMvDelta hPE hQE hPQE k (topCohomologyCast (Nat.sub_add_cancel b.2)
        (cup (topSSet ↥(PE ∩ QE)) (Mod2CapProduct.cohomologyMap (topSSetMap πI) (k - b.1.1) (z b))
          (cupPow1 (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) 1 ξ) b.1.1))) := by
    change mod2AbsMvDelta hPE hQE hPQE k (∑ b : {i : Fin r // i.1 ≤ k}, _) = _; exact map_sum _ _ _
  have hRsub : ∑ i ∈ Finset.univ.filter (fun i : {i : Fin r // i.1 ≤ k + 1} => i.1.1 ≤ k), fR i = ∑ i : {i : Fin r // i.1 ≤ k + 1}, fR i :=
    Finset.sum_subset (Finset.filter_subset _ _) fun ⟨⟨j, hj⟩, hjk⟩ _ hnot => by
      have hgt : ¬ j ≤ k := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h0 : (if hle : j ≤ k then topCohomologyCast (by omega : k - j + 1 = k + 1 - j) (mod2AbsMvDelta hP hQ hPQ (k - j) (z ⟨⟨j, hj⟩, hle⟩)) else 0) = 0 := dif_neg hgt
      have h1 : Mod2CapProduct.cohomologyMap (topSSetMap π) (k + 1 - j) 0 = 0 := LinearMap.map_zero _
      have h2 : cup (topSSet EY) (0 : topCohomology EY (k + 1 - j)) (cupPow1 ξ j) = 0 := by rw [LinearMap.map_zero, LinearMap.zero_apply]
      have h3 : topCohomologyCast (X := EY) (Nat.sub_add_cancel hjk) 0 = 0 := LinearMap.map_zero _
      exact (congrArg (fun w => topCohomologyCast (Nat.sub_add_cancel hjk) (cup (topSSet EY) (Mod2CapProduct.cohomologyMap (topSSetMap π) (k + 1 - j) w) (cupPow1 ξ j))) h0).trans
        ((congrArg (fun w => topCohomologyCast (Nat.sub_add_cancel hjk) (cup (topSSet EY) w (cupPow1 ξ j))) h1).trans
          ((congrArg (topCohomologyCast (Nat.sub_add_cancel hjk)) h2).trans h3))
  refine hL.trans ((?_: _ = ∑ i ∈ Finset.univ.filter (fun i : {i : Fin r // i.1 ≤ k + 1} => i.1.1 ≤ k), fR i).trans hRsub)
  symm
  refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun p : {i : Fin r // i.1 ≤ k} => p.1) h))
    (fun b _ => ⟨⟨b.1, Nat.le_succ_of_le b.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩) fun ⟨⟨j, hj⟩, hjk⟩ hi => ?_
  have hle : j ≤ k := (Finset.mem_filter.mp hi).2
  have hd_pos : (if h : j ≤ k then topCohomologyCast (by omega : k - j + 1 = k + 1 - j) (mod2AbsMvDelta hP hQ hPQ (k - j) (z ⟨⟨j, hj⟩, h⟩)) else 0) =
      topCohomologyCast (by omega : k - j + 1 = k + 1 - j) (mod2AbsMvDelta hP hQ hPQ (k - j) (z ⟨⟨j, hj⟩, hle⟩)) := dif_pos hle
  exact (congrArg (fun w => topCohomologyCast (Nat.sub_add_cancel hjk) (cup (topSSet EY) (Mod2CapProduct.cohomologyMap (topSSetMap π) (k + 1 - j) w) (cupPow1 ξ j))) hd_pos).trans
    (rlhMv_delta_term hP hQ hPQ π ξ hle (z ⟨⟨j, hj⟩, hle⟩))

private lemma rlhMv_diff_comm {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY] (P Q : Set Y)
    (π : C(EY, Y)) (ξ : topCohomology EY 1) (r k : ℕ) (x : RealLerayHirschDom ↥P r k) (y : RealLerayHirschDom ↥Q r k) :
    mod2AbsMvDiff (π ⁻¹' P) (π ⁻¹' Q) k
      (realLerayHirschMap (rlhSubProj π P) (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := π ⁻¹' P))) 1 ξ) r k x,
       realLerayHirschMap (rlhSubProj π Q) (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclQ (Q := π ⁻¹' Q))) 1 ξ) r k y) =
    realLerayHirschMap
      (⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥(π ⁻¹' P ∩ π ⁻¹' Q), ↥(P ∩ Q)))
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) 1 ξ) r k
      (fun i => Mod2CapProduct.cohomologyMap (topSSetMap (mvInterP (P := P) (Q := Q))) _ (x i) +
        Mod2CapProduct.cohomologyMap (topSSetMap (mvInterQ (P := P) (Q := Q))) _ (y i)) := by
  let PE := π ⁻¹' P; let QE := π ⁻¹' Q
  let πI : C(↥(PE ∩ QE), ↥(P ∩ Q)) := ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ξI := Mod2CapProduct.cohomologyMap (topSSetMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(PE ∩ QE), EY))) 1 ξ
  have hL : mod2AbsMvDiff PE QE k (realLerayHirschMap (rlhSubProj π P) (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := PE))) 1 ξ) r k x,
      realLerayHirschMap (rlhSubProj π Q) (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclQ (Q := QE))) 1 ξ) r k y) =
      ∑ i : {i : Fin r // i.1 ≤ k}, (Mod2CapProduct.cohomologyMap (topSSetMap (mvInterP (P := PE) (Q := QE))) k
          (topCohomologyCast (Nat.sub_add_cancel i.2) (cup (topSSet ↥PE) (Mod2CapProduct.cohomologyMap (topSSetMap (rlhSubProj π P)) (k - i.1.1) (x i))
            (cupPow1 (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := PE))) 1 ξ) i.1.1))) +
        Mod2CapProduct.cohomologyMap (topSSetMap (mvInterQ (P := PE) (Q := QE))) k
          (topCohomologyCast (Nat.sub_add_cancel i.2) (cup (topSSet ↥QE) (Mod2CapProduct.cohomologyMap (topSSetMap (rlhSubProj π Q)) (k - i.1.1) (y i))
            (cupPow1 (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclQ (Q := QE))) 1 ξ) i.1.1)))) := by
    change Mod2CapProduct.cohomologyMap (topSSetMap (mvInterP (P := PE) (Q := QE))) k (∑ i : {i : Fin r // i.1 ≤ k}, _) +
      Mod2CapProduct.cohomologyMap (topSSetMap (mvInterQ (P := PE) (Q := QE))) k (∑ i : {i : Fin r // i.1 ≤ k}, _) = _
    rw [map_sum, map_sum, ← Finset.sum_add_distrib]
  refine hL.trans (Finset.sum_congr rfl fun ⟨⟨j, hj⟩, hjk⟩ _ => ?_)
  have hξP : Mod2CapProduct.cohomologyMap (topSSetMap (mvInterP (P := PE) (Q := QE))) 1
      (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := PE))) 1 ξ) = ξI :=
    topCohomologyMap_comp_eq_t (f := mvInterP (P := PE) (Q := QE)) (g := mvInclP (P := PE)) (h := ⟨Subtype.val, continuous_subtype_val⟩) (fun _ => rfl) 1 ξ
  have hξQ : Mod2CapProduct.cohomologyMap (topSSetMap (mvInterQ (P := PE) (Q := QE))) 1
      (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclQ (Q := QE))) 1 ξ) = ξI :=
    topCohomologyMap_comp_eq_t (f := mvInterQ (P := PE) (Q := QE)) (g := mvInclQ (Q := QE)) (h := ⟨Subtype.val, continuous_subtype_val⟩) (fun _ => rfl) 1 ξ
  have hxP := (topCohomologyMap_comp_eq_t (f := mvInterP (P := PE) (Q := QE)) (g := rlhSubProj π P) (h := (mvInterP (P := P) (Q := Q)).comp πI) (fun _ => rfl) (k - j) (x ⟨⟨j, hj⟩, hjk⟩)).trans
    (topCohomologyMap_comp_eq_t (f := πI) (g := mvInterP (P := P) (Q := Q)) (h := (mvInterP (P := P) (Q := Q)).comp πI) (fun _ => rfl) (k - j) (x ⟨⟨j, hj⟩, hjk⟩)).symm
  have hyQ := (topCohomologyMap_comp_eq_t (f := mvInterQ (P := PE) (Q := QE)) (g := rlhSubProj π Q) (h := (mvInterQ (P := P) (Q := Q)).comp πI) (fun _ => rfl) (k - j) (y ⟨⟨j, hj⟩, hjk⟩)).trans
    (topCohomologyMap_comp_eq_t (f := πI) (g := mvInterQ (P := P) (Q := Q)) (h := (mvInterQ (P := P) (Q := Q)).comp πI) (fun _ => rfl) (k - j) (y ⟨⟨j, hj⟩, hjk⟩)).symm
  have t1 : Mod2CapProduct.cohomologyMap (topSSetMap (mvInterP (P := PE) (Q := QE))) k
      (topCohomologyCast (Nat.sub_add_cancel hjk) (cup (topSSet ↥PE) (Mod2CapProduct.cohomologyMap (topSSetMap (rlhSubProj π P)) (k - j) (x ⟨⟨j, hj⟩, hjk⟩))
        (cupPow1 (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := PE))) 1 ξ) j))) =
      topCohomologyCast (Nat.sub_add_cancel hjk) (cup (topSSet ↥(PE ∩ QE))
        (Mod2CapProduct.cohomologyMap (topSSetMap πI) (k - j) (Mod2CapProduct.cohomologyMap (topSSetMap (mvInterP (P := P) (Q := Q))) (k - j) (x ⟨⟨j, hj⟩, hjk⟩))) (cupPow1 ξI j)) :=
    (topCohomologyCast_natural _ (Nat.sub_add_cancel hjk) _).trans
      (congrArg (topCohomologyCast (Nat.sub_add_cancel hjk))
        ((topCohomologyMap_cup_t _ _ _).trans
          ((congrArg (fun a => cup (topSSet ↥(PE ∩ QE)) a _) hxP).trans
            (congrArg (cup (topSSet ↥(PE ∩ QE)) _) ((topCohomologyMap_cupPow1 _ _ j).trans (congrArg (fun t => cupPow1 t j) hξP))))))
  have t2 : Mod2CapProduct.cohomologyMap (topSSetMap (mvInterQ (P := PE) (Q := QE))) k
      (topCohomologyCast (Nat.sub_add_cancel hjk) (cup (topSSet ↥QE) (Mod2CapProduct.cohomologyMap (topSSetMap (rlhSubProj π Q)) (k - j) (y ⟨⟨j, hj⟩, hjk⟩))
        (cupPow1 (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclQ (Q := QE))) 1 ξ) j))) =
      topCohomologyCast (Nat.sub_add_cancel hjk) (cup (topSSet ↥(PE ∩ QE))
        (Mod2CapProduct.cohomologyMap (topSSetMap πI) (k - j) (Mod2CapProduct.cohomologyMap (topSSetMap (mvInterQ (P := P) (Q := Q))) (k - j) (y ⟨⟨j, hj⟩, hjk⟩))) (cupPow1 ξI j)) :=
    (topCohomologyCast_natural _ (Nat.sub_add_cancel hjk) _).trans
      (congrArg (topCohomologyCast (Nat.sub_add_cancel hjk))
        ((topCohomologyMap_cup_t _ _ _).trans
          ((congrArg (fun a => cup (topSSet ↥(PE ∩ QE)) a _) hyQ).trans
            (congrArg (cup (topSSet ↥(PE ∩ QE)) _) ((topCohomologyMap_cupPow1 _ _ j).trans (congrArg (fun t => cupPow1 t j) hξQ))))))
  exact (congrArg₂ (· + ·) t1 t2).trans
    ((LinearMap.map_add (topCohomologyCast (Nat.sub_add_cancel hjk)) _ _).symm.trans
      (congrArg (topCohomologyCast (Nat.sub_add_cancel hjk))
        ((LinearMap.add_apply _ _ (cupPow1 ξI j)).symm.trans
          (congrArg (fun f => f (cupPow1 ξI j))
            ((LinearMap.map_add (cup (topSSet ↥(PE ∩ QE))) _ _).symm.trans
              (congrArg (cup (topSSet ↥(PE ∩ QE))) (LinearMap.map_add (Mod2CapProduct.cohomologyMap (topSSetMap πI) (k - j)) _ _).symm))))))

private lemma rlhMv_restr_comm {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY] (U : Set Y)
    (π : C(EY, Y)) (ξ : topCohomology EY 1) (r k : ℕ) (c : RealLerayHirschDom Y r k) :
    Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := π ⁻¹' U))) k (realLerayHirschMap π ξ r k c) =
      realLerayHirschMap (rlhSubProj π U) (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := π ⁻¹' U))) 1 ξ) r k
        (fun i => Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := U))) (k - i.1.1) (c i)) := by
  have hL : Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := π ⁻¹' U))) k (realLerayHirschMap π ξ r k c) =
      ∑ i : {i : Fin r // i.1 ≤ k}, Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := π ⁻¹' U))) k
        (topCohomologyCast (Nat.sub_add_cancel i.2) (cup (topSSet EY) (Mod2CapProduct.cohomologyMap (topSSetMap π) (k - i.1.1) (c i)) (cupPow1 ξ i.1.1))) := by
    change Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := π ⁻¹' U))) k (∑ i : {i : Fin r // i.1 ≤ k}, _) = _; exact map_sum _ _ _
  refine hL.trans (Finset.sum_congr rfl fun ⟨⟨j, hj⟩, hjk⟩ _ => ?_)
  have hc := (topCohomologyMap_comp_eq_t (f := mvInclP (P := π ⁻¹' U)) (g := π) (h := π.comp (mvInclP (P := π ⁻¹' U))) (fun _ => rfl) (k - j) (c ⟨⟨j, hj⟩, hjk⟩)).trans
    (topCohomologyMap_comp_eq_t (f := rlhSubProj π U) (g := mvInclP (P := U)) (h := π.comp (mvInclP (P := π ⁻¹' U))) (fun _ => rfl) (k - j) (c ⟨⟨j, hj⟩, hjk⟩)).symm
  exact (topCohomologyCast_natural _ (Nat.sub_add_cancel hjk) _).trans
    (congrArg (topCohomologyCast (Nat.sub_add_cancel hjk))
      ((topCohomologyMap_cup_t _ _ _).trans
        ((congrArg (fun z => cup (topSSet ↥(π ⁻¹' U)) z _) hc).trans
          (congrArg (cup (topSSet ↥(π ⁻¹' U)) _) (topCohomologyMap_cupPow1 _ ξ j)))))

private lemma realLerayHirschMv_bijective {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY]
    {P Q : Set Y} (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ)
    (π : C(EY, Y)) (ξ : topCohomology EY 1) (r : ℕ)
    (hP_bij : ∀ m, Function.Bijective (realLerayHirschMap (rlhSubProj π P) (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := π ⁻¹' P))) 1 ξ) r m))
    (hQ_bij : ∀ m, Function.Bijective (realLerayHirschMap (rlhSubProj π Q) (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclQ (Q := π ⁻¹' Q))) 1 ξ) r m))
    (hI_bij : ∀ m, Function.Bijective (realLerayHirschMap
      (⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥(π ⁻¹' P ∩ π ⁻¹' Q), ↥(P ∩ Q)))
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) 1 ξ) r m)) :
    ∀ m, Function.Bijective (realLerayHirschMap π ξ r m) := by
  let PE := π ⁻¹' P; let QE := π ⁻¹' Q
  have hPE : IsOpen PE := hP.preimage π.continuous; have hQE : IsOpen QE := hQ.preimage π.continuous
  have hPQE : PE ∪ QE = Set.univ := by rw [← Set.preimage_union, hPQ, Set.preimage_univ]
  let πI : C(↥(PE ∩ QE), ↥(P ∩ Q)) := ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ΦY (k : ℕ) := realLerayHirschMap π ξ r k
  let ΦP (k : ℕ) := realLerayHirschMap (rlhSubProj π P) (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := PE))) 1 ξ) r k
  let ΦQ (k : ℕ) := realLerayHirschMap (rlhSubProj π Q) (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclQ (Q := QE))) 1 ξ) r k
  let ΦPQ (k : ℕ) := LinearMap.prodMap (ΦP k) (ΦQ k)
  let ΦI (k : ℕ) := realLerayHirschMap πI (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) 1 ξ) r k
  have hΦPQ_bij : ∀ k, Function.Bijective (ΦPQ k) := fun k =>
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h => Prod.ext ((hP_bij k).1 (congrArg Prod.fst h)) ((hQ_bij k).1 (congrArg Prod.snd h)),
     fun ⟨a, b⟩ => let ⟨x, hx⟩ := (hP_bij k).2 a; let ⟨y, hy⟩ := (hQ_bij k).2 b; ⟨(x, y), Prod.ext hx hy⟩⟩
  let dRestr (k : ℕ) : RealLerayHirschDom Y r k →ₗ[ZMod 2] RealLerayHirschDom ↥P r k × RealLerayHirschDom ↥Q r k :=
    { toFun := fun c => (fun i => Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := P))) _ (c i),
        fun i => Mod2CapProduct.cohomologyMap (topSSetMap (mvInclQ (Q := Q))) _ (c i))
      map_add' := fun _ _ => Prod.ext (funext fun _ => map_add _ _ _) (funext fun _ => map_add _ _ _)
      map_smul' := fun _ _ => Prod.ext (funext fun _ => by simp [Pi.smul_apply, map_smul])
        (funext fun _ => by simp [Pi.smul_apply, map_smul]) }
  let dDiff (k : ℕ) : RealLerayHirschDom ↥P r k × RealLerayHirschDom ↥Q r k →ₗ[ZMod 2] RealLerayHirschDom ↥(P ∩ Q) r k :=
    { toFun := fun xy i => Mod2CapProduct.cohomologyMap (topSSetMap (mvInterP (P := P) (Q := Q))) _ (xy.1 i) +
        Mod2CapProduct.cohomologyMap (topSSetMap (mvInterQ (P := P) (Q := Q))) _ (xy.2 i)
      map_add' := fun _ _ => funext fun _ => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; abel
      map_smul' := fun _ _ => funext fun _ => by simp [smul_add] }
  let dDelta (k : ℕ) : RealLerayHirschDom ↥(P ∩ Q) r k →ₗ[ZMod 2] RealLerayHirschDom Y r (k + 1) :=
    { toFun := fun z i => if hle : i.1.1 ≤ k then
        topCohomologyCast (by omega : k - i.1.1 + 1 = k + 1 - i.1.1) (mod2AbsMvDelta hP hQ hPQ (k - i.1.1) (z ⟨i.1, hle⟩)) else 0
      map_add' := fun _ _ => funext fun i => by by_cases hle : i.1.1 ≤ k <;> simp [hle, map_add]
      map_smul' := fun _ _ => funext fun i => by by_cases hle : i.1.1 ≤ k <;> simp [hle, map_smul] }
  have hsq1 : ∀ k c, mod2AbsMvRestr PE QE k (ΦY k c) = ΦPQ k (dRestr k c) := fun k c =>
    Prod.ext (rlhMv_restr_comm P π ξ r k c) (rlhMv_restr_comm Q π ξ r k c)
  have hsq2 : ∀ k xy, mod2AbsMvDiff PE QE k (ΦPQ k xy) = ΦI k (dDiff k xy) := fun k ⟨x, y⟩ => rlhMv_diff_comm P Q π ξ r k x y
  have hsq_delta : ∀ k z, mod2AbsMvDelta hPE hQE hPQE k (ΦI k z) = ΦY (k + 1) (dDelta k z) :=
    fun k z => rlhMv_delta_comm hP hQ hPQ π ξ r k z
  have hEX := mod2AbsMv_exact hP hQ hPQ; have hEX_E := mod2AbsMv_exact hPE hQE hPQE
  have hY0 : ∀ {z : ℕ} (_ : z = 0) (x : topCohomology Y z), mod2AbsMvRestr P Q z x = 0 → x = 0 := by
    rintro _ rfl x hx; exact hEX.1 (hx.trans (map_zero _).symm)
  have hD_prod : ∀ k, LinearMap.ker (dDiff k) = LinearMap.range (dRestr k) := fun k => by
    ext ⟨a, b⟩; rw [LinearMap.mem_ker, LinearMap.mem_range]; constructor
    · intro hab
      have hcomp : ∀ i : {i : Fin r // i.1 ≤ k}, ∃ x, mod2AbsMvRestr P Q (k - i.1.1) x = (a i, b i) := fun i => by
        have hmem : (a i, b i) ∈ LinearMap.ker (mod2AbsMvDiff P Q (k - i.1.1)) := congrFun hab i
        rw [hEX.2.1] at hmem; exact hmem
      exact ⟨fun i => (hcomp i).choose, Prod.ext (funext fun i => congrArg Prod.fst (hcomp i).choose_spec)
        (funext fun i => congrArg Prod.snd (hcomp i).choose_spec)⟩
    · rintro ⟨c, hc⟩; rw [← hc]; funext i
      have hr : mod2AbsMvRestr P Q (k - i.1.1) (c i) ∈ LinearMap.range (mod2AbsMvRestr P Q (k - i.1.1)) := ⟨c i, rfl⟩
      rw [← hEX.2.1] at hr; exact hr
  have hD_inter : ∀ k, LinearMap.ker (dDelta k) = LinearMap.range (dDiff k) := fun k => by
    ext z; rw [LinearMap.mem_ker, LinearMap.mem_range]; constructor
    · intro hz
      have hcomp : ∀ i : {i : Fin r // i.1 ≤ k}, ∃ ab, mod2AbsMvDiff P Q (k - i.1.1) ab = z i := fun i => by
        have hi := congrFun hz ⟨i.1, Nat.le_succ_of_le i.2⟩; simp only [dDelta, LinearMap.coe_mk, AddHom.coe_mk, i.2, ↓reduceDIte] at hi
        have hmem : z i ∈ LinearMap.ker (mod2AbsMvDelta hP hQ hPQ (k - i.1.1)) := topCohomologyCast_injective _ (hi.trans (LinearMap.map_zero _).symm)
        rw [hEX.2.2.1] at hmem; exact hmem
      exact ⟨(fun i => (hcomp i).choose.1, fun i => (hcomp i).choose.2), funext fun i => (hcomp i).choose_spec⟩
    · rintro ⟨⟨a, b⟩, rfl⟩; funext i; by_cases hle : i.1.1 ≤ k
      · simp only [dDelta, dDiff, LinearMap.coe_mk, AddHom.coe_mk, hle, ↓reduceDIte]
        have h0 : mod2AbsMvDelta hP hQ hPQ (k - i.1.1) (mod2AbsMvDiff P Q (k - i.1.1) (a ⟨i.1, hle⟩, b ⟨i.1, hle⟩)) = 0 :=
          LinearMap.mem_ker.mp ((hEX.2.2.1 (k - i.1.1)).symm ▸ ⟨(a ⟨i.1, hle⟩, b ⟨i.1, hle⟩), rfl⟩)
        exact (congrArg (topCohomologyCast _) h0).trans (LinearMap.map_zero _)
      · change (if h : i.1.1 ≤ k then _ else (0 : topCohomology Y (k + 1 - i.1.1))) = 0; exact dif_neg hle
  have hD_union : ∀ k, LinearMap.ker (dRestr (k + 1)) = LinearMap.range (dDelta k) := fun k => by
    ext c; rw [LinearMap.mem_ker, LinearMap.mem_range]; constructor
    · intro hc
      have hcomp : ∀ i : {i : Fin r // i.1 ≤ k}, ∃ z, topCohomologyCast (by omega : k - i.1.1 + 1 = k + 1 - i.1.1)
          (mod2AbsMvDelta hP hQ hPQ (k - i.1.1) z) = c ⟨i.1, Nat.le_succ_of_le i.2⟩ := fun i => by
        let c' := topCohomologyCast (by omega : k + 1 - i.1.1 = k - i.1.1 + 1) (c ⟨i.1, Nat.le_succ_of_le i.2⟩)
        have hc1 : Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := P))) (k + 1 - i.1.1) (c ⟨i.1, Nat.le_succ_of_le i.2⟩) = 0 :=
          congrFun (congrArg Prod.fst hc) ⟨i.1, Nat.le_succ_of_le i.2⟩
        have hc2 : Mod2CapProduct.cohomologyMap (topSSetMap (mvInclQ (Q := Q))) (k + 1 - i.1.1) (c ⟨i.1, Nat.le_succ_of_le i.2⟩) = 0 :=
          congrFun (congrArg Prod.snd hc) ⟨i.1, Nat.le_succ_of_le i.2⟩
        have hker : c' ∈ LinearMap.ker (mod2AbsMvRestr P Q (k - i.1.1 + 1)) := Prod.ext
          ((topCohomologyCast_natural (mvInclP (P := P)) _ _).trans ((congrArg _ hc1).trans (LinearMap.map_zero _)))
          ((topCohomologyCast_natural (mvInclQ (Q := Q)) _ _).trans ((congrArg _ hc2).trans (LinearMap.map_zero _)))
        rw [hEX.2.2.2] at hker; rcases hker with ⟨z, hz⟩
        exact ⟨z, (congrArg (topCohomologyCast _) hz).trans ((show ∀ {a b : ℕ} (h : a = b) (x : topCohomology Y b), topCohomologyCast h (topCohomologyCast h.symm x) = x by rintro _ _ rfl _; rfl) _ _)⟩
      refine ⟨fun i => (hcomp i).choose, funext fun i => ?_⟩
      by_cases hle : i.1.1 ≤ k
      · change (if h : i.1.1 ≤ k then topCohomologyCast _ (mod2AbsMvDelta hP hQ hPQ (k - i.1.1) (hcomp ⟨i.1, h⟩).choose) else 0) = c i
        exact (dif_pos hle).trans (hcomp ⟨i.1, hle⟩).choose_spec
      · change (if h : i.1.1 ≤ k then _ else (0 : topCohomology Y (k + 1 - i.1.1))) = c i
        have hi2 := i.2
        exact (dif_neg hle).trans (hY0 (by omega) (c i) (Prod.ext (congrFun (congrArg Prod.fst hc) i) (congrFun (congrArg Prod.snd hc) i))).symm
    · rintro ⟨z, rfl⟩
      have h0 : ∀ i : {i : Fin r // i.1 ≤ k + 1}, mod2AbsMvRestr P Q (k + 1 - i.1.1) (dDelta k z i) = 0 := fun i => by
        by_cases hle : i.1.1 ≤ k
        · have hd : dDelta k z i = topCohomologyCast (by omega : k - i.1.1 + 1 = k + 1 - i.1.1) (mod2AbsMvDelta hP hQ hPQ (k - i.1.1) (z ⟨i.1, hle⟩)) := dif_pos hle
          have hm : mod2AbsMvRestr P Q (k - i.1.1 + 1) (mod2AbsMvDelta hP hQ hPQ (k - i.1.1) (z ⟨i.1, hle⟩)) = 0 := by
            have hr : mod2AbsMvDelta hP hQ hPQ (k - i.1.1) (z ⟨i.1, hle⟩) ∈ LinearMap.range (mod2AbsMvDelta hP hQ hPQ (k - i.1.1)) := ⟨z ⟨i.1, hle⟩, rfl⟩
            rw [← hEX.2.2.2] at hr; exact hr
          have hm1 : Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := P))) (k - i.1.1 + 1) (mod2AbsMvDelta hP hQ hPQ (k - i.1.1) (z ⟨i.1, hle⟩)) = 0 := congrArg Prod.fst hm
          have hm2 : Mod2CapProduct.cohomologyMap (topSSetMap (mvInclQ (Q := Q))) (k - i.1.1 + 1) (mod2AbsMvDelta hP hQ hPQ (k - i.1.1) (z ⟨i.1, hle⟩)) = 0 := congrArg Prod.snd hm
          exact (congrArg (mod2AbsMvRestr P Q (k + 1 - i.1.1)) hd).trans <| Prod.ext
            ((topCohomologyCast_natural (mvInclP (P := P)) _ _).trans ((congrArg _ hm1).trans (LinearMap.map_zero _)))
            ((topCohomologyCast_natural (mvInclQ (Q := Q)) _ _).trans ((congrArg _ hm2).trans (LinearMap.map_zero _)))
        · have hd : dDelta k z i = 0 := dif_neg hle
          exact (congrArg (mod2AbsMvRestr P Q (k + 1 - i.1.1)) hd).trans (LinearMap.map_zero _)
      exact Prod.ext (funext fun i => congrArg Prod.fst (h0 i)) (funext fun i => congrArg Prod.snd (h0 i))
  intro m; cases m with
  | zero =>
    refine ⟨fun c₁ c₂ hc => sub_eq_zero.mp (funext fun i => hY0 (by have := i.2; omega) ((c₁ - c₂) i) <| by
        have h0Y : ΦY 0 (c₁ - c₂) = 0 := (map_sub (ΦY 0) c₁ c₂).trans (sub_eq_zero.mpr hc)
        have h0 : dRestr 0 (c₁ - c₂) = 0 := (hΦPQ_bij 0).1
          (((hsq1 0 (c₁ - c₂)).symm.trans ((congrArg (mod2AbsMvRestr PE QE 0) h0Y).trans (LinearMap.map_zero _))).trans (LinearMap.map_zero _).symm)
        exact Prod.ext (congrFun (congrArg Prod.fst h0) i) (congrFun (congrArg Prod.snd h0) i)), fun y => ?_⟩
    obtain ⟨xy, hxy⟩ := (hΦPQ_bij 0).2 (mod2AbsMvRestr PE QE 0 y)
    have hker : xy ∈ LinearMap.ker (dDiff 0) := by
      rw [LinearMap.mem_ker]; apply (hI_bij 0).1; rw [← hsq2 0, hxy, LinearMap.map_zero]
      have hr : mod2AbsMvRestr PE QE 0 y ∈ LinearMap.range (mod2AbsMvRestr PE QE 0) := ⟨y, rfl⟩
      rw [← hEX_E.2.1] at hr; exact hr
    rw [hD_prod 0] at hker; rcases hker with ⟨c, hc⟩
    exact ⟨c, hEX_E.1 ((hsq1 0 c).trans (by rw [hc, hxy]))⟩
  | succ k =>
    refine ⟨fun c₁ c₂ hc => sub_eq_zero.mp ?_, fun y => ?_⟩
    · have h0 : ΦY (k + 1) (c₁ - c₂) = 0 := (map_sub (ΦY (k + 1)) c₁ c₂).trans (sub_eq_zero.mpr hc)
      have hR0 : c₁ - c₂ ∈ LinearMap.ker (dRestr (k + 1)) := (hΦPQ_bij (k + 1)).1
        (((hsq1 (k + 1) (c₁ - c₂)).symm.trans ((congrArg (mod2AbsMvRestr PE QE (k + 1)) h0).trans (LinearMap.map_zero _))).trans (LinearMap.map_zero _).symm)
      rw [hD_union k] at hR0; rcases hR0 with ⟨z, hz⟩
      have hIz : ΦI k z ∈ LinearMap.ker (mod2AbsMvDelta hPE hQE hPQE k) :=
        (hsq_delta k z).trans ((congrArg (ΦY (k + 1)) hz).trans h0)
      rw [hEX_E.2.2.1 k] at hIz; rcases hIz with ⟨ab, hab⟩; obtain ⟨xy, hxy⟩ := (hΦPQ_bij k).2 ab
      have hz' : dDiff k xy = z := (hI_bij k).1 ((hsq2 k xy).symm.trans ((congrArg (mod2AbsMvDiff PE QE k) hxy).trans hab))
      have hdd : dDelta k (dDiff k xy) = 0 := by
        have hr : dDiff k xy ∈ LinearMap.range (dDiff k) := ⟨xy, rfl⟩; rw [← hD_inter k] at hr; exact hr
      exact hz.symm.trans ((congrArg (dDelta k) hz'.symm).trans hdd)
    · obtain ⟨xy, hxy⟩ := (hΦPQ_bij (k + 1)).2 (mod2AbsMvRestr PE QE (k + 1) y)
      have hker : xy ∈ LinearMap.ker (dDiff (k + 1)) := by
        rw [LinearMap.mem_ker]; apply (hI_bij (k + 1)).1
        have hr : mod2AbsMvRestr PE QE (k + 1) y ∈ LinearMap.range (mod2AbsMvRestr PE QE (k + 1)) := ⟨y, rfl⟩
        rw [← hEX_E.2.1] at hr
        exact ((hsq2 (k + 1) xy).symm.trans ((congrArg (mod2AbsMvDiff PE QE (k + 1)) hxy).trans hr)).trans (LinearMap.map_zero _).symm
      rw [hD_prod (k + 1)] at hker; rcases hker with ⟨c₁, hc₁⟩
      have hdiff_ker : y - ΦY (k + 1) c₁ ∈ LinearMap.ker (mod2AbsMvRestr PE QE (k + 1)) :=
        (map_sub (mod2AbsMvRestr PE QE (k + 1)) y (ΦY (k + 1) c₁)).trans (sub_eq_zero.mpr (((hsq1 (k + 1) c₁).trans ((congrArg (ΦPQ (k + 1)) hc₁).trans hxy)).symm))
      rw [hEX_E.2.2.2 k] at hdiff_ker; rcases hdiff_ker with ⟨w, hw⟩; obtain ⟨z, hz⟩ := (hI_bij k).2 w
      exact ⟨c₁ + dDelta k z, (LinearMap.map_add (ΦY (k + 1)) c₁ (dDelta k z)).trans
        ((congrArg (ΦY (k + 1) c₁ + ·) ((hsq_delta k z).symm.trans ((congrArg (mod2AbsMvDelta hPE hQE hPQE k) hz).trans hw))).trans (add_sub_cancel _ _))⟩

/-- **Global Mod-2 Real Projective Bundle Leray–Hirsch Theorem:** for any continuous map
`π : C(Y, B)` over compact `B`, fiber dimension `n`, and global degree-1 class `ξ ∈ H¹(Y; 𝔽₂)`
that locally trivializes to `(U × ℝℙ^n, pr₂^*(rpGen n))`, `realLerayHirschMap π ξ (n + 1) m`
is bijective for every `m : ℕ`. -/
theorem realLerayHirsch_bijective {B Y : Type} [TopologicalSpace B] [CompactSpace B] [TopologicalSpace Y]
    (π : C(Y, B)) (ξ : topCohomology Y 1) (n : ℕ)
    (htriv : ∀ b : B, ∃ (U : Set B) (_ : IsOpen U) (_ : b ∈ U) (e : ↥(π ⁻¹' U) ≃ₜ ↥U × RealProjManifold n),
      (∀ p, (e p).1.1 = π p.1) ∧
      Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := π ⁻¹' U))) 1 ξ =
        Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun p => (e p).2, continuous_snd.comp e.continuous⟩) 1 (rpGen n))
    (m : ℕ) :
    Function.Bijective (realLerayHirschMap π ξ (n + 1) m) := by
  choose U hU_open hU_mem eU heU_proj heU_xi using htriv
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open (fun b _ => Set.mem_iUnion.mpr ⟨b, hU_mem b⟩)
  have hlocal : ∀ (b : B) (W : Set B) (_ : W ⊆ U b) (k : ℕ),
      Function.Bijective (realLerayHirschMap (rlhSubProj π W)
        (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := π ⁻¹' W))) 1 ξ) (n + 1) k) := fun b W hWU k => by
    have hinv_mem : ∀ q : ↥W × RealProjManifold n, ((eU b).symm (⟨q.1.1, hWU q.1.2⟩, q.2)).1 ∈ π ⁻¹' W := fun q => by
      change π ((eU b).symm (⟨q.1.1, hWU q.1.2⟩, q.2)).1 ∈ W
      rw [← heU_proj b _, (eU b).apply_symm_apply]; exact q.1.2
    let eW : ↥(π ⁻¹' W) ≃ₜ ↥W × RealProjManifold n :=
      { toFun := fun p => (⟨π p.1, p.2⟩, (eU b ⟨p.1, hWU p.2⟩).2)
        invFun := fun q => ⟨((eU b).symm (⟨q.1.1, hWU q.1.2⟩, q.2)).1, hinv_mem q⟩
        left_inv := fun p => Subtype.ext <| by
          have hp : (⟨π p.1, hWU p.2⟩, (eU b ⟨p.1, hWU p.2⟩).2) = eU b ⟨p.1, hWU p.2⟩ :=
            Prod.ext (Subtype.ext (heU_proj b ⟨p.1, hWU p.2⟩).symm) rfl
          exact congrArg (fun x : ↥(π ⁻¹' U b) => x.1) ((congrArg (eU b).symm hp).trans ((eU b).symm_apply_apply _))
        right_inv := fun q => Prod.ext (Subtype.ext ((heU_proj b _).symm.trans (congrArg (fun r => r.1.1) ((eU b).apply_symm_apply _))))
          (congrArg (fun r => r.2) ((eU b).apply_symm_apply _))
        continuous_toFun := ((π.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp ((eU b).continuous.comp (continuous_subtype_val.subtype_mk _)))
        continuous_invFun := (continuous_subtype_val.comp ((eU b).symm.continuous.comp
          (((continuous_subtype_val.comp continuous_fst).subtype_mk fun q => hWU q.1.2).prodMk continuous_snd))).subtype_mk hinv_mem }
    refine realLerayHirsch_bijective_of_homeo (rlhSubProj π W) ⟨Prod.fst, continuous_fst⟩ _
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 1 (rpGen n))
      (Homeomorph.refl ↥W) eW (fun _ => rfl) ?_ (n + 1) k (realLerayHirschProd_bijective ↥W n k)
    let jW : C(↥(π ⁻¹' W), ↥(π ⁻¹' U b)) := ⟨fun p => ⟨p.1, hWU p.2⟩, continuous_subtype_val.subtype_mk _⟩
    rw [← topCohomologyMap_comp_eq_t (f := jW) (g := mvInclP (P := π ⁻¹' U b)) (h := mvInclP (P := π ⁻¹' W)) (fun _ => rfl) 1 ξ,
      heU_xi b, topCohomologyMap_comp_eq_t (h := ⟨fun p => (eW p).2, continuous_snd.comp eW.continuous⟩) (fun _ => rfl),
      ← topCohomologyMap_comp_eq_t (f := ⟨eW, eW.continuous⟩) (g := ⟨Prod.snd, continuous_snd⟩) (fun _ => rfl)]
  have hfin : ∀ (S : Finset B) (W : Set B), IsOpen W → W ⊆ ⋃ b ∈ S, U b →
      ∀ k, Function.Bijective (realLerayHirschMap (rlhSubProj π W)
        (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := π ⁻¹' W))) 1 ξ) (n + 1) k) := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro W _ hW k
      have hEW : IsEmpty ↥W := ⟨fun w => by simpa using hW w.2⟩
      have hEY : IsEmpty ↥(π ⁻¹' W) := ⟨fun p => hEW.false ⟨π p.1, p.2⟩⟩
      have : Subsingleton (RealLerayHirschDom ↥W (n + 1) k) := ⟨fun a b => funext fun i =>
        Quotient.inductionOn₂' (a i) (b i) fun _ _ => congrArg (cohomologyMk _ _)
          (Subtype.ext (funext fun σ => False.elim (hEW.false (((TopCat.of ↥W).toSSetObjEquiv _ σ) (stdSimplexVertex 0)))))⟩
      have : Subsingleton (topCohomology ↥(π ⁻¹' W) k) := ⟨fun a b =>
        Quotient.inductionOn₂' a b fun _ _ => congrArg (cohomologyMk _ _)
          (Subtype.ext (funext fun σ => False.elim (hEY.false (((TopCat.of ↥(π ⁻¹' W)).toSSetObjEquiv _ σ) (stdSimplexVertex 0)))))⟩
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
    | @insert a S' _ ih =>
      intro W hW_open hW_sub
      let P : Set ↥W := {w | w.1 ∈ U a}; let Q : Set ↥W := {w | w.1 ∈ ⋃ b ∈ S', U b}
      have hP : IsOpen P := (hU_open a).preimage continuous_subtype_val
      have hQ : IsOpen Q := (isOpen_biUnion fun b _ => hU_open b).preimage continuous_subtype_val
      have hPQ : P ∪ Q = Set.univ := by
        ext w; simp only [P, Q, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hw := hW_sub w.2; simp only [Finset.mem_insert, Set.mem_iUnion] at hw ⊢
        rcases hw with ⟨b, rfl | hb, hmem⟩; exact Or.inl hmem; exact Or.inr ⟨b, hb, hmem⟩
      have htr : ∀ (T : Set ↥W) (T' : Set B) (hT'_sub : T' ⊆ W) (hTT' : ∀ w : ↥W, w ∈ T ↔ w.1 ∈ T'),
          (∀ k, Function.Bijective (realLerayHirschMap (rlhSubProj π T') (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := π ⁻¹' T'))) 1 ξ) (n + 1) k)) →
          ∀ k, Function.Bijective (realLerayHirschMap
            (⟨fun p => ⟨rlhSubProj π W p.1, p.2⟩, ((rlhSubProj π W).continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥((rlhSubProj π W) ⁻¹' T), ↥T))
            (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) 1
              (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := π ⁻¹' W))) 1 ξ)) (n + 1) k) := fun T T' hT'_sub hTT' hT'_bij k => by
        let eT : ↥T ≃ₜ ↥T' := ⟨⟨fun u => ⟨u.1.1, (hTT' u.1).mp u.2⟩, fun b => ⟨⟨b.1, hT'_sub b.2⟩, (hTT' ⟨b.1, hT'_sub b.2⟩).mpr b.2⟩, fun _ => rfl, fun _ => rfl⟩,
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
        let eET : ↥((rlhSubProj π W) ⁻¹' T) ≃ₜ ↥(π ⁻¹' T') := ⟨⟨fun p => ⟨p.1.1, (hTT' ⟨π p.1.1, p.1.2⟩).mp p.2⟩,
          fun p => ⟨⟨p.1, hT'_sub p.2⟩, (hTT' ⟨π p.1, hT'_sub p.2⟩).mpr p.2⟩, fun _ => rfl, fun _ => rfl⟩,
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
        exact realLerayHirsch_bijective_of_homeo _ (rlhSubProj π T') _ _ eT eET (fun _ => rfl)
          ((topCohomologyMap_comp_eq_t (h := ⟨fun p => p.1.1, continuous_subtype_val.comp continuous_subtype_val⟩) (fun _ => rfl) 1 ξ).trans
            (topCohomologyMap_comp_eq_t (f := ⟨eET, eET.continuous⟩) (g := mvInclP (P := π ⁻¹' T')) (fun _ => rfl) 1 ξ).symm)
          (n + 1) k (hT'_bij k)
      exact realLerayHirschMv_bijective hP hQ hPQ (rlhSubProj π W) (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := π ⁻¹' W))) 1 ξ) (n + 1)
        (htr P (W ∩ U a) Set.inter_subset_left (fun w => ⟨fun h => ⟨w.2, h⟩, fun h => h.2⟩) (hlocal a _ Set.inter_subset_right))
        (htr Q (W ∩ ⋃ b ∈ S', U b) Set.inter_subset_left (fun w => ⟨fun h => ⟨w.2, h⟩, fun h => h.2⟩)
          (ih _ (hW_open.inter (isOpen_biUnion fun b _ => hU_open b)) Set.inter_subset_right))
        (htr (P ∩ Q) (W ∩ U a ∩ ⋃ b ∈ S', U b) (Set.inter_subset_left.trans Set.inter_subset_left)
          (fun w => ⟨fun ⟨h1, h2⟩ => ⟨⟨w.2, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩)
          (hlocal a _ (Set.inter_subset_left.trans Set.inter_subset_right)))
  let eB : B ≃ₜ ↥(Set.univ : Set B) := (Homeomorph.Set.univ B).symm
  let eY : Y ≃ₜ ↥(π ⁻¹' (Set.univ : Set B)) := ⟨⟨fun y => ⟨y, trivial⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩,
    continuous_id.subtype_mk _, continuous_subtype_val⟩
  exact realLerayHirsch_bijective_of_homeo π (rlhSubProj π Set.univ) ξ
    (Mod2CapProduct.cohomologyMap (topSSetMap (mvInclP (P := π ⁻¹' Set.univ))) 1 ξ) eB eY (fun _ => rfl)
    ((topCohomologyMap_id_t (f := ContinuousMap.id Y) (fun _ => rfl) 1 ξ).symm.trans
      (topCohomologyMap_comp_eq_t (f := ⟨eY, eY.continuous⟩) (g := mvInclP (P := π ⁻¹' Set.univ))
        (h := ContinuousMap.id Y) (fun _ => rfl) 1 ξ).symm)
    (n + 1) m (hfin s Set.univ isOpen_univ (by simpa using hs) m)

/-- Concrete non-vacuous sanity check: `realLerayHirsch_bijective` applied to the trivial
`ℝℙ¹`-bundle `ℝℙ¹ × ℝℙ¹ → ℝℙ¹`. -/
theorem realLerayHirsch_rp1_bundle_sanity :
    Function.Bijective (realLerayHirschMap
      (⟨Prod.fst, continuous_fst⟩ : C(RealProjManifold 1 × RealProjManifold 1, RealProjManifold 1))
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 1 (rpGen 1)) 2 1) := by
  let π : C(RealProjManifold 1 × RealProjManifold 1, RealProjManifold 1) := ⟨Prod.fst, continuous_fst⟩
  let e : ↥(π ⁻¹' Set.univ) ≃ₜ ↥(Set.univ : Set (RealProjManifold 1)) × RealProjManifold 1 :=
    ⟨⟨fun p => (⟨p.1.1, trivial⟩, p.1.2), fun q => ⟨(q.1.1, q.2), trivial⟩, fun _ => rfl, fun _ => rfl⟩,
     ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val),
     ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _⟩
  exact realLerayHirsch_bijective π (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 1 (rpGen 1)) 1
    (fun _ => ⟨Set.univ, isOpen_univ, trivial, e, fun _ => rfl,
      topCohomologyMap_comp_eq_t (f := mvInclP (P := π ⁻¹' Set.univ)) (g := ⟨Prod.snd, continuous_snd⟩)
        (h := ⟨fun p => (e p).2, continuous_snd.comp e.continuous⟩) (fun _ => rfl) 1 (rpGen 1)⟩) 1

end SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
