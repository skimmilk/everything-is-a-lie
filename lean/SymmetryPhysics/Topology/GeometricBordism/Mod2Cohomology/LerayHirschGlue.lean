/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.ProjBundleClassRestrict

/-!
# Global Projective Bundle Leray–Hirsch Theorem over `ℤ`

Glues `lerayHirschProd_bijective` over compact bases via Mayer–Vietoris and the Five Lemma over `ℤ`,
yielding `lerayHirsch_bijective` and `lerayHirschEquiv : LerayHirschDom B (n + 1) m ≃ₗ[ℤ] H^m(ℙ(E); ℤ)`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

private lemma intTopCohomologyMap_comp_eq_g2 {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopCohomology Z k) :
    intTopCohomologyMap f k (intTopCohomologyMap g k x) = intTopCohomologyMap h k x :=
  Quotient.inductionOn' x fun α => congrArg (intCohomologyMk _ k) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))

private def lhHomeoEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (k : ℕ) : IntTopCohomology Y k ≃ₗ[ℤ] IntTopCohomology X k :=
  LinearEquiv.ofLinearMap (intTopCohomologyMap ⟨e, e.continuous⟩ k)
    (intTopCohomologyMap ⟨e.symm, e.symm.continuous⟩ k)
    (LinearMap.ext fun x => (intTopCohomologyMap_comp_eq_g2 (f := ⟨e, e.continuous⟩) (g := ⟨e.symm, e.symm.continuous⟩)
      (h := ContinuousMap.id _) (fun y => e.symm_apply_apply y) k x).trans (Quotient.inductionOn' x fun _ => rfl))
    (LinearMap.ext fun x => (intTopCohomologyMap_comp_eq_g2 (f := ⟨e.symm, e.symm.continuous⟩) (g := ⟨e, e.continuous⟩)
      (h := ContinuousMap.id _) (fun y => e.apply_symm_apply y) k x).trans (Quotient.inductionOn' x fun _ => rfl))

private lemma intTopRelCohomologyEmptyEquiv_nat {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (k : ℕ) (u : IntTopRelCohomology Y ∅ k) :
    intTopCohomologyMap f k (intTopRelCohomologyEmptyEquiv Y k u) =
      intTopRelCohomologyEmptyEquiv X k (intTopRelCohomologyMap (A := ∅) (B := ∅) f (fun _ h => h) k u) :=
  Quotient.inductionOn' u fun α => by
    change intTopCohomologyMap f k (intTopRelCohomologyEmptyEquiv Y k (intRelCohomologyMk _ _ k α)) =
      intTopRelCohomologyEmptyEquiv X k (intRelCohomologyMk _ _ k _)
    simp only [intTopRelCohomologyEmptyEquiv, LinearEquiv.trans_apply, intRelCohomologySubCast_mk]; rfl

private lemma intTopRelCohomologyEmptyEquiv_cup {Z : Type} [TopologicalSpace Z] {a b : ℕ}
    (x : IntTopCohomology Z a) (y : IntTopCohomology Z b) :
    intTopRelCohomologyEmptyEquiv Z (a + b)
      (intCupRelRight (topSSet Z) (subspaceSubcomplex Z ∅) x ((intTopRelCohomologyEmptyEquiv Z b).symm y)) =
      intCup (topSSet Z) x y := by
  rw [← (intTopRelCohomologyEmptyEquiv Z b).apply_symm_apply y]
  generalize (intTopRelCohomologyEmptyEquiv Z b).symm y = u
  rw [(intTopRelCohomologyEmptyEquiv Z b).symm_apply_apply]
  exact Quotient.inductionOn₂' x u fun α β => by
    change intTopRelCohomologyEmptyEquiv Z (a + b)
      (intCupRelRight _ _ (intCohomologyMk _ a α) (intRelCohomologyMk _ _ b β)) =
      intCup _ (intCohomologyMk _ a α) (intTopRelCohomologyEmptyEquiv Z b (intRelCohomologyMk _ _ b β))
    rw [intCupRelRight_mk]
    simp only [intTopRelCohomologyEmptyEquiv, LinearEquiv.trans_apply, intRelCohomologySubCast_mk]
    exact (intCup_mk _ α ⟨β.1, β.2.2⟩).symm

private def absMvRestr {Z : Type} [TopologicalSpace Z] (U V : Set Z) (k : ℕ) :
    IntTopCohomology Z k →ₗ[ℤ] IntTopCohomology ↥U k × IntTopCohomology ↥V k :=
  LinearMap.prod (intTopCohomologyMap (intMvInclP (P := U)) k) (intTopCohomologyMap (intMvInclQ (Q := V)) k)

private def absMvDiff {Z : Type} [TopologicalSpace Z] (U V : Set Z) (k : ℕ) :
    IntTopCohomology ↥U k × IntTopCohomology ↥V k →ₗ[ℤ] IntTopCohomology ↥(U ∩ V) k :=
  (intTopCohomologyMap (intMvInterP (P := U) (Q := V)) k).comp (LinearMap.fst ℤ _ _) -
    (intTopCohomologyMap (intMvInterQ (P := U) (Q := V)) k).comp (LinearMap.snd ℤ _ _)

private def intTopMvDelta {Y : Type} [TopologicalSpace Y] {P Q : Set Y}
    (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (k : ℕ) :
    IntTopCohomology ↥(P ∩ Q) k →ₗ[ℤ] IntTopCohomology Y (k + 1) :=
  (intTopRelCohomologyEmptyEquiv Y (k + 1)).toLinearMap.comp
    ((intMvDelta hP hQ hPQ ∅ k).comp ((intTopRelCohomologyEmptyEquiv ↥(P ∩ Q) k).symm.toLinearMap))

private lemma absMvRestr_eq {Z : Type} [TopologicalSpace Z] (U V : Set Z) (k : ℕ) (x : IntTopCohomology Z k) :
    absMvRestr U V k x =
      (intTopRelCohomologyEmptyEquiv ↥U k (intMvRestr (P := U) (Q := V) ∅ k ((intTopRelCohomologyEmptyEquiv Z k).symm x)).1,
       intTopRelCohomologyEmptyEquiv ↥V k (intMvRestr (P := U) (Q := V) ∅ k ((intTopRelCohomologyEmptyEquiv Z k).symm x)).2) := by
  let u := (intTopRelCohomologyEmptyEquiv Z k).symm x
  have hx : x = intTopRelCohomologyEmptyEquiv Z k u := ((intTopRelCohomologyEmptyEquiv Z k).apply_symm_apply x).symm
  rw [hx, (intTopRelCohomologyEmptyEquiv Z k).symm_apply_apply]
  exact Prod.ext (intTopRelCohomologyEmptyEquiv_nat (intMvInclP (P := U)) k u)
    (intTopRelCohomologyEmptyEquiv_nat (intMvInclQ (Q := V)) k u)

private lemma absMvDiff_eq {Z : Type} [TopologicalSpace Z] (U V : Set Z) (k : ℕ)
    (a : IntTopCohomology ↥U k) (b : IntTopCohomology ↥V k) :
    absMvDiff U V k (a, b) = intTopRelCohomologyEmptyEquiv ↥(U ∩ V) k
      (intMvDiff (P := U) (Q := V) ∅ k ((intTopRelCohomologyEmptyEquiv ↥U k).symm a, (intTopRelCohomologyEmptyEquiv ↥V k).symm b)) := by
  let u := (intTopRelCohomologyEmptyEquiv ↥U k).symm a
  let v := (intTopRelCohomologyEmptyEquiv ↥V k).symm b
  have ha : a = intTopRelCohomologyEmptyEquiv ↥U k u := ((intTopRelCohomologyEmptyEquiv ↥U k).apply_symm_apply a).symm
  have hb : b = intTopRelCohomologyEmptyEquiv ↥V k v := ((intTopRelCohomologyEmptyEquiv ↥V k).apply_symm_apply b).symm
  rw [ha, hb, (intTopRelCohomologyEmptyEquiv ↥U k).symm_apply_apply, (intTopRelCohomologyEmptyEquiv ↥V k).symm_apply_apply]
  change intTopCohomologyMap (intMvInterP (P := U) (Q := V)) k (intTopRelCohomologyEmptyEquiv ↥U k u) -
      intTopCohomologyMap (intMvInterQ (P := U) (Q := V)) k (intTopRelCohomologyEmptyEquiv ↥V k v) = _
  rw [intTopRelCohomologyEmptyEquiv_nat (intMvInterP (P := U) (Q := V)) k u,
    intTopRelCohomologyEmptyEquiv_nat (intMvInterQ (P := U) (Q := V)) k v, ← map_sub]; rfl

private lemma absMv_inj0 {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) : Function.Injective (absMvRestr U V 0) := fun a b hab => by
  apply (intTopRelCohomologyEmptyEquiv Z 0).symm.injective
  apply intMvRestr_zero_inj hU hV hUV ∅
  have ha := absMvRestr_eq U V 0 a; have hb := absMvRestr_eq U V 0 b; rw [hab] at ha
  exact Prod.ext ((intTopRelCohomologyEmptyEquiv ↥U 0).injective (congrArg Prod.fst (ha.symm.trans hb)))
    ((intTopRelCohomologyEmptyEquiv ↥V 0).injective (congrArg Prod.snd (ha.symm.trans hb)))

private lemma absMv_exact_prod {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ) :
    LinearMap.ker (absMvDiff U V k) = LinearMap.range (absMvRestr U V k) := by
  let eU : IntTopRelCohomology ↥U (Subtype.val ⁻¹' (∅ : Set Z)) k ≃ₗ[ℤ] IntTopCohomology ↥U k := intTopRelCohomologyEmptyEquiv ↥U k
  let eV : IntTopRelCohomology ↥V (Subtype.val ⁻¹' (∅ : Set Z)) k ≃ₗ[ℤ] IntTopCohomology ↥V k := intTopRelCohomologyEmptyEquiv ↥V k
  let eI : IntTopRelCohomology ↥(U ∩ V) (Subtype.val ⁻¹' (∅ : Set Z)) k ≃ₗ[ℤ] IntTopCohomology ↥(U ∩ V) k := intTopRelCohomologyEmptyEquiv ↥(U ∩ V) k
  ext ⟨a, b⟩; rw [LinearMap.mem_ker, LinearMap.mem_range, absMvDiff_eq, eI.map_eq_zero_iff]
  change (eU.symm a, eV.symm b) ∈ LinearMap.ker (intMvDiff (P := U) (Q := V) ∅ k) ↔ _
  rw [intMv_exact_at_prod hU hV hUV ∅ k, LinearMap.mem_range]
  exact ⟨fun ⟨u, hu⟩ => ⟨intTopRelCohomologyEmptyEquiv Z k u, by
      rw [absMvRestr_eq, (intTopRelCohomologyEmptyEquiv Z k).symm_apply_apply, hu]; exact Prod.ext (eU.apply_symm_apply a) (eV.apply_symm_apply b)⟩,
    fun ⟨x, hx⟩ => ⟨(intTopRelCohomologyEmptyEquiv Z k).symm x, by
      have h := absMvRestr_eq U V k x; rw [hx] at h
      exact Prod.ext (eU.injective ((congrArg Prod.fst h).symm.trans (eU.apply_symm_apply a).symm))
        (eV.injective ((congrArg Prod.snd h).symm.trans (eV.apply_symm_apply b).symm))⟩⟩

private lemma absMv_exact_inter {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ) :
    LinearMap.ker (intTopMvDelta hU hV hUV k) = LinearMap.range (absMvDiff U V k) := by
  let eU : IntTopRelCohomology ↥U (Subtype.val ⁻¹' (∅ : Set Z)) k ≃ₗ[ℤ] IntTopCohomology ↥U k := intTopRelCohomologyEmptyEquiv ↥U k
  let eV : IntTopRelCohomology ↥V (Subtype.val ⁻¹' (∅ : Set Z)) k ≃ₗ[ℤ] IntTopCohomology ↥V k := intTopRelCohomologyEmptyEquiv ↥V k
  let eI : IntTopRelCohomology ↥(U ∩ V) (Subtype.val ⁻¹' (∅ : Set Z)) k ≃ₗ[ℤ] IntTopCohomology ↥(U ∩ V) k := intTopRelCohomologyEmptyEquiv ↥(U ∩ V) k
  ext z; rw [LinearMap.mem_ker, LinearMap.mem_range]
  change intTopRelCohomologyEmptyEquiv Z (k + 1) (intMvDelta hU hV hUV ∅ k (eI.symm z)) = 0 ↔ _
  rw [(intTopRelCohomologyEmptyEquiv Z (k + 1)).map_eq_zero_iff]
  change eI.symm z ∈ LinearMap.ker (intMvDelta hU hV hUV ∅ k) ↔ _
  rw [intMv_exact_at_inter hU hV hUV ∅ k, LinearMap.mem_range]
  exact ⟨fun ⟨⟨u, v⟩, huv⟩ => ⟨(eU u, eV v), by rw [absMvDiff_eq, eU.symm_apply_apply, eV.symm_apply_apply, huv, eI.apply_symm_apply]⟩,
    fun ⟨⟨a, b⟩, hab⟩ => ⟨(eU.symm a, eV.symm b), eI.injective (by rw [eI.apply_symm_apply, ← absMvDiff_eq]; exact hab)⟩⟩

private lemma absMv_exact_union {Z : Type} [TopologicalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ) :
    LinearMap.ker (absMvRestr U V (k + 1)) = LinearMap.range (intTopMvDelta hU hV hUV k) := by
  let eU : IntTopRelCohomology ↥U (Subtype.val ⁻¹' (∅ : Set Z)) (k + 1) ≃ₗ[ℤ] IntTopCohomology ↥U (k + 1) := intTopRelCohomologyEmptyEquiv ↥U (k + 1)
  let eV : IntTopRelCohomology ↥V (Subtype.val ⁻¹' (∅ : Set Z)) (k + 1) ≃ₗ[ℤ] IntTopCohomology ↥V (k + 1) := intTopRelCohomologyEmptyEquiv ↥V (k + 1)
  let eI : IntTopRelCohomology ↥(U ∩ V) (Subtype.val ⁻¹' (∅ : Set Z)) k ≃ₗ[ℤ] IntTopCohomology ↥(U ∩ V) k := intTopRelCohomologyEmptyEquiv ↥(U ∩ V) k
  ext y; rw [LinearMap.mem_ker, LinearMap.mem_range]
  have hker : absMvRestr U V (k + 1) y = 0 ↔
      (intTopRelCohomologyEmptyEquiv Z (k + 1)).symm y ∈ LinearMap.ker (intMvRestr (P := U) (Q := V) ∅ (k + 1)) := by
    rw [LinearMap.mem_ker, absMvRestr_eq]; constructor
    · intro h; exact Prod.ext (eU.injective ((congrArg Prod.fst h).trans (map_zero eU).symm))
        (eV.injective ((congrArg Prod.snd h).trans (map_zero eV).symm))
    · intro h; rw [h, Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]; rfl
  rw [hker, intMv_exact_at_union hU hV hUV ∅ k, LinearMap.mem_range]
  exact ⟨fun ⟨w, hw⟩ => ⟨eI w, by
      change intTopRelCohomologyEmptyEquiv Z (k + 1) (intMvDelta hU hV hUV ∅ k (eI.symm (eI w))) = y
      rw [eI.symm_apply_apply, hw, (intTopRelCohomologyEmptyEquiv Z (k + 1)).apply_symm_apply]⟩,
    fun ⟨z, hz⟩ => ⟨eI.symm z, (intTopRelCohomologyEmptyEquiv Z (k + 1)).injective
      (by rw [(intTopRelCohomologyEmptyEquiv Z (k + 1)).apply_symm_apply]; exact hz)⟩⟩

private lemma absMv_delta_cup {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY]
    {P Q : Set Y} (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (π : C(EY, Y))
    {m r : ℕ} (x : IntTopCohomology ↥(P ∩ Q) m) (y : IntTopCohomology EY r) :
    intCohomologyCast (topSSet EY) (by omega : (m + r) + 1 = (m + 1) + r)
      (intTopMvDelta (hP.preimage π.continuous) (hQ.preimage π.continuous)
        (by rw [← Set.preimage_union, hPQ, Set.preimage_univ]) (m + r)
        (intCup (topSSet ↥(π ⁻¹' P ∩ π ⁻¹' Q))
          (intTopCohomologyMap ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ m x)
          (intTopCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ r y))) =
      intCup (topSSet EY) (intTopCohomologyMap π (m + 1) (intTopMvDelta hP hQ hPQ m x)) y := by
  let PE := π ⁻¹' P; let QE := π ⁻¹' Q
  let eEI : IntTopRelCohomology ↥(PE ∩ QE) (Subtype.val ⁻¹' (∅ : Set EY)) r ≃ₗ[ℤ] IntTopCohomology ↥(PE ∩ QE) r :=
    intTopRelCohomologyEmptyEquiv ↥(PE ∩ QE) r
  let eEImr : IntTopRelCohomology ↥(PE ∩ QE) (Subtype.val ⁻¹' (∅ : Set EY)) (m + r) ≃ₗ[ℤ] IntTopCohomology ↥(PE ∩ QE) (m + r) :=
    intTopRelCohomologyEmptyEquiv ↥(PE ∩ QE) (m + r)
  let ePI : IntTopRelCohomology ↥(P ∩ Q) (Subtype.val ⁻¹' (∅ : Set Y)) m ≃ₗ[ℤ] IntTopCohomology ↥(P ∩ Q) m :=
    intTopRelCohomologyEmptyEquiv ↥(P ∩ Q) m
  have hd := congrArg (intTopRelCohomologyEmptyEquiv EY ((m + 1) + r))
    (intMvDelta_cupRelRight hP hQ hPQ π ∅ ((intTopRelCohomologyEmptyEquiv EY r).symm y) (ePI.symm x))
  have hcast_e : ∀ {a b : ℕ} (h : a = b) (u : IntTopRelCohomology EY ∅ a),
      intTopRelCohomologyEmptyEquiv EY b (intRelCohomologyCast (topSSet EY) (subspaceSubcomplex EY ∅) h u) =
        intCohomologyCast (topSSet EY) h (intTopRelCohomologyEmptyEquiv EY a u) := by rintro _ _ rfl _; rfl
  rw [hcast_e, intTopRelCohomologyEmptyEquiv_cup, ePI.apply_symm_apply] at hd
  have hyI : intTopRelCohomologyMap (A := Subtype.val ⁻¹' (∅ : Set EY)) (B := ∅) ⟨Subtype.val, continuous_subtype_val⟩
      (fun _ h => Set.mem_preimage.mp h) r ((intTopRelCohomologyEmptyEquiv EY r).symm y) =
      eEI.symm (intTopCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ r y) := by
    apply eEI.injective; rw [eEI.apply_symm_apply]
    exact (intTopRelCohomologyEmptyEquiv_nat (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(PE ∩ QE), EY)) r _).symm.trans
      (congrArg (intTopCohomologyMap _ r) ((intTopRelCohomologyEmptyEquiv EY r).apply_symm_apply y))
  rw [hyI] at hd
  have hcupL : intCupRelRight (topSSet ↥(PE ∩ QE)) (subspaceSubcomplex _ (Subtype.val ⁻¹' (∅ : Set EY)))
      (intTopCohomologyMap ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ m x)
      (eEI.symm (intTopCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ r y)) =
      eEImr.symm (intCup (topSSet ↥(PE ∩ QE))
        (intTopCohomologyMap ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ m x)
        (intTopCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ r y)) :=
    eEImr.injective ((intTopRelCohomologyEmptyEquiv_cup _ _).trans (eEImr.apply_symm_apply _).symm)
  rw [hcupL] at hd; exact hd

private def lhSubProj {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY] (π : C(EY, Y)) (U : Set Y) :
    C(↥(π ⁻¹' U), ↥U) :=
  ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩

private def lerayHirschMvRestr {Y : Type} [TopologicalSpace Y] (P Q : Set Y) (r m : ℕ) :
    LerayHirschDom Y r m →ₗ[ℤ] LerayHirschDom ↥P r m × LerayHirschDom ↥Q r m where
  toFun c := (fun i => intTopCohomologyMap (intMvInclP (P := P)) _ (c i),
    fun i => intTopCohomologyMap (intMvInclQ (Q := Q)) _ (c i))
  map_add' _ _ := Prod.ext (funext fun _ => map_add _ _ _) (funext fun _ => map_add _ _ _)
  map_smul' a c := Prod.ext (funext fun i => (intTopCohomologyMap (intMvInclP (P := P)) _).map_smul a (c i))
    (funext fun i => (intTopCohomologyMap (intMvInclQ (Q := Q)) _).map_smul a (c i))

private def lerayHirschMvDiff {Y : Type} [TopologicalSpace Y] (P Q : Set Y) (r m : ℕ) :
    LerayHirschDom ↥P r m × LerayHirschDom ↥Q r m →ₗ[ℤ] LerayHirschDom ↥(P ∩ Q) r m where
  toFun xy i := intTopCohomologyMap (intMvInterP (P := P) (Q := Q)) _ (xy.1 i) -
    intTopCohomologyMap (intMvInterQ (P := P) (Q := Q)) _ (xy.2 i)
  map_add' _ _ := funext fun _ => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; abel
  map_smul' a xy := funext fun i => by
    have h1 := (intTopCohomologyMap (intMvInterP (P := P) (Q := Q)) (m - 2 * i.1.1)).map_smul a (xy.1 i)
    have h2 := (intTopCohomologyMap (intMvInterQ (P := P) (Q := Q)) (m - 2 * i.1.1)).map_smul a (xy.2 i)
    exact (congrArg₂ (· - ·) h1 h2).trans (smul_sub a _ _).symm

private def lerayHirschMvDelta {Y : Type} [TopologicalSpace Y] {P Q : Set Y}
    (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ) (r m : ℕ) :
    LerayHirschDom ↥(P ∩ Q) r m →ₗ[ℤ] LerayHirschDom Y r (m + 1) where
  toFun z i :=
    if hle : 2 * i.1.1 ≤ m then
      intCohomologyCast (topSSet Y) (by omega : m - 2 * i.1.1 + 1 = m + 1 - 2 * i.1.1)
        (intTopMvDelta hP hQ hPQ (m - 2 * i.1.1) (z ⟨i.1, hle⟩))
    else 0
  map_add' _ _ := funext fun i => by
    by_cases hle : 2 * i.1.1 ≤ m
    · simp only [hle, ↓reduceDIte, Pi.add_apply, map_add]
    · simp only [hle, ↓reduceDIte, Pi.add_apply, add_zero]
  map_smul' a z := funext fun i => by
    by_cases hle : 2 * i.1.1 ≤ m
    · simp only [hle, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
      have h1 := (intTopMvDelta hP hQ hPQ (m - 2 * i.1.1)).map_smul a (z ⟨i.1, hle⟩)
      have h2 := (intCohomologyCast (topSSet Y) (by omega : m - 2 * i.1.1 + 1 = m + 1 - 2 * i.1.1)).map_smul a
        (intTopMvDelta hP hQ hPQ (m - 2 * i.1.1) (z ⟨i.1, hle⟩))
      exact (congrArg _ h1).trans h2
    · simp only [hle, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]; exact (smul_zero a).symm

/-- **Mayer–Vietoris Five Lemma for `lerayHirschMap`:** if `lerayHirschMap` is bijective over
open `P`, `Q`, and `P ∩ Q` (with `P ∪ Q = univ`), then it is bijective over `Y`. -/
lemma lerayHirschMvBijective {Y EY : Type} [TopologicalSpace Y] [TopologicalSpace EY]
    {P Q : Set Y} (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ∪ Q = Set.univ)
    (π : C(EY, Y)) (t : IntTopCohomology EY 2) (r : ℕ)
    (hP_bij : ∀ m, Function.Bijective (lerayHirschMap (lhSubProj π P) (intTopCohomologyMap (intMvInclP (P := π ⁻¹' P)) 2 t) r m))
    (hQ_bij : ∀ m, Function.Bijective (lerayHirschMap (lhSubProj π Q) (intTopCohomologyMap (intMvInclQ (Q := π ⁻¹' Q)) 2 t) r m))
    (hI_bij : ∀ m, Function.Bijective (lerayHirschMap
      (⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥(π ⁻¹' P ∩ π ⁻¹' Q), ↥(P ∩ Q)))
      (intTopCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ 2 t) r m)) :
    ∀ m, Function.Bijective (lerayHirschMap π t r m) := by
  let PE := π ⁻¹' P; let QE := π ⁻¹' Q
  have hPE : IsOpen PE := hP.preimage π.continuous; have hQE : IsOpen QE := hQ.preimage π.continuous
  have hPQE : PE ∪ QE = Set.univ := by rw [← Set.preimage_union, hPQ, Set.preimage_univ]
  let πI : C(↥(PE ∩ QE), ↥(P ∩ Q)) := ⟨fun p => ⟨π p.1, p.2⟩, (π.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let tP := intTopCohomologyMap (intMvInclP (P := PE)) 2 t
  let tQ := intTopCohomologyMap (intMvInclQ (Q := QE)) 2 t
  let tI := intTopCohomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(PE ∩ QE), EY)) 2 t
  let ΦY (k : ℕ) := lerayHirschMap π t r k
  let ΦP (k : ℕ) := lerayHirschMap (lhSubProj π P) tP r k
  let ΦQ (k : ℕ) := lerayHirschMap (lhSubProj π Q) tQ r k
  let ΦPQ (k : ℕ) := LinearMap.prodMap (ΦP k) (ΦQ k)
  let ΦI (k : ℕ) := lerayHirschMap πI tI r k
  have hΦPQ_bij : ∀ k, Function.Bijective (ΦPQ k) := fun k =>
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h => Prod.ext ((hP_bij k).1 (congrArg Prod.fst h)) ((hQ_bij k).1 (congrArg Prod.snd h)),
     fun ⟨a, b⟩ => let ⟨x, hx⟩ := (hP_bij k).2 a; let ⟨y, hy⟩ := (hQ_bij k).2 b; ⟨(x, y), Prod.ext hx hy⟩⟩
  have hcast_nat : ∀ {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (f : C(X, Z)) {a b : ℕ} (h : a = b) (x : IntTopCohomology Z a),
      intTopCohomologyMap f b (intCohomologyCast (topSSet Z) h x) = intCohomologyCast (topSSet X) h (intTopCohomologyMap f a x) := by
    rintro _ _ _ _ _ _ _ rfl _; rfl
  have hsq1 : ∀ k c, absMvRestr PE QE k (ΦY k c) = ΦPQ k (lerayHirschMvRestr P Q r k c) := fun k c => by
    refine Prod.ext ?_ ?_
    · change intTopCohomologyMap (intMvInclP (P := PE)) k (ΦY k c) = ΦP k (lerayHirschMvRestr P Q r k c).1
      simp only [ΦY, ΦP, lerayHirschMap, lerayHirschMvRestr, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcast_nat, intTopCohomologyMap_intCup, intTopCohomologyMap_intCupPow2]
      have hπ : intTopCohomologyMap (intMvInclP (P := PE)) (k - 2 * i.1.1) (intTopCohomologyMap π (k - 2 * i.1.1) (c i)) =
          intTopCohomologyMap (lhSubProj π P) (k - 2 * i.1.1) (intTopCohomologyMap (intMvInclP (P := P)) (k - 2 * i.1.1) (c i)) :=
        (intTopCohomologyMap_comp_eq_g2 (f := intMvInclP (P := PE)) (g := π) (h := π.comp (intMvInclP (P := PE))) (fun _ => rfl) _ _).trans
          (intTopCohomologyMap_comp_eq_g2 (f := lhSubProj π P) (g := intMvInclP (P := P)) (h := π.comp (intMvInclP (P := PE))) (fun _ => rfl) _ _).symm
      rw [hπ]
    · change intTopCohomologyMap (intMvInclQ (Q := QE)) k (ΦY k c) = ΦQ k (lerayHirschMvRestr P Q r k c).2
      simp only [ΦY, ΦQ, lerayHirschMap, lerayHirschMvRestr, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcast_nat, intTopCohomologyMap_intCup, intTopCohomologyMap_intCupPow2]
      have hπ : intTopCohomologyMap (intMvInclQ (Q := QE)) (k - 2 * i.1.1) (intTopCohomologyMap π (k - 2 * i.1.1) (c i)) =
          intTopCohomologyMap (lhSubProj π Q) (k - 2 * i.1.1) (intTopCohomologyMap (intMvInclQ (Q := Q)) (k - 2 * i.1.1) (c i)) :=
        (intTopCohomologyMap_comp_eq_g2 (f := intMvInclQ (Q := QE)) (g := π) (h := π.comp (intMvInclQ (Q := QE))) (fun _ => rfl) _ _).trans
          (intTopCohomologyMap_comp_eq_g2 (f := lhSubProj π Q) (g := intMvInclQ (Q := Q)) (h := π.comp (intMvInclQ (Q := QE))) (fun _ => rfl) _ _).symm
      rw [hπ]
  have hsq2 : ∀ k xy, absMvDiff PE QE k (ΦPQ k xy) = ΦI k (lerayHirschMvDiff P Q r k xy) := fun k ⟨x, y⟩ => by
    simp only [absMvDiff, ΦPQ, ΦP, ΦQ, ΦI, lerayHirschMap, lerayHirschMvDiff, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.prodMap_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcast_nat, hcast_nat, intTopCohomologyMap_intCup, intTopCohomologyMap_intCup,
      intTopCohomologyMap_intCupPow2, intTopCohomologyMap_intCupPow2]
    have ht1 : intTopCohomologyMap (intMvInterP (P := PE) (Q := QE)) 2 tP = tI := intTopCohomologyMap_comp_eq_g2 (fun _ => rfl) 2 t
    have ht2 : intTopCohomologyMap (intMvInterQ (P := PE) (Q := QE)) 2 tQ = tI := intTopCohomologyMap_comp_eq_g2 (fun _ => rfl) 2 t
    have hx1 : intTopCohomologyMap (intMvInterP (P := PE) (Q := QE)) (k - 2 * i.1.1) (intTopCohomologyMap (lhSubProj π P) _ (x i)) =
        intTopCohomologyMap πI _ (intTopCohomologyMap (intMvInterP (P := P) (Q := Q)) _ (x i)) :=
      (intTopCohomologyMap_comp_eq_g2 (h := (intMvInterP (P := P) (Q := Q)).comp πI) (fun _ => rfl) _ _).trans
        (intTopCohomologyMap_comp_eq_g2 (h := (intMvInterP (P := P) (Q := Q)).comp πI) (fun _ => rfl) _ _).symm
    have hy1 : intTopCohomologyMap (intMvInterQ (P := PE) (Q := QE)) (k - 2 * i.1.1) (intTopCohomologyMap (lhSubProj π Q) _ (y i)) =
        intTopCohomologyMap πI _ (intTopCohomologyMap (intMvInterQ (P := P) (Q := Q)) _ (y i)) :=
      (intTopCohomologyMap_comp_eq_g2 (h := (intMvInterQ (P := P) (Q := Q)).comp πI) (fun _ => rfl) _ _).trans
        (intTopCohomologyMap_comp_eq_g2 (h := (intMvInterQ (P := P) (Q := Q)).comp πI) (fun _ => rfl) _ _).symm
    rw [ht1, ht2, hx1, hy1, ← map_sub, ← LinearMap.sub_apply, ← map_sub, ← map_sub]
  have hsq_delta : ∀ k z, intTopMvDelta hPE hQE hPQE k (ΦI k z) = ΦY (k + 1) (lerayHirschMvDelta hP hQ hPQ r k z) := fun k z => by
    simp only [ΦI, ΦY, lerayHirschMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    refine (Finset.sum_subset (s₁ := Finset.univ.filter fun i : {i : Fin r // 2 * i.1 ≤ k + 1} => 2 * i.1.1 ≤ k)
      (Finset.subset_univ _) fun i _ hnot => ?_).symm.trans ?_ |>.symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      simp only [lerayHirschMvDelta, LinearMap.coe_mk, AddHom.coe_mk, hnot, ↓reduceDIte, map_zero, LinearMap.zero_apply]
    · refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg (fun p : {i : Fin r // 2 * i.1 ≤ k} => p.1) h))
        (fun b _ => ⟨⟨b.1, Nat.le_succ_of_le b.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
        (fun i hi => ?_)
      have hle : 2 * i.1.1 ≤ k := (Finset.mem_filter.mp hi).2
      simp only [lerayHirschMvDelta, LinearMap.coe_mk, AddHom.coe_mk, hle, ↓reduceDIte]
      have hδ_cast : ∀ {a b : ℕ} (h : a = b) (x : IntTopCohomology ↥(PE ∩ QE) a),
          intTopMvDelta hPE hQE hPQE b (intCohomologyCast (topSSet _) h x) =
            intCohomologyCast (topSSet EY) (congrArg (· + 1) h) (intTopMvDelta hPE hQE hPQE a x) := by rintro _ _ rfl _; rfl
      have hcast_comp : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : IntTopCohomology EY a),
          intCohomologyCast (topSSet EY) h2 (intCohomologyCast (topSSet EY) h1 x) =
            intCohomologyCast (topSSet EY) (h1.trans h2) x := by rintro _ _ _ rfl rfl _; rfl
      have hcup_cast : ∀ {a b : ℕ} (h : a = b) (x : IntTopCohomology EY a) (y : IntTopCohomology EY (2 * i.1.1)),
          intCup (topSSet EY) (intCohomologyCast (topSSet EY) h x) y =
            intCohomologyCast (topSSet EY) (congrArg (· + 2 * i.1.1) h) (intCup (topSSet EY) x y) := by rintro _ _ rfl _ _; rfl
      rw [hcast_nat, hcup_cast, hcast_comp, hδ_cast, ← intTopCohomologyMap_intCupPow2 (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(PE ∩ QE), EY)) t i.1.1]
      have hstep := congrArg (intCohomologyCast (topSSet EY) (by omega : (k - 2 * i.1.1 + 1) + 2 * i.1.1 = k + 1))
        (absMv_delta_cup hP hQ hPQ π (z ⟨i.1, hle⟩) (intCupPow2 t i.1.1))
      rw [hcast_comp] at hstep; exact hstep.symm
  have habs0 : ∀ {z : ℕ} (_ : z = 0) (x : IntTopCohomology Y z), absMvRestr P Q z x = 0 → x = 0 := by
    rintro _ rfl x hx; exact absMv_inj0 hP hQ hPQ (hx.trans (map_zero _).symm)
  have hY_inj0 : ∀ c : LerayHirschDom Y r 0, lerayHirschMvRestr P Q r 0 c = 0 → c = 0 := fun c hc => funext fun i =>
    habs0 (by omega) (c i) (Prod.ext (congrFun (congrArg Prod.fst hc) i) (congrFun (congrArg Prod.snd hc) i))
  have hD_ex_prod : ∀ k, LinearMap.ker (lerayHirschMvDiff P Q r k) = LinearMap.range (lerayHirschMvRestr P Q r k) := fun k => by
    ext ⟨a, b⟩; rw [LinearMap.mem_ker, LinearMap.mem_range]; constructor
    · intro hab
      have hcomp : ∀ i : {i : Fin r // 2 * i.1 ≤ k}, ∃ x : IntTopCohomology Y (k - 2 * i.1.1),
          absMvRestr P Q (k - 2 * i.1.1) x = (a i, b i) := fun i => by
        have hi : (a i, b i) ∈ LinearMap.ker (absMvDiff P Q (k - 2 * i.1.1)) := congrFun hab i
        rw [absMv_exact_prod hP hQ hPQ _] at hi; exact hi
      exact ⟨fun i => (hcomp i).choose, Prod.ext (funext fun i => congrArg Prod.fst (hcomp i).choose_spec)
        (funext fun i => congrArg Prod.snd (hcomp i).choose_spec)⟩
    · rintro ⟨c, hc⟩; rw [← hc]; funext i
      have hmem : absMvRestr P Q (k - 2 * i.1.1) (c i) ∈ LinearMap.ker (absMvDiff P Q (k - 2 * i.1.1)) := by
        rw [absMv_exact_prod hP hQ hPQ _]; exact ⟨c i, rfl⟩
      exact hmem
  have hD_ex_inter : ∀ k, LinearMap.ker (lerayHirschMvDelta hP hQ hPQ r k) = LinearMap.range (lerayHirschMvDiff P Q r k) := fun k => by
    ext z; rw [LinearMap.mem_ker, LinearMap.mem_range]; constructor
    · intro hz
      have hcomp : ∀ i : {i : Fin r // 2 * i.1 ≤ k}, ∃ ab : IntTopCohomology ↥P (k - 2 * i.1.1) × IntTopCohomology ↥Q (k - 2 * i.1.1),
          absMvDiff P Q (k - 2 * i.1.1) ab = z i := fun i => by
        have hi := congrFun hz ⟨i.1, Nat.le_succ_of_le i.2⟩
        simp only [lerayHirschMvDelta, LinearMap.coe_mk, AddHom.coe_mk, i.2, ↓reduceDIte] at hi
        have hker : z i ∈ LinearMap.ker (intTopMvDelta hP hQ hPQ (k - 2 * i.1.1)) :=
          (intCohomologyCast (topSSet Y) _).injective (hi.trans (map_zero _).symm)
        rw [absMv_exact_inter hP hQ hPQ _] at hker; exact hker
      exact ⟨(fun i => (hcomp i).choose.1, fun i => (hcomp i).choose.2), funext fun i => (hcomp i).choose_spec⟩
    · rintro ⟨⟨a, b⟩, rfl⟩; funext i
      by_cases hle : 2 * i.1.1 ≤ k
      · simp only [lerayHirschMvDelta, lerayHirschMvDiff, LinearMap.coe_mk, AddHom.coe_mk, hle, ↓reduceDIte]
        have hmem : absMvDiff P Q (k - 2 * i.1.1) (a ⟨i.1, hle⟩, b ⟨i.1, hle⟩) ∈ LinearMap.ker (intTopMvDelta hP hQ hPQ (k - 2 * i.1.1)) := by
          rw [absMv_exact_inter hP hQ hPQ _]; exact ⟨_, rfl⟩
        exact (congrArg _ (LinearMap.mem_ker.mp hmem)).trans (map_zero _)
      · simp only [lerayHirschMvDelta, LinearMap.coe_mk, AddHom.coe_mk, hle, ↓reduceDIte]; rfl
  have hD_ex_union : ∀ k, LinearMap.ker (lerayHirschMvRestr P Q r (k + 1)) = LinearMap.range (lerayHirschMvDelta hP hQ hPQ r k) := fun k => by
    ext c; rw [LinearMap.mem_ker, LinearMap.mem_range]; constructor
    · intro hc
      have hcomp : ∀ i : {i : Fin r // 2 * i.1 ≤ k}, ∃ z : IntTopCohomology ↥(P ∩ Q) (k - 2 * i.1.1),
          intCohomologyCast (topSSet Y) (by omega : k - 2 * i.1.1 + 1 = k + 1 - 2 * i.1.1)
            (intTopMvDelta hP hQ hPQ (k - 2 * i.1.1) z) = c ⟨i.1, Nat.le_succ_of_le i.2⟩ := fun i => by
        let c' := intCohomologyCast (topSSet Y) (by omega : k + 1 - 2 * i.1.1 = k - 2 * i.1.1 + 1) (c ⟨i.1, Nat.le_succ_of_le i.2⟩)
        have hP0 : intTopCohomologyMap (intMvInclP (P := P)) _ (c ⟨i.1, Nat.le_succ_of_le i.2⟩) = 0 :=
          congrFun (congrArg Prod.fst hc) ⟨i.1, Nat.le_succ_of_le i.2⟩
        have hQ0 : intTopCohomologyMap (intMvInclQ (Q := Q)) _ (c ⟨i.1, Nat.le_succ_of_le i.2⟩) = 0 :=
          congrFun (congrArg Prod.snd hc) ⟨i.1, Nat.le_succ_of_le i.2⟩
        have hker : c' ∈ LinearMap.ker (absMvRestr P Q (k - 2 * i.1.1 + 1)) := by
          rw [LinearMap.mem_ker]; exact Prod.ext
            (by change intTopCohomologyMap (intMvInclP (P := P)) _ c' = 0; rw [hcast_nat, hP0, map_zero])
            (by change intTopCohomologyMap (intMvInclQ (Q := Q)) _ c' = 0; rw [hcast_nat, hQ0, map_zero])
        rw [absMv_exact_union hP hQ hPQ _] at hker; rcases hker with ⟨z, hz⟩
        refine ⟨z, ?_⟩; rw [hz]
        have hcancel : ∀ {a b : ℕ} (h : a = b) (x : IntTopCohomology Y b),
            intCohomologyCast (topSSet Y) h (intCohomologyCast (topSSet Y) h.symm x) = x := by rintro _ _ rfl _; rfl
        exact hcancel _ _
      refine ⟨fun i => (hcomp i).choose, funext fun i => ?_⟩
      by_cases hle : 2 * i.1.1 ≤ k
      · simp only [lerayHirschMvDelta, LinearMap.coe_mk, AddHom.coe_mk, hle, ↓reduceDIte]; exact (hcomp ⟨i.1, hle⟩).choose_spec
      · simp only [lerayHirschMvDelta, LinearMap.coe_mk, AddHom.coe_mk, hle, ↓reduceDIte]
        have hi2 := i.2
        exact (habs0 (by omega) (c i) (Prod.ext (congrFun (congrArg Prod.fst hc) i) (congrFun (congrArg Prod.snd hc) i))).symm
    · rintro ⟨z, rfl⟩
      have hcomp_zero : ∀ i : {i : Fin r // 2 * i.1 ≤ k + 1},
          absMvRestr P Q (k + 1 - 2 * i.1.1) (lerayHirschMvDelta hP hQ hPQ r k z i) = 0 := fun i => by
        by_cases hle : 2 * i.1.1 ≤ k
        · simp only [lerayHirschMvDelta, LinearMap.coe_mk, AddHom.coe_mk, hle, ↓reduceDIte]
          have hmem : intTopMvDelta hP hQ hPQ (k - 2 * i.1.1) (z ⟨i.1, hle⟩) ∈ LinearMap.ker (absMvRestr P Q (k - 2 * i.1.1 + 1)) := by
            rw [absMv_exact_union hP hQ hPQ _]; exact ⟨_, rfl⟩
          have h1 : intTopCohomologyMap (intMvInclP (P := P)) _ (intTopMvDelta hP hQ hPQ (k - 2 * i.1.1) (z ⟨i.1, hle⟩)) = 0 :=
            congrArg Prod.fst (LinearMap.mem_ker.mp hmem)
          have h2 : intTopCohomologyMap (intMvInclQ (Q := Q)) _ (intTopMvDelta hP hQ hPQ (k - 2 * i.1.1) (z ⟨i.1, hle⟩)) = 0 :=
            congrArg Prod.snd (LinearMap.mem_ker.mp hmem)
          exact Prod.ext (by change intTopCohomologyMap _ _ _ = 0; rw [hcast_nat, h1, map_zero])
            (by change intTopCohomologyMap _ _ _ = 0; rw [hcast_nat, h2, map_zero])
        · simp only [lerayHirschMvDelta, LinearMap.coe_mk, AddHom.coe_mk, hle, ↓reduceDIte, map_zero]
      exact Prod.ext (funext fun i => congrArg Prod.fst (hcomp_zero i)) (funext fun i => congrArg Prod.snd (hcomp_zero i))
  intro m; cases m with
  | zero =>
    refine ⟨fun c₁ c₂ hc => sub_eq_zero.mp (hY_inj0 (c₁ - c₂) ((hΦPQ_bij 0).1 (by
      rw [map_zero, ← hsq1 0, map_sub, sub_eq_zero.mpr hc, map_zero]))), fun y => ?_⟩
    obtain ⟨xy, hxy⟩ := (hΦPQ_bij 0).2 (absMvRestr PE QE 0 y)
    have hker : xy ∈ LinearMap.ker (lerayHirschMvDiff P Q r 0) := by
      rw [LinearMap.mem_ker]; apply (hI_bij 0).1; rw [← hsq2 0, hxy, map_zero]
      have h0 : absMvRestr PE QE 0 y ∈ LinearMap.ker (absMvDiff PE QE 0) := by rw [absMv_exact_prod hPE hQE hPQE 0]; exact ⟨y, rfl⟩
      exact h0
    rw [hD_ex_prod 0] at hker; rcases hker with ⟨c, hc⟩
    exact ⟨c, absMv_inj0 hPE hQE hPQE ((hsq1 0 c).trans (by rw [hc, hxy]))⟩
  | succ k =>
    exact fiveLemmaZ
      (lerayHirschMvDiff P Q r k) (lerayHirschMvDelta hP hQ hPQ r k) (lerayHirschMvRestr P Q r (k + 1)) (lerayHirschMvDiff P Q r (k + 1))
      (absMvDiff PE QE k) (intTopMvDelta hPE hQE hPQE k) (absMvRestr PE QE (k + 1)) (absMvDiff PE QE (k + 1))
      (ΦPQ k) (ΦI k) (ΦY (k + 1)) (ΦPQ (k + 1)) (ΦI (k + 1))
      (hsq2 k) (hsq_delta k) (hsq1 (k + 1)) (hsq2 (k + 1))
      (hD_ex_inter k) (hD_ex_union k) (hD_ex_prod (k + 1))
      (absMv_exact_inter hPE hQE hPQE k) (absMv_exact_union hPE hQE hPQE k) (absMv_exact_prod hPE hQE hPQE (k + 1))
      (hΦPQ_bij k) (hI_bij k) (hΦPQ_bij (k + 1)) (hI_bij (k + 1))

private lemma lerayHirsch_bijective_of_homeo {X₁ E₁ X₂ E₂ : Type}
    [TopologicalSpace X₁] [TopologicalSpace E₁] [TopologicalSpace X₂] [TopologicalSpace E₂]
    (π₁ : C(E₁, X₁)) (π₂ : C(E₂, X₂)) (t₁ : IntTopCohomology E₁ 2) (t₂ : IntTopCohomology E₂ 2)
    (eX : X₁ ≃ₜ X₂) (eE : E₁ ≃ₜ E₂) (hπ : ∀ p, π₂ (eE p) = eX (π₁ p))
    (ht : t₁ = intTopCohomologyMap ⟨eE, eE.continuous⟩ 2 t₂) (r m : ℕ)
    (h₂ : Function.Bijective (lerayHirschMap π₂ t₂ r m)) :
    Function.Bijective (lerayHirschMap π₁ t₁ r m) := by
  let eDom : LerayHirschDom X₁ r m ≃ₗ[ℤ] LerayHirschDom X₂ r m :=
    LinearEquiv.piCongrRight fun i => (lhHomeoEquiv eX (m - 2 * i.1.1)).symm
  have hcomp : (lerayHirschMap π₁ t₁ r m : _ → _) =
      lhHomeoEquiv eE m ∘ lerayHirschMap π₂ t₂ r m ∘ eDom := by
    funext c; simp only [Function.comp_apply, lerayHirschMap, LinearMap.coe_mk, AddHom.coe_mk]; rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcast : ∀ {a b : ℕ} (h : a = b) (z : IntTopCohomology E₂ a),
        lhHomeoEquiv eE b (intCohomologyCast (topSSet E₂) h z) =
          intCohomologyCast (topSSet E₁) h (lhHomeoEquiv eE a z) := by rintro _ _ rfl _; rfl
    rw [hcast]
    change _ = intCohomologyCast _ _ (intTopCohomologyMap ⟨eE, eE.continuous⟩ _ (intCup _ _ _))
    rw [intTopCohomologyMap_intCup, intTopCohomologyMap_intCupPow2, ht]
    have hπ_eq : intTopCohomologyMap ⟨eE, eE.continuous⟩ (m - 2 * i.1.1)
        (intTopCohomologyMap π₂ (m - 2 * i.1.1) (intTopCohomologyMap ⟨eX.symm, eX.symm.continuous⟩ (m - 2 * i.1.1) (c i))) =
        intTopCohomologyMap π₁ (m - 2 * i.1.1) (c i) :=
      (intTopCohomologyMap_comp_eq_g2 (f := ⟨eE, eE.continuous⟩) (g := π₂) (h := π₂.comp ⟨eE, eE.continuous⟩) (fun _ => rfl) _ _).trans
        (intTopCohomologyMap_comp_eq_g2 (f := π₂.comp ⟨eE, eE.continuous⟩) (g := ⟨eX.symm, eX.symm.continuous⟩)
          (h := π₁) (fun p => by change eX.symm (π₂ (eE p)) = π₁ p; rw [hπ p, eX.symm_apply_apply]) _ _)
    exact congrArg (intCohomologyCast _ _) (congrArg (fun z => intCup _ z _) hπ_eq.symm)
  rw [hcomp]; exact (lhHomeoEquiv eE m).bijective.comp (h₂.comp eDom.bijective)

/-- **Projective Bundle Leray–Hirsch Theorem over `ℤ`:** for any rank-`(n + 1)` complex vector
bundle `E → B` over a compact base `B` and any `m : ℕ`, `lerayHirschMap` is bijective. -/
theorem lerayHirsch_bijective {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {n : ℕ} (eF : F ≃L[ℂ] (Fin (n + 1) → ℂ)) (m : ℕ) :
    Function.Bijective (lerayHirschMap (projBundleProj F E) (projBundleClass E eF) (n + 1) m) := by
  let π := projBundleProj F E; let tE := projBundleClass E eF
  have hlocal : ∀ (t : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
      [t.IsLinear ℂ] (U : Set B) (_ : U ⊆ t.baseSet) (k : ℕ),
      Function.Bijective (lerayHirschMap (lhSubProj π U) (intTopCohomologyMap (intMvInclP (P := π ⁻¹' U)) 2 tE) (n + 1) k) := by
    intro t _ U hU_sub k
    let eT := projBundleLocalHomeo eF t
    have hproj_eT : ∀ p : ↥(π ⁻¹' t.baseSet), (eT p).1.1 = π p.1 := fun ⟨q, hq⟩ => by
      revert hq; refine Quotient.inductionOn' q fun _ _ => rfl
    have hinv_mem : ∀ q : ↥U × ComplexProjSpace (n + 1), (eT.symm (⟨q.1.1, hU_sub q.1.2⟩, q.2)).1 ∈ π ⁻¹' U := fun q => by
      change π (eT.symm (⟨q.1.1, hU_sub q.1.2⟩, q.2)).1 ∈ U
      rw [(hproj_eT _).symm.trans (congrArg (fun r => r.1.1) (eT.apply_symm_apply (⟨q.1.1, hU_sub q.1.2⟩, q.2)))]; exact q.1.2
    let eU : ↥(π ⁻¹' U) ≃ₜ ↥U × ComplexProjSpace (n + 1) :=
      { toFun := fun p => (⟨π p.1, p.2⟩, (eT ⟨p.1, hU_sub p.2⟩).2),
        invFun := fun q => ⟨(eT.symm (⟨q.1.1, hU_sub q.1.2⟩, q.2)).1, hinv_mem q⟩,
        left_inv := fun p => by
          apply Subtype.ext
          have hp : (⟨π p.1, hU_sub p.2⟩, (eT ⟨p.1, hU_sub p.2⟩).2) = eT ⟨p.1, hU_sub p.2⟩ :=
            Prod.ext (Subtype.ext (hproj_eT ⟨p.1, hU_sub p.2⟩).symm) rfl
          exact congrArg (fun x : ↥(π ⁻¹' t.baseSet) => x.1) ((congrArg eT.symm hp).trans (eT.symm_apply_apply ⟨p.1, hU_sub p.2⟩)),
        right_inv := fun q => by
          refine Prod.ext (Subtype.ext ((hproj_eT _).symm.trans
            (congrArg (fun r => r.1.1) (eT.apply_symm_apply (⟨q.1.1, hU_sub q.1.2⟩, q.2))))) ?_
          exact congrArg (fun r : ↥t.baseSet × ComplexProjSpace (n + 1) => r.2) (eT.apply_symm_apply (⟨q.1.1, hU_sub q.1.2⟩, q.2)),
        continuous_toFun := ((π.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp (eT.continuous.comp (continuous_subtype_val.subtype_mk _))),
        continuous_invFun := (continuous_subtype_val.comp (eT.symm.continuous.comp
          (((continuous_subtype_val.comp continuous_fst).subtype_mk (fun q => hU_sub q.1.2)).prodMk continuous_snd))).subtype_mk hinv_mem }
    exact lerayHirsch_bijective_of_homeo (lhSubProj π U) ⟨Prod.fst, continuous_fst⟩
      (intTopCohomologyMap (intMvInclP (P := π ⁻¹' U)) 2 tE)
      (intTopCohomologyMap ⟨Prod.snd, continuous_snd⟩ 2 (cpHyperplaneClass n))
      (Homeomorph.refl ↥U) eU (fun _ => rfl)
      ((projBundleClass_restrict_triv E eF t U hU_sub).trans
        (intTopCohomologyMap_comp_eq_g2 (f := ⟨eU, eU.continuous⟩) (g := ⟨Prod.snd, continuous_snd⟩)
          (h := ⟨fun p => (eT ⟨p.1, hU_sub p.2⟩).2, continuous_snd.comp (eT.continuous.comp (continuous_subtype_val.subtype_mk _))⟩) (fun _ => rfl) 2 _).symm)
      (n + 1) k (lerayHirschProd_bijective ↥U n k)
  have hcov : Set.univ ⊆ ⋃ b : B, (trivializationAt F E b).baseSet := fun b _ =>
    Set.mem_iUnion.mpr ⟨b, mem_baseSet_trivializationAt F E b⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun b : B => (trivializationAt F E b).baseSet)
    (fun b => (trivializationAt F E b).open_baseSet) hcov
  have hfin : ∀ (S : Finset B) (U : Set B), IsOpen U → U ⊆ ⋃ b ∈ S, (trivializationAt F E b).baseSet →
      ∀ k, Function.Bijective (lerayHirschMap (lhSubProj π U) (intTopCohomologyMap (intMvInclP (P := π ⁻¹' U)) 2 tE) (n + 1) k) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro U _ hU k
      have hemptyU : IsEmpty ↥U := ⟨fun u => by simpa using hU u.2⟩
      have hemptyE : IsEmpty ↥(π ⁻¹' U) := ⟨fun p => hemptyU.false ⟨π p.1, p.2⟩⟩
      have : Subsingleton (LerayHirschDom ↥U (n + 1) k) := ⟨fun a b => funext fun i =>
        Quotient.inductionOn₂' (a i) (b i) fun _ _ => congrArg (intCohomologyMk _ _)
          (Subtype.ext (funext fun σ => False.elim (hemptyU.false (((TopCat.of ↥U).toSSetObjEquiv _ σ) (stdSimplexVertex 0)))))⟩
      have : Subsingleton (IntTopCohomology ↥(π ⁻¹' U) k) := ⟨fun a b =>
        Quotient.inductionOn₂' a b fun _ _ => congrArg (intCohomologyMk _ _)
          (Subtype.ext (funext fun σ => False.elim (hemptyE.false (((TopCat.of ↥(π ⁻¹' U)).toSSetObjEquiv _ σ) (stdSimplexVertex 0)))))⟩
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
    | @insert a S' _ ih =>
      intro U hU_open hU_sub
      let P : Set ↥U := {u | u.1 ∈ (trivializationAt F E a).baseSet}
      let Q : Set ↥U := {u | u.1 ∈ ⋃ b ∈ S', (trivializationAt F E b).baseSet}
      have hP : IsOpen P := (trivializationAt F E a).open_baseSet.preimage continuous_subtype_val
      have hQ : IsOpen Q := (isOpen_biUnion fun b _ => (trivializationAt F E b).open_baseSet).preimage continuous_subtype_val
      have hPQ : P ∪ Q = Set.univ := by
        ext u; simp only [P, Q, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hu := hU_sub u.2; simp only [Finset.mem_insert, Set.mem_iUnion] at hu ⊢
        rcases hu with ⟨b, rfl | hb, hmem⟩
        · exact Or.inl hmem
        · exact Or.inr ⟨b, hb, hmem⟩
      have htransU : ∀ (W : Set ↥U) (W' : Set B) (hW'_sub : W' ⊆ U) (hWW' : ∀ u : ↥U, u ∈ W ↔ u.1 ∈ W'),
          (∀ k, Function.Bijective (lerayHirschMap (lhSubProj π W') (intTopCohomologyMap (intMvInclP (P := π ⁻¹' W')) 2 tE) (n + 1) k)) →
          ∀ k, Function.Bijective (lerayHirschMap
            (⟨fun p => ⟨lhSubProj π U p.1, p.2⟩, ((lhSubProj π U).continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(↥((lhSubProj π U) ⁻¹' W), ↥W))
            (intTopCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ 2 (intTopCohomologyMap (intMvInclP (P := π ⁻¹' U)) 2 tE)) (n + 1) k) := by
        intro W W' hW'_sub hWW' hW'_bij k
        let eW : ↥W ≃ₜ ↥W' := ⟨⟨fun u => ⟨u.1.1, (hWW' u.1).mp u.2⟩, fun b => ⟨⟨b.1, hW'_sub b.2⟩, (hWW' ⟨b.1, hW'_sub b.2⟩).mpr b.2⟩, fun _ => rfl, fun _ => rfl⟩,
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
        let eEW : ↥((lhSubProj π U) ⁻¹' W) ≃ₜ ↥(π ⁻¹' W') := ⟨⟨fun p => ⟨p.1.1, (hWW' ⟨π p.1.1, p.1.2⟩).mp p.2⟩,
          fun p => ⟨⟨p.1, hW'_sub p.2⟩, (hWW' ⟨π p.1, hW'_sub p.2⟩).mpr p.2⟩, fun _ => rfl, fun _ => rfl⟩,
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
        exact lerayHirsch_bijective_of_homeo
          (⟨fun p => ⟨lhSubProj π U p.1, p.2⟩, ((lhSubProj π U).continuous.comp continuous_subtype_val).subtype_mk _⟩)
          (lhSubProj π W')
          (intTopCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩ 2 (intTopCohomologyMap (intMvInclP (P := π ⁻¹' U)) 2 tE))
          (intTopCohomologyMap (intMvInclP (P := π ⁻¹' W')) 2 tE)
          eW eEW (fun _ => rfl)
          ((intTopCohomologyMap_comp_eq_g2 (f := ⟨Subtype.val, continuous_subtype_val⟩) (g := intMvInclP (P := π ⁻¹' U))
            (h := ⟨fun p => p.1.1, continuous_subtype_val.comp continuous_subtype_val⟩) (fun _ => rfl) 2 tE).trans
            (intTopCohomologyMap_comp_eq_g2 (f := ⟨eEW, eEW.continuous⟩) (g := intMvInclP (P := π ⁻¹' W'))
              (h := ⟨fun p => p.1.1, continuous_subtype_val.comp continuous_subtype_val⟩) (fun _ => rfl) 2 tE).symm)
          (n + 1) k (hW'_bij k)
      exact lerayHirschMvBijective hP hQ hPQ (lhSubProj π U) (intTopCohomologyMap (intMvInclP (P := π ⁻¹' U)) 2 tE) (n + 1)
        (htransU P (U ∩ (trivializationAt F E a).baseSet) Set.inter_subset_left (fun u => ⟨fun h => ⟨u.2, h⟩, fun h => h.2⟩)
          (hlocal (trivializationAt F E a) (U ∩ (trivializationAt F E a).baseSet) Set.inter_subset_right))
        (htransU Q (U ∩ ⋃ b ∈ S', (trivializationAt F E b).baseSet) Set.inter_subset_left (fun u => ⟨fun h => ⟨u.2, h⟩, fun h => h.2⟩)
          (ih (U ∩ ⋃ b ∈ S', (trivializationAt F E b).baseSet) (hU_open.inter (isOpen_biUnion fun b _ => (trivializationAt F E b).open_baseSet))
            Set.inter_subset_right))
        (htransU (P ∩ Q) (U ∩ ((trivializationAt F E a).baseSet ∩ ⋃ b ∈ S', (trivializationAt F E b).baseSet)) Set.inter_subset_left
          (fun u => ⟨fun h => ⟨u.2, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩)
          (hlocal (trivializationAt F E a) _ (Set.inter_subset_right.trans Set.inter_subset_left)))
  let eB : B ≃ₜ ↥(Set.univ : Set B) := (Homeomorph.Set.univ B).symm
  let eEB : ComplexProjBundle F E ≃ₜ ↥(π ⁻¹' Set.univ) :=
    ⟨⟨fun p => ⟨p, Set.mem_univ _⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩,
      continuous_id.subtype_mk _, continuous_subtype_val⟩
  have hid : ∀ z : IntTopCohomology (ComplexProjBundle F E) 2,
      intTopCohomologyMap (ContinuousMap.id _) 2 z = z := fun z => Quotient.inductionOn' z fun _ => rfl
  exact lerayHirsch_bijective_of_homeo π (lhSubProj π Set.univ) tE
    (intTopCohomologyMap (intMvInclP (P := π ⁻¹' Set.univ)) 2 tE) eB eEB (fun _ => rfl)
    ((intTopCohomologyMap_comp_eq_g2 (f := ⟨eEB, eEB.continuous⟩) (g := intMvInclP (P := π ⁻¹' Set.univ))
      (h := ContinuousMap.id _) (fun _ => rfl) 2 tE).trans (hid tE)).symm
    (n + 1) m (hfin s Set.univ isOpen_univ hs m)

/-- The Leray–Hirsch `ℤ`-linear equivalence `LerayHirschDom B (n + 1) m ≃ₗ[ℤ] H^m(ℙ(E); ℤ)`. -/
def lerayHirschEquiv {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {n : ℕ} (eF : F ≃L[ℂ] (Fin (n + 1) → ℂ)) (m : ℕ) :
    LerayHirschDom B (n + 1) m ≃ₗ[ℤ] IntTopCohomology (ComplexProjBundle F E) m :=
  LinearEquiv.ofBijective (lerayHirschMap (projBundleProj F E) (projBundleClass E eF) (n + 1) m)
    (lerayHirsch_bijective E eF m)

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
