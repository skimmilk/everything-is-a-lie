/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.CPTopRelClass

/-!
# Product Projective Bundle Leray–Hirsch Theorem over `ℤ`

Proves `lerayHirschProd_bijective`: for every topological space `U` and `n, m : ℕ`,
`lerayHirschMap pr₁ (pr₂^* t_n) (n + 1) m : LerayHirschDom U (n + 1) m →ₗ[ℤ] H^m(U × ℂℙ^n; ℤ)`
is a `ℤ`-linear isomorphism.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

private lemma intTopRelCohomologyMap_comp_eq_lh {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)}
    {hf : Set.MapsTo f A B} {hg : Set.MapsTo g B C} {hh : Set.MapsTo h A C}
    (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopRelCohomology Z C k) :
    intTopRelCohomologyMap f hf k (intTopRelCohomologyMap g hg k x) = intTopRelCohomologyMap h hh k x :=
  Quotient.inductionOn' x fun α => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))

private lemma intTopCohomologyMap_comp_eq_lh {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopCohomology Z k) :
    intTopCohomologyMap f k (intTopCohomologyMap g k x) = intTopCohomologyMap h k x :=
  Quotient.inductionOn' x fun α => congrArg (intCohomologyMk _ k) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))

private def lhSubspaceTopIso (X : Type) [TopologicalSpace X] (A : Set X) :
    ((subspaceSubcomplex X A : (topSSet X).Subcomplex) : SSet.{0}) ≅ topSSet ↥A where
  hom :=
    { app := fun m => TypeCat.ofHom fun σ => ((TopCat.of ↥A).toSSetObjEquiv m).symm
        ⟨fun t => ⟨((TopCat.of X).toSSetObjEquiv m σ.1) t, σ.2 ⟨t, rfl⟩⟩,
          ((TopCat.of X).toSSetObjEquiv m σ.1).continuous.subtype_mk _⟩
      naturality := fun _ _ _ => by ext σ; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; ext t; rfl }
  inv :=
    { app := fun m => TypeCat.ofHom fun τ => ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m τ,
        by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥A).toSSetObjEquiv m τ) t).2⟩
      naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; ext t; rfl }
  hom_inv_id := by ext m σ; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; ext t; rfl
  inv_hom_id := by ext m τ; apply ((TopCat.of ↥A).toSSetObjEquiv m).injective; ext t; rfl

private lemma lhCohomologyMap_bijective_of_iso {S₁ S₂ : SSet.{0}} (e : S₁ ≅ S₂) (n : ℕ) :
    Function.Bijective (intCohomologyMap e.inv n) :=
  Function.bijective_iff_has_inverse.mpr ⟨intCohomologyMap e.hom n,
    fun x => Quotient.inductionOn' x fun α => congrArg (intCohomologyMk S₁ n) (Subtype.ext (funext fun σ =>
      congrArg α.1 (congrFun (congrArg (fun φ => φ.hom) (NatTrans.congr_app e.hom_inv_id _)) σ))),
    fun y => Quotient.inductionOn' y fun α => congrArg (intCohomologyMk S₂ n) (Subtype.ext (funext fun σ =>
      congrArg α.1 (congrFun (congrArg (fun φ => φ.hom) (NatTrans.congr_app e.inv_hom_id _)) σ)))⟩

private lemma intTopRelCohomologyMap_intCupRelRight_lh {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) {p q : ℕ}
    (x : IntTopCohomology Y p) (u : IntTopRelCohomology Y B q) :
    intTopRelCohomologyMap f hf (p + q) (intCupRelRight (topSSet Y) (subspaceSubcomplex Y B) x u) =
      intCupRelRight (topSSet X) (subspaceSubcomplex X A) (intTopCohomologyMap f p x) (intTopRelCohomologyMap f hf q u) :=
  intRelCohomologyMap_intCupRelRight (topSSetMap f)
    (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hf (hσ ⟨t, rfl⟩)) x u

private lemma intRelToAbs_intCupRelRight_lh {X : Type} [TopologicalSpace X] {A : Set X} {p q : ℕ}
    (x : IntTopCohomology X p) (u : IntTopRelCohomology X A q) :
    intRelToAbs (topSSet X) (subspaceSubcomplex X A) (p + q) (intCupRelRight (topSSet X) (subspaceSubcomplex X A) x u) =
      intCup (topSSet X) x (intRelToAbs (topSSet X) (subspaceSubcomplex X A) q u) :=
  Quotient.inductionOn₂' x u fun α β => by
    change intRelToAbs (topSSet X) (subspaceSubcomplex X A) (p + q)
        (intCupRelRight (topSSet X) (subspaceSubcomplex X A) (intCohomologyMk _ _ α) (intRelCohomologyMk _ _ _ β)) =
      intCup (topSSet X) (intCohomologyMk _ _ α) (intCohomologyMk _ _ ⟨β.1, β.2.2⟩)
    rw [intCupRelRight_mk, intCup_mk]; rfl

/-- Direct sum `⨁_{i < r, 2i ≤ m} H^{m - 2i}(X; ℤ)` serving as the Leray–Hirsch domain. -/
abbrev LerayHirschDom (X : Type) [TopologicalSpace X] (r m : ℕ) : Type :=
  ∀ i : {i : Fin r // 2 * i.1 ≤ m}, IntTopCohomology X (m - 2 * i.1)

/-- The Leray–Hirsch `ℤ`-linear map `(c_i) ↦ ∑_i π^* c_i ⌣ t^i`. -/
def lerayHirschMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (π : C(Y, X)) (t : IntTopCohomology Y 2) (r m : ℕ) :
    LerayHirschDom X r m →ₗ[ℤ] IntTopCohomology Y m where
  toFun c := ∑ i : {i : Fin r // 2 * i.1 ≤ m},
    intCohomologyCast (topSSet Y) (Nat.sub_add_cancel i.2)
      (intCup (topSSet Y) (intTopCohomologyMap π (m - 2 * i.1) (c i)) (intCupPow2 t i.1.1))
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' a c := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := (intTopCohomologyMap π (m - 2 * i.1)).map_smul a (c i)
    have h2 := (intCup (topSSet Y) (q := 2 * i.1.1)).map_smul a ((intTopCohomologyMap π (m - 2 * i.1)) (c i))
    have h3 := (intCohomologyCast (topSSet Y) (Nat.sub_add_cancel i.2)).map_smul a
      (((intCup (topSSet Y)) ((intTopCohomologyMap π (m - 2 * i.1)) (c i))) (intCupPow2 t i.1.1))
    exact (congrArg (intCohomologyCast (topSSet Y) (Nat.sub_add_cancel i.2))
      ((congrArg (fun x => intCup (topSSet Y) x (intCupPow2 t i.1.1)) h1).trans
        (congrFun (congrArg DFunLike.coe h2) (intCupPow2 t i.1.1)))).trans h3

/-- Excision isomorphism `H^k(U; ℤ) ≃ₗ[ℤ] H^{k + 2(n+1)}(U × ℂℙ^{n+1}, U × V_0; ℤ)` via `cpTopRelClass n`,
and vanishing of `H^m(U × ℂℙ^{n+1}, U × V_0; ℤ)` for `m < 2(n+1)`. -/
lemma cpProdExcision (U : Type) [TopologicalSpace U] (n : ℕ) :
    (∀ m < 2 * (n + 1), Subsingleton (IntTopRelCohomology (U × ComplexProjSpace (n + 2)) (Set.univ ×ˢ cpOpenV0 n) m)) ∧
    ∀ k : ℕ, Function.Bijective (fun x : IntTopCohomology U k =>
      intCupRelRight (topSSet (U × ComplexProjSpace (n + 2)))
        (subspaceSubcomplex _ (Set.univ ×ˢ cpOpenV0 n))
        (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ k x)
        (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) (2 * (n + 1)) (cpTopRelClass n))) := by
  let Z : Set (U × ComplexProjSpace (n + 2)) := (Set.univ ×ˢ cpOpenU0 n)ᶜ
  have hZ_closed : IsClosed Z := (isOpen_univ.prod (isOpen_cpOpenU0 n)).isClosed_compl
  have hZA : closure Z ⊆ interior (Set.univ ×ˢ cpOpenV0 n) := by
    rw [hZ_closed.closure_eq, (isOpen_univ.prod (isOpen_cpOpenV0 n)).interior_eq]
    intro ⟨u, ℓ⟩ hZ
    have hUV : ℓ ∈ cpOpenU0 n ∪ cpOpenV0 n := by rw [cpOpenU0_union_V0]; exact Set.mem_univ _
    exact ⟨trivial, hUV.resolve_left fun hU => hZ ⟨trivial, hU⟩⟩
  let eExc (m : ℕ) := intTopRelCohomology_excision hZA m
  let e1 : U × (Fin (2 * (n + 1)) → ℝ) ≃ₜ ↥(Zᶜ : Set (U × ComplexProjSpace (n + 2))) :=
    { toFun := fun ⟨u, x⟩ => ⟨(u, cpAffineChart n ((complexHomeoReal2 (n + 1)).symm x)),
        not_not.mpr ⟨trivial, (cpAffineHomeo n ((complexHomeoReal2 (n + 1)).symm x)).2⟩⟩
      invFun := fun ⟨⟨u, ℓ⟩, hℓ⟩ => (u, complexHomeoReal2 (n + 1) ((cpAffineHomeo n).symm ⟨ℓ, (not_not.mp hℓ).2⟩))
      left_inv := fun ⟨u, x⟩ => Prod.ext rfl (by
        have h1 : (cpAffineHomeo n).symm (cpAffineHomeo n ((complexHomeoReal2 (n + 1)).symm x)) = (complexHomeoReal2 (n + 1)).symm x :=
          (cpAffineHomeo n).symm_apply_apply _
        change complexHomeoReal2 (n + 1) ((cpAffineHomeo n).symm (cpAffineHomeo n ((complexHomeoReal2 (n + 1)).symm x))) = x
        rw [h1, (complexHomeoReal2 (n + 1)).apply_symm_apply])
      right_inv := fun ⟨⟨u, ℓ⟩, hℓ⟩ => Subtype.ext (Prod.ext rfl (by
        change (cpAffineHomeo n ((complexHomeoReal2 (n + 1)).symm (complexHomeoReal2 (n + 1) ((cpAffineHomeo n).symm ⟨ℓ, (not_not.mp hℓ).2⟩)))).1 = ℓ
        rw [(complexHomeoReal2 (n + 1)).symm_apply_apply, (cpAffineHomeo n).apply_symm_apply]))
      continuous_toFun := (continuous_fst.prodMk ((cpAffineChart n).continuous.comp
        ((complexHomeoReal2 (n + 1)).symm.continuous.comp continuous_snd))).subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk ((complexHomeoReal2 (n + 1)).continuous.comp
        ((cpAffineHomeo n).symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => (not_not.mp p.2).2))) }
  have he1_nz : ∀ p : U × (Fin (2 * (n + 1)) → ℝ),
      p ∈ (Set.univ ×ˢ finNonzero (2 * (n + 1)) : Set (U × (Fin (2 * (n + 1)) → ℝ))) ↔
      e1 p ∈ (Subtype.val ⁻¹' (Set.univ ×ˢ cpOpenV0 n) : Set ↥(Zᶜ : Set (U × ComplexProjSpace (n + 2)))) := fun ⟨u, x⟩ => by
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
    change x ∈ finNonzero (2 * (n + 1)) ↔ cpAffineChart n ((complexHomeoReal2 (n + 1)).symm x) ∈ cpOpenV0 n
    let w := (complexHomeoReal2 (n + 1)).symm x
    have hwx : x ∈ finNonzero (2 * (n + 1)) ↔ w ∈ complexNonzero (n + 1) := by
      have := complexHomeoReal2_nz (n + 1) w; rw [(complexHomeoReal2 (n + 1)).apply_symm_apply] at this; exact this.symm
    rw [hwx]
    constructor
    · intro hw; have hex : ∃ j : Fin (n + 1), w j ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
      rcases hex with ⟨j, hj⟩; refine Set.mem_iUnion.mpr ⟨j, fun v hv => ?_⟩
      change Quotient.mk (complexProjSetoid (n + 2)) v = Quotient.mk (complexProjSetoid (n + 2)) ⟨Fin.cons (1 : ℂ) w, _⟩ at hv
      rcases Quotient.exact hv with ⟨c, hc⟩; intro h0
      have h := congrFun hc j.succ
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.cons_succ, h0, mul_zero] at h
      exact hj h.symm
    · intro hV h0; rcases Set.mem_iUnion.mp hV with ⟨j, hj⟩
      have h1 := hj ⟨Fin.cons (1 : ℂ) w, fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h (0 : Fin (n + 2)))⟩ rfl
      simp [h0] at h1
  let eTot (m : ℕ) := (eExc m).trans (intTopPairHomeomorphEquiv e1 he1_nz m)
  refine ⟨fun m hm => (eTot m).toEquiv.subsingleton_congr.mpr (intTrivialBundle_relCohomology_lt_subsingleton U (2 * (n + 1)) m hm), fun k => ?_⟩
  have hcompat : ∀ x : IntTopCohomology U k,
      eTot (k + 2 * (n + 1)) (intCupRelRight (topSSet (U × ComplexProjSpace (n + 2)))
        (subspaceSubcomplex _ (Set.univ ×ˢ cpOpenV0 n))
        (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ k x)
        (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) (2 * (n + 1)) (cpTopRelClass n))) =
      intTrivialBundleThomIso U (2 * (n + 1)) k x := fun x => by
    let f1 : C(U × (Fin (2 * (n + 1)) → ℝ), U × ComplexProjSpace (n + 2)) :=
      ⟨fun p => (e1 p).1, continuous_subtype_val.comp e1.continuous⟩
    have hf1_eq : ∀ u, eTot (k + 2 * (n + 1)) u = intTopRelCohomologyMap f1 (fun p hp => (he1_nz p).mp hp) (k + 2 * (n + 1)) u := fun u =>
      Quotient.inductionOn' u fun _ => rfl
    refine (hf1_eq _).trans ((intTopRelCohomologyMap_intCupRelRight_lh f1 (fun p hp => (he1_nz p).mp hp) _ _).trans ?_)
    have hfst : intTopCohomologyMap f1 k (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ k x) =
        intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ k x :=
      intTopCohomologyMap_comp_eq_lh (fun _ => rfl) k x
    have hsnd : intTopRelCohomologyMap f1 (fun p hp => (he1_nz p).mp hp) (2 * (n + 1))
        (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) (2 * (n + 1)) (cpTopRelClass n)) =
        intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) (2 * (n + 1)) (intStdThomClass (2 * (n + 1))) := by
      have hchart_nz : Set.MapsTo (cpAffineChart n) (complexNonzero (n + 1)) (cpOpenV0 n) := fun w hw => by
        have hex : ∃ j : Fin (n + 1), w j ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
        rcases hex with ⟨j, hj⟩; refine Set.mem_iUnion.mpr ⟨j, fun v hv => ?_⟩
        change Quotient.mk (complexProjSetoid (n + 2)) v = Quotient.mk (complexProjSetoid (n + 2)) ⟨Fin.cons (1 : ℂ) w, _⟩ at hv
        rcases Quotient.exact hv with ⟨c, hc⟩; intro h0; have h := congrFun hc j.succ
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.cons_succ, h0, mul_zero] at h; exact hj h.symm
      let g_symm : C(U × (Fin (2 * (n + 1)) → ℝ), Fin (n + 1) → ℂ) :=
        ⟨fun p => (complexHomeoReal2 (n + 1)).symm p.2, (complexHomeoReal2 (n + 1)).symm.continuous.comp continuous_snd⟩
      have hc1 : intTopRelCohomologyMap f1 (fun p hp => (he1_nz p).mp hp) (2 * (n + 1))
          (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) (2 * (n + 1)) (cpTopRelClass n)) =
          intTopRelCohomologyMap g_symm
            (fun p hp => by have := complexHomeoReal2_nz (n + 1) ((complexHomeoReal2 (n + 1)).symm p.2); rw [(complexHomeoReal2 (n + 1)).apply_symm_apply] at this; exact this.mpr hp.2)
            (2 * (n + 1)) (intTopRelCohomologyMap (A := complexNonzero (n + 1)) (B := cpOpenV0 n) (cpAffineChart n) hchart_nz (2 * (n + 1)) (cpTopRelClass n)) :=
        (intTopRelCohomologyMap_comp_eq_lh (h := (cpAffineChart n).comp g_symm)
          (hh := fun p hp => ((he1_nz p).mp hp).2) (fun _ => rfl) (2 * (n + 1)) (cpTopRelClass n)).trans
          (intTopRelCohomologyMap_comp_eq_lh (h := (cpAffineChart n).comp g_symm)
            (hg := hchart_nz) (hh := fun p hp => ((he1_nz p).mp hp).2) (fun _ => rfl) (2 * (n + 1)) (cpTopRelClass n)).symm
      rw [hc1, cpAffineChart_cpTopRelClass n]
      exact intTopRelCohomologyMap_comp_eq_lh (h := ⟨Prod.snd, continuous_snd⟩) (hh := fun _ h => h.2)
        (fun p => (complexHomeoReal2 (n + 1)).apply_symm_apply p.2) (2 * (n + 1)) (intStdThomClass (2 * (n + 1)))
    rw [hfst, hsnd]; rfl
  have hcomp_bij : Function.Bijective ((eTot (k + 2 * (n + 1))) ∘ fun x : IntTopCohomology U k =>
      intCupRelRight (topSSet (U × ComplexProjSpace (n + 2))) (subspaceSubcomplex _ (Set.univ ×ˢ cpOpenV0 n))
        (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ k x)
        (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) (2 * (n + 1)) (cpTopRelClass n))) := by
    have heq : ((eTot (k + 2 * (n + 1))) ∘ _) = intTrivialBundleThomIso U (2 * (n + 1)) k := funext hcompat
    rw [heq]; exact (intTrivialBundleThomIso U (2 * (n + 1)) k).bijective
  exact (Function.Bijective.of_comp_iff' (eTot (k + 2 * (n + 1))).bijective _).mp hcomp_bij

private lemma cpIncl_mem_cpOpenV0 (n : ℕ) (ℓ : ComplexProjSpace (n + 1)) : cpIncl n ℓ ∈ cpOpenV0 n := by
  refine Quotient.inductionOn' ℓ fun ⟨v, hv⟩ => ?_
  have hex : ∃ j : Fin (n + 1), v j ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  rcases hex with ⟨j, hj⟩; refine Set.mem_iUnion.mpr ⟨j, fun w hw => ?_⟩
  change Quotient.mk (complexProjSetoid (n + 2)) w = Quotient.mk (complexProjSetoid (n + 2)) ⟨Fin.cons (0 : ℂ) v, _⟩ at hw
  rcases Quotient.exact hw with ⟨c, hc⟩; intro h0
  have h := congrFun hc j.succ
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.cons_succ, h0, mul_zero] at h
  exact hj h.symm

/-- Deformation retraction `V_0 ≃ ℂℙ^n` inducing `H^m(U × V_0; ℤ) ≃ₗ[ℤ] H^m(U × ℂℙ^n; ℤ)`. -/
lemma cpProdV0Incl_bijective (U : Type) [TopologicalSpace U] (n m : ℕ) :
    Function.Bijective (intTopCohomologyMap (⟨fun p : U × ComplexProjSpace (n + 1) =>
      (p.1, ⟨cpIncl n p.2, cpIncl_mem_cpOpenV0 n p.2⟩),
      continuous_fst.prodMk (((cpIncl n).continuous.comp continuous_snd).subtype_mk _)⟩ :
      C(U × ComplexProjSpace (n + 1), U × ↥(cpOpenV0 n))) m) := by
  let mkQ : {v : Fin (n + 2) → ℂ // v ≠ 0} → ComplexProjSpace (n + 2) := Quotient.mk (complexProjSetoid (n + 2))
  let f0 : ↥(mkQ ⁻¹' cpOpenV0 n) → ↥(cpOpenV0 n) := fun v => ⟨mkQ v.1, v.2⟩
  have hopen : IsOpenMap f0 := by
    intro W hW; rw [isOpen_induced_iff] at hW ⊢; rcases hW with ⟨V, hV, rfl⟩
    refine ⟨mkQ '' (V ∩ mkQ ⁻¹' cpOpenV0 n), isOpenMap_complexProjMk (n + 2) _ (hV.inter ((isOpen_cpOpenV0 n).preimage continuous_quotient_mk')), ?_⟩
    ext ⟨ℓ, hℓ⟩; exact ⟨fun ⟨v, ⟨hV, hU⟩, heq⟩ => ⟨⟨v, hU⟩, hV, Subtype.ext heq⟩, fun ⟨⟨v, hU⟩, hV, heq⟩ => ⟨v, ⟨hV, hU⟩, congrArg Subtype.val heq⟩⟩
  have hsurj : Function.Surjective f0 := fun ⟨ℓ, hℓ⟩ => by
    have hout : mkQ ℓ.out = ℓ := Quotient.out_eq ℓ
    exact ⟨⟨ℓ.out, by change mkQ ℓ.out ∈ cpOpenV0 n; rw [hout]; exact hℓ⟩, Subtype.ext hout⟩
  have hq0 : IsQuotientMap f0 := hopen.isQuotientMap ((continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _) hsurj
  have htail_nz : ∀ ℓ : ↥(cpOpenV0 n), (fun j : Fin (n + 1) => ℓ.1.out.1 j.succ) ≠ 0 := fun ℓ h0 => by
    rcases Set.mem_iUnion.mp ℓ.2 with ⟨j, hj⟩
    exact hj ℓ.1.out (Quotient.out_eq ℓ.1) (congrFun h0 j)
  let r0 : C(↥(cpOpenV0 n), ComplexProjSpace (n + 1)) :=
    ⟨fun ℓ => complexProjMk (fun j => ℓ.1.out.1 j.succ) (htail_nz ℓ), by
      rw [hq0.continuous_iff]
      have hcont : Continuous (fun v : ↥(mkQ ⁻¹' cpOpenV0 n) =>
          complexProjMk (fun j : Fin (n + 1) => v.1.1 j.succ) (fun h0 => by
            rcases Set.mem_iUnion.mp v.2 with ⟨j, hj⟩; exact hj v.1 rfl (congrFun h0 j))) :=
        continuous_quotient_mk'.comp ((continuous_pi fun j => (continuous_apply j.succ).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
      refine hcont.congr fun ⟨v, hv⟩ => ?_
      rcases Quotient.exact (Quotient.out_eq (mkQ v)) with ⟨c, hc⟩
      exact Quotient.sound ⟨c⁻¹, funext fun j => by
        have hj := congrFun hc j.succ
        simp only [Pi.smul_apply, Units.smul_def, Units.val_inv_eq_inv_val, smul_eq_mul] at hj ⊢
        rw [← hj, inv_mul_cancel_left₀ c.ne_zero]⟩⟩
  let ιV : C(U × ComplexProjSpace (n + 1), U × ↥(cpOpenV0 n)) :=
    ⟨fun p => (p.1, ⟨cpIncl n p.2, cpIncl_mem_cpOpenV0 n p.2⟩),
      continuous_fst.prodMk (((cpIncl n).continuous.comp continuous_snd).subtype_mk _)⟩
  let rU : C(U × ↥(cpOpenV0 n), U × ComplexProjSpace (n + 1)) := ⟨fun p => (p.1, r0 p.2), continuous_fst.prodMk (r0.continuous.comp continuous_snd)⟩
  have hri : ∀ p : U × ComplexProjSpace (n + 1), rU (ιV p) = p := fun ⟨u, ℓ⟩ => Prod.ext rfl (by
    refine Quotient.inductionOn' ℓ fun v => ?_
    rcases Quotient.exact (Quotient.out_eq (cpIncl n (Quotient.mk _ v))) with ⟨c, hc⟩
    exact Quotient.sound ⟨c, funext fun j => congrFun hc j.succ⟩)
  have hmem_raw : ∀ (s : unitInterval) (v : ↥(mkQ ⁻¹' cpOpenV0 n)),
      complexProjMk (Fin.cons ((1 - (s : ℝ) : ℂ) * v.1.1 0) (fun j => v.1.1 j.succ)) (fun h0 => by
        rcases Set.mem_iUnion.mp v.2 with ⟨j, hj⟩; exact hj v.1 rfl (by simpa using congrFun h0 j.succ)) ∈ cpOpenV0 n := by
    intro s v; rcases Set.mem_iUnion.mp v.2 with ⟨j, hj⟩
    refine Set.mem_iUnion.mpr ⟨j, fun w hw => ?_⟩
    rcases Quotient.exact hw with ⟨c, hc⟩; intro h0
    have h := congrFun hc j.succ
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.cons_succ, h0, mul_zero] at h
    exact hj v.1 rfl h.symm
  let H_raw : unitInterval × ↥(mkQ ⁻¹' cpOpenV0 n) → ↥(cpOpenV0 n) := fun ⟨s, v⟩ => ⟨_, hmem_raw s v⟩
  have hH_raw_cont : Continuous H_raw :=
    (continuous_quotient_mk'.comp ((continuous_pi fun i => Fin.cases
      (motive := fun i => Continuous fun p : unitInterval × ↥(mkQ ⁻¹' cpOpenV0 n) =>
        Fin.cons (α := fun _ => ℂ) ((1 - (p.1 : ℝ) : ℂ) * p.2.1.1 0) (fun j => p.2.1.1 j.succ) i)
      (by
        change Continuous fun p : unitInterval × ↥(mkQ ⁻¹' cpOpenV0 n) => (1 - (p.1 : ℝ) : ℂ) * p.2.1.1 0
        exact (continuous_const.sub (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))).mul
          ((continuous_apply (0 : Fin (n + 2)) : Continuous fun v : Fin (n + 2) → ℂ => v 0).comp
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
      (fun j => by
        change Continuous fun p : unitInterval × ↥(mkQ ⁻¹' cpOpenV0 n) => p.2.1.1 j.succ
        exact (continuous_apply j.succ : Continuous fun v : Fin (n + 2) → ℂ => v j.succ).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))) i).subtype_mk _)).subtype_mk _
  have hq_prod : IsQuotientMap (Prod.map (id : unitInterval → unitInterval) f0) :=
    (IsOpenMap.id.prodMap hopen).isQuotientMap (continuous_id.prodMap hq0.continuous) (Function.surjective_id.prodMap hsurj)
  have hmem_toF : ∀ (s : unitInterval) (ℓ : ↥(cpOpenV0 n)),
      complexProjMk (Fin.cons ((1 - (s : ℝ) : ℂ) * ℓ.1.out.1 0) (fun j => ℓ.1.out.1 j.succ)) (fun h0 =>
        htail_nz ℓ (funext fun j => by simpa using congrFun h0 j.succ)) ∈ cpOpenV0 n := by
    intro s ℓ; rcases Set.mem_iUnion.mp ℓ.2 with ⟨j, hj⟩
    refine Set.mem_iUnion.mpr ⟨j, fun w hw => ?_⟩
    rcases Quotient.exact hw with ⟨c, hc⟩; intro h0
    have h := congrFun hc j.succ
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.cons_succ, h0, mul_zero] at h
    exact hj ℓ.1.out (Quotient.out_eq ℓ.1) h.symm
  let H0 : ContinuousMap.Homotopy (ContinuousMap.id ↥(cpOpenV0 n))
      ⟨fun ℓ => ⟨cpIncl n (r0 ℓ), cpIncl_mem_cpOpenV0 n (r0 ℓ)⟩, ((cpIncl n).continuous.comp r0.continuous).subtype_mk _⟩ :=
    { toFun := fun ⟨s, ℓ⟩ => ⟨_, hmem_toF s ℓ⟩
      continuous_toFun := by
        rw [hq_prod.continuous_iff]
        refine hH_raw_cont.congr fun ⟨s, ⟨v, hv⟩⟩ => Subtype.ext ?_
        rcases Quotient.exact (Quotient.out_eq (mkQ v)) with ⟨c, hc⟩
        exact Quotient.sound ⟨c⁻¹, funext fun i => Fin.cases
          (by
            have h0 := congrFun hc 0
            simp only [Pi.smul_apply, Units.smul_def, Units.val_inv_eq_inv_val, smul_eq_mul] at h0 ⊢
            change (c : ℂ)⁻¹ * ((1 - (s : ℝ) : ℂ) * v.1 0) = (1 - (s : ℝ) : ℂ) * (mkQ v).out.1 0
            rw [← h0, mul_left_comm, inv_mul_cancel_left₀ c.ne_zero])
          (fun j => by
            have hj := congrFun hc j.succ
            simp only [Pi.smul_apply, Units.smul_def, Units.val_inv_eq_inv_val, smul_eq_mul] at hj ⊢
            change (c : ℂ)⁻¹ * v.1 j.succ = (mkQ v).out.1 j.succ
            rw [← hj, inv_mul_cancel_left₀ c.ne_zero]) i⟩
      map_zero_left := fun ℓ => Subtype.ext ((Quotient.sound (s := complexProjSetoid (n + 2))
        ⟨1, funext fun i => Fin.cases (by simp) (fun _ => by simp) i⟩).trans (Quotient.out_eq ℓ.1))
      map_one_left := fun ℓ => Subtype.ext (Quotient.sound ⟨1, funext fun i => Fin.cases (by simp) (fun _ => by simp) i⟩) }
  let HU : ContinuousMap.Homotopy (ContinuousMap.id (U × ↥(cpOpenV0 n))) (ιV.comp rU) :=
    { toFun := fun ⟨s, u, ℓ⟩ => (u, H0 (s, ℓ))
      continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
        (H0.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      map_zero_left := fun ⟨u, ℓ⟩ => Prod.ext rfl (H0.map_zero_left ℓ)
      map_one_left := fun ⟨u, ℓ⟩ => Prod.ext rfl (H0.map_one_left ℓ) }
  have hcomp1 : ∀ x, intTopCohomologyMap ιV m (intTopCohomologyMap rU m x) = x := fun x =>
    (intTopCohomologyMap_comp_eq_lh (h := ContinuousMap.id _) hri m x).trans (Quotient.inductionOn' x fun _ => rfl)
  have hcomp2 : ∀ y, intTopCohomologyMap rU m (intTopCohomologyMap ιV m y) = y := fun y =>
    (intTopCohomologyMap_comp_eq_lh (h := ιV.comp rU) (fun _ => rfl) m y).trans
      ((congrFun (congrArg DFunLike.coe (intTopCohomologyMap_eq_of_homotopy HU m)) y).symm.trans (Quotient.inductionOn' y fun _ => rfl))
  exact Function.bijective_iff_has_inverse.mpr ⟨intTopCohomologyMap rU m, hcomp2, hcomp1⟩

/-- **Product Leray–Hirsch Theorem:** `H^m(U × ℂℙ^n; ℤ) ≃ₗ[ℤ] LerayHirschDom U (n + 1) m`
for every topological space `U` and all `n, m : ℕ`. -/
theorem lerayHirschProd_bijective (U : Type) [TopologicalSpace U] (n : ℕ) :
    ∀ m : ℕ, Function.Bijective (lerayHirschMap (⟨Prod.fst, continuous_fst⟩ : C(U × ComplexProjSpace (n + 1), U))
      (intTopCohomologyMap ⟨Prod.snd, continuous_snd⟩ 2 (cpHyperplaneClass n)) (n + 1) m) := by
  induction n with
  | zero =>
    intro m
    let p0 : ComplexProjSpace 1 := complexProjMk (fun _ => 1) (fun h0 => one_ne_zero (congrFun h0 0))
    have huniq : ∀ x : ComplexProjSpace 1, x = p0 := fun x => Quotient.inductionOn' x fun ⟨v, hv⟩ => by
      have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by rw [Fin.eq_zero i]; exact h0)
      exact Quotient.sound ⟨Units.mk0 (v 0)⁻¹ (inv_ne_zero hv0), funext fun i => by
        rw [Fin.eq_zero i]; change (v 0)⁻¹ * v 0 = 1; exact inv_mul_cancel₀ hv0⟩
    let pr1 : C(U × ComplexProjSpace 1, U) := ⟨Prod.fst, continuous_fst⟩
    let sec1 : C(U, U × ComplexProjSpace 1) := ⟨fun u => (u, p0), continuous_id.prodMk continuous_const⟩
    have hpr1_bij : Function.Bijective (intTopCohomologyMap pr1 m) :=
      Function.bijective_iff_has_inverse.mpr ⟨intTopCohomologyMap sec1 m,
        fun x => (intTopCohomologyMap_comp_eq_lh (h := ContinuousMap.id U) (fun _ => rfl) m x).trans (Quotient.inductionOn' x fun _ => rfl),
        fun y => (intTopCohomologyMap_comp_eq_lh (h := ContinuousMap.id _) (fun ⟨u, x⟩ => Prod.ext rfl (huniq x).symm) m y).trans
          (Quotient.inductionOn' y fun _ => rfl)⟩
    have hdom : ∀ c : LerayHirschDom U 1 m,
        lerayHirschMap pr1 (intTopCohomologyMap ⟨Prod.snd, continuous_snd⟩ 2 (cpHyperplaneClass 0)) 1 m c =
          intTopCohomologyMap pr1 m (c ⟨0, by simp⟩) := fun c => by
      have huniv : (Finset.univ : Finset {i : Fin 1 // 2 * i.1 ≤ m}) = {⟨0, by simp⟩} := by
        ext ⟨i, hi⟩; simp [Fin.eq_zero i]
      simp only [lerayHirschMap, LinearMap.coe_mk, AddHom.coe_mk, huniv, Finset.sum_singleton]
      exact intCup_one_right (topSSet (U × ComplexProjSpace 1)) _
    have hev_bij : Function.Bijective (fun c : LerayHirschDom U 1 m => c ⟨0, by simp⟩) :=
      ⟨fun c₁ c₂ h => funext fun ⟨i, hi⟩ => by
          have hi0 : (⟨i, hi⟩ : {i : Fin 1 // 2 * i.1 ≤ m}) = ⟨0, by simp⟩ := Subtype.ext (Fin.eq_zero i)
          rw [hi0]; exact h,
       fun x => ⟨fun ⟨i, hi⟩ => intCohomologyCast (topSSet U) (by have := Fin.eq_zero i; simp [this]) x, rfl⟩⟩
    have hcomp : (lerayHirschMap pr1 (intTopCohomologyMap ⟨Prod.snd, continuous_snd⟩ 2 (cpHyperplaneClass 0)) 1 m : _ → _) =
        intTopCohomologyMap pr1 m ∘ fun c => c ⟨0, by simp⟩ := funext hdom
    rw [hcomp]; exact hpr1_bij.comp hev_bij
  | succ n ih =>
    intro m
    let X := U × ComplexProjSpace (n + 2)
    let A : Set X := Set.univ ×ˢ cpOpenV0 n
    let t_big := intTopCohomologyMap (⟨Prod.snd, continuous_snd⟩ : C(X, ComplexProjSpace (n + 2))) 2 (cpHyperplaneClass (n + 1))
    change Function.Bijective (lerayHirschMap (⟨Prod.fst, continuous_fst⟩ : C(X, U)) t_big (n + 2) m)
    let t_sm := intTopCohomologyMap (⟨Prod.snd, continuous_snd⟩ : C(U × ComplexProjSpace (n + 1), ComplexProjSpace (n + 1))) 2 (cpHyperplaneClass n)
    let ιX : C(U × ComplexProjSpace (n + 1), X) := ⟨fun p => (p.1, cpIncl n p.2), continuous_fst.prodMk ((cpIncl n).continuous.comp continuous_snd)⟩
    let ιA : C(U × ComplexProjSpace (n + 1), ↥A) :=
      ⟨fun p => ⟨ιX p, ⟨trivial, cpIncl_mem_cpOpenV0 n p.2⟩⟩, ιX.continuous.subtype_mk _⟩
    let eA : ↥A ≃ₜ U × ↥(cpOpenV0 n) :=
      { toFun := fun ⟨⟨u, ℓ⟩, h⟩ => (u, ⟨ℓ, h.2⟩)
        invFun := fun ⟨u, ⟨ℓ, h⟩⟩ => ⟨(u, ℓ), ⟨trivial, h⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
        continuous_invFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
    have hιA_bij : ∀ k, Function.Bijective (intTopCohomologyMap ιA k) := fun k => by
      have hcomp : (intTopCohomologyMap ιA k : _ → _) =
          intTopCohomologyMap (⟨fun p : U × ComplexProjSpace (n + 1) => (p.1, ⟨cpIncl n p.2, cpIncl_mem_cpOpenV0 n p.2⟩),
            continuous_fst.prodMk (((cpIncl n).continuous.comp continuous_snd).subtype_mk _)⟩ : C(U × ComplexProjSpace (n + 1), U × ↥(cpOpenV0 n))) k ∘
          intTopCohomologyMap ⟨eA.symm, eA.symm.continuous⟩ k :=
        funext fun z => (intTopCohomologyMap_comp_eq_lh (fun _ => rfl) k z).symm
      rw [hcomp]
      have heA_bij : Function.Bijective (intTopCohomologyMap ⟨eA.symm, eA.symm.continuous⟩ k) :=
        Function.bijective_iff_has_inverse.mpr ⟨intTopCohomologyMap ⟨eA, eA.continuous⟩ k,
          fun x => (intTopCohomologyMap_comp_eq_lh (h := ContinuousMap.id _) (fun _ => rfl) k x).trans (Quotient.inductionOn' x fun _ => rfl),
          fun y => (intTopCohomologyMap_comp_eq_lh (h := ContinuousMap.id _) (fun _ => rfl) k y).trans (Quotient.inductionOn' y fun _ => rfl)⟩
      exact (cpProdV0Incl_bijective U n k).comp heA_bij
    have ht_pull : intTopCohomologyMap ιX 2 t_big = t_sm :=
      (intTopCohomologyMap_comp_eq_lh (h := (cpIncl n).comp ⟨Prod.snd, continuous_snd⟩) (fun _ => rfl) 2 _).trans
        ((intTopCohomologyMap_comp_eq_lh (f := ⟨Prod.snd, continuous_snd⟩) (g := cpIncl n) (fun _ => rfl) 2 _).symm.trans
          (congrArg (intTopCohomologyMap ⟨Prod.snd, continuous_snd⟩ 2) (cpIncl_hyperplaneClass n)))
    let restrictDom (c : LerayHirschDom U (n + 2) m) : LerayHirschDom U (n + 1) m :=
      fun ⟨i, hi⟩ => c ⟨i.castSucc, hi⟩
    have hιX_lh : ∀ (k : ℕ) (c : LerayHirschDom U (n + 1) k),
        intTopCohomologyMap ιX k (lerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_big (n + 2) k
          (fun ⟨i, hi⟩ => if hlt : i.1 < n + 1 then c ⟨⟨i.1, hlt⟩, hi⟩ else 0)) =
        lerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_sm (n + 1) k c := fun k c => by
      simp only [lerayHirschMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
      refine (Finset.sum_subset (s₁ := Finset.univ.filter fun i : {i : Fin (n + 2) // 2 * i.1 ≤ k} => i.1.1 < n + 1)
        (Finset.subset_univ _) fun ⟨i, hi⟩ _ hnot => ?_).symm.trans ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rw [dif_neg hnot, map_zero, map_zero, LinearMap.zero_apply, map_zero, map_zero]
      · refine Finset.sum_bij (fun a ha => ⟨⟨a.1.1, (Finset.mem_filter.mp ha).2⟩, a.2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a₁ _ a₂ _ h => Subtype.ext (Fin.ext (congrArg (fun x : {i : Fin (n + 1) // 2 * i.1 ≤ k} => x.1.1) h)))
          (fun b _ => ⟨⟨b.1.castSucc, b.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.1.2⟩, rfl⟩)
          (fun a ha => ?_)
        have hlt : a.1.1 < n + 1 := (Finset.mem_filter.mp ha).2
        rw [dif_pos hlt]
        have hcast : ∀ {a' b' : ℕ} (h : a' = b') (z : IntTopCohomology X a'),
            intTopCohomologyMap ιX b' (intCohomologyCast (topSSet X) h z) =
              intCohomologyCast (topSSet _) h (intTopCohomologyMap ιX a' z) := fun h _ => by subst h; rfl
        rw [hcast, intTopCohomologyMap_intCup, intTopCohomologyMap_intCupPow2, ht_pull]
        congr 3; exact intTopCohomologyMap_comp_eq_lh (f := ιX) (g := ⟨Prod.fst, continuous_fst⟩) (h := ⟨Prod.fst, continuous_fst⟩) (fun _ => rfl) _ _
    have hι_surj : ∀ k : ℕ, Function.Surjective (intCohomologyMap (subspaceSubcomplex X A).ι k) := fun k y => by
      let eIso := lhSubspaceTopIso X A
      have hfac : ∀ z, intTopCohomologyMap ιX k z = intTopCohomologyMap ιA k (intCohomologyMap eIso.inv k (intCohomologyMap (subspaceSubcomplex X A).ι k z)) :=
        fun z => Quotient.inductionOn' z fun _ => rfl
      rcases (ih k).2 (intTopCohomologyMap ιA k (intCohomologyMap eIso.inv k y)) with ⟨c, hc⟩
      refine ⟨lerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_big (n + 2) k
        (fun ⟨i, hi⟩ => if hlt : i.1 < n + 1 then c ⟨⟨i.1, hlt⟩, hi⟩ else 0), ?_⟩
      apply (lhCohomologyMap_bijective_of_iso eIso k).1
      apply (hιA_bij k).1
      rw [← hfac, hιX_lh k c, hc]
    have hrel_inj : Function.Injective (intRelToAbs (topSSet X) (subspaceSubcomplex X A) m) := by
      cases m with
      | zero => exact intRelToAbs_zero_injective _ _
      | succ k =>
        rw [injective_iff_map_eq_zero]; intro z hz
        have hmem : z ∈ LinearMap.ker (intRelToAbs (topSSet X) (subspaceSubcomplex X A) (k + 1)) := hz
        rw [intPairLES_exact_rel] at hmem
        rcases hmem with ⟨y, rfl⟩
        rcases hι_surj k y with ⟨w, rfl⟩
        have hker : intCohomologyMap (subspaceSubcomplex X A).ι k w ∈ LinearMap.ker (intCoboundaryConnect (topSSet X) (subspaceSubcomplex X A) k) := by
          rw [intPairLES_exact_sub]; exact ⟨w, rfl⟩
        exact hker
    have htop_rel_eq : ∀ (x : IntTopCohomology U (m - 2 * (n + 1))) (hm : 2 * (n + 1) ≤ m),
        intCohomologyCast (topSSet X) (Nat.sub_add_cancel hm)
          (intCup (topSSet X) (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ (m - 2 * (n + 1)) x) (intCupPow2 t_big (n + 1))) =
        intRelToAbs (topSSet X) (subspaceSubcomplex X A) m
          (intRelCohomologyCast (topSSet X) (subspaceSubcomplex X A) (Nat.sub_add_cancel hm)
            (intCupRelRight (topSSet X) (subspaceSubcomplex X A)
              (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ (m - 2 * (n + 1)) x)
              (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) (2 * (n + 1)) (cpTopRelClass n)))) := fun x hm => by
      have h1 : intRelToAbs (topSSet X) (subspaceSubcomplex X A) (2 * (n + 1))
          (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) (2 * (n + 1)) (cpTopRelClass n)) = intCupPow2 t_big (n + 1) := by
        have ha : intRelToAbs (topSSet X) (subspaceSubcomplex X A) (2 * (n + 1))
            (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) (2 * (n + 1)) (cpTopRelClass n)) =
            intTopCohomologyMap ⟨Prod.snd, continuous_snd⟩ (2 * (n + 1))
              (intRelToAbs (topSSet _) (subspaceSubcomplex _ (cpOpenV0 n)) (2 * (n + 1)) (cpTopRelClass n)) :=
          Quotient.inductionOn' (cpTopRelClass n) fun _ => rfl
        rw [ha, intRelToAbs_cpTopRelClass, intTopCohomologyMap_intCupPow2]
      have hcast : ∀ {a b : ℕ} (h : a = b) (u : IntTopRelCohomology X A a),
          intCohomologyCast (topSSet X) h (intRelToAbs (topSSet X) (subspaceSubcomplex X A) a u) =
            intRelToAbs (topSSet X) (subspaceSubcomplex X A) b (intRelCohomologyCast (topSSet X) (subspaceSubcomplex X A) h u) :=
        fun h _ => by subst h; rfl
      rw [← hcast, intRelToAbs_intCupRelRight_lh, h1]
    have htop_van : ∀ (x : IntTopCohomology U (m - 2 * (n + 1))) (hm : 2 * (n + 1) ≤ m),
        intTopCohomologyMap ιX m (intCohomologyCast (topSSet X) (Nat.sub_add_cancel hm)
          (intCup (topSSet X) (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ (m - 2 * (n + 1)) x) (intCupPow2 t_big (n + 1)))) = 0 := fun x hm => by
      rw [htop_rel_eq x hm]
      let eIso := lhSubspaceTopIso X A
      have hfac : ∀ z, intTopCohomologyMap ιX m z = intTopCohomologyMap ιA m (intCohomologyMap eIso.inv m (intCohomologyMap (subspaceSubcomplex X A).ι m z)) :=
        fun z => Quotient.inductionOn' z fun _ => rfl
      rw [hfac]
      have h0 : ∀ v : IntTopRelCohomology X A m,
          intCohomologyMap (subspaceSubcomplex X A).ι m (intRelToAbs (topSSet X) (subspaceSubcomplex X A) m v) = 0 := fun v => by
        change _ ∈ LinearMap.ker _; rw [intPairLES_exact_abs]; exact ⟨v, rfl⟩
      rw [h0, map_zero, map_zero]
    have hsplit : ∀ (c : LerayHirschDom U (n + 2) m),
        lerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_big (n + 2) m c =
        lerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_big (n + 2) m
          (fun ⟨i, hi⟩ => if hlt : i.1 < n + 1 then c ⟨i, hi⟩ else 0) +
        (if hm : 2 * (n + 1) ≤ m then
          intCohomologyCast (topSSet X) (Nat.sub_add_cancel hm)
            (intCup (topSSet X) (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ (m - 2 * (n + 1)) (c ⟨Fin.last (n + 1), hm⟩))
              (intCupPow2 t_big (n + 1)))
        else 0) := fun c => by
      simp only [lerayHirschMap, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ∀ i : {i : Fin (n + 2) // 2 * i.1 ≤ m}, i.1.1 < n + 1 ∨ i.1 = Fin.last (n + 1) := fun ⟨i, _⟩ => by
        by_cases h : i.1 < n + 1
        · exact Or.inl h
        · exact Or.inr (Fin.ext (by have := i.2; simp; omega))
      by_cases hm : 2 * (n + 1) ≤ m
      · rw [dif_pos hm]
        let topIdx : {i : Fin (n + 2) // 2 * i.1 ≤ m} := ⟨Fin.last (n + 1), hm⟩
        conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ topIdx), add_comm]
        conv_rhs =>
          lhs
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ topIdx)]
        have htop0 : ¬topIdx.1.1 < n + 1 := by simp [topIdx]
        rw [dif_neg htop0, map_zero, map_zero, LinearMap.zero_apply, map_zero, zero_add]
        congr 1; refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ topIdx := Finset.ne_of_mem_erase hi
        have hlt : i.1.1 < n + 1 := (h1 i).resolve_right fun h => hne (Subtype.ext h)
        rw [dif_pos hlt]
      · rw [dif_neg hm, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hlt : i.1.1 < n + 1 := (h1 i).resolve_right fun h => hm (by simpa [h] using i.2)
        rw [dif_pos hlt]
    constructor
    · rw [injective_iff_map_eq_zero]; intro c hc
      have hι0 : intTopCohomologyMap ιX m (lerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_big (n + 2) m c) = 0 := by rw [hc, map_zero]
      rw [hsplit c, map_add] at hι0
      have htop0 : intTopCohomologyMap ιX m (if hm : 2 * (n + 1) ≤ m then
          intCohomologyCast (topSSet X) (Nat.sub_add_cancel hm)
            (intCup (topSSet X) (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ (m - 2 * (n + 1)) (c ⟨Fin.last (n + 1), hm⟩))
              (intCupPow2 t_big (n + 1))) else 0) = 0 := by
        split_ifs with hm
        · exact htop_van _ hm
        · exact map_zero _
      rw [htop0, add_zero] at hι0
      have hlow_eq : ((fun ⟨i, hi⟩ => if hlt : i.1 < n + 1 then c ⟨i, hi⟩ else 0) : LerayHirschDom U (n + 2) m) =
          (fun ⟨i, hi⟩ => if hlt : i.1 < n + 1 then restrictDom c ⟨⟨i.1, hlt⟩, hi⟩ else 0) :=
        funext fun ⟨i, hi⟩ => by
          dsimp only
          by_cases hlt : i.1 < n + 1
          · rw [dif_pos hlt, dif_pos hlt]; rfl
          · rw [dif_neg hlt, dif_neg hlt]
      rw [hlow_eq, hιX_lh m (restrictDom c)] at hι0
      have hrest0 : restrictDom c = 0 := (ih m).1 (hι0.trans (map_zero _).symm)
      have hlow0 : ∀ (i : Fin (n + 2)) (hi : 2 * i.1 ≤ m), i.1 < n + 1 → c ⟨i, hi⟩ = 0 := fun i hi hlt =>
        congrFun hrest0 ⟨⟨i.1, hlt⟩, hi⟩
      rw [hsplit c] at hc
      have hsum0 : lerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_big (n + 2) m (fun ⟨i, hi⟩ => if hlt : i.1 < n + 1 then c ⟨i, hi⟩ else 0) = 0 := by
        have hcz : (fun ⟨i, hi⟩ => if hlt : i.1 < n + 1 then c ⟨i, hi⟩ else 0) = (0 : LerayHirschDom U (n + 2) m) :=
          funext fun ⟨i, hi⟩ => by
            dsimp only
            by_cases hlt : i.1 < n + 1
            · rw [dif_pos hlt]; exact hlow0 i hi hlt
            · rw [dif_neg hlt]; rfl
        rw [hcz, map_zero]
      rw [hsum0, zero_add] at hc
      funext idx; rcases idx with ⟨i, hi⟩
      by_cases hlt : i.1 < n + 1
      · exact hlow0 i hi hlt
      · have hil : i = Fin.last (n + 1) := Fin.ext (by have := i.2; simp; omega)
        subst hil
        have hi' : 2 * (n + 1) ≤ m := by simpa using hi
        rw [dif_pos hi', htop_rel_eq _ hi'] at hc
        have hrel0 := hrel_inj (hc.trans (map_zero _).symm)
        have hrel0' : intCupRelRight (topSSet X) (subspaceSubcomplex X A)
            (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ (m - 2 * (n + 1)) (c ⟨Fin.last (n + 1), hi⟩))
            (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) (2 * (n + 1)) (cpTopRelClass n)) = 0 :=
          (intRelCohomologyCast (topSSet X) (subspaceSubcomplex X A) (Nat.sub_add_cancel hi)).injective (hrel0.trans (map_zero _).symm)
        have h0eq : intCupRelRight (topSSet X) (subspaceSubcomplex X A)
            (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ (m - 2 * (n + 1)) 0)
            (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) (2 * (n + 1)) (cpTopRelClass n)) = 0 := by
          rw [map_zero, map_zero, LinearMap.zero_apply]
        exact (cpProdExcision U n).2 (m - 2 * (n + 1)) |>.1 (hrel0'.trans h0eq.symm)
    · intro y
      rcases (ih m).2 (intTopCohomologyMap ιX m y) with ⟨c_low, hc_low⟩
      let c0 : LerayHirschDom U (n + 2) m := fun ⟨i, hi⟩ => if hlt : i.1 < n + 1 then c_low ⟨⟨i.1, hlt⟩, hi⟩ else 0
      let y' := y - lerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_big (n + 2) m c0
      have hy'_ι : intTopCohomologyMap ιX m y' = 0 := by
        rw [map_sub, hιX_lh m c_low, hc_low, sub_self]
      let eIso := lhSubspaceTopIso X A
      have hfac : intTopCohomologyMap ιX m y' = intTopCohomologyMap ιA m (intCohomologyMap eIso.inv m (intCohomologyMap (subspaceSubcomplex X A).ι m y')) :=
        Quotient.inductionOn' y' fun _ => rfl
      rw [hfac] at hy'_ι
      have hsub0 : intCohomologyMap (subspaceSubcomplex X A).ι m y' = 0 :=
        (lhCohomologyMap_bijective_of_iso eIso m).1 ((hιA_bij m).1 (hy'_ι.trans (map_zero _).symm) |>.trans (map_zero _).symm)
      have hmem : y' ∈ LinearMap.ker (intCohomologyMap (subspaceSubcomplex X A).ι m) := hsub0
      rw [intPairLES_exact_abs] at hmem
      rcases hmem with ⟨u, hu⟩
      by_cases hm : 2 * (n + 1) ≤ m
      · rcases (cpProdExcision U n).2 (m - 2 * (n + 1)) |>.2
            (intRelCohomologyCast (topSSet X) (subspaceSubcomplex X A) (Nat.sub_add_cancel hm).symm u) with ⟨x_top, hx_top⟩
        let c_full : LerayHirschDom U (n + 2) m := fun ⟨i, hi⟩ => if hlt : i.1 < n + 1 then c_low ⟨⟨i.1, hlt⟩, hi⟩ else
          intCohomologyCast (topSSet U) (congrArg (fun k => m - 2 * k) (show n + 1 = i.1 by have := i.2; omega)) x_top
        refine ⟨c_full, ?_⟩
        rw [hsplit c_full]
        have hlow_eq : (fun ⟨i, hi⟩ => if hlt : i.1 < n + 1 then c_full ⟨i, hi⟩ else 0) = c0 := by
          funext idx; rcases idx with ⟨i, hi⟩; dsimp only [c_full, c0]
          by_cases hlt : i.1 < n + 1 <;> simp only [hlt, ↓reduceDIte]
        rw [hlow_eq, dif_pos hm]
        have htop_not : ¬(Fin.last (n + 1)).1 < n + 1 := by simp
        change lerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_big (n + 2) m c0 +
          intCohomologyCast (topSSet X) (Nat.sub_add_cancel hm)
            (intCup (topSSet X) (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ (m - 2 * (n + 1))
              (if hlt : (Fin.last (n + 1)).1 < n + 1 then c_low ⟨⟨(Fin.last (n + 1)).1, hlt⟩, hm⟩ else
                intCohomologyCast (topSSet U) (by simp) x_top)) (intCupPow2 t_big (n + 1))) = y
        rw [dif_neg htop_not]
        have hcast_id : intCohomologyCast (topSSet U) (by simp : m - 2 * (n + 1) = m - 2 * (Fin.last (n + 1)).1) x_top = x_top := rfl
        rw [hcast_id, htop_rel_eq x_top hm]
        have hcancel : ∀ {a b : ℕ} (h : a = b) (v : IntTopRelCohomology X A b),
            intRelCohomologyCast (topSSet X) (subspaceSubcomplex X A) h
              (intRelCohomologyCast (topSSet X) (subspaceSubcomplex X A) h.symm v) = v := by
          rintro _ _ rfl _; rfl
        refine (congrArg (fun z => lerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_big (n + 2) m c0 +
          intRelToAbs (topSSet X) (subspaceSubcomplex X A) m
            (intRelCohomologyCast (topSSet X) (subspaceSubcomplex X A) (Nat.sub_add_cancel hm) z)) hx_top).trans ?_
        rw [hcancel (Nat.sub_add_cancel hm) u, hu]
        exact add_sub_cancel (lerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_big (n + 2) m c0) y
      · have : Subsingleton (IntTopRelCohomology X A m) := (cpProdExcision U n).1 m (Nat.lt_of_not_ge hm)
        rw [Subsingleton.elim u 0, map_zero] at hu
        have h1 : lerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_big (n + 2) m c0 + y' = y := add_sub_cancel _ _
        rw [← hu, add_zero] at h1; exact ⟨c0, h1⟩

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
