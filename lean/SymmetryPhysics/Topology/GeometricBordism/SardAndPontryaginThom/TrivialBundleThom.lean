/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.RealLineThom

/-!
# Trivial-Bundle Mod-2 Thom Isomorphism

This module constructs the canonical rank-`r` mod-2 Thom class
`finRealThomClass r ∈ H^r(ℝ^r, ℝ^r \ {0}; 𝔽₂)` and proves the trivial-bundle Thom
isomorphism `trivialBundleThomIso U r m : H^m(U; 𝔽₂) ≃ₗ H^{m+r}(U × ℝ^r, U × (ℝ^r \ {0}); 𝔽₂)`
for any topological space `U` by induction on `r`.

It also establishes uniqueness of the nonzero fiber generator (`finRealThomClass_unique`),
invariance under pair homeomorphisms of `(ℝ^r, ℝ^r \ {0})` (`finRealThomClass_homeomorph`),
and multiplicativity under direct products (`finRealThomClass_prod`).
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open scoped BigOperators

/-! ### 1. Rank-`r` Euclidean Thom Class and Trivial-Bundle Thom Isomorphism -/

private lemma topCohomologyMap_comp_eq {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : topCohomology Z k) :
    Mod2CapProduct.cohomologyMap (topSSetMap f) k (Mod2CapProduct.cohomologyMap (topSSetMap g) k x) =
      Mod2CapProduct.cohomologyMap (topSSetMap h) k x :=
  Quotient.inductionOn' x fun α => congrArg (cohomologyMk _ k) (Subtype.ext (funext fun σ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext t; exact hfg _))))

private lemma topRelCohomologyMap_comp_eq {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)}
    {hf : Set.MapsTo f A B} {hg : Set.MapsTo g B C} {hh : Set.MapsTo h A C}
    (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : topRelCohomology Z C k) :
    topRelCohomologyMap f hf k (topRelCohomologyMap g hg k x) = topRelCohomologyMap h hh k x :=
  Quotient.inductionOn' x fun α => congrArg (relCohomologyMk _ _ k) (Subtype.ext (funext fun σ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext t; exact hfg _))))

private lemma relCohomologyCast_symm_cancel {S : SSet.{0}} {A : S.Subcomplex} {m n : ℕ} (h : m = n)
    (z : RelCohomology S A m) : relCohomologyCast S A h.symm (relCohomologyCast S A h z) = z := by
  subst h; rfl

/-- The nonzero vectors in `ℝ^r = Fin r → ℝ`. -/
def finNonzero (r : ℕ) : Set (Fin r → ℝ) := {v | v ≠ 0}

lemma isOpen_finNonzero (r : ℕ) : IsOpen (finNonzero r) := isOpen_ne

private def finSuccHomeomorph (r : ℕ) : (Fin (r + 1) → ℝ) ≃ₜ (Fin r → ℝ) × ℝ where
  toFun v := (Fin.init v, v (Fin.last r))
  invFun p := Fin.snoc (α := fun _ => ℝ) p.1 p.2
  left_inv v := Fin.snoc_init_self v
  right_inv p := by ext <;> simp
  continuous_toFun := (continuous_pi fun i => continuous_apply _).prodMk (continuous_apply _)
  continuous_invFun := continuous_pi fun i => Fin.lastCases
    (motive := fun i => Continuous (fun p : (Fin r → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2 i))
    (by simpa [Fin.snoc_last] using (continuous_snd : Continuous (Prod.snd : (Fin r → ℝ) × ℝ → ℝ)))
    (fun j => by
      have : (fun p : (Fin r → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2 j.castSucc) = fun p => p.1 j := by ext p; simp
      rw [this]; exact (continuous_apply j).comp continuous_fst) i

private lemma finSuccHomeomorph_nonzero (r : ℕ) (v : Fin (r + 1) → ℝ) :
    v ∈ finNonzero (r + 1) ↔
      finSuccHomeomorph r v ∈ (finNonzero r ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero) := by
  simp only [finNonzero, realNonzero, finSuccHomeomorph, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod,
    Set.mem_univ, and_true, true_and, ne_eq, funext_iff, not_forall]
  constructor
  · rintro ⟨i, hi⟩; refine Fin.lastCases (fun h => Or.inr h) (fun j hj => Or.inl ⟨j, hj⟩) i hi
  · rintro (⟨j, hj⟩ | h)
    · exact ⟨j.castSucc, hj⟩
    · exact ⟨Fin.last r, h⟩

private def prodFinSuccHomeomorph (U : Type) [TopologicalSpace U] (r : ℕ) :
    U × (Fin (r + 1) → ℝ) ≃ₜ (U × (Fin r → ℝ)) × ℝ where
  toFun p := ((p.1, Fin.init p.2), p.2 (Fin.last r))
  invFun q := (q.1.1, Fin.snoc (α := fun _ => ℝ) q.1.2 q.2)
  left_inv p := Prod.ext rfl (Fin.snoc_init_self p.2)
  right_inv q := by ext <;> simp
  continuous_toFun := (continuous_fst.prodMk (continuous_pi fun i => (continuous_apply _).comp continuous_snd)).prodMk
    ((continuous_apply _).comp continuous_snd)
  continuous_invFun := (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i => Fin.lastCases
    (motive := fun i => Continuous (fun q : (U × (Fin r → ℝ)) × ℝ => Fin.snoc (α := fun _ => ℝ) q.1.2 q.2 i))
    (by simpa [Fin.snoc_last] using (continuous_snd : Continuous (Prod.snd : (U × (Fin r → ℝ)) × ℝ → ℝ)))
    (fun j => by
      have : (fun q : (U × (Fin r → ℝ)) × ℝ => Fin.snoc (α := fun _ => ℝ) q.1.2 q.2 j.castSucc) = fun q => q.1.2 j := by ext q; simp
      rw [this]; exact (continuous_apply j).comp (continuous_snd.comp continuous_fst)) i)

private lemma prodFinSuccHomeomorph_nonzero (U : Type) [TopologicalSpace U] (r : ℕ) (p : U × (Fin (r + 1) → ℝ)) :
    p ∈ Set.univ ×ˢ finNonzero (r + 1) ↔
      prodFinSuccHomeomorph U r p ∈ ((Set.univ ×ˢ finNonzero r) ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero) := by
  have h := finSuccHomeomorph_nonzero r p.2
  simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and] at h ⊢; exact h

/-- The canonical rank-`r` mod-2 Thom class `u_r ∈ H^r(ℝ^r, ℝ^r \ {0}; 𝔽₂)`. -/
def finRealThomClass : ∀ r : ℕ, topRelCohomology (Fin r → ℝ) (finNonzero r) r := fun r =>
  match r with
  | 0 => relCohomologyMk (topSSet (Fin 0 → ℝ)) (subspaceSubcomplex (Fin 0 → ℝ) (finNonzero 0)) 0
      ⟨cochainOne (topSSet (Fin 0 → ℝ)),
        (relCochains_mem_iff _ _ _).mpr fun _ hσ =>
          False.elim (hσ ⟨stdSimplexVertex 0, rfl⟩ (Subsingleton.elim _ _)),
        coboundary_cochainOne _⟩
  | r + 1 =>
      topRelCohomologyMap ⟨finSuccHomeomorph r, (finSuccHomeomorph r).continuous⟩
        (fun v hv => (finSuccHomeomorph_nonzero r v).mp hv) (r + 1)
        (prodRealThomIso (Fin r → ℝ) (finNonzero r) (isOpen_finNonzero r) r (finRealThomClass r))

/-- Linear equivalence on `topRelCohomology` induced by a pair homeomorphism. -/
def topPairHomeomorphEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (hAB : ∀ x, x ∈ A ↔ e x ∈ B) (k : ℕ) :
    topRelCohomology Y B k ≃ₗ[ZMod 2] topRelCohomology X A k where
  toFun := topRelCohomologyMap ⟨e, e.continuous⟩ (fun x hx => (hAB x).mp hx) k
  invFun := topRelCohomologyMap ⟨e.symm, e.symm.continuous⟩
    (fun y hy => (hAB (e.symm y)).mpr (by simpa using hy)) k
  map_add' := map_add _; map_smul' := map_smul _
  left_inv z := Quotient.inductionOn' z fun α => congrArg (relCohomologyMk _ _ k)
    (Subtype.ext (funext fun σ => congrArg α.1 (((TopCat.of Y).toSSetObjEquiv _).injective (by ext t; exact e.apply_symm_apply _))))
  right_inv z := Quotient.inductionOn' z fun α => congrArg (relCohomologyMk _ _ k)
    (Subtype.ext (funext fun σ => congrArg α.1 (((TopCat.of X).toSSetObjEquiv _).injective (by ext t; exact e.symm_apply_apply _))))

/-- Vanishing of `H^k(U × ℝ^r, U × (ℝ^r \ {0}); 𝔽₂)` for all `k < r`. -/
theorem trivialBundle_relCohomology_lt_subsingleton (U : Type) [TopologicalSpace U] (r : ℕ) :
    ∀ k : ℕ, k < r → Subsingleton (topRelCohomology (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r) k) := by
  induction r with
  | zero => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
  | succ r ih =>
    intro k hk
    cases k with
    | zero =>
      exact (topPairHomeomorphEquiv (prodFinSuccHomeomorph U r) (prodFinSuccHomeomorph_nonzero U r) 0).toEquiv.subsingleton_congr.mp
        (prodRealThom_zero_subsingleton (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r))
    | succ k =>
      exact (topPairHomeomorphEquiv (prodFinSuccHomeomorph U r) (prodFinSuccHomeomorph_nonzero U r) (k + 1)).toEquiv.subsingleton_congr.mp
        ((prodRealThomIso (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r)
          (isOpen_univ.prod (isOpen_finNonzero r)) k).toEquiv.subsingleton_congr.mp
          (ih k (Nat.lt_of_succ_lt_succ hk)))

private def trivialBundleThomMap (U : Type) [TopologicalSpace U] (r m : ℕ) :
    topCohomology U m →ₗ[ZMod 2]
      topRelCohomology (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r) (m + r) where
  toFun x := cupRelRight (topSSet (U × (Fin r → ℝ)))
    (subspaceSubcomplex (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r))
    (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) m x)
    (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) r (finRealThomClass r))
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

/-- **Trivial-Bundle Mod-2 Thom Isomorphism:** for any space `U`, rank `r`, and degree `m`,
`x ↦ pr₁^* x ⌣ pr₂^* u_r` is a linear isomorphism `H^m(U; 𝔽₂) ≃ₗ H^{m+r}(U × ℝ^r, U × (ℝ^r \ {0}); 𝔽₂)`. -/
def trivialBundleThomIso (U : Type) [TopologicalSpace U] (r m : ℕ) :
    topCohomology U m ≃ₗ[ZMod 2]
      topRelCohomology (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r) (m + r) :=
  LinearEquiv.ofBijective (trivialBundleThomMap U r m) (by
    revert m
    induction r with
    | zero =>
      intro m
      let e0 : U × (Fin 0 → ℝ) ≃ₜ U :=
        { toFun := Prod.fst, invFun := fun u => (u, 0), left_inv := fun ⟨_, v⟩ => Prod.ext rfl (Subsingleton.elim _ _),
          right_inv := fun _ => rfl, continuous_toFun := continuous_fst, continuous_invFun := continuous_id.prodMk continuous_const }
      have he0 : ∀ p : U × (Fin 0 → ℝ), p ∈ Set.univ ×ˢ finNonzero 0 ↔ e0 p ∈ (∅ : Set U) := fun ⟨_, v⟩ => by
        simp [finNonzero, Subsingleton.elim v 0]
      let eU : topCohomology U m ≃ₗ[ZMod 2] topRelCohomology U ∅ m := (topRelCohomologyEmptyEquiv U m).symm
      have hΦ0 : (trivialBundleThomMap U 0 m : _ → _) = topPairHomeomorphEquiv e0 he0 m ∘ eU := funext fun x =>
        Quotient.inductionOn' x fun α => by
          change relCohomologyMk _ _ m _ = relCohomologyMk _ _ m _; refine congrArg (relCohomologyMk _ _ m) (Subtype.ext ?_)
          change cochainCup (topSSet (U × (Fin 0 → ℝ))) (cochainMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) m α.1)
              (cochainMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 0 (cochainOne (topSSet (Fin 0 → ℝ)))) =
            cochainMap (topSSetMap ⟨e0, e0.continuous⟩) m α.1
          rw [show cochainMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 0 (cochainOne (topSSet (Fin 0 → ℝ))) =
              cochainOne (topSSet (U × (Fin 0 → ℝ))) from rfl, cochainCup_one_right]
      rw [hΦ0]; exact (topPairHomeomorphEquiv e0 he0 m).bijective.comp eU.bijective
    | succ r ih =>
      intro m; let e := prodFinSuccHomeomorph U r; let he := prodFinSuccHomeomorph_nonzero U r
      have hfac : (trivialBundleThomMap U (r + 1) m : _ → _) =
          topPairHomeomorphEquiv e he (m + (r + 1)) ∘
            prodRealThomIso (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r)
              (isOpen_univ.prod (isOpen_finNonzero r)) (m + r) ∘ trivialBundleThomMap U r m := by
        funext x; simp only [Function.comp_apply, trivialBundleThomMap, LinearMap.coe_mk, AddHom.coe_mk,
          prodRealThomIso_apply, topPairHomeomorphEquiv, LinearEquiv.coe_mk]
        let hP := ((isOpen_univ : IsOpen (Set.univ : Set U)).prod (isOpen_finNonzero r)).prod
          (isOpen_univ : IsOpen (Set.univ : Set ℝ))
        let hQ := (isOpen_univ : IsOpen (Set.univ : Set (U × (Fin r → ℝ)))).prod isOpen_realNonzero
        have hcup : openRelCup hP hQ
              (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => (Set.mem_prod.mp h).1) (m + r)
                (cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) m x)
                  (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) r (finRealThomClass r))))
              (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) 1 realThomClass) =
            cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun p => p.1.1, continuous_fst.comp continuous_fst⟩) m x)
              (openRelCup hP hQ
                (topRelCohomologyMap ⟨fun p => p.1.2, continuous_snd.comp continuous_fst⟩
                  (fun _ h => (Set.mem_prod.mp (Set.mem_prod.mp h).1).2) r (finRealThomClass r))
                (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) 1 realThomClass)) := by
          have hcr1 := topRelCohomologyMap_cupRelRight
            (f := (⟨Prod.fst, continuous_fst⟩ : C((U × (Fin r → ℝ)) × ℝ, U × (Fin r → ℝ))))
            (hAB := (fun _ h => (Set.mem_prod.mp h).1 : Set.MapsTo (⟨Prod.fst, continuous_fst⟩ : C(_, _))
              ((Set.univ ×ˢ finNonzero r) ×ˢ Set.univ) (Set.univ ×ˢ finNonzero r)))
            (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) m x)
            (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) r (finRealThomClass r))
          rw [hcr1]
          have h1 := openRelCup_cupRelRight_both (hP := hP) (hQ := hQ)
            (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) m
              (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) m x)) (cohomologyOne _)
            (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => (Set.mem_prod.mp h).1) r
              (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) r (finRealThomClass r)))
            (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) 1 realThomClass)
          rw [cupRelRight_one] at h1
          have hcup1 : cup (topSSet ((U × (Fin r → ℝ)) × ℝ))
              (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) m
                (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) m x)) (cohomologyOne _) =
              Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun p => p.1.1, continuous_fst.comp continuous_fst⟩) m x := by
            rw [topCohomologyMap_comp_eq (h := ⟨fun p => p.1.1, continuous_fst.comp continuous_fst⟩) (fun _ => rfl)]
            refine Quotient.inductionOn' x fun α => congrArg (cohomologyMk _ m) (Subtype.ext ?_)
            change cochainCup (topSSet ((U × (Fin r → ℝ)) × ℝ)) (cochainMap (topSSetMap _) m α.1) (cochainOne _) =
              cochainMap (topSSetMap _) m α.1; rw [cochainCup_one_right]
          have hrc : topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩
                (A := (Set.univ ×ˢ finNonzero r) ×ˢ Set.univ) (B := Set.univ ×ˢ finNonzero r)
                (fun _ h => (Set.mem_prod.mp h).1) r
              (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) r (finRealThomClass r)) =
              topRelCohomologyMap (⟨fun p => p.1.2, continuous_snd.comp continuous_fst⟩ :
                  C((U × (Fin r → ℝ)) × ℝ, Fin r → ℝ))
                (A := (Set.univ ×ˢ finNonzero r) ×ˢ Set.univ) (B := finNonzero r)
                (fun _ h => (Set.mem_prod.mp (Set.mem_prod.mp h).1).2) r (finRealThomClass r) := by
            apply topRelCohomologyMap_comp_eq; intro _; rfl
          have hcast0 : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂) (z : topRelCohomology ((U × (Fin r → ℝ)) × ℝ) (Set.univ ×ˢ realNonzero) q₁)
              (w : topRelCohomology ((U × (Fin r → ℝ)) × ℝ) ((Set.univ ×ˢ finNonzero r) ×ˢ Set.univ) (m + r)),
              openRelCup hP hQ w (relCohomologyCast _ _ hq z) =
              relCohomologyCast _ _ (congrArg ((m + r) + ·) hq) (openRelCup hP hQ w z) := by rintro _ _ rfl _ _; rfl
          have hcast_id : ∀ {k l : ℕ} (h1 : k = l) (h2 : l = k)
              (z : topRelCohomology ((U × (Fin r → ℝ)) × ℝ) ((Set.univ ×ˢ finNonzero r) ×ˢ Set.univ ∪ Set.univ ×ˢ realNonzero) k),
              relCohomologyCast _ _ h2 (relCohomologyCast _ _ h1 z) = z := by rintro _ _ rfl _ _; rfl
          rw [hrc] at h1 ⊢; rw [hcast0 (Nat.zero_add 1).symm, hcup1] at h1
          have h2 := congrArg (relCohomologyCast _ _ (by omega : (m + r) + (0 + 1) = (m + r) + 1)) h1
          rw [hcast_id, hcast_id] at h2; exact h2
        have hcr2 := topRelCohomologyMap_cupRelRight
          (f := (⟨e, e.continuous⟩ : C(U × (Fin (r + 1) → ℝ), (U × (Fin r → ℝ)) × ℝ)))
          (hAB := (fun p hp => (he p).mp hp : Set.MapsTo (⟨e, e.continuous⟩ : C(_, _))
            (Set.univ ×ˢ finNonzero (r + 1)) (((Set.univ ×ˢ finNonzero r) ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero))))
          (Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun p => p.1.1, continuous_fst.comp continuous_fst⟩) m x)
          (openRelCup hP hQ
            (topRelCohomologyMap ⟨fun p => p.1.2, continuous_snd.comp continuous_fst⟩
              (fun _ h => (Set.mem_prod.mp (Set.mem_prod.mp h).1).2) r (finRealThomClass r))
            (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) 1 realThomClass))
        rw [hcup, hcr2]
        have hf1 : Mod2CapProduct.cohomologyMap (topSSetMap ⟨e, e.continuous⟩) m
            (Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun p => p.1.1, continuous_fst.comp continuous_fst⟩) m x) =
            Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) m x :=
          topCohomologyMap_comp_eq (fun _ => rfl) m x
        have hf2 : topRelCohomologyMap ⟨e, e.continuous⟩ (fun p hp => (he p).mp hp) (r + 1)
            (openRelCup hP hQ
              (topRelCohomologyMap ⟨fun p => p.1.2, continuous_snd.comp continuous_fst⟩
                (fun _ h => (Set.mem_prod.mp (Set.mem_prod.mp h).1).2) r (finRealThomClass r))
              (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) 1 realThomClass)) =
            topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) (r + 1) (finRealThomClass (r + 1)) := by
          let q : C((U × (Fin r → ℝ)) × ℝ, (Fin r → ℝ) × ℝ) :=
            ⟨fun p => (p.1.2, p.2), (continuous_snd.comp continuous_fst).prodMk continuous_snd⟩
          have hqP : Set.MapsTo q ((Set.univ ×ˢ finNonzero r) ×ˢ Set.univ) (finNonzero r ×ˢ Set.univ) :=
            fun _ h => ⟨(Set.mem_prod.mp (Set.mem_prod.mp h).1).2, trivial⟩
          have hqQ : Set.MapsTo q (Set.univ ×ˢ realNonzero) (Set.univ ×ˢ realNonzero) :=
            fun _ h => ⟨trivial, (Set.mem_prod.mp h).2⟩
          have hq := openRelCup_natural hP hQ ((isOpen_finNonzero r).prod isOpen_univ)
            (isOpen_univ.prod isOpen_realNonzero) q hqP hqQ
            (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => (Set.mem_prod.mp h).1) r (finRealThomClass r))
            (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) 1 realThomClass)
          have hq1 : topRelCohomologyMap q hqP r (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => (Set.mem_prod.mp h).1) r (finRealThomClass r)) =
              topRelCohomologyMap ⟨fun p => p.1.2, continuous_snd.comp continuous_fst⟩ (fun _ h => (Set.mem_prod.mp (Set.mem_prod.mp h).1).2) r (finRealThomClass r) := by
            apply topRelCohomologyMap_comp_eq; intro _; rfl
          have hq2 : topRelCohomologyMap q hqQ 1 (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) 1 realThomClass) =
              topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) 1 realThomClass := by
            apply topRelCohomologyMap_comp_eq; intro _; rfl
          rw [hq1, hq2] at hq; rw [← hq]; simp only [finRealThomClass, prodRealThomIso_apply]
          let tmap : C(U × (Fin (r + 1) → ℝ), (Fin r → ℝ) × ℝ) :=
            ⟨fun p => (Fin.init p.2, p.2 (Fin.last r)),
              (continuous_pi fun _ => (continuous_apply _).comp continuous_snd).prodMk ((continuous_apply _).comp continuous_snd)⟩
          have ht : Set.MapsTo tmap (Set.univ ×ˢ finNonzero (r + 1)) ((finNonzero r ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero)) :=
            fun p hp => (finSuccHomeomorph_nonzero r p.2).mp (Set.mem_prod.mp hp).2
          exact (topRelCohomologyMap_comp_eq (h := tmap) (hh := ht) (fun _ => rfl) (r + 1) _).trans
            (topRelCohomologyMap_comp_eq (h := tmap) (hh := ht) (fun _ => rfl) (r + 1) _).symm
        rw [hf1, hf2]
      rw [hfac]
      exact (topPairHomeomorphEquiv e he (m + (r + 1))).bijective.comp
        ((prodRealThomIso (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r) (isOpen_univ.prod (isOpen_finNonzero r)) (m + r)).bijective.comp (ih m)))

@[simp] lemma trivialBundleThomIso_apply (U : Type) [TopologicalSpace U] (r m : ℕ) (x : topCohomology U m) :
    trivialBundleThomIso U r m x =
      cupRelRight (topSSet (U × (Fin r → ℝ)))
        (subspaceSubcomplex (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r))
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) m x)
        (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) r (finRealThomClass r)) := by
  simp [trivialBundleThomIso, trivialBundleThomMap]

/-! ### 2. Uniqueness and Multiplicativity of the Euclidean Thom Class -/

/-- Evaluation of `H^0(PUnit; 𝔽₂)` on the unique 0-simplex yields `H^0(PUnit; 𝔽₂) ≃ₗ 𝔽₂`. -/
def punitCohomologyZeroEquiv : topCohomology PUnit.{1} 0 ≃ₗ[ZMod 2] ZMod 2 := by
  let pt0 : (topSSet PUnit.{1}) _⦋0⦌ :=
    ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩
  have huniq : ∀ σ : (topSSet PUnit.{1}) _⦋0⦌, σ = pt0 := fun σ =>
    ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).injective (by ext t)
  let ev : topCohomology PUnit.{1} 0 →ₗ[ZMod 2] ZMod 2 :=
    Submodule.liftQ _
      ({ toFun := fun α => α.1 pt0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        Mod2CapProduct.cocycles (topSSet PUnit.{1}) 0 →ₗ[ZMod 2] ZMod 2)
      (by rintro _ rfl; rfl)
  exact LinearEquiv.ofBijective ev
    ⟨(injective_iff_map_eq_zero ev).mpr fun x hx => Quotient.inductionOn' x (fun α hα =>
        congrArg (cohomologyMk _ 0) (Subtype.ext (funext fun σ => by rw [huniq σ]; exact hα))) hx,
     fun c => ⟨c • cohomologyOne (topSSet PUnit.{1}), by change c * (1 : ZMod 2) = c; rw [mul_one]⟩⟩

/-- `H^r(ℝ^r, ℝ^r \ {0}; 𝔽₂) ≃ₗ 𝔽₂`. -/
def finRealThomEquivZMod2 (r : ℕ) : topRelCohomology (Fin r → ℝ) (finNonzero r) r ≃ₗ[ZMod 2] ZMod 2 := by
  let e : (Fin r → ℝ) ≃ₜ PUnit.{1} × (Fin r → ℝ) :=
    { toFun := fun v => (PUnit.unit, v), invFun := Prod.snd, left_inv := fun _ => rfl,
      right_inv := fun ⟨_, _⟩ => rfl, continuous_toFun := continuous_const.prodMk continuous_id,
      continuous_invFun := continuous_snd }
  have he : ∀ v, v ∈ finNonzero r ↔ e v ∈ Set.univ ×ˢ finNonzero r := fun _ => by simp [e]
  let eCast : topRelCohomology (PUnit.{1} × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r) r ≃ₗ[ZMod 2]
      topRelCohomology (PUnit.{1} × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r) (0 + r) :=
    { toFun := relCohomologyCast _ _ (Nat.zero_add r).symm, invFun := relCohomologyCast _ _ (Nat.zero_add r),
      map_add' := map_add _, map_smul' := map_smul _,
      left_inv := fun z => relCohomologyCast_symm_cancel (Nat.zero_add r).symm z,
      right_inv := fun z => relCohomologyCast_symm_cancel (Nat.zero_add r) z }
  exact (topPairHomeomorphEquiv e he r).symm.trans
    (eCast.trans ((trivialBundleThomIso PUnit.{1} r 0).symm.trans punitCohomologyZeroEquiv))

lemma finRealThomClass_ne_zero (r : ℕ) : finRealThomClass r ≠ 0 := by
  let e : (Fin r → ℝ) ≃ₜ PUnit.{1} × (Fin r → ℝ) :=
    { toFun := fun v => (PUnit.unit, v), invFun := Prod.snd, left_inv := fun _ => rfl,
      right_inv := fun ⟨_, _⟩ => rfl, continuous_toFun := continuous_const.prodMk continuous_id,
      continuous_invFun := continuous_snd }
  have he : ∀ v, v ∈ finNonzero r ↔ e v ∈ Set.univ ×ˢ finNonzero r := fun _ => by simp [e]
  have h1 : topPairHomeomorphEquiv e he r
      (relCohomologyCast (topSSet (PUnit.{1} × (Fin r → ℝ))) _ (Nat.zero_add r)
        (trivialBundleThomIso PUnit.{1} r 0 (cohomologyOne (topSSet PUnit.{1})))) =
      finRealThomClass r := by
    rw [trivialBundleThomIso_apply, show Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) 0
        (cohomologyOne (topSSet PUnit.{1})) = cohomologyOne (topSSet (PUnit.{1} × (Fin r → ℝ))) from rfl,
      cupRelRight_one, relCohomologyCast_symm_cancel]
    have hcomp := topRelCohomologyMap_comp_eq (f := (⟨e, e.continuous⟩ : C(Fin r → ℝ, PUnit.{1} × (Fin r → ℝ))))
      (g := ⟨Prod.snd, continuous_snd⟩) (h := ContinuousMap.id _)
      (hf := fun v hv => (he v).mp hv) (hg := fun _ h => (Set.mem_prod.mp h).2)
      (hh := fun _ h => h) (fun _ => rfl) r (finRealThomClass r)
    exact hcomp.trans (Quotient.inductionOn' (finRealThomClass r) fun α => congrArg (relCohomologyMk _ _ r)
      (Subtype.ext (funext fun σ => congrArg α.1 (((TopCat.of (Fin r → ℝ)).toSSetObjEquiv _).injective (by ext t; rfl)))))
  rw [← h1]; intro h0
  have h2 := (topPairHomeomorphEquiv e he r).injective (h0.trans (map_zero _).symm)
  have h3 : trivialBundleThomIso PUnit.{1} r 0 (cohomologyOne (topSSet PUnit.{1})) = 0 := by
    have := congrArg (relCohomologyCast _ _ (Nat.zero_add r).symm) h2
    rw [relCohomologyCast_symm_cancel, map_zero] at this; exact this
  have h4 : cohomologyOne (topSSet PUnit.{1}) = 0 :=
    (trivialBundleThomIso PUnit.{1} r 0).injective (h3.trans (map_zero _).symm)
  exact one_ne_zero (show (1 : ZMod 2) = 0 from
    (show punitCohomologyZeroEquiv (cohomologyOne (topSSet PUnit.{1})) = 1 from rfl).symm.trans
      ((congrArg punitCohomologyZeroEquiv h4).trans (map_zero _)))

lemma finRealThomClass_unique (r : ℕ) (u : topRelCohomology (Fin r → ℝ) (finNonzero r) r) (hu : u ≠ 0) :
    u = finRealThomClass r := by
  let e := finRealThomEquivZMod2 r
  apply e.injective
  have h1 : e u ≠ 0 := fun h => hu (e.injective (h.trans (map_zero e).symm))
  have h2 : e (finRealThomClass r) ≠ 0 := fun h => finRealThomClass_ne_zero r (e.injective (h.trans (map_zero e).symm))
  have hz : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  rw [hz _ h1, hz _ h2]

/-- Any pair homeomorphism of `(ℝ^r, ℝ^r \ {0})` fixes `finRealThomClass r`. -/
lemma finRealThomClass_homeomorph (r : ℕ) (e : (Fin r → ℝ) ≃ₜ (Fin r → ℝ))
    (he : ∀ v, v ∈ finNonzero r ↔ e v ∈ finNonzero r) :
    topRelCohomologyMap ⟨e, e.continuous⟩ (fun v hv => (he v).mp hv) r (finRealThomClass r) =
      finRealThomClass r :=
  finRealThomClass_unique r _ fun h => finRealThomClass_ne_zero r
    ((topPairHomeomorphEquiv e he r).injective (h.trans (map_zero _).symm))

/-- Direct-product homeomorphism `(Fin r₁ → ℝ) × (Fin r₂ → ℝ) ≃ₜ (Fin (r₁ + r₂) → ℝ)`. -/
def finAddHomeomorph (r₁ r₂ : ℕ) : (Fin r₁ → ℝ) × (Fin r₂ → ℝ) ≃ₜ (Fin (r₁ + r₂) → ℝ) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun i => v (Fin.castAdd r₂ i), fun j => v (Fin.natAdd r₁ j))
  left_inv p := Prod.ext (funext fun i => Fin.append_left p.1 p.2 i) (funext fun j => Fin.append_right p.1 p.2 j)
  right_inv v := funext fun k => Fin.addCases (fun i => by simp) (fun j => by simp) k
  continuous_toFun := continuous_pi fun k => Fin.addCases
    (fun i => by
      have : (fun p : (Fin r₁ → ℝ) × (Fin r₂ → ℝ) => Fin.append p.1 p.2 (Fin.castAdd r₂ i)) = fun p => p.1 i := by
        ext p; exact Fin.append_left p.1 p.2 i
      rw [this]; exact (continuous_apply i).comp continuous_fst)
    (fun j => by
      have : (fun p : (Fin r₁ → ℝ) × (Fin r₂ → ℝ) => Fin.append p.1 p.2 (Fin.natAdd r₁ j)) = fun p => p.2 j := by
        ext p; exact Fin.append_right p.1 p.2 j
      rw [this]; exact (continuous_apply j).comp continuous_snd) k
  continuous_invFun := (continuous_pi fun i => continuous_apply _).prodMk (continuous_pi fun j => continuous_apply _)

lemma finAddHomeomorph_nonzero (r₁ r₂ : ℕ) (p : (Fin r₁ → ℝ) × (Fin r₂ → ℝ)) :
    p ∈ (finNonzero r₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ finNonzero r₂) ↔
      finAddHomeomorph r₁ r₂ p ∈ finNonzero (r₁ + r₂) := by
  simp only [finNonzero, Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true,
    true_and, ne_eq, funext_iff, not_forall]
  constructor
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.castAdd r₂ i, by simpa [finAddHomeomorph] using hi⟩
    · exact ⟨Fin.natAdd r₁ j, by simpa [finAddHomeomorph] using hj⟩
  · rintro ⟨k, hk⟩
    exact Fin.addCases (fun i hi => Or.inl ⟨i, by simpa [finAddHomeomorph] using hi⟩)
      (fun j hj => Or.inr ⟨j, by simpa [finAddHomeomorph] using hj⟩) k hk

/-- **Multiplicativity of the Euclidean Thom Class:**
under `ℝ^{r₁} × ℝ^{r₂} ≃ₜ ℝ^{r₁ + r₂}`, `u_{r₁ + r₂}` pulls back to `pr₁^* u_{r₁} ⌣ pr₂^* u_{r₂}`. -/
theorem finRealThomClass_prod (r₁ r₂ : ℕ) :
    topRelCohomologyMap ⟨finAddHomeomorph r₁ r₂, (finAddHomeomorph r₁ r₂).continuous⟩
        (fun p hp => (finAddHomeomorph_nonzero r₁ r₂ p).mp hp) (r₁ + r₂) (finRealThomClass (r₁ + r₂)) =
      openRelCup ((isOpen_finNonzero r₁).prod isOpen_univ) (isOpen_univ.prod (isOpen_finNonzero r₂))
        (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (finRealThomClass r₁))
        (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) r₂ (finRealThomClass r₂)) := by
  let e := finAddHomeomorph r₁ r₂
  let he := finAddHomeomorph_nonzero r₁ r₂
  suffices hne : openRelCup ((isOpen_finNonzero r₁).prod isOpen_univ) (isOpen_univ.prod (isOpen_finNonzero r₂))
      (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (finRealThomClass r₁))
      (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) r₂ (finRealThomClass r₂)) ≠ 0 by
    have h1 := finRealThomClass_unique (r₁ + r₂) ((topPairHomeomorphEquiv e he (r₁ + r₂)).symm _)
      (fun h0 => hne ((topPairHomeomorphEquiv e he (r₁ + r₂)).symm.injective (h0.trans (map_zero _).symm)))
    have h2 := congrArg (topPairHomeomorphEquiv e he (r₁ + r₂)) h1
    rw [LinearEquiv.apply_symm_apply] at h2; exact h2.symm
  induction r₂ with
  | zero =>
    let e0 : (Fin r₁ → ℝ) × (Fin 0 → ℝ) ≃ₜ (Fin r₁ → ℝ) :=
      { toFun := Prod.fst, invFun := fun v => (v, 0), left_inv := fun ⟨_, w⟩ => Prod.ext rfl (Subsingleton.elim _ _),
        right_inv := fun _ => rfl, continuous_toFun := continuous_fst, continuous_invFun := continuous_id.prodMk continuous_const }
    have he0 : ∀ p : (Fin r₁ → ℝ) × (Fin 0 → ℝ),
        p ∈ (finNonzero r₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ finNonzero 0) ↔ e0 p ∈ finNonzero r₁ := fun ⟨_, w⟩ => by
      simp [e0, finNonzero, Subsingleton.elim w 0]
    have hEq : openRelCup ((isOpen_finNonzero r₁).prod isOpen_univ) (isOpen_univ.prod (isOpen_finNonzero 0))
        (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (finRealThomClass r₁))
        (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 0 (finRealThomClass 0)) =
        topPairHomeomorphEquiv e0 he0 r₁ (finRealThomClass r₁) := by
      apply (openUnionRelEquiv ((isOpen_finNonzero r₁).prod isOpen_univ) (isOpen_univ.prod (isOpen_finNonzero 0)) (r₁ + 0)).injective
      rw [openUnionRelEquiv_openRelCup]
      refine Quotient.inductionOn' (finRealThomClass r₁) fun α => congrArg (relCohomologyMk _ _ r₁) (Subtype.ext ?_)
      change cochainCup (topSSet ((Fin r₁ → ℝ) × (Fin 0 → ℝ)))
          (cochainMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) r₁ α.1)
          (cochainMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 0 (cochainOne (topSSet (Fin 0 → ℝ)))) =
        cochainMap (topSSetMap ⟨e0, e0.continuous⟩) r₁ α.1
      have h1 : cochainMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 0 (cochainOne (topSSet (Fin 0 → ℝ))) =
          cochainOne (topSSet ((Fin r₁ → ℝ) × (Fin 0 → ℝ))) := rfl
      rw [h1, cochainCup_one_right]
    rw [hEq]; exact fun h0 => finRealThomClass_ne_zero r₁ ((topPairHomeomorphEquiv e0 he0 r₁).injective (h0.trans (map_zero _).symm))
  | succ r₂ ih =>
    let eS := prodFinSuccHomeomorph (Fin r₁ → ℝ) r₂
    have heS : ∀ p, p ∈ (finNonzero r₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ finNonzero (r₂ + 1)) ↔
        eS p ∈ (((finNonzero r₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ finNonzero r₂)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero) := by
      intro ⟨v, w⟩
      have h := finSuccHomeomorph_nonzero r₂ w
      simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, or_assoc] at h ⊢
      exact or_congr_right h
    have hstep : openRelCup ((isOpen_finNonzero r₁).prod isOpen_univ) (isOpen_univ.prod (isOpen_finNonzero (r₂ + 1)))
        (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (finRealThomClass r₁))
        (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) (r₂ + 1) (finRealThomClass (r₂ + 1))) =
        topPairHomeomorphEquiv eS heS (r₁ + (r₂ + 1))
          (relCohomologyCast _ _ (Nat.add_assoc r₁ r₂ 1)
            (prodRealThomIso ((Fin r₁ → ℝ) × (Fin r₂ → ℝ))
              ((finNonzero r₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ finNonzero r₂))
              (((isOpen_finNonzero r₁).prod isOpen_univ).union (isOpen_univ.prod (isOpen_finNonzero r₂)))
              (r₁ + r₂)
              (openRelCup ((isOpen_finNonzero r₁).prod isOpen_univ) (isOpen_univ.prod (isOpen_finNonzero r₂))
                (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (finRealThomClass r₁))
                (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) r₂ (finRealThomClass r₂))))) := by
      let P : Set (((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ) := (finNonzero r₁ ×ˢ Set.univ) ×ˢ Set.univ
      let Q : Set (((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ) := (Set.univ ×ˢ finNonzero r₂) ×ˢ Set.univ
      let R : Set (((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ) := Set.univ ×ˢ realNonzero
      have hP : IsOpen P := ((isOpen_finNonzero r₁).prod isOpen_univ).prod isOpen_univ
      have hQ : IsOpen Q := (isOpen_univ.prod (isOpen_finNonzero r₂)).prod isOpen_univ
      have hR : IsOpen R := isOpen_univ.prod isOpen_realNonzero
      have hPQ : P ∪ Q = ((finNonzero r₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ finNonzero r₂)) ×ˢ (Set.univ : Set ℝ) := by
        ext ⟨⟨_, _⟩, _⟩; simp [P, Q]
      have hass := openRelCup_assoc hP hQ hR
        (topRelCohomologyMap ⟨fun p => p.1.1, continuous_fst.comp continuous_fst⟩ (fun _ h => h.1.1) r₁ (finRealThomClass r₁))
        (topRelCohomologyMap ⟨fun p => p.1.2, continuous_snd.comp continuous_fst⟩ (fun _ h => h.1.2) r₂ (finRealThomClass r₂))
        (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 1 realThomClass)
      have hpull : topRelCohomologyMap ⟨eS, eS.continuous⟩ (fun p hp => by
          have := (heS p).mp hp; rw [← hPQ, Set.union_assoc] at this; exact this) (r₁ + (r₂ + 1))
          (openRelCup hP (hQ.union hR)
            (topRelCohomologyMap ⟨fun p => p.1.1, continuous_fst.comp continuous_fst⟩ (fun _ h => h.1.1) r₁ (finRealThomClass r₁))
            (openRelCup hQ hR
              (topRelCohomologyMap ⟨fun p => p.1.2, continuous_snd.comp continuous_fst⟩ (fun _ h => h.1.2) r₂ (finRealThomClass r₂))
              (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 1 realThomClass))) =
          openRelCup ((isOpen_finNonzero r₁).prod isOpen_univ) (isOpen_univ.prod (isOpen_finNonzero (r₂ + 1)))
            (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (finRealThomClass r₁))
            (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) (r₂ + 1) (finRealThomClass (r₂ + 1))) := by
        rw [openRelCup_natural (hP₁ := (isOpen_finNonzero r₁).prod isOpen_univ)
            (hQ₁ := isOpen_univ.prod (isOpen_finNonzero (r₂ + 1))) (hP₂ := hP) (hQ₂ := hQ.union hR)
            (f := ⟨eS, eS.continuous⟩)
            (hfP := fun _ h => ⟨⟨(Set.mem_prod.mp h).1, trivial⟩, trivial⟩)
            (hfQ := fun p h => by
              have := (finSuccHomeomorph_nonzero r₂ p.2).mp (Set.mem_prod.mp h).2
              rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Or.inl ⟨⟨trivial, h1⟩, trivial⟩
              · exact Or.inr ⟨trivial, h2⟩)]
        congr 1
        · congr 1; apply topRelCohomologyMap_comp_eq; intro _; rfl
        · simp only [finRealThomClass, prodRealThomIso_apply]
          let q : C(((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ, (Fin r₂ → ℝ) × ℝ) :=
            ⟨fun p => (p.1.2, p.2), (continuous_snd.comp continuous_fst).prodMk continuous_snd⟩
          let tmap : C((Fin r₁ → ℝ) × (Fin (r₂ + 1) → ℝ), (Fin r₂ → ℝ) × ℝ) :=
            ⟨fun p => (Fin.init p.2, p.2 (Fin.last r₂)),
              (continuous_pi fun _ => (continuous_apply _).comp continuous_snd).prodMk ((continuous_apply _).comp continuous_snd)⟩
          have hqQR : Set.MapsTo q (Q ∪ R) ((finNonzero r₂ ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero)) := fun _ h =>
            h.elim (fun h1 => Or.inl ⟨(Set.mem_prod.mp (Set.mem_prod.mp h1).1).2, trivial⟩)
              (fun h2 => Or.inr ⟨trivial, (Set.mem_prod.mp h2).2⟩)
          have hmap : ∀ z, topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩
                (A := Set.univ ×ˢ finNonzero (r₂ + 1)) (B := finNonzero (r₂ + 1)) (fun _ h => (Set.mem_prod.mp h).2) (r₂ + 1)
              (topRelCohomologyMap ⟨finSuccHomeomorph r₂, (finSuccHomeomorph r₂).continuous⟩
                (fun v hv => (finSuccHomeomorph_nonzero r₂ v).mp hv) (r₂ + 1) z) =
              topRelCohomologyMap ⟨eS, eS.continuous⟩
                (A := Set.univ ×ˢ finNonzero (r₂ + 1)) (B := Q ∪ R)
                (fun p h => by
                  have := (finSuccHomeomorph_nonzero r₂ p.2).mp (Set.mem_prod.mp h).2
                  rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact Or.inl ⟨⟨trivial, h1⟩, trivial⟩
                  · exact Or.inr ⟨trivial, h2⟩) (r₂ + 1)
                (topRelCohomologyMap q hqQR (r₂ + 1) z) :=
            fun z => (topRelCohomologyMap_comp_eq (h := tmap) (hh := fun p h => (finSuccHomeomorph_nonzero r₂ p.2).mp (Set.mem_prod.mp h).2) (fun _ => rfl) (r₂ + 1) z).trans
              (topRelCohomologyMap_comp_eq (h := tmap) (hh := fun p h => (finSuccHomeomorph_nonzero r₂ p.2).mp (Set.mem_prod.mp h).2) (fun _ => rfl) (r₂ + 1) z).symm
          rw [hmap, openRelCup_natural (f := q) (hP₁ := hQ) (hQ₁ := hR)
            (hP₂ := (isOpen_finNonzero r₂).prod isOpen_univ) (hQ₂ := isOpen_univ.prod isOpen_realNonzero)
            (hfP := fun _ h => ⟨(Set.mem_prod.mp (Set.mem_prod.mp h).1).2, trivial⟩)
            (hfQ := fun _ h => ⟨trivial, (Set.mem_prod.mp h).2⟩)]
          congr 1; apply congrArg₂ (fun a b => openRelCup hQ hR a b)
          · symm; apply topRelCohomologyMap_comp_eq; intro _; rfl
          · symm; apply topRelCohomologyMap_comp_eq; intro _; rfl
      rw [← hpull]
      let w₁ := topRelCohomologyMap (⟨fun p => p.1.1, continuous_fst.comp continuous_fst⟩ :
        C(((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ, Fin r₁ → ℝ)) (A := P) (fun _ h => h.1.1) r₁ (finRealThomClass r₁)
      let w₂ := topRelCohomologyMap (⟨fun p => p.1.2, continuous_snd.comp continuous_fst⟩ :
        C(((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ, Fin r₂ → ℝ)) (A := Q) (fun _ h => h.1.2) r₂ (finRealThomClass r₂)
      let w₃ := topRelCohomologyMap (⟨Prod.snd, continuous_snd⟩ :
        C(((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ, ℝ)) (A := R) (fun _ h => h.2) 1 realThomClass
      have hpr : prodRealThomIso ((Fin r₁ → ℝ) × (Fin r₂ → ℝ))
            ((finNonzero r₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ finNonzero r₂))
            (((isOpen_finNonzero r₁).prod isOpen_univ).union (isOpen_univ.prod (isOpen_finNonzero r₂))) (r₁ + r₂)
            (openRelCup ((isOpen_finNonzero r₁).prod isOpen_univ) (isOpen_univ.prod (isOpen_finNonzero r₂))
              (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (finRealThomClass r₁))
              (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) r₂ (finRealThomClass r₂))) =
          relCohomologySubCast (congrArg (subspaceSubcomplex _) (congrArg (· ∪ R) hPQ)) ((r₁ + r₂) + 1)
            (openRelCup (hP.union hQ) hR (openRelCup hP hQ w₁ w₂) w₃) := by
        rw [prodRealThomIso_apply]
        have hsub_open : ∀ {U₁ U₂ : Set (((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ)} (hU : U₁ = U₂)
            (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (a : topRelCohomology _ U₁ (r₁ + r₂)) (b : topRelCohomology _ R 1),
            openRelCup hU₂ hR (relCohomologySubCast (congrArg (subspaceSubcomplex _) hU) (r₁ + r₂) a) b =
              relCohomologySubCast (congrArg (subspaceSubcomplex _) (congrArg (· ∪ R) hU)) ((r₁ + r₂) + 1)
                (openRelCup hU₁ hR a b) := by rintro _ _ rfl _ _ _ _; rfl
        have hnat := openRelCup_natural hP hQ ((isOpen_finNonzero r₁).prod isOpen_univ)
          (isOpen_univ.prod (isOpen_finNonzero r₂)) ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) (fun _ h => h.1)
          (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (finRealThomClass r₁))
          (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) r₂ (finRealThomClass r₂))
        have harg : openRelCup hP hQ
              (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁
                (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (finRealThomClass r₁)))
              (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₂
                (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) r₂ (finRealThomClass r₂))) =
            openRelCup hP hQ w₁ w₂ := by
          apply congrArg₂ (fun a b => openRelCup hP hQ a b) <;> (apply topRelCohomologyMap_comp_eq; intro _; rfl)
        rw [harg] at hnat
        have haux : ∀ {A₁ A₂ : Set (((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ)}
            {B : Set ((Fin r₁ → ℝ) × (Fin r₂ → ℝ))} (hA : A₁ = A₂)
            (h1 : Set.MapsTo Prod.fst A₁ B) (h2 : Set.MapsTo Prod.fst A₂ B) (z : topRelCohomology _ B (r₁ + r₂)),
            topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ h2 (r₁ + r₂) z =
              relCohomologySubCast (congrArg (subspaceSubcomplex _) hA) (r₁ + r₂)
                (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ h1 (r₁ + r₂) z) := by rintro _ _ _ rfl _ _ _; rfl
        refine (congrArg (fun t => openRelCup _ hR t w₃) ?_).trans (hsub_open hPQ _ _ _ _)
        exact (haux hPQ _ _ _).trans (congrArg (relCohomologySubCast _ (r₁ + r₂)) hnat)
      rw [hpr, hass]
      have hfin : ∀ {S : Set ((Fin r₁ → ℝ) × (Fin (r₂ + 1) → ℝ))}
          {A₁ A₂ A₃ : Set (((Fin r₁ → ℝ) × (Fin r₂ → ℝ)) × ℝ)} (h12 : A₁ = A₂) (h23 : A₂ = A₃)
          {k l : ℕ} (hk : k = l) (hf1 : Set.MapsTo eS S A₁) (hf3 : Set.MapsTo eS S A₃) (z : topRelCohomology _ A₁ k),
          topRelCohomologyMap ⟨eS, eS.continuous⟩ hf1 k z =
            topRelCohomologyMap ⟨eS, eS.continuous⟩ hf3 k
              (relCohomologyCast (topSSet _) _ hk.symm (relCohomologySubCast (congrArg (subspaceSubcomplex _) h23) l
                (relCohomologySubCast (congrArg (subspaceSubcomplex _) h12) l (relCohomologyCast (topSSet _) _ hk z)))) := by
        rintro _ _ _ _ rfl rfl _ _ rfl _ _ _; rfl
      exact hfin (Set.union_assoc P Q R).symm (congrArg (· ∪ R) hPQ) (Nat.add_assoc r₁ r₂ 1).symm
        _ (fun p hp => (heS p).mp hp) _
    rw [hstep]; intro h0
    have h1 := (topPairHomeomorphEquiv eS heS (r₁ + (r₂ + 1))).injective (h0.trans (map_zero _).symm)
    have h2 := congrArg (relCohomologyCast _ _ (Nat.add_assoc r₁ r₂ 1).symm) h1
    rw [relCohomologyCast_symm_cancel, map_zero] at h2
    exact ih ((prodRealThomIso _ _ _ (r₁ + r₂)).injective (h2.trans (map_zero _).symm))

/-- Non-vacuous sanity check: `finRealThomClass r` is nonzero for `r = 0, 1, 2`, and `H^0(ℝ^2, ℝ^2 \ {0})` vanishes. -/
lemma trivialBundleThom_sanity :
    finRealThomClass 0 ≠ 0 ∧ finRealThomClass 1 ≠ 0 ∧ finRealThomClass 2 ≠ 0 ∧
      Subsingleton (topRelCohomology (PUnit.{1} × (Fin 2 → ℝ)) (Set.univ ×ˢ finNonzero 2) 0) :=
  ⟨finRealThomClass_ne_zero 0, finRealThomClass_ne_zero 1, finRealThomClass_ne_zero 2,
    trivialBundle_relCohomology_lt_subsingleton PUnit.{1} 2 0 (by omega)⟩

end SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
