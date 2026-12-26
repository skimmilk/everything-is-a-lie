/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralThomGlue
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomIsomorphism

/-!
# Integral Thom Isomorphism and Integral Euler Class

Packages the finite-cover Mayer–Vietoris induction from `IntegralThomGlue` into:

1. **Integral Thom class and Thom isomorphism:** `intThomClassGen`, `intThomClass`,
   existence and uniqueness (`intThomClass_existsUnique`), bijectivity (`intThomCupEquiv`),
   and vanishing below the bundle rank (`intThom_relCohomology_lt_subsingleton`).
2. **Integral Euler class:** `eulerClassGen` and `eulerClass` (`z^* (intRelToAbs U_ℤ)`),
   with proofs of:
   - naturality under oriented bundle morphisms (`eulerClassGen_pullback`),
   - direct-sum multiplicativity (`BundleOrientation.prod`, `eulerClassGen_prod`),
   - vanishing in the presence of a nowhere-zero continuous section (`eulerClassGen_eq_zero_of_section`),
   - mod-2 reduction matching the mod-2 Thom/Euler class (`reduceMod2Rel_intThomClassGen`,
     `reduceMod2_eulerClassGen`).
3. **Non-vacuous sanity check:** `trivialBundleOrientation` and `intThomIsomorphism_triv_sanity`
   on the trivial rank-`r` bundle over `PUnit`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Integral Thom Class and Oriented Vector Bundles -/

/-- An oriented rank-`r` real Euclidean vector bundle over `B`. -/
abbrev OrientedVectorBundle {B : Type} [TopologicalSpace B] (r : ℕ) (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E] :=
  BundleOrientation E (eucEquivFin r) (eucEquivFin_nonzero r)

section IntThomClassAndIso

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The unique integral Thom class `U_ℤ ∈ H^r(E, E \ 0; ℤ)` compatible with `O`. -/
def intThomClassGen {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0}
    (O : BundleOrientation E eF h0) :
    IntTopRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) r :=
  Classical.choose (intThomIsomorphism_exists_gen O).2

lemma intThomClassGen_fiber {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0}
    (O : BundleOrientation E eF h0) (b : B) :
    intFiberRestrict E b (intThomClassGen O) = O.ori b :=
  (Classical.choose_spec (intThomIsomorphism_exists_gen O).2).1 b

lemma intThomClassGen_unique {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0}
    (O : BundleOrientation E eF h0)
    (u' : IntTopRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) r)
    (hu' : ∀ b : B, intFiberRestrict E b u' = O.ori b) :
    u' = intThomClassGen O :=
  (Classical.choose_spec (intThomIsomorphism_exists_gen O).2).2.1 u' hu'

theorem intThomCupMap_bijective_gen {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0}
    (O : BundleOrientation E eF h0) (m : ℕ) :
    Function.Bijective (intThomCupMap F E m (intThomClassGen O)) :=
  (Classical.choose_spec (intThomIsomorphism_exists_gen O).2).2.2 m

/-- **General Integral Thom Isomorphism:** `H^m(B; ℤ) ≃ₗ[ℤ] H^{m+r}(E, E \ 0; ℤ)`. -/
def intThomCupEquivGen {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0}
    (O : BundleOrientation E eF h0) (m : ℕ) :
    IntTopCohomology B m ≃ₗ[ℤ] IntTopRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) (m + r) :=
  LinearEquiv.ofBijective (intThomCupMap F E m (intThomClassGen O)) (intThomCupMap_bijective_gen O m)

theorem intThom_relCohomology_lt_subsingleton_gen {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0}
    (O : BundleOrientation E eF h0) {k : ℕ} (hk : k < r) :
    Subsingleton (IntTopRelCohomology (Bundle.TotalSpace F E) (nonzeroSet F E) k) :=
  (intThomIsomorphism_exists_gen O).1 k hk

end IntThomClassAndIso

section EuclideanSpecialization

variable {B : Type} [TopologicalSpace B] [CompactSpace B]

/-- Integral Thom class `U_ℤ ∈ H^r(E, E \ 0; ℤ)` of an oriented rank-`r` Euclidean bundle. -/
def intThomClass {r : ℕ} {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (O : OrientedVectorBundle r E) :
    IntTopRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E) (nonzeroSet _ E) r :=
  intThomClassGen O

/-- Existence and uniqueness of the integral Thom class for an oriented rank-`r` bundle. -/
theorem intThomClass_existsUnique {r : ℕ} {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (O : OrientedVectorBundle r E) :
    ∃! U : IntTopRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E) (nonzeroSet _ E) r,
      ∀ b : B, intFiberRestrict E b U = O.ori b :=
  ⟨intThomClass O, intThomClassGen_fiber O, fun U hU => intThomClassGen_unique O U hU⟩

/-- **Integral Thom Isomorphism:** `H^m(B; ℤ) ≃ₗ[ℤ] H^{m+r}(E, E \ 0; ℤ)` via `x ↦ π^* x ⌣ U_ℤ`. -/
def intThomCupEquiv {r : ℕ} {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (O : OrientedVectorBundle r E) (m : ℕ) :
    IntTopCohomology B m ≃ₗ[ℤ]
      IntTopRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E) (nonzeroSet _ E) (m + r) :=
  intThomCupEquivGen O m

theorem intThom_relCohomology_lt_subsingleton {r : ℕ} {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (O : OrientedVectorBundle r E) {k : ℕ} (hk : k < r) :
    Subsingleton (IntTopRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E) (nonzeroSet _ E) k) :=
  intThom_relCohomology_lt_subsingleton_gen O hk

end EuclideanSpecialization

/-! ### 2. Integral Euler Class: Naturality, Direct Sums, Sections, and Mod-2 Reduction -/

private lemma continuous_to_totalSpace {X B F : Type} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace F] {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {f : X → Bundle.TotalSpace F E}
    (hproj : Continuous fun x => (f x).1)
    (htriv : ∀ x₀ : X, ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      (∀ x ∈ U, (f x).1 ∈ (trivializationAt F E (f x₀).1).baseSet) ∧
      ContinuousOn (fun x => (trivializationAt F E (f x₀).1 (f x)).2) U) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases htriv x₀ with ⟨U, hU_open, hx₀, hU_sub, hU_cont⟩
  let t := trivializationAt F E (f x₀).1
  have hcomp : ContinuousOn (fun x => t.invFun ((f x).1, (t (f x)).2)) U :=
    t.continuousOn_invFun.comp (hproj.continuousOn.prodMk hU_cont)
      (fun x hx => by rw [t.mem_target]; exact hU_sub x hx)
  refine (hcomp.congr fun x hx => ?_).continuousAt (hU_open.mem_nhds hx₀)
  have hsrc : f x ∈ t.source := by rw [t.mem_source]; exact hU_sub x hx
  have hfst : (t (f x)).1 = (f x).1 := t.coe_fst hsrc
  rw [← hfst]; exact (t.left_inv hsrc).symm

private lemma isOpen_fiber_ne_zero {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    (b : B) : IsOpen ({v | v ≠ 0} : Set (E b)) :=
  isOpen_nonzeroSet.preimage (FiberBundle.continuous_totalSpaceMk F E b)

/-- Continuous zero section `b ↦ (b, 0)` of a real vector bundle. -/
def zeroSectionMap {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E] :
    C(B, Bundle.TotalSpace F E) :=
  ⟨Bundle.zeroSection F E, continuous_to_totalSpace continuous_id fun b₀ => by
    let t := trivializationAt F E b₀
    refine ⟨t.baseSet, t.open_baseSet, mem_baseSet_trivializationAt F E b₀, fun _ h => h, ?_⟩
    exact (continuousOn_const (c := (0 : F))).congr fun b hb => by
      change (t (Bundle.TotalSpace.mk' F b (0 : E b))).2 = 0
      rw [← t.linearEquivAt_apply (R := ℝ) b hb 0, map_zero]⟩

/-- The integral Euler class `e(E, O) = z^* (j^* U_ℤ) ∈ H^r(B; ℤ)`. -/
def eulerClassGen {B : Type} [TopologicalSpace B] [CompactSpace B]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0} (O : BundleOrientation E eF h0) :
    IntTopCohomology B r :=
  intTopCohomologyMap (zeroSectionMap F E) r
    (intRelToAbs (topSSet (Bundle.TotalSpace F E)) (subspaceSubcomplex (Bundle.TotalSpace F E) (nonzeroSet F E)) r
      (intThomClassGen O))

/-- Integral Euler class of an oriented rank-`r` Euclidean vector bundle. -/
def eulerClass {B : Type} [TopologicalSpace B] [CompactSpace B] {r : ℕ} {E : B → Type}
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (O : OrientedVectorBundle r E) : IntTopCohomology B r :=
  eulerClassGen O

private lemma intTopCohomologyMap_comp_eq_t {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopCohomology Z k) :
    intTopCohomologyMap f k (intTopCohomologyMap g k x) = intTopCohomologyMap h k x :=
  Quotient.inductionOn' x fun α => congrArg (intCohomologyMk _ k) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))

private lemma intTopRelCohomologyMap_comp_eq_t {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)}
    {hf : Set.MapsTo f A B} {hg : Set.MapsTo g B C} {hh : Set.MapsTo h A C}
    (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopRelCohomology Z C k) :
    intTopRelCohomologyMap f hf k (intTopRelCohomologyMap g hg k x) = intTopRelCohomologyMap h hh k x :=
  Quotient.inductionOn' x fun α => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))

private lemma intRelToAbs_natural_top {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (k : ℕ) (u : IntTopRelCohomology Y B k) :
    intTopCohomologyMap f k (intRelToAbs (topSSet Y) (subspaceSubcomplex Y B) k u) =
      intRelToAbs (topSSet X) (subspaceSubcomplex X A) k (intTopRelCohomologyMap f hf k u) :=
  Quotient.inductionOn' u fun _ => rfl

/-- Naturality of the integral Thom class under an orientation-preserving bundle map. -/
theorem intThomClassGen_pullback {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    [CompactSpace B] [CompactSpace B']
    {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {E' : B' → Type} [TopologicalSpace (Bundle.TotalSpace F' E')] [∀ b, TopologicalSpace (E' b)]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0} (O : BundleOrientation E eF h0)
    {eF' : F' ≃ₜ (Fin r → ℝ)} {h0' : ∀ v, v ≠ 0 ↔ eF' v ≠ 0} (O' : BundleOrientation E' eF' h0')
    (f : C(B', B)) (φ : C(Bundle.TotalSpace F' E', Bundle.TotalSpace F E))
    (hφ_nz : Set.MapsTo φ (nonzeroSet F' E') (nonzeroSet F E))
    (φfib : ∀ b' : B', C(E' b', E (f b')))
    (hφfib_eq : ∀ (b' : B') (v : E' b'), φ (Bundle.TotalSpace.mk' F' b' v) = Bundle.TotalSpace.mk' F (f b') (φfib b' v))
    (hφfib_nz : ∀ b' : B', Set.MapsTo (φfib b') {v | v ≠ 0} {v | v ≠ 0})
    (hori : ∀ b' : B', intTopRelCohomologyMap (φfib b') (hφfib_nz b') r (O.ori (f b')) = O'.ori b') :
    intTopRelCohomologyMap φ hφ_nz r (intThomClassGen O) = intThomClassGen O' := by
  refine intThomClassGen_unique O' _ fun b' => ?_
  have hcomp : intFiberRestrict E' b' (intTopRelCohomologyMap φ hφ_nz r (intThomClassGen O)) =
      intTopRelCohomologyMap (φfib b') (hφfib_nz b') r (intFiberRestrict E (f b') (intThomClassGen O)) :=
    (intTopRelCohomologyMap_comp_eq_t (h := (fiberIncl F E (f b')).comp (φfib b'))
      (hh := fun v hv => hφfib_nz b' hv) (fun v => hφfib_eq b' v) r (intThomClassGen O)).trans
      (intTopRelCohomologyMap_comp_eq_t (f := φfib b') (g := fiberIncl F E (f b'))
        (hf := hφfib_nz b') (hg := fun _ h => h) (fun _ => rfl) r (intThomClassGen O)).symm
  rw [hcomp, intThomClassGen_fiber, hori]

/-- Naturality of the integral Euler class under orientation-preserving bundle maps. -/
theorem eulerClassGen_pullback {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    [CompactSpace B] [CompactSpace B']
    {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {E' : B' → Type} [TopologicalSpace (Bundle.TotalSpace F' E')] [∀ b, TopologicalSpace (E' b)]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0} (O : BundleOrientation E eF h0)
    {eF' : F' ≃ₜ (Fin r → ℝ)} {h0' : ∀ v, v ≠ 0 ↔ eF' v ≠ 0} (O' : BundleOrientation E' eF' h0')
    (f : C(B', B)) (φ : C(Bundle.TotalSpace F' E', Bundle.TotalSpace F E))
    (hφ_nz : Set.MapsTo φ (nonzeroSet F' E') (nonzeroSet F E))
    (hφ_zero : ∀ b' : B', φ (zeroSectionMap F' E' b') = zeroSectionMap F E (f b'))
    (φfib : ∀ b' : B', C(E' b', E (f b')))
    (hφfib_eq : ∀ (b' : B') (v : E' b'), φ (Bundle.TotalSpace.mk' F' b' v) = Bundle.TotalSpace.mk' F (f b') (φfib b' v))
    (hφfib_nz : ∀ b' : B', Set.MapsTo (φfib b') {v | v ≠ 0} {v | v ≠ 0})
    (hori : ∀ b' : B', intTopRelCohomologyMap (φfib b') (hφfib_nz b') r (O.ori (f b')) = O'.ori b') :
    intTopCohomologyMap f r (eulerClassGen O) = eulerClassGen O' := by
  unfold eulerClassGen
  rw [intTopCohomologyMap_comp_eq_t (h := φ.comp (zeroSectionMap F' E')) (fun b' => (hφ_zero b').symm),
    ← intTopCohomologyMap_comp_eq_t (f := zeroSectionMap F' E') (g := φ) (fun _ => rfl),
    intRelToAbs_natural_top φ hφ_nz, intThomClassGen_pullback O O' f φ hφ_nz φfib hφfib_eq hφfib_nz hori]

/-- `intRelToAbs` sends `intOpenRelCup` to the absolute cup product `intCup`. -/
lemma intRelToAbs_intOpenRelCup {X : Type} [TopologicalSpace X] {P Q : Set X} (hP : IsOpen P) (hQ : IsOpen Q)
    {p q : ℕ} (a : IntTopRelCohomology X P p) (b : IntTopRelCohomology X Q q) :
    intRelToAbs (topSSet X) (subspaceSubcomplex X (P ∪ Q)) (p + q) (intOpenRelCup hP hQ a b) =
      intCup (topSSet X) (intRelToAbs (topSSet X) (subspaceSubcomplex X P) p a)
        (intRelToAbs (topSSet X) (subspaceSubcomplex X Q) q b) := by
  have h1 : ∀ z : IntTopRelCohomology X (P ∪ Q) (p + q),
      intRelToAbs (topSSet X) (subspaceSubcomplex X (P ∪ Q)) (p + q) z =
        intRelToAbs (topSSet X) (subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q) (p + q) (intOpenUnionRelEquiv hP hQ (p + q) z) :=
    fun z => Quotient.inductionOn' z fun _ => rfl
  rw [h1, intOpenUnionRelEquiv_openRelCup]
  refine Quotient.inductionOn₂' a b fun α β => ?_
  change intRelToAbs _ _ (p + q) (intCupRelSup _ _ _ (intRelCohomologyMk _ _ p α) (intRelCohomologyMk _ _ q β)) =
    intCup _ (intCohomologyMk _ p _) (intCohomologyMk _ q _)
  rw [intCupRelSup_mk]
  exact (intCup_mk (topSSet X) ((LinearMap.id.restrict _) α) ((LinearMap.id.restrict _) β)).symm

/-- Product orientation on the Whitney direct sum `E₁ ×ᵇ E₂` of two oriented vector bundles. -/
def BundleOrientation.prod {B : Type} [TopologicalSpace B]
    {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {E₁ : B → Type} [TopologicalSpace (Bundle.TotalSpace F₁ E₁)] [∀ b, TopologicalSpace (E₁ b)]
    [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
    {E₂ : B → Type} [TopologicalSpace (Bundle.TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
    {r₁ r₂ : ℕ} {eF₁ : F₁ ≃ₜ (Fin r₁ → ℝ)} {h0₁ : ∀ v, v ≠ 0 ↔ eF₁ v ≠ 0} (O₁ : BundleOrientation E₁ eF₁ h0₁)
    {eF₂ : F₂ ≃ₜ (Fin r₂ → ℝ)} {h0₂ : ∀ v, v ≠ 0 ↔ eF₂ v ≠ 0} (O₂ : BundleOrientation E₂ eF₂ h0₂) :
    BundleOrientation (E₁ ×ᵇ E₂) ((eF₁.prodCongr eF₂).trans (finAddHomeo r₁ r₂).symm)
      (fun ⟨v₁, v₂⟩ => by
        simp only [Homeomorph.trans_apply, ne_eq, Prod.mk_eq_zero]
        constructor
        · intro h h0
          have h1 := congrArg (finAddHomeo r₁ r₂) h0
          rw [(finAddHomeo r₁ r₂).apply_symm_apply] at h1
          have h0' : finAddHomeo r₁ r₂ 0 = (0, 0) := Prod.ext rfl rfl
          rw [h0'] at h1
          exact h ⟨not_not.mp ((not_iff_not.mpr (h0₁ v₁)).mpr (not_not.mpr (congrArg Prod.fst h1))),
            not_not.mp ((not_iff_not.mpr (h0₂ v₂)).mpr (not_not.mpr (congrArg Prod.snd h1)))⟩
        · intro h ⟨h1, h2⟩
          have hv1 : eF₁ v₁ = 0 := not_not.mp ((not_iff_not.mpr (h0₁ v₁)).mp (not_not.mpr h1))
          have hv2 : eF₂ v₂ = 0 := not_not.mp ((not_iff_not.mpr (h0₂ v₂)).mp (not_not.mpr h2))
          exact h ((finAddHomeo r₁ r₂).injective (by
            rw [(finAddHomeo r₁ r₂).apply_symm_apply]
            exact Prod.ext hv1 hv2))) where
  ori b :=
    intTopRelCohomologyMap (A := ({v | v ≠ 0} : Set (E₁ b × E₂ b)))
      (B := (({v | v ≠ 0} : Set (E₁ b)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({v | v ≠ 0} : Set (E₂ b))))
      (ContinuousMap.id (E₁ b × E₂ b))
      (fun ⟨v₁, v₂⟩ hv => by
        by_cases h1 : v₁ = 0
        · exact Or.inr ⟨trivial, fun h2 => hv (Prod.ext h1 h2)⟩
        · exact Or.inl ⟨h1, trivial⟩) (r₁ + r₂)
      (intOpenRelCup ((isOpen_fiber_ne_zero (F := F₁) b).prod isOpen_univ) (isOpen_univ.prod (isOpen_fiber_ne_zero (F := F₂) b))
        (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (O₁.ori b))
        (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) r₂ (O₂.ori b)))
  local_compat b₀ := by
    rcases O₁.local_compat b₀ with ⟨t₁, ht₁, s₁, hb₁, hs₁, hc₁⟩
    rcases O₂.local_compat b₀ with ⟨t₂, ht₂, s₂, hb₂, hs₂, hc₂⟩
    refine ⟨t₁.prod t₂, inferInstance, s₁ * s₂, ⟨hb₁, hb₂⟩,
      by rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp, fun b ⟨h1, h2⟩ => ?_⟩
    let eF₁₂ := (eF₁.prodCongr eF₂).trans (finAddHomeo r₁ r₂).symm
    let φ₁ : C(E₁ b, Fin r₁ → ℝ) := ⟨fun v => eF₁ (t₁ (Bundle.TotalSpace.mk' F₁ b v)).2,
      eF₁.continuous.comp ((continuous_snd.comp_continuousOn t₁.continuousOn_toFun).comp_continuous
        (FiberBundle.continuous_totalSpaceMk F₁ E₁ b) (fun _ => by rw [t₁.mem_source]; exact h1))⟩
    let φ₂ : C(E₂ b, Fin r₂ → ℝ) := ⟨fun v => eF₂ (t₂ (Bundle.TotalSpace.mk' F₂ b v)).2,
      eF₂.continuous.comp ((continuous_snd.comp_continuousOn t₂.continuousOn_toFun).comp_continuous
        (FiberBundle.continuous_totalSpaceMk F₂ E₂ b) (fun _ => by rw [t₂.mem_source]; exact h2))⟩
    have hφ₁ : Set.MapsTo φ₁ {v | v ≠ 0} (finNonzero r₁) := fun v hv => by
      change eF₁ (t₁ (Bundle.TotalSpace.mk' F₁ b v)).2 ≠ 0; rw [← h0₁, ← t₁.linearEquivAt_apply (R := ℝ) b h1 v]
      exact (t₁.linearEquivAt ℝ b h1).map_ne_zero_iff.mpr hv
    have hφ₂ : Set.MapsTo φ₂ {v | v ≠ 0} (finNonzero r₂) := fun v hv => by
      change eF₂ (t₂ (Bundle.TotalSpace.mk' F₂ b v)).2 ≠ 0; rw [← h0₂, ← t₂.linearEquivAt_apply (R := ℝ) b h2 v]
      exact (t₂.linearEquivAt ℝ b h2).map_ne_zero_iff.mpr hv
    let φ12 : C(E₁ b × E₂ b, (Fin r₁ → ℝ) × (Fin r₂ → ℝ)) := ⟨fun p => (φ₁ p.1, φ₂ p.2), (φ₁.continuous.comp continuous_fst).prodMk (φ₂.continuous.comp continuous_snd)⟩
    have hnat := intOpenRelCup_natural ((isOpen_fiber_ne_zero (F := F₁) b).prod isOpen_univ) (isOpen_univ.prod (isOpen_fiber_ne_zero (F := F₂) b))
      ((isOpen_finNonzero r₁).prod isOpen_univ) (isOpen_univ.prod (isOpen_finNonzero r₂)) φ12
      (fun _ h => ⟨hφ₁ h.1, trivial⟩) (fun _ h => ⟨trivial, hφ₂ h.2⟩)
      (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (intStdThomClass r₁))
      (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) r₂ (intStdThomClass r₂))
    have hL : intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (A := ({v | v ≠ 0} : Set (E₁ b)) ×ˢ Set.univ) (B := {v | v ≠ 0}) (fun _ h => h.1) r₁ (O₁.ori b) =
        s₁ • intTopRelCohomologyMap φ12 (A := ({v | v ≠ 0} : Set (E₁ b)) ×ˢ Set.univ) (B := finNonzero r₁ ×ˢ Set.univ) (fun _ h => ⟨hφ₁ h.1, trivial⟩) r₁
          (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (intStdThomClass r₁)) := by
      rw [hc₁ b h1, map_zsmul]; congr 1
      exact (intTopRelCohomologyMap_comp_eq_t (h := φ₁.comp ⟨Prod.fst, continuous_fst⟩) (hh := fun _ h => hφ₁ h.1) (fun _ => rfl) r₁ _).trans
        (intTopRelCohomologyMap_comp_eq_t (h := φ₁.comp ⟨Prod.fst, continuous_fst⟩) (hh := fun _ h => hφ₁ h.1) (fun _ => rfl) r₁ _).symm
    have hR : intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (A := Set.univ ×ˢ ({v | v ≠ 0} : Set (E₂ b))) (B := {v | v ≠ 0}) (fun _ h => h.2) r₂ (O₂.ori b) =
        s₂ • intTopRelCohomologyMap φ12 (A := Set.univ ×ˢ ({v | v ≠ 0} : Set (E₂ b))) (B := Set.univ ×ˢ finNonzero r₂) (fun _ h => ⟨trivial, hφ₂ h.2⟩) r₂
          (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) r₂ (intStdThomClass r₂)) := by
      rw [hc₂ b h2, map_zsmul]; congr 1
      exact (intTopRelCohomologyMap_comp_eq_t (h := φ₂.comp ⟨Prod.snd, continuous_snd⟩) (hh := fun _ h => hφ₂ h.2) (fun _ => rfl) r₂ _).trans
        (intTopRelCohomologyMap_comp_eq_t (h := φ₂.comp ⟨Prod.snd, continuous_snd⟩) (hh := fun _ h => hφ₂ h.2) (fun _ => rfl) r₂ _).symm
    have hsmulL : ∀ (c : ℤ) (a : IntTopRelCohomology (E₁ b × E₂ b) (({v | v ≠ 0} : Set (E₁ b)) ×ˢ Set.univ) r₁)
        (d : IntTopRelCohomology (E₁ b × E₂ b) (Set.univ ×ˢ ({v | v ≠ 0} : Set (E₂ b))) r₂),
        intOpenRelCup ((isOpen_fiber_ne_zero (F := F₁) b).prod isOpen_univ) (isOpen_univ.prod (isOpen_fiber_ne_zero (F := F₂) b)) (c • a) d =
          c • intOpenRelCup ((isOpen_fiber_ne_zero (F := F₁) b).prod isOpen_univ) (isOpen_univ.prod (isOpen_fiber_ne_zero (F := F₂) b)) a d := fun c a d =>
      congrArg (fun f => f d) (map_zsmul (intOpenRelCup ((isOpen_fiber_ne_zero (F := F₁) b).prod isOpen_univ) (isOpen_univ.prod (isOpen_fiber_ne_zero (F := F₂) b))) c a)
    rw [hL, hR, map_zsmul, hsmulL, ← mul_smul, mul_comm s₂ s₁, ← hnat, map_zsmul]; congr 1
    rw [← intStdThomClass_prod r₁ r₂]
    refine (intTopRelCohomologyMap_comp_eq_t (h := φ12) (hh := fun ⟨v₁, v₂⟩ hv => by
      by_cases hv1 : v₁ = 0
      · exact Or.inr ⟨trivial, hφ₂ (fun hv2 => hv (Prod.ext hv1 hv2))⟩
      · exact Or.inl ⟨hφ₁ hv1, trivial⟩)
      (fun _ => rfl) (r₁ + r₂) _).trans ?_
    exact (intTopRelCohomologyMap_comp_eq_t (h := φ12) (hh := fun ⟨v₁, v₂⟩ hv => by
      by_cases hv1 : v₁ = 0
      · exact Or.inr ⟨trivial, hφ₂ (fun hv2 => hv (Prod.ext hv1 hv2))⟩
      · exact Or.inl ⟨hφ₁ hv1, trivial⟩)
      (fun ⟨v₁, v₂⟩ => by change finAddHomeo r₁ r₂ ((finAddHomeo r₁ r₂).symm (φ₁ v₁, φ₂ v₂)) = (φ₁ v₁, φ₂ v₂); exact (finAddHomeo r₁ r₂).apply_symm_apply _)
      (r₁ + r₂) _).symm

/-- **Multiplicativity of the Integral Euler Class:** `e(E₁ ⊕ E₂) = e(E₁) ⌣ e(E₂)`. -/
theorem eulerClassGen_prod {B : Type} [TopologicalSpace B] [CompactSpace B]
    {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {E₁ : B → Type} [TopologicalSpace (Bundle.TotalSpace F₁ E₁)] [∀ b, TopologicalSpace (E₁ b)]
    [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
    {E₂ : B → Type} [TopologicalSpace (Bundle.TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
    {r₁ r₂ : ℕ} {eF₁ : F₁ ≃ₜ (Fin r₁ → ℝ)} {h0₁ : ∀ v, v ≠ 0 ↔ eF₁ v ≠ 0} (O₁ : BundleOrientation E₁ eF₁ h0₁)
    {eF₂ : F₂ ≃ₜ (Fin r₂ → ℝ)} {h0₂ : ∀ v, v ≠ 0 ↔ eF₂ v ≠ 0} (O₂ : BundleOrientation E₂ eF₂ h0₂) :
    eulerClassGen (O₁.prod O₂) = intCup (topSSet B) (eulerClassGen O₁) (eulerClassGen O₂) := by
  let E12 := Bundle.TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)
  let pr₁ : C(E12, Bundle.TotalSpace F₁ E₁) := ⟨fun p => Bundle.TotalSpace.mk' F₁ p.1 p.2.1,
    continuous_to_totalSpace (FiberBundle.continuous_proj (F₁ × F₂) (E₁ ×ᵇ E₂)) fun p₀ => by
      let t := trivializationAt (F₁ × F₂) (E₁ ×ᵇ E₂) p₀.1
      refine ⟨t.source, t.open_source, by rw [t.mem_source]; exact mem_baseSet_trivializationAt _ _ p₀.1,
        fun p hp => (t.mem_source.mp hp).1,
        (continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn t.continuousOn_toFun)).congr fun _ _ => rfl⟩⟩
  let pr₂ : C(E12, Bundle.TotalSpace F₂ E₂) := ⟨fun p => Bundle.TotalSpace.mk' F₂ p.1 p.2.2,
    continuous_to_totalSpace (FiberBundle.continuous_proj (F₁ × F₂) (E₁ ×ᵇ E₂)) fun p₀ => by
      let t := trivializationAt (F₁ × F₂) (E₁ ×ᵇ E₂) p₀.1
      refine ⟨t.source, t.open_source, by rw [t.mem_source]; exact mem_baseSet_trivializationAt _ _ p₀.1,
        fun p hp => (t.mem_source.mp hp).2,
        (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn t.continuousOn_toFun)).congr fun _ _ => rfl⟩⟩
  let P₁ : Set E12 := pr₁ ⁻¹' nonzeroSet F₁ E₁; let P₂ : Set E12 := pr₂ ⁻¹' nonzeroSet F₂ E₂
  have hP₁ : IsOpen P₁ := isOpen_nonzeroSet.preimage pr₁.continuous
  have hP₂ : IsOpen P₂ := isOpen_nonzeroSet.preimage pr₂.continuous
  have hU_eq : nonzeroSet (F₁ × F₂) (E₁ ×ᵇ E₂) = P₁ ∪ P₂ := by
    ext ⟨b, v₁, v₂⟩
    refine ⟨fun h => ?_, fun h h0 => h.elim (fun h1 => h1 (congrArg Prod.fst h0)) (fun h2 => h2 (congrArg Prod.snd h0))⟩
    by_cases h1 : v₁ = 0
    · exact Or.inr (fun h2 => h (Prod.ext h1 h2))
    · exact Or.inl h1
  let U12 : IntTopRelCohomology E12 (nonzeroSet (F₁ × F₂) (E₁ ×ᵇ E₂)) (r₁ + r₂) :=
    intTopRelCohomologyMap (A := nonzeroSet (F₁ × F₂) (E₁ ×ᵇ E₂)) (B := P₁ ∪ P₂) (ContinuousMap.id E12) (fun _ h => hU_eq ▸ h) (r₁ + r₂)
      (intOpenRelCup hP₁ hP₂ (intTopRelCohomologyMap pr₁ (fun _ h => h) r₁ (intThomClassGen O₁))
        (intTopRelCohomologyMap pr₂ (fun _ h => h) r₂ (intThomClassGen O₂)))
  have hThom : U12 = intThomClassGen (O₁.prod O₂) := by
    refine intThomClassGen_unique (O₁.prod O₂) U12 fun b => ?_
    have hnat := intOpenRelCup_natural ((isOpen_fiber_ne_zero (F := F₁) b).prod isOpen_univ) (isOpen_univ.prod (isOpen_fiber_ne_zero (F := F₂) b)) hP₁ hP₂ (fiberIncl (F₁ × F₂) (E₁ ×ᵇ E₂) b)
      (fun _ h => h.1) (fun _ h => h.2)
      (intTopRelCohomologyMap pr₁ (fun _ h => h) r₁ (intThomClassGen O₁))
      (intTopRelCohomologyMap pr₂ (fun _ h => h) r₂ (intThomClassGen O₂))
    have h1 : intTopRelCohomologyMap (fiberIncl (F₁ × F₂) (E₁ ×ᵇ E₂) b) (A := ({v | v ≠ 0} : Set (E₁ b)) ×ˢ Set.univ) (B := P₁) (fun _ h => h.1) r₁
        (intTopRelCohomologyMap pr₁ (fun _ h => h) r₁ (intThomClassGen O₁)) =
        intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r₁ (O₁.ori b) := by
      rw [← intThomClassGen_fiber O₁ b]
      exact (intTopRelCohomologyMap_comp_eq_t (h := (fiberIncl F₁ E₁ b).comp ⟨Prod.fst, continuous_fst⟩) (hh := fun _ h => h.1) (fun _ => rfl) r₁ _).trans
        (intTopRelCohomologyMap_comp_eq_t (h := (fiberIncl F₁ E₁ b).comp ⟨Prod.fst, continuous_fst⟩) (hh := fun _ h => h.1) (fun _ => rfl) r₁ _).symm
    have h2 : intTopRelCohomologyMap (fiberIncl (F₁ × F₂) (E₁ ×ᵇ E₂) b) (A := Set.univ ×ˢ ({v | v ≠ 0} : Set (E₂ b))) (B := P₂) (fun _ h => h.2) r₂
        (intTopRelCohomologyMap pr₂ (fun _ h => h) r₂ (intThomClassGen O₂)) =
        intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) r₂ (O₂.ori b) := by
      rw [← intThomClassGen_fiber O₂ b]
      exact (intTopRelCohomologyMap_comp_eq_t (h := (fiberIncl F₂ E₂ b).comp ⟨Prod.snd, continuous_snd⟩) (hh := fun _ h => h.2) (fun _ => rfl) r₂ _).trans
        (intTopRelCohomologyMap_comp_eq_t (h := (fiberIncl F₂ E₂ b).comp ⟨Prod.snd, continuous_snd⟩) (hh := fun _ h => h.2) (fun _ => rfl) r₂ _).symm
    rw [h1, h2] at hnat
    exact (intTopRelCohomologyMap_comp_eq_t (h := (fiberIncl (F₁ × F₂) (E₁ ×ᵇ E₂) b).comp (ContinuousMap.id _))
      (hh := fun _ h => hU_eq ▸ h) (fun _ => rfl) (r₁ + r₂) _).trans
      ((intTopRelCohomologyMap_comp_eq_t (A := ({v | v ≠ 0} : Set (E₁ b × E₂ b)))
        (B := (({v | v ≠ 0} : Set (E₁ b)) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({v | v ≠ 0} : Set (E₂ b)))) (C := P₁ ∪ P₂)
        (h := (fiberIncl (F₁ × F₂) (E₁ ×ᵇ E₂) b).comp (ContinuousMap.id _))
        (hh := fun _ h => hU_eq ▸ h) (fun _ => rfl) (r₁ + r₂) _).symm.trans (congrArg _ hnat))
  unfold eulerClassGen; rw [← hThom, ← intRelToAbs_natural_top (ContinuousMap.id E12) (fun _ h => hU_eq ▸ h),
    intRelToAbs_intOpenRelCup hP₁ hP₂]
  have hr₁ := intRelToAbs_natural_top pr₁ (A := P₁) (B := nonzeroSet F₁ E₁) (fun _ h => h) r₁ (intThomClassGen O₁)
  have hr₂ := intRelToAbs_natural_top pr₂ (A := P₂) (B := nonzeroSet F₂ E₂) (fun _ h => h) r₂ (intThomClassGen O₂)
  rw [← hr₁, ← hr₂]
  have hid : intTopCohomologyMap (ContinuousMap.id E12) (r₁ + r₂) = LinearMap.id :=
    LinearMap.ext fun z => Quotient.inductionOn' z fun _ => rfl
  have hcup_nat : ∀ {p q : ℕ} (a : IntTopCohomology E12 p) (b : IntTopCohomology E12 q),
      intTopCohomologyMap (zeroSectionMap (F₁ × F₂) (E₁ ×ᵇ E₂)) (p + q) (intCup (topSSet E12) a b) =
        intCup (topSSet B) (intTopCohomologyMap (zeroSectionMap (F₁ × F₂) (E₁ ×ᵇ E₂)) p a)
          (intTopCohomologyMap (zeroSectionMap (F₁ × F₂) (E₁ ×ᵇ E₂)) q b) := fun a b =>
    Quotient.inductionOn₂' a b fun α β => by
      change intTopCohomologyMap _ _ (intCup (topSSet E12) (intCohomologyMk _ _ α) (intCohomologyMk _ _ β)) = _
      rw [intCup_mk]
      exact (intCup_mk (topSSet B) ⟨intCochainMap (topSSetMap (zeroSectionMap (F₁ × F₂) (E₁ ×ᵇ E₂))) _ α.1, _⟩
        ⟨intCochainMap (topSSetMap (zeroSectionMap (F₁ × F₂) (E₁ ×ᵇ E₂))) _ β.1, _⟩).symm
  rw [hid, LinearMap.id_apply, hcup_nat]
  exact congrArg₂ (fun a b => intCup (topSSet B) a b)
    (intTopCohomologyMap_comp_eq_t (h := zeroSectionMap F₁ E₁) (fun _ => rfl) r₁ _)
    (intTopCohomologyMap_comp_eq_t (h := zeroSectionMap F₂ E₂) (fun _ => rfl) r₂ _)

/-- **Vanishing under a nowhere-zero section:** if `E → B` admits a continuous nowhere-zero
section, its integral Euler class vanishes. -/
theorem eulerClassGen_eq_zero_of_section {B : Type} [TopologicalSpace B] [CompactSpace B]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0} (O : BundleOrientation E eF h0)
    (s : C(B, Bundle.TotalSpace F E)) (hs_proj : ∀ b, (s b).1 = b) (hs_nz : ∀ b, (s b).2 ≠ 0) :
    eulerClassGen O = 0 := by
  let H : ContinuousMap.Homotopy (zeroSectionMap F E) s :=
    { toFun := fun ⟨t, b⟩ => Bundle.TotalSpace.mk' F (s b).1 ((t : ℝ) • (s b).2)
      continuous_toFun := continuous_to_totalSpace
        (show Continuous fun p : unitInterval × B => (s p.2).1 from (FiberBundle.continuous_proj F E).comp (s.continuous.comp continuous_snd))
        fun ⟨t₀, b₀⟩ => by
        let t0 := trivializationAt F E (s b₀).1
        refine ⟨Set.univ ×ˢ t0.baseSet, isOpen_univ.prod t0.open_baseSet,
          ⟨trivial, by rw [← hs_proj b₀]; exact mem_baseSet_trivializationAt F E (s b₀).1⟩,
          fun p hp => by change (s p.2).1 ∈ t0.baseSet; rw [hs_proj p.2]; exact hp.2, ?_⟩
        have hs_triv : ContinuousOn (fun p : unitInterval × B => (t0 (s p.2)).2) (Set.univ ×ˢ t0.baseSet) :=
          (continuous_snd.comp_continuousOn t0.continuousOn_toFun).comp (s.continuous.comp continuous_snd).continuousOn
            (fun p hp => by rw [t0.mem_source, hs_proj p.2]; exact hp.2)
        have hsmul : ContinuousOn (fun p : unitInterval × B => (p.1 : ℝ) • (t0 (s p.2)).2) (Set.univ ×ˢ t0.baseSet) :=
          (continuous_subtype_val.comp continuous_fst).continuousOn.smul hs_triv
        refine hsmul.congr fun ⟨t, b⟩ ⟨_, hb⟩ => ?_
        have hb' : (s b).1 ∈ t0.baseSet := by rw [hs_proj b]; exact hb
        change (t0 (Bundle.TotalSpace.mk' F (s b).1 ((t : ℝ) • (s b).2))).2 = (t : ℝ) • (t0 (s b)).2
        rw [← t0.linearEquivAt_apply (R := ℝ) (s b).1 hb', map_smul, t0.linearEquivAt_apply (R := ℝ) (s b).1 hb']
      map_zero_left := fun b => by
        have h := hs_proj b
        rcases hs_eq : s b with ⟨b', v⟩
        simp only [hs_eq] at h; subst h
        change Bundle.TotalSpace.mk' F (s b').1 ((0 : ℝ) • (s b').2) = Bundle.TotalSpace.mk' F b' 0
        rw [hs_eq]; exact Bundle.TotalSpace.ext rfl (by simp)
      map_one_left := fun b => Bundle.TotalSpace.ext rfl (by simp) }
  unfold eulerClassGen
  rw [intTopCohomologyMap_eq_of_homotopy H r]
  generalize intThomClassGen O = U
  refine Quotient.inductionOn' U fun α => ?_
  have h0 : intCochainMap (topSSetMap s) r α.1 = 0 := funext fun σ =>
    (intRelCochains_mem_iff _ _ α.1).mp α.2.1 _ (by rintro _ ⟨t, rfl⟩; exact hs_nz _)
  exact (congrArg (intCohomologyMk _ r) (Subtype.ext h0)).trans (map_zero _)

/-- Mod-2 reduction sends the integral Thom class to the canonical mod-2 Thom class. -/
theorem reduceMod2Rel_intThomClassGen {B : Type} [TopologicalSpace B] [CompactSpace B]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0} (O : BundleOrientation E eF h0) :
    reduceMod2Rel (topSSet (Bundle.TotalSpace F E)) (subspaceSubcomplex (Bundle.TotalSpace F E) (nonzeroSet F E)) r
      (intThomClassGen O) = thomClassGen (E := E) eF h0 := by
  refine thomClassGen_unique (E := E) eF h0 _ fun b => ?_
  have hnat : fiberRestrict E b (reduceMod2Rel _ _ r (intThomClassGen O)) =
      reduceMod2Rel (topSSet (E b)) (subspaceSubcomplex (E b) {v | v ≠ 0}) r (intFiberRestrict E b (intThomClassGen O)) :=
    Quotient.inductionOn' (intThomClassGen O) fun _ => rfl
  rw [hnat, intThomClassGen_fiber]
  rcases O.local_compat b with ⟨t, _, s, hb, hs, hcompat⟩
  rw [hcompat b hb, map_zsmul]
  have hs2 : ∀ z : RelCohomology (topSSet (E b)) (subspaceSubcomplex (E b) {v | v ≠ 0}) r, s • z = z := fun z => by
    rcases hs with rfl | rfl
    · exact one_zsmul z
    · rw [neg_one_zsmul, ← neg_one_smul (ZMod 2) z, show (-1 : ZMod 2) = 1 from by decide, one_smul]
  rw [hs2]
  let eb : E b ≃ₜ (Fin r → ℝ) := (t.continuousLinearEquivAt ℝ b hb).toHomeomorph.trans eF
  have heb : ∀ v : E b, v ∈ ({v | v ≠ 0} : Set (E b)) ↔ eb v ∈ finNonzero r := fun v => by
    simp only [Set.mem_ofPred_eq, finNonzero, eb, Homeomorph.trans_apply, ContinuousLinearEquiv.coe_toHomeomorph, ← h0, ne_eq]
    exact not_iff_not.mpr (t.continuousLinearEquivAt ℝ b hb).map_eq_zero_iff.symm
  have hred : ∀ (f : C(E b, Fin r → ℝ)) (hf : Set.MapsTo f {v | v ≠ 0} (finNonzero r)),
      (∀ v, f v = eb v) →
      reduceMod2Rel (topSSet (E b)) (subspaceSubcomplex (E b) {v | v ≠ 0}) r
        (intTopRelCohomologyMap f hf r (intStdThomClass r)) =
        topPairHomeomorphEquiv eb heb r (finRealThomClass r) := by
    intro f hf hfeq
    rw [← reduceMod2Rel_intStdThomClass r]
    refine Quotient.inductionOn' (intStdThomClass r) fun α => congrArg (relCohomologyMk _ _ r) (Subtype.ext (funext fun _ =>
      congrArg (fun x : ℤ => (x : ZMod 2)) (congrArg α.1 (((TopCat.of (Fin r → ℝ)).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => hfeq _)))))
  intro hz
  refine finRealThomClass_ne_zero r ((topPairHomeomorphEquiv eb heb r).injective ((Eq.symm ?_ |>.trans hz).trans (map_zero _).symm))
  exact hred _ _ fun v => by
    change eF (t (Bundle.TotalSpace.mk' F b v)).2 = eF ((t.linearEquivAt ℝ b hb) v)
    rw [t.linearEquivAt_apply (R := ℝ) b hb v]

/-- Mod-2 reduction of the integral Euler class equals the mod-2 Euler class `z^* (j^* U_2)`. -/
theorem reduceMod2_eulerClassGen {B : Type} [TopologicalSpace B] [CompactSpace B]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} {eF : F ≃ₜ (Fin r → ℝ)} {h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0} (O : BundleOrientation E eF h0) :
    reduceMod2 (topSSet B) r (eulerClassGen O) =
      Mod2CapProduct.cohomologyMap (topSSetMap (zeroSectionMap F E)) r
        (relToAbs (topSSet (Bundle.TotalSpace F E)) (subspaceSubcomplex (Bundle.TotalSpace F E) (nonzeroSet F E)) r
          (thomClassGen (E := E) eF h0)) := by
  rw [← reduceMod2Rel_intThomClassGen O]
  unfold eulerClassGen; generalize intThomClassGen O = U
  exact Quotient.inductionOn' U fun _ => rfl

/-! ### 3. Non-Vacuous Sanity Check on Trivial Bundles over `PUnit` -/

/-- Canonical positive orientation on the trivial rank-`r` Euclidean bundle over `PUnit`. -/
def trivialBundleOrientation (r : ℕ) :
    OrientedVectorBundle r (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin r))) where
  ori _ := intTopRelCohomologyMap (A := {v | v ≠ 0}) (B := finNonzero r)
    ⟨eucEquivFin r, (eucEquivFin r).continuous⟩ (fun v hv => (eucEquivFin_nonzero r v).mp hv) r (intStdThomClass r)
  local_compat b₀ := ⟨trivializationAt (EuclideanSpace ℝ (Fin r)) (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin r))) b₀,
    inferInstance, 1, mem_baseSet_trivializationAt _ _ b₀, Or.inl rfl, fun _ _ => by rw [one_zsmul]; rfl⟩

/-- Non-vacuous witness: the trivial oriented rank-`r` bundle over `PUnit` has a unique integral
Thom class, bijective Thom cup isomorphism, and vanishing Euler class for `r > 0`. -/
theorem intThomIsomorphism_triv_sanity (r : ℕ) :
    (∃! U : IntTopRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r))
        (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin r)))) (nonzeroSet _ _) r,
      ∀ b : PUnit.{1}, intFiberRestrict (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin r))) b U =
        (trivialBundleOrientation r).ori b) ∧
    Function.Bijective (intThomCupMap (EuclideanSpace ℝ (Fin r))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin r))) 0 (intThomClass (trivialBundleOrientation r))) ∧
    (0 < r → eulerClass (trivialBundleOrientation r) = 0) :=
  ⟨intThomClass_existsUnique (trivialBundleOrientation r),
   intThomCupMap_bijective_gen (trivialBundleOrientation r) 0,
   fun hr => eulerClassGen_eq_zero_of_section (trivialBundleOrientation r)
     ⟨fun b => Bundle.TotalSpace.mk' _ b ((EuclideanSpace.equiv (Fin r) ℝ).symm (fun _ => 1)),
       continuous_to_totalSpace continuous_id fun _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => trivial, continuousOn_const⟩⟩
     (fun _ => rfl) (fun _ h0 => one_ne_zero (congrFun (congrArg (EuclideanSpace.equiv (Fin r) ℝ) h0) ⟨0, hr⟩))⟩

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
