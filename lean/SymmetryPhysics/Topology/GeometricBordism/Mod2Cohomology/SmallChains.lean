/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.BarycentricSubdivision

/-!
# Small Singular Chains, Strong Deformation Retract, and Dual Mod-2 Cohomology

Building on barycentric subdivision (`BarycentricSubdivision`), this module proves:
1. **Small simplices and Lebesgue subdivision order:** `smallSSet`, `smallChains`,
   `smallChainsIncl`, `projSmall`, `exists_isSmallAt` (via the Lebesgue number lemma on
   compact `Δ^n`), and `smallOrder` with `smallOrder_eq_zero_of_isSmall` and
   `smallOrder_face_le`.
2. **Small-chains homotopy equivalence:** `smallChainsIncl_homotopyEquiv` constructs a
   strong deformation retract `smallChains X 𝒰 ≃ singularChainComplex X` for any cover
   `𝒰 : ι → Set X` with `⋃ i, interior (𝒰 i) = Set.univ`, yielding the homology
   isomorphism `smallChainsHomologyIso`.
3. **Dual mod-2 cochain complex:** `mod2CochainComplex`, `mod2CochainMap`,
   `mod2CochainHomotopy`, `mod2CochainHomotopyEquiv`, and the cohomology isomorphism
   `smallChainsCohomologyIso`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision

open CategoryTheory Limits Simplicial
open scoped BigOperators

/-! ### 1. Small Singular Simplicial Set and Lebesgue Subdivision Order -/

/-- A singular simplex `σ` in `X` is `𝒰`-small if its image lies inside some `𝒰 i`. -/
def IsSmall {X : TopCat.{0}} {ι : Type*} (𝒰 : ι → Set X) {m : SimplexCategory}
    (σ : (TopCat.toSSet.obj X).obj (.op m)) : Prop :=
  ∃ i : ι, Set.range (X.toSSetObjEquiv (.op m) σ) ⊆ 𝒰 i

lemma isSmall_map {X : TopCat.{0}} {ι : Type*} (𝒰 : ι → Set X) {m n : SimplexCategory}
    (f : m ⟶ n) {σ : (TopCat.toSSet.obj X).obj (.op n)} (hσ : IsSmall 𝒰 σ) :
    IsSmall 𝒰 ((TopCat.toSSet.obj X).map f.op σ) := by
  obtain ⟨i, hi⟩ := hσ
  refine ⟨i, ?_⟩
  rintro x ⟨t, rfl⟩
  exact hi ⟨stdSimplex.map f t, rfl⟩

lemma isSmall_precompAff {X : TopCat.{0}} {ι : Type*} (𝒰 : ι → Set X) {n m : ℕ}
    {σ : (TopCat.toSSet.obj X) _⦋n⦌} (hσ : IsSmall 𝒰 σ) (v : AffSimplex n m) :
    IsSmall 𝒰 (precompAff X σ v) := by
  obtain ⟨i, hi⟩ := hσ
  refine ⟨i, ?_⟩
  rintro x ⟨t, rfl⟩
  exact hi ⟨affineSimplex v t, by simp [precompAff]⟩

/-- The simplicial subset of `TopCat.toSSet.obj X` consisting of `𝒰`-small simplices. -/
noncomputable def smallSSet (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X) : SSet.{0} where
  obj m := {σ : (TopCat.toSSet.obj X).obj m // IsSmall 𝒰 σ}
  map f := TypeCat.ofHom fun σ => ⟨(TopCat.toSSet.obj X).map f σ.1, isSmall_map 𝒰 f.unop σ.2⟩
  map_id m := by
    ext ⟨σ, hσ⟩
    exact congrFun (congrArg (·.hom) ((TopCat.toSSet.obj X).map_id m)) σ
  map_comp f g := by
    ext ⟨σ, hσ⟩
    exact congrFun (congrArg (·.hom) ((TopCat.toSSet.obj X).map_comp f g)) σ

/-- Simplicial inclusion `smallSSet X 𝒰 ⟶ TopCat.toSSet.obj X`. -/
noncomputable def smallSSetIncl (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X) :
    smallSSet X 𝒰 ⟶ TopCat.toSSet.obj X where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := rfl

/-- The `𝒰`-small mod-2 singular chain complex of `X`. -/
noncomputable abbrev smallChains (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X) :
    ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  (smallSSet X 𝒰).chainComplex Mod2

/-- Chain map inclusion `smallChains X 𝒰 ⟶ singularChainComplex X`. -/
noncomputable abbrev smallChainsIncl (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X) :
    smallChains X 𝒰 ⟶ singularChainComplex X :=
  SSet.chainComplexMap (smallSSetIncl X 𝒰) Mod2

open Classical in
/-- Degreewise retraction `C_n(X) ⟶ C_n^{𝒰}(X)` sending `𝒰`-small simplices to themselves
and non-small simplices to `0`. -/
noncomputable def projSmall (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X) (n : ℕ) :
    (singularChainComplex X).X n ⟶ (smallChains X 𝒰).X n :=
  descChain fun σ =>
    if h : IsSmall 𝒰 σ then (smallSSet X 𝒰).ιChainComplex (⟨σ, h⟩ : (smallSSet X 𝒰) _⦋n⦌) else 0

lemma smallChainsIncl_projSmall (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X) (n : ℕ) :
    (smallChainsIncl X 𝒰).f n ≫ projSmall X 𝒰 n = 𝟙 ((smallChains X 𝒰).X n) := by
  classical
  refine SSet.chainComplex_hom_ext fun σ => ?_
  rw [← Category.assoc, SSet.ι_chainComplexMap_f]
  change (TopCat.toSSet.obj X).ιChainComplex σ.1 ≫ projSmall X 𝒰 n = _
  rw [projSmall, ι_descChain, dif_pos σ.2, Category.comp_id]
  rfl

instance mono_smallChainsIncl_f (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X) (n : ℕ) :
    Mono ((smallChainsIncl X 𝒰).f n) :=
  mono_of_mono_fac (smallChainsIncl_projSmall X 𝒰 n)

lemma ι_projSmall_incl_of_isSmall (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X) {n : ℕ}
    {σ : (TopCat.toSSet.obj X) _⦋n⦌} (hσ : IsSmall 𝒰 σ) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ projSmall X 𝒰 n ≫ (smallChainsIncl X 𝒰).f n =
      (TopCat.toSSet.obj X).ιChainComplex σ := by
  classical
  rw [← Category.assoc, projSmall, ι_descChain, dif_pos hσ]
  exact SSet.ι_chainComplexMap_f (X := smallSSet X 𝒰) (Y := TopCat.toSSet.obj X)
    (f := smallSSetIncl X 𝒰) (R := Mod2) (⟨σ, hσ⟩ : (smallSSet X 𝒰) _⦋n⦌)

lemma pushAffChain_projSmall_incl (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X) {n m : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (c : AffChain n m)
    (hc : ∀ v ∈ c.support, IsSmall 𝒰 (precompAff X σ v)) :
    pushAffChain X σ c ≫ projSmall X 𝒰 m ≫ (smallChainsIncl X 𝒰).f m = pushAffChain X σ c := by
  classical
  have hsum : c = ∑ v ∈ c.support, (c v) • Finsupp.single v (1 : ZMod 2) := by
    ext x; simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    split_ifs with h
    · rfl
    · exact not_not.mp h
  conv_lhs => rw [hsum, map_sum]
  conv_rhs => rw [hsum, map_sum]
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [map_smul, pushAffChain_single, Linear.smul_comp, ι_projSmall_incl_of_isSmall X 𝒰 (hc v hv)]

/-- `σ` becomes `𝒰`-small after `k` iterated barycentric subdivisions. -/
def IsSmallAt {X : TopCat.{0}} {ι : Type*} (𝒰 : ι → Set X) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (k : ℕ) : Prop :=
  ∀ u ∈ sdSimplicesIter n k, IsSmall 𝒰 (precompAff X σ u)

lemma isSmallAt_zero_iff {X : TopCat.{0}} {ι : Type*} (𝒰 : ι → Set X) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) : IsSmallAt 𝒰 σ 0 ↔ IsSmall 𝒰 σ := by
  simp [IsSmallAt, sdSimplicesIter]

lemma isSmallAt_succ {X : TopCat.{0}} {ι : Type*} (𝒰 : ι → Set X) {n k : ℕ}
    {σ : (TopCat.toSSet.obj X) _⦋n⦌} (h : IsSmallAt 𝒰 σ k) : IsSmallAt 𝒰 σ (k + 1) := by
  intro u hu
  obtain ⟨v, hv, hrange⟩ := sdSimplicesIter_succ_range_subset hu
  obtain ⟨i, hi⟩ := h v hv
  refine ⟨i, ?_⟩
  rintro x ⟨t, rfl⟩
  obtain ⟨s, hs⟩ := hrange ⟨t, rfl⟩
  refine hi ⟨s, ?_⟩
  simp only [precompAff, Equiv.apply_symm_apply, ContinuousMap.comp_apply] at hs ⊢
  rw [hs]

lemma isSmallAt_mono {X : TopCat.{0}} {ι : Type*} (𝒰 : ι → Set X) {n k k' : ℕ}
    {σ : (TopCat.toSSet.obj X) _⦋n⦌} (h : IsSmallAt 𝒰 σ k) (hle : k ≤ k') :
    IsSmallAt 𝒰 σ k' := by
  induction hle with
  | refl => exact h
  | step _ ih => exact isSmallAt_succ 𝒰 ih

lemma isSmallAt_face {X : TopCat.{0}} {ι : Type*} (𝒰 : ι → Set X) {n k : ℕ}
    {σ : (TopCat.toSSet.obj X) _⦋n + 1⦌} (j : Fin (n + 2)) (h : IsSmallAt 𝒰 σ k) :
    IsSmallAt 𝒰 ((TopCat.toSSet.obj X).δ j σ) k := by
  intro w hw
  obtain ⟨u, hu, r, hr⟩ := sdSimplicesIter_face_heredity j k hw
  obtain ⟨i, hi⟩ := h u hu
  refine ⟨i, ?_⟩
  rintro x ⟨t, rfl⟩
  rw [← precompAff_faceVerts, precompAff_comp, hr]
  have hface : (fun a => affineSimplex u (faceVerts r a)) = u ∘ r.succAbove := by
    funext a; exact affineSimplex_eval_stdVertex u (r.succAbove a)
  rw [← hface, ← precompAff_comp]
  exact hi ⟨affineSimplex (faceVerts r) t, by simp [precompAff]⟩

/-- By the Lebesgue number lemma on compact `Δ^n`, every singular simplex becomes `𝒰`-small
after finitely many barycentric subdivisions. -/
theorem exists_isSmallAt {X : TopCat.{0}} {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ∃ k : ℕ, IsSmallAt 𝒰 σ k := by
  let f : C(StdSimp n, X) := X.toSSetObjEquiv (.op ⦋n⦌) σ
  have hcov : (Set.univ : Set (StdSimp n)) ⊆ ⋃ i, f ⁻¹' interior (𝒰 i) := by
    intro x _
    have hx : f x ∈ ⋃ i, interior (𝒰 i) := by rw [h𝒰]; trivial
    simpa [Set.mem_iUnion] using hx
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ (X := StdSimp n)) (fun i => isOpen_interior.preimage f.continuous) hcov
  have hr1 : (n : ℝ) / (n + 1 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ hr1
  refine ⟨k, fun u hu => ?_⟩
  let x₀ : StdSimp n := affineSimplex u (stdVertex 0)
  obtain ⟨i, hi⟩ := hleb x₀ (Set.mem_univ _)
  refine ⟨i, ?_⟩
  rintro y ⟨t, rfl⟩
  have hdist : dist (affineSimplex u t) x₀ < δ :=
    calc dist (affineSimplex u t) x₀ ≤ simplexDiam u := dist_affineSimplex_le_simplexDiam u t _
      _ ≤ ((n : ℝ) / (n + 1 : ℝ)) ^ k := simplexDiam_sdSimplicesIter_le n k hu
      _ < δ := hk
  exact interior_subset (hi hdist)

/-- The least number of barycentric subdivisions making `σ` become `𝒰`-small. -/
noncomputable def smallOrder {X : TopCat.{0}} {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_isSmallAt 𝒰 h𝒰 σ)

lemma smallOrder_spec {X : TopCat.{0}} {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    IsSmallAt 𝒰 σ (smallOrder 𝒰 h𝒰 σ) :=
  @Nat.find_spec _ (Classical.decPred _) (exists_isSmallAt 𝒰 h𝒰 σ)

lemma smallOrder_eq_zero_of_isSmall {X : TopCat.{0}} {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) {n : ℕ} {σ : (TopCat.toSSet.obj X) _⦋n⦌}
    (hσ : IsSmall 𝒰 σ) : smallOrder 𝒰 h𝒰 σ = 0 :=
  Nat.eq_zero_of_le_zero (@Nat.find_min' _ (Classical.decPred _) _ 0 ((isSmallAt_zero_iff 𝒰 σ).mpr hσ))

lemma smallOrder_face_le {X : TopCat.{0}} {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌)
    (j : Fin (n + 2)) :
    smallOrder 𝒰 h𝒰 ((TopCat.toSSet.obj X).δ j σ) ≤ smallOrder 𝒰 h𝒰 σ :=
  @Nat.find_min' _ (Classical.decPred _) _ _ (isSmallAt_face 𝒰 j (smallOrder_spec 𝒰 h𝒰 σ))

/-! ### 2. Small-Chains Strong Deformation Retract and Homology Equivalence -/

/-- The adaptive subdivision homotopy component `D_n : C_n(X) ⟶ C_{n+1}(X)` sending each
`σ` to `D_{smallOrder σ}(σ)`. -/
noncomputable def smallHomotopyStep (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) (n : ℕ) :
    (singularChainComplex X).X n ⟶ (singularChainComplex X).X (n + 1) :=
  descChain fun σ =>
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ (sdPowHomotopy X (smallOrder 𝒰 h𝒰 σ)).hom n (n + 1)

/-- The raw homotopy data `D` as a degree-indexed family `C_i(X) ⟶ C_j(X)`. -/
noncomputable def smallHomotopyRaw (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) (i j : ℕ) :
    (singularChainComplex X).X i ⟶ (singularChainComplex X).X j :=
  if h : j = i + 1 then
    smallHomotopyStep X 𝒰 h𝒰 i ≫ eqToHom (congrArg (singularChainComplex X).X h.symm)
  else 0

lemma ι_smallHomotopyRaw_succ (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ smallHomotopyRaw X 𝒰 h𝒰 n (n + 1) =
      (TopCat.toSSet.obj X).ιChainComplex σ ≫
        (sdPowHomotopy X (smallOrder 𝒰 h𝒰 σ)).hom n (n + 1) := by
  simp [smallHomotopyRaw, smallHomotopyStep]

/-- The chain map `ρ_full = id + ∂D + D∂ : C_*(X) ⟶ C_*(X)`. -/
noncomputable def smallRetractFull (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) :
    singularChainComplex X ⟶ singularChainComplex X where
  f i := 𝟙 _ + dNext i (smallHomotopyRaw X 𝒰 h𝒰) + prevD i (smallHomotopyRaw X 𝒰 h𝒰)
  comm' m n hmn := by
    change n + 1 = m at hmn; subst hmn
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id]
    rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)]
    simp only [Category.assoc, HomologicalComplex.d_comp_d, comp_zero, add_zero]
    have hd : (singularChainComplex X).d (n + 1) n ≫ dNext n (smallHomotopyRaw X 𝒰 h𝒰) = 0 := by
      cases n with
      | zero => rw [dNext_eq_zero _ 0 (by simp), comp_zero]
      | succ k =>
        rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl),
          HomologicalComplex.d_comp_d_assoc, zero_comp]
    rw [hd, add_zero]

/-- Explicit chain homotopy `Homotopy (𝟙 C_*(X)) (smallRetractFull X 𝒰 h𝒰)`. -/
noncomputable def smallRetractFullHomotopy (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) :
    Homotopy (𝟙 (singularChainComplex X)) (smallRetractFull X 𝒰 h𝒰) where
  hom := smallHomotopyRaw X 𝒰 h𝒰
  zero i j hij := by
    have hne : j ≠ i + 1 := fun h => hij (by change i + 1 = j; exact h.symm)
    simp [smallHomotopyRaw, hne]
  comm i := by
    change 𝟙 _ = dNext i (smallHomotopyRaw X 𝒰 h𝒰) + prevD i (smallHomotopyRaw X 𝒰 h𝒰) +
      (𝟙 _ + dNext i (smallHomotopyRaw X 𝒰 h𝒰) + prevD i (smallHomotopyRaw X 𝒰 h𝒰))
    have hcancel :
        dNext i (smallHomotopyRaw X 𝒰 h𝒰) + prevD i (smallHomotopyRaw X 𝒰 h𝒰) +
          (𝟙 _ + dNext i (smallHomotopyRaw X 𝒰 h𝒰) + prevD i (smallHomotopyRaw X 𝒰 h𝒰)) =
        𝟙 _ + ((dNext i (smallHomotopyRaw X 𝒰 h𝒰) + dNext i (smallHomotopyRaw X 𝒰 h𝒰)) +
          (prevD i (smallHomotopyRaw X 𝒰 h𝒰) + prevD i (smallHomotopyRaw X 𝒰 h𝒰))) := by abel
    rw [hcancel, mod2_add_self, mod2_add_self, add_zero, add_zero]

private lemma sdPowHomotopy_add_of_le (X : TopCat.{0}) {r₀ k : ℕ} (hle : r₀ ≤ k) (i j : ℕ) :
    (sdPowHomotopy X k).hom i j + (sdPowHomotopy X r₀).hom i j =
      ∑ r ∈ Finset.Ico r₀ k, (sdPow X r).f i ≫ (sdHomotopy X).hom i j := by
  induction hle with
  | refl => simp [mod2_add_self]
  | @step m hm ih =>
    rw [sdPowHomotopy_hom_succ, Nat.Ico_succ_right_eq_insert_Ico hm,
      Finset.sum_insert (by simp), ← ih]
    abel

/-- Every image of `smallRetractFull` lands in `smallChains X 𝒰`. -/
lemma smallRetractFull_factors (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) (n : ℕ) :
    (smallRetractFull X 𝒰 h𝒰).f n ≫ projSmall X 𝒰 n ≫ (smallChainsIncl X 𝒰).f n =
      (smallRetractFull X 𝒰 h𝒰).f n := by
  refine SSet.chainComplex_hom_ext fun σ => ?_
  set k := smallOrder 𝒰 h𝒰 σ
  have hcomm := (sdPowHomotopy X k).comm n
  have hrewrite :
      (TopCat.toSSet.obj X).ιChainComplex σ ≫ (smallRetractFull X 𝒰 h𝒰).f n =
      (TopCat.toSSet.obj X).ιChainComplex σ ≫ (sdPow X k).f n +
        (TopCat.toSSet.obj X).ιChainComplex σ ≫
          (dNext n (sdPowHomotopy X k).hom + dNext n (smallHomotopyRaw X 𝒰 h𝒰)) := by
    have hprev : (TopCat.toSSet.obj X).ιChainComplex σ ≫ prevD n (smallHomotopyRaw X 𝒰 h𝒰) =
        (TopCat.toSSet.obj X).ιChainComplex σ ≫ prevD n (sdPowHomotopy X k).hom := by
      rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
        prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
        ← Category.assoc, ι_smallHomotopyRaw_succ, Category.assoc]
    have h1 : (𝟙 ((singularChainComplex X).X n) + prevD n (sdPowHomotopy X k).hom) =
        dNext n (sdPowHomotopy X k).hom + (sdPow X k).f n := by
      have h' := congrArg (· + prevD n (sdPowHomotopy X k).hom) hcomm
      dsimp only [HomologicalComplex.id_f] at h'
      calc 𝟙 _ + prevD n (sdPowHomotopy X k).hom
          = (dNext n (sdPowHomotopy X k).hom + prevD n (sdPowHomotopy X k).hom +
              (sdPow X k).f n) + prevD n (sdPowHomotopy X k).hom := h'
        _ = dNext n (sdPowHomotopy X k).hom + (sdPow X k).f n +
              (prevD n (sdPowHomotopy X k).hom + prevD n (sdPowHomotopy X k).hom) := by abel
        _ = _ := by rw [mod2_add_self, add_zero]
    simp only [smallRetractFull, Preadditive.comp_add, Category.comp_id]
    rw [hprev]
    calc (TopCat.toSSet.obj X).ιChainComplex σ +
            (TopCat.toSSet.obj X).ιChainComplex σ ≫ dNext n (smallHomotopyRaw X 𝒰 h𝒰) +
            (TopCat.toSSet.obj X).ιChainComplex σ ≫ prevD n (sdPowHomotopy X k).hom
        = (TopCat.toSSet.obj X).ιChainComplex σ ≫ (𝟙 _ + prevD n (sdPowHomotopy X k).hom) +
            (TopCat.toSSet.obj X).ιChainComplex σ ≫ dNext n (smallHomotopyRaw X 𝒰 h𝒰) := by
          rw [Preadditive.comp_add, Category.comp_id]; abel
      _ = (TopCat.toSSet.obj X).ιChainComplex σ ≫
            (dNext n (sdPowHomotopy X k).hom + (sdPow X k).f n) +
            (TopCat.toSSet.obj X).ιChainComplex σ ≫ dNext n (smallHomotopyRaw X 𝒰 h𝒰) := by rw [h1]
      _ = _ := by simp only [Preadditive.comp_add]; abel
  rw [← Category.assoc, hrewrite, Preadditive.add_comp]
  congr 1
  · rw [ι_sdPow_f]
    exact pushAffChain_projSmall_incl X 𝒰 σ _ fun v hv =>
      smallOrder_spec 𝒰 h𝒰 σ v (mem_sdSimplicesIter_of_mem_support_affSd_iter n k hv)
  · cases n with
    | zero => simp
    | succ m =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
        dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
        ← Preadditive.comp_add, SSet.ιChainComplex_d_assoc, Preadditive.sum_comp,
        Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Preadditive.zsmul_comp, mod2_zsmul_neg_one_pow, Preadditive.comp_add,
        ι_smallHomotopyRaw_succ, ← Preadditive.comp_add,
        sdPowHomotopy_add_of_le X (smallOrder_face_le 𝒰 h𝒰 σ j),
        Preadditive.comp_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hsmallr : IsSmallAt 𝒰 ((TopCat.toSSet.obj X).δ j σ) r :=
        isSmallAt_mono 𝒰 (smallOrder_spec 𝒰 h𝒰 _) (Finset.mem_Ico.mp hr).1
      have hstep : (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ j σ) ≫
          (sdPow X r).f m ≫ (sdHomotopy X).hom m (m + 1) =
          pushAffChain X ((TopCat.toSSet.obj X).δ j σ)
            ((affSd m)^[r] (Finsupp.single (stdVertex : AffSimplex m m) (1 : ZMod 2))) ≫
            (sdHomotopy X).hom m (m + 1) := by
        rw [← Category.assoc, ι_sdPow_f]
      rw [hstep]
      set τ := (TopCat.toSSet.obj X).δ j σ
      set c := (affSd m)^[r] (Finsupp.single (stdVertex : AffSimplex m m) (1 : ZMod 2))
      have hsum : c = ∑ v ∈ c.support, (c v) • Finsupp.single v (1 : ZMod 2) := by
        ext x; simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
        split_ifs with h
        · rfl
        · exact not_not.mp h
      rw [hsum, map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [map_smul, pushAffChain_single, Linear.smul_comp, Linear.smul_comp, ι_sdHomotopy_hom]
      congr 1
      have htv : IsSmall 𝒰 (precompAff X τ v) :=
        hsmallr v (mem_sdSimplicesIter_of_mem_support_affSd_iter m r hv)
      exact pushAffChain_projSmall_incl X 𝒰 (precompAff X τ v) _ fun w _ =>
        isSmall_precompAff 𝒰 htv w

/-- The retraction chain map `ρ : C_*(X) ⟶ smallChains X 𝒰`. -/
noncomputable def smallRetract (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) :
    singularChainComplex X ⟶ smallChains X 𝒰 where
  f n := (smallRetractFull X 𝒰 h𝒰).f n ≫ projSmall X 𝒰 n
  comm' m n _ := by
    rw [← cancel_mono ((smallChainsIncl X 𝒰).f n)]
    calc ((smallRetractFull X 𝒰 h𝒰).f m ≫ projSmall X 𝒰 m) ≫
          (smallChains X 𝒰).d m n ≫ (smallChainsIncl X 𝒰).f n
        = ((smallRetractFull X 𝒰 h𝒰).f m ≫ projSmall X 𝒰 m ≫ (smallChainsIncl X 𝒰).f m) ≫
            (singularChainComplex X).d m n := by
          rw [← (smallChainsIncl X 𝒰).comm m n]; simp only [Category.assoc]
      _ = (smallRetractFull X 𝒰 h𝒰).f m ≫ (singularChainComplex X).d m n := by
          rw [smallRetractFull_factors]
      _ = (singularChainComplex X).d m n ≫ (smallRetractFull X 𝒰 h𝒰).f n :=
          (smallRetractFull X 𝒰 h𝒰).comm m n
      _ = (singularChainComplex X).d m n ≫
            ((smallRetractFull X 𝒰 h𝒰).f n ≫ projSmall X 𝒰 n ≫ (smallChainsIncl X 𝒰).f n) := by
          rw [smallRetractFull_factors]
      _ = ((singularChainComplex X).d m n ≫ (smallRetractFull X 𝒰 h𝒰).f n ≫ projSmall X 𝒰 n) ≫
            (smallChainsIncl X 𝒰).f n := by simp only [Category.assoc]

lemma smallRetract_comp_incl (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) :
    smallRetract X 𝒰 h𝒰 ≫ smallChainsIncl X 𝒰 = smallRetractFull X 𝒰 h𝒰 :=
  HomologicalComplex.hom_ext _ _ fun n => smallRetractFull_factors X 𝒰 h𝒰 n

lemma smallRetractFull_on_small (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) {n : ℕ}
    {σ : (TopCat.toSSet.obj X) _⦋n⦌} (hσ : IsSmall 𝒰 σ) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ (smallRetractFull X 𝒰 h𝒰).f n =
      (TopCat.toSSet.obj X).ιChainComplex σ := by
  simp only [smallRetractFull, Preadditive.comp_add, Category.comp_id]
  have hprev : (TopCat.toSSet.obj X).ιChainComplex σ ≫ prevD n (smallHomotopyRaw X 𝒰 h𝒰) = 0 := by
    rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
      ← Category.assoc, ι_smallHomotopyRaw_succ, smallOrder_eq_zero_of_isSmall 𝒰 h𝒰 hσ,
      sdPowHomotopy_hom_zero, comp_zero, zero_comp]
  have hdnext : (TopCat.toSSet.obj X).ιChainComplex σ ≫ dNext n (smallHomotopyRaw X 𝒰 h𝒰) = 0 := by
    cases n with
    | zero => rw [dNext_eq_zero _ 0 (by simp), comp_zero]
    | succ m =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
        SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hδ : IsSmall 𝒰 ((TopCat.toSSet.obj X).δ j σ) :=
        isSmall_map 𝒰 (SimplexCategory.δ j) hσ
      rw [Preadditive.zsmul_comp, mod2_zsmul_neg_one_pow, ι_smallHomotopyRaw_succ,
        smallOrder_eq_zero_of_isSmall 𝒰 h𝒰 hδ, sdPowHomotopy_hom_zero, comp_zero]
  rw [hdnext, hprev, add_zero, add_zero]

lemma incl_comp_smallRetract (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) :
    smallChainsIncl X 𝒰 ≫ smallRetract X 𝒰 h𝒰 = 𝟙 (smallChains X 𝒰) := by
  refine HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun σ => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id, ← Category.assoc,
    SSet.ι_chainComplexMap_f]
  change (TopCat.toSSet.obj X).ιChainComplex σ.1 ≫ (smallRetractFull X 𝒰 h𝒰).f n ≫ projSmall X 𝒰 n = _
  rw [← Category.assoc, smallRetractFull_on_small X 𝒰 h𝒰 σ.2]
  classical
  rw [projSmall, ι_descChain, dif_pos σ.2]
  rfl

/-- **Small-Chains Strong Deformation Retract:** `smallChains X 𝒰 ≃ singularChainComplex X`. -/
noncomputable def smallChainsIncl_homotopyEquiv (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) :
    HomotopyEquiv (smallChains X 𝒰) (singularChainComplex X) where
  hom := smallChainsIncl X 𝒰
  inv := smallRetract X 𝒰 h𝒰
  homotopyHomInvId := Homotopy.ofEq (incl_comp_smallRetract X 𝒰 h𝒰)
  homotopyInvHomId :=
    (Homotopy.ofEq (smallRetract_comp_incl X 𝒰 h𝒰)).trans
      (smallRetractFullHomotopy X 𝒰 h𝒰).symm

/-- **Small-Chains Homology Isomorphism:** `H_n(smallChains X 𝒰; 𝔽₂) ≅ H_n(X; 𝔽₂)`. -/
noncomputable def smallChainsHomologyIso (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) (n : ℕ) :
    (smallChains X 𝒰).homology n ≅ (singularChainComplex X).homology n :=
  (smallChainsIncl_homotopyEquiv X 𝒰 h𝒰).toHomologyIso n

/-! ### 3. Dual Mod-2 Cochain Complex and Cohomology Equivalence -/

/-- Dualization of a morphism `φ : A ⟶ B` in `ModuleCat (ZMod 2)` to `Hom(B, 𝔽₂) ⟶ Hom(A, 𝔽₂)`. -/
noncomputable def mod2DualHom {A B : ModuleCat.{0} (ZMod 2)} (φ : A ⟶ B) :
    ModuleCat.of (ZMod 2) (B ⟶ Mod2) ⟶ ModuleCat.of (ZMod 2) (A ⟶ Mod2) :=
  ModuleCat.ofHom
    { toFun := fun c => φ ≫ c
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun r c => by
        change φ ≫ (r • c) = r • (φ ≫ c)
        exact Linear.comp_smul A B Mod2 φ r c }

@[simp]
lemma mod2DualHom_apply {A B : ModuleCat.{0} (ZMod 2)} (φ : A ⟶ B) (c : B ⟶ Mod2) :
    mod2DualHom φ c = φ ≫ c := rfl

lemma mod2DualHom_comp {A B C : ModuleCat.{0} (ZMod 2)} (φ : A ⟶ B) (ψ : B ⟶ C) :
    mod2DualHom ψ ≫ mod2DualHom φ = mod2DualHom (φ ≫ ψ) :=
  ModuleCat.hom_ext <| LinearMap.ext fun c => (Category.assoc φ ψ c).symm

lemma mod2DualHom_zero {A B : ModuleCat.{0} (ZMod 2)} :
    mod2DualHom (0 : A ⟶ B) = 0 :=
  ModuleCat.hom_ext <| LinearMap.ext fun c => by change (0 : A ⟶ B) ≫ c = 0; exact zero_comp

lemma mod2DualHom_id (A : ModuleCat.{0} (ZMod 2)) :
    mod2DualHom (𝟙 A) = 𝟙 (ModuleCat.of (ZMod 2) (A ⟶ Mod2)) :=
  ModuleCat.hom_ext <| LinearMap.ext fun c => Category.id_comp c

lemma mod2DualHom_add {A B : ModuleCat.{0} (ZMod 2)} (φ ψ : A ⟶ B) :
    mod2DualHom (φ + ψ) = mod2DualHom φ + mod2DualHom ψ :=
  ModuleCat.hom_ext <| LinearMap.ext fun c => by
    change (φ + ψ) ≫ c = φ ≫ c + ψ ≫ c; exact Preadditive.add_comp _ _ _ _ _ _

/-- Dual mod-2 cochain complex `Hom(K_n, 𝔽₂)` of a chain complex `K` in `ModuleCat (ZMod 2)`. -/
noncomputable def mod2CochainComplex (K : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ) :
    CochainComplex (ModuleCat.{0} (ZMod 2)) ℕ where
  X n := ModuleCat.of (ZMod 2) (K.X n ⟶ Mod2)
  d i j := mod2DualHom (K.d j i)
  shape i j hij := by
    rw [K.shape j i (fun h => hij (by change i + 1 = j; exact h)), mod2DualHom_zero]
  d_comp_d' i j k _ _ := by
    rw [mod2DualHom_comp, K.d_comp_d, mod2DualHom_zero]

/-- Contravariant cochain map induced by a chain map `f : K ⟶ L`. -/
noncomputable def mod2CochainMap {K L : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ} (f : K ⟶ L) :
    mod2CochainComplex L ⟶ mod2CochainComplex K where
  f n := mod2DualHom (f.f n)
  comm' i j _ := by
    change mod2DualHom (f.f i) ≫ mod2DualHom (K.d j i) =
      mod2DualHom (L.d j i) ≫ mod2DualHom (f.f j)
    rw [mod2DualHom_comp, mod2DualHom_comp, f.comm]

/-- Contravariant cochain homotopy induced by a chain homotopy `h : Homotopy f g`. -/
noncomputable def mod2CochainHomotopy {K L : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ}
    {f g : K ⟶ L} (h : Homotopy f g) :
    Homotopy (mod2CochainMap f) (mod2CochainMap g) where
  hom i j := mod2DualHom (h.hom j i)
  zero i j hij := by
    change mod2DualHom (h.hom j i) = 0
    rw [h.zero j i (fun hw => hij (by change j + 1 = i; exact hw)), mod2DualHom_zero]
  comm i := by
    let H : ∀ a b : ℕ, (mod2CochainComplex L).X a ⟶ (mod2CochainComplex K).X b :=
      fun a b => mod2DualHom (h.hom b a)
    have hd1 : dNext i H = (mod2DualHom (prevD i h.hom) :
        (mod2CochainComplex L).X i ⟶ (mod2CochainComplex K).X i) := by
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel i (i + 1) from rfl),
        prevD_eq _ (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl)]
      exact mod2DualHom_comp (h.hom i (i + 1)) (L.d (i + 1) i)
    have hd2 : prevD i H = (mod2DualHom (dNext i h.hom) :
        (mod2CochainComplex L).X i ⟶ (mod2CochainComplex K).X i) := by
      cases i with
      | zero =>
        rw [prevD_eq_zero _ 0 (by simp), dNext_eq_zero _ 0 (by simp)]
        exact (mod2DualHom_zero (A := K.X 0) (B := L.X 0)).symm
      | succ m =>
        rw [prevD_eq _ (show (ComplexShape.up ℕ).Rel m (m + 1) from rfl),
          dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl)]
        exact mod2DualHom_comp (K.d (m + 1) m) (h.hom m (m + 1))
    show (mod2CochainMap f).f i = dNext i H + prevD i H + (mod2CochainMap g).f i
    rw [hd1, hd2]
    change mod2DualHom (f.f i) =
      mod2DualHom (prevD i h.hom) + mod2DualHom (dNext i h.hom) + mod2DualHom (g.f i)
    rw [← mod2DualHom_add, ← mod2DualHom_add, add_comm (prevD i h.hom), ← h.comm i]

/-- A chain homotopy equivalence induces a dual cochain homotopy equivalence. -/
noncomputable def mod2CochainHomotopyEquiv {K L : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ}
    (e : HomotopyEquiv K L) :
    HomotopyEquiv (mod2CochainComplex L) (mod2CochainComplex K) where
  hom := mod2CochainMap e.hom
  inv := mod2CochainMap e.inv
  homotopyHomInvId :=
    (Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun n => mod2DualHom_comp (e.inv.f n) (e.hom.f n))).trans
      ((mod2CochainHomotopy e.homotopyInvHomId).trans
        (Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun n => mod2DualHom_id (L.X n))))
  homotopyInvHomId :=
    (Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun n => mod2DualHom_comp (e.hom.f n) (e.inv.f n))).trans
      ((mod2CochainHomotopy e.homotopyHomInvId).trans
        (Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun n => mod2DualHom_id (K.X n))))

/-- **Small-Chains Cohomology Isomorphism:** `H^n(X; 𝔽₂) ≅ H^n(smallChains X 𝒰; 𝔽₂)`. -/
noncomputable def smallChainsCohomologyIso (X : TopCat.{0}) {ι : Type*} (𝒰 : ι → Set X)
    (h𝒰 : (⋃ i, interior (𝒰 i)) = Set.univ) (n : ℕ) :
    (mod2CochainComplex (singularChainComplex X)).homology n ≅
      (mod2CochainComplex (smallChains X 𝒰)).homology n :=
  (mod2CochainHomotopyEquiv (smallChainsIncl_homotopyEquiv X 𝒰 h𝒰)).toHomologyIso n

end SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
