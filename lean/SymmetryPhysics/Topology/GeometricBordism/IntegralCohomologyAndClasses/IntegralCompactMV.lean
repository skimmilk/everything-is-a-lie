/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Compactness.LocallyCompact
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralRelCohomologyMV
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralCompactCohomology

/-!
# Compactly Supported Integral Cohomology Pushforward and Mayer–Vietoris Sequence

1. **Extension-by-zero pushforward:** `intOpenInclRelCohomologyEquiv`,
   `intCompactCohomologyPush`, `intCompactCohomologyPush_comp`, and
   `intDualityMap_compactCohomologyPush`.
2. **Compactly supported integral Mayer–Vietoris sequence:** `intMvCompactIncl`,
   `intMvCompactSum`, `intMvCompactDelta`, and exactness `intMvCompact_exact_j`,
   `intMvCompact_exact_δ`, `intMvCompact_exact_i`, plus degree-0 injectivity
   `intMvCompactIncl_zero_inj`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open scoped BigOperators

/-! ### 1. Extension-by-Zero `intCompactCohomologyPush` and Compatibility with `intDualityMap` -/

/-- Linear equivalence `IntTopRelCohomology X S k ≃ₗ[ℤ] IntTopRelCohomology X T k` along a set equality. -/
def intTopRelCohomologyCastSet {X : Type} [TopologicalSpace X] {S T : Set X} (h : S = T) (k : ℕ) :
    IntTopRelCohomology X S k ≃ₗ[ℤ] IntTopRelCohomology X T k := h ▸ LinearEquiv.refl ℤ _

lemma intTopRelCohomologyMap_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)}
    {hf : Set.MapsTo f A B} {hg : Set.MapsTo g B C} {hh : Set.MapsTo h A C}
    (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopRelCohomology Z C k) :
    intTopRelCohomologyMap f hf k (intTopRelCohomologyMap g hg k x) = intTopRelCohomologyMap h hh k x :=
  Quotient.inductionOn' x fun α => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))

lemma intTopRelCohomologyMap_id_apply {X : Type} [TopologicalSpace X] {A : Set X} (k : ℕ)
    (x : IntTopRelCohomology X A k) :
    intTopRelCohomologyMap (ContinuousMap.id X) (fun _ h => h) k x = x :=
  Quotient.inductionOn' x fun α => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun _ =>
    congrArg α.1 (((TopCat.of X).toSSetObjEquiv _).injective (by ext _; rfl))))

private lemma intTopRelCohomology_excision_apply {X : Type} [TopologicalSpace X] {A Z : Set X}
    (hZA : closure Z ⊆ interior A) (n : ℕ) (α : IntTopRelCohomology X A n) :
    intTopRelCohomology_excision hZA n α =
      intTopRelCohomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Zᶜ : Set X), X)) (fun _ h => h) n α :=
  Quotient.inductionOn' α fun f => congrArg (intRelCohomologyMk _ _ n) (Subtype.ext (funext fun _ =>
    congrArg f.1 (((TopCat.of X).toSSetObjEquiv _).injective (by ext _; rfl))))

section CompactMV

variable {M : Type} [TopologicalSpace M] [T2Space M]

/-- For open `U ⊆ V` in Hausdorff `M` and compact `K ⊆ U`, restriction `H^k(V, V \ K; ℤ) ≃ₗ[ℤ] H^k(U, U \ K; ℤ)` is an equivalence. -/
def intOpenInclRelCohomologyEquiv {U V : Set M} (hU : IsOpen U) (hUV : U ⊆ V) (K : CompactIn U) (k : ℕ) :
    IntTopRelCohomology ↥V (uCompl V ⟨K.1, K.2.1, K.2.2.trans hUV⟩) k ≃ₗ[ℤ] IntTopRelCohomology ↥U (uCompl U K) k := by
  let KV : CompactIn V := ⟨K.1, K.2.1, K.2.2.trans hUV⟩; let W : Set ↥V := Subtype.val ⁻¹' U
  have hExc : closure (Wᶜ : Set ↥V) ⊆ interior (uCompl V KV) := by
    have hopen : IsOpen (uCompl V KV) := K.2.1.isClosed.isOpen_compl.preimage continuous_subtype_val
    rw [(hU.preimage continuous_subtype_val).isClosed_compl.closure_eq, hopen.interior_eq]; exact fun y hy hK => hy (K.2.2 hK)
  let ef : C(↥U, ↥((Wᶜ)ᶜ : Set ↥V)) := ⟨fun u => ⟨⟨u.1, hUV u.2⟩, fun h => h u.2⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let eg : C(↥((Wᶜ)ᶜ : Set ↥V), ↥U) := ⟨fun w => ⟨w.1.1, not_not.mp w.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let e1 := intTopRelCohomology_excision hExc k
  let e2 : IntTopRelCohomology ↥((Wᶜ)ᶜ : Set ↥V) (Subtype.val ⁻¹' uCompl V KV) k ≃ₗ[ℤ] IntTopRelCohomology ↥U (uCompl U K) k :=
    LinearEquiv.ofLinearMap
      (intTopRelCohomologyMap (A := uCompl U K) (B := Subtype.val ⁻¹' uCompl V KV) ef (fun _ h => h) k)
      (intTopRelCohomologyMap (A := Subtype.val ⁻¹' uCompl V KV) (B := uCompl U K) eg (fun _ h => h) k)
      (LinearMap.ext fun α => (intTopRelCohomologyMap_comp_apply (A := uCompl U K) (B := Subtype.val ⁻¹' uCompl V KV) (C := uCompl U K) (hf := fun _ h => h) (hg := fun _ h => h) (h := ContinuousMap.id _) (hh := fun _ h => h) (fun _ => rfl) k α).trans (intTopRelCohomologyMap_id_apply k α))
      (LinearMap.ext fun α => (intTopRelCohomologyMap_comp_apply (A := Subtype.val ⁻¹' uCompl V KV) (B := uCompl U K) (C := Subtype.val ⁻¹' uCompl V KV) (hf := fun _ h => h) (hg := fun _ h => h) (h := ContinuousMap.id _) (hh := fun _ h => h) (fun _ => rfl) k α).trans (intTopRelCohomologyMap_id_apply k α))
  refine LinearEquiv.ofBijective (intTopRelCohomologyMap (openIncl hUV) (uCompl_openIncl_mapsTo hUV K) k) ?_
  have hEq : (intTopRelCohomologyMap (openIncl hUV) (uCompl_openIncl_mapsTo hUV K) k : _ → _) = e2 ∘ e1 := funext fun α => by
    change _ = intTopRelCohomologyMap (A := uCompl U K) (B := Subtype.val ⁻¹' uCompl V KV) ef (fun _ h => h) k (intTopRelCohomology_excision hExc k α)
    rw [intTopRelCohomology_excision_apply hExc k α]; exact (intTopRelCohomologyMap_comp_apply (fun _ => rfl) k α).symm
  rw [hEq]; exact e2.bijective.comp e1.bijective

@[simp] lemma intOpenInclRelCohomologyEquiv_apply {U V : Set M} (hU : IsOpen U) (hUV : U ⊆ V)
    (K : CompactIn U) (k : ℕ) (β : IntTopRelCohomology ↥V (uCompl V ⟨K.1, K.2.1, K.2.2.trans hUV⟩) k) :
    intOpenInclRelCohomologyEquiv hU hUV K k β = intTopRelCohomologyMap (openIncl hUV) (uCompl_openIncl_mapsTo hUV K) k β := rfl

lemma intOpenInclRelCohomologyEquiv_comp {U V W : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) (hVW : V ⊆ W) (K : CompactIn U) (k : ℕ)
    (γ : IntTopRelCohomology ↥W (uCompl W ⟨K.1, K.2.1, K.2.2.trans (hUV.trans hVW)⟩) k) :
    intOpenInclRelCohomologyEquiv hU hUV K k (intOpenInclRelCohomologyEquiv hV hVW ⟨K.1, K.2.1, K.2.2.trans hUV⟩ k γ) =
      intOpenInclRelCohomologyEquiv hU (hUV.trans hVW) K k γ := by
  simp only [intOpenInclRelCohomologyEquiv_apply]; exact intTopRelCohomologyMap_comp_apply (fun _ => rfl) k γ

lemma intOpenInclRelCohomologyEquiv_res {U V : Set M} (hU : IsOpen U) (hUV : U ⊆ V)
    {K₁ K₂ : CompactIn U} (h : K₁ ≤ K₂) (k : ℕ) (β : IntTopRelCohomology ↥V (uCompl V ⟨K₁.1, K₁.2.1, K₁.2.2.trans hUV⟩) k) :
    intOpenInclRelCohomologyEquiv hU hUV K₂ k (intCompactRes V k ⟨K₁.1, K₁.2.1, K₁.2.2.trans hUV⟩ ⟨K₂.1, K₂.2.1, K₂.2.2.trans hUV⟩ h β) =
      intCompactRes U k K₁ K₂ h (intOpenInclRelCohomologyEquiv hU hUV K₁ k β) := by
  simp only [intOpenInclRelCohomologyEquiv_apply, intCompactRes]
  exact (intTopRelCohomologyMap_comp_apply (h := openIncl hUV) (hh := (uCompl_openIncl_mapsTo hUV K₁).mono_left (uCompl_mapsTo U h)) (fun _ => rfl) k β).trans
    (intTopRelCohomologyMap_comp_apply (h := openIncl hUV) (hh := (uCompl_openIncl_mapsTo hUV K₁).mono_left (uCompl_mapsTo U h)) (fun _ => rfl) k β).symm

lemma intOpenInclRelCohomologyEquiv_symm_res {U V : Set M} (hU : IsOpen U) (hUV : U ⊆ V)
    {K₁ K₂ : CompactIn U} (h : K₁ ≤ K₂) (k : ℕ) (α : IntTopRelCohomology ↥U (uCompl U K₁) k) :
    (intOpenInclRelCohomologyEquiv hU hUV K₂ k).symm (intCompactRes U k K₁ K₂ h α) =
      intCompactRes V k ⟨K₁.1, K₁.2.1, K₁.2.2.trans hUV⟩ ⟨K₂.1, K₂.2.1, K₂.2.2.trans hUV⟩ h ((intOpenInclRelCohomologyEquiv hU hUV K₁ k).symm α) := by
  apply (intOpenInclRelCohomologyEquiv hU hUV K₂ k).injective
  rw [LinearEquiv.apply_symm_apply, intOpenInclRelCohomologyEquiv_res, LinearEquiv.apply_symm_apply]

/-- Extension-by-zero pushforward `H^k_c(U; ℤ) →ₗ[ℤ] H^k_c(V; ℤ)` for open `U ⊆ V`. -/
def intCompactCohomologyPush {U V : Set M} (hU : IsOpen U) (hUV : U ⊆ V) (k : ℕ) :
    IntCompactCohomology U k →ₗ[ℤ] IntCompactCohomology V k :=
  intCompactCohomologyLift U k
    (fun K => (intCompactCohomologyOf V k ⟨K.1, K.2.1, K.2.2.trans hUV⟩).comp (intOpenInclRelCohomologyEquiv hU hUV K k).symm.toLinearMap)
    (fun K₁ K₂ h α => by
      change intCompactCohomologyOf V k _ ((intOpenInclRelCohomologyEquiv hU hUV K₂ k).symm (intCompactRes U k K₁ K₂ h α)) = _
      rw [intOpenInclRelCohomologyEquiv_symm_res, intCompactCohomologyOf_res]; rfl)

@[simp] lemma intCompactCohomologyPush_of {U V : Set M} (hU : IsOpen U) (hUV : U ⊆ V)
    (K : CompactIn U) (k : ℕ) (α : IntTopRelCohomology ↥U (uCompl U K) k) :
    intCompactCohomologyPush hU hUV k (intCompactCohomologyOf U k K α) =
      intCompactCohomologyOf V k ⟨K.1, K.2.1, K.2.2.trans hUV⟩ ((intOpenInclRelCohomologyEquiv hU hUV K k).symm α) :=
  intCompactCohomologyLift_of U k _ _ K α

lemma intCompactCohomologyPush_comp {U V W : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) (hVW : V ⊆ W) (k : ℕ) (x : IntCompactCohomology U k) :
    intCompactCohomologyPush hV hVW k (intCompactCohomologyPush hU hUV k x) = intCompactCohomologyPush hU (hUV.trans hVW) k x := by
  obtain ⟨K, α, rfl⟩ := intCompactCohomology_exists_of U k x
  rw [intCompactCohomologyPush_of, intCompactCohomologyPush_of, intCompactCohomologyPush_of]
  apply congrArg (intCompactCohomologyOf W k _); apply (intOpenInclRelCohomologyEquiv hU (hUV.trans hVW) K k).injective
  rw [LinearEquiv.apply_symm_apply, ← intOpenInclRelCohomologyEquiv_comp hU hV hUV hVW K k, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Compatibility of `intDualityMap` with extension-by-zero `intCompactCohomologyPush`. -/
theorem intDualityMap_compactCohomologyPush {d : ℕ} (O : IntOrientationSystem M d) {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (k : ℕ) (x : IntCompactCohomology U k) :
    intDualityMap O V hV k (intCompactCohomologyPush hU hUV k x) = intZHomologyMap (openIncl hUV) ((d : ℤ) - k) (intDualityMap O U hU k x) := by
  by_cases hk : k ≤ d
  · obtain ⟨K, α, rfl⟩ := intCompactCohomology_exists_of U k x
    let β := (intOpenInclRelCohomologyEquiv hU hUV K k).symm α
    have hα : intTopRelCohomologyMap (openIncl hUV) (uCompl_openIncl_mapsTo hUV K) k β = α := (intOpenInclRelCohomologyEquiv hU hUV K k).apply_symm_apply α
    apply (intZHomologySubEquiv ↥V hk).injective
    have hZmap : ∀ (m : ℤ) (n : ℕ) (hm : m = (n : ℤ)) (z : IntZHomology ↥U m),
        (hm.symm ▸ intZHomologyOfNatEquiv ↥V n) (intZHomologyMap (openIncl hUV) m z) =
          intTopHomologyMap (openIncl hUV) n ((hm.symm ▸ intZHomologyOfNatEquiv ↥U n) z) := by rintro _ n rfl z; rfl
    have hEval : ∀ (W : Set M) (hW : IsOpen W) (S : CompactIn W) (γ : IntTopRelCohomology ↥W (uCompl W S) k),
        intZHomologySubEquiv ↥W hk (intDualityMap O W hW k (intCompactCohomologyOf W k S γ)) =
          intRelCapRel (topSSet ↥W) (subspaceSubcomplex ↥W (uCompl W S))
            (intRelHomologyCast _ _ (Nat.sub_add_cancel hk).symm (O.fundClass W hW S)) γ := fun W hW S γ => by
      dsimp only [intDualityMap]; rw [dif_pos hk]; change intZHomologySubEquiv _ hk ((intZHomologySubEquiv _ hk).symm _) = _
      rw [LinearEquiv.apply_symm_apply, intCompactCohomologyLift_of]
    rw [intCompactCohomologyPush_of, hEval V hV _ β,
      show intZHomologySubEquiv ↥V hk (intZHomologyMap (openIncl hUV) ((d : ℤ) - k) _) =
        intTopHomologyMap (openIncl hUV) (d - k) (intZHomologySubEquiv ↥U hk (intDualityMap O U hU k (intCompactCohomologyOf U k K α))) from
        hZmap ((d : ℤ) - k) (d - k) (by omega) _, hEval U hU K α, ← hα, intTopRelCapRel_natural]; congr 1
    have hcast : ∀ (m : ℕ) (hm : d = m) (z : IntTopRelHomology ↥U (uCompl U K) d),
        intTopRelHomologyMap (openIncl hUV) (uCompl_openIncl_mapsTo hUV K) m (intRelHomologyCast _ _ hm z) =
        intRelHomologyCast _ _ hm (intTopRelHomologyMap (openIncl hUV) (uCompl_openIncl_mapsTo hUV K) d z) := by rintro _ rfl _; rfl
    rw [hcast _ _ _, O.compat_open U V hU hV hUV K]
  · simp [intDualityMap, hk]

/-! ### 2. Compactly Supported Integral Mayer–Vietoris Sequence -/

lemma intCompact_union_decomp {M : Type} [TopologicalSpace M] [LocallyCompactSpace M]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (C : CompactIn (U ∪ V)) :
    ∃ (K : CompactIn U) (L : CompactIn V), C.1 ⊆ K.1 ∪ L.1 := by
  classical
  have hpt : ∀ x ∈ C.1, ∃ N : Set M, IsCompact N ∧ x ∈ interior N ∧ (N ⊆ U ∨ N ⊆ V) := fun x hx =>
    (C.2.2 hx).elim (fun hxU => let ⟨N, h1, h2, h3⟩ := exists_compact_subset hU hxU; ⟨N, h1, h2, Or.inl h3⟩)
      (fun hxV => let ⟨N, h1, h2, h3⟩ := exists_compact_subset hV hxV; ⟨N, h1, h2, Or.inr h3⟩)
  choose N hNc hNint hNsub using fun x : C.1 => hpt x.1 x.2
  obtain ⟨t, ht⟩ := C.2.1.elim_finite_subcover (fun x : C.1 => interior (N x)) (fun _ => isOpen_interior)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hNint ⟨y, hy⟩⟩)
  let tU := t.filter fun x => N x ⊆ U; let tV := t.filter fun x => ¬(N x ⊆ U)
  refine ⟨⟨⋃ x ∈ tU, N x, tU.isCompact_biUnion fun x _ => hNc x, Set.iUnion₂_subset fun x hx => (Finset.mem_filter.mp hx).2⟩,
    ⟨⋃ x ∈ tV, N x, tV.isCompact_biUnion fun x _ => hNc x, Set.iUnion₂_subset fun x hx => (hNsub x).resolve_left (Finset.mem_filter.mp hx).2⟩,
    fun y hy => by
      rcases Set.mem_iUnion₂.mp (ht hy) with ⟨x, hxt, hyx⟩
      by_cases hxU : N x ⊆ U
      · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hxt, hxU⟩) (interior_subset hyx))
      · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hxt, hxU⟩) (interior_subset hyx))⟩

abbrev intCompactUnion {U V : Set M} (K : CompactIn U) (L : CompactIn V) : CompactIn (U ∪ V) := ⟨K.1 ∪ L.1, K.2.1.union L.2.1, Set.union_subset_union K.2.2 L.2.2⟩
abbrev intCompactInter {U V : Set M} (K : CompactIn U) (L : CompactIn V) : CompactIn (U ∩ V) := ⟨K.1 ∩ L.1, K.2.1.inter L.2.1, Set.inter_subset_inter K.2.2 L.2.2⟩
abbrev intCompactInUnionL {U V : Set M} (K : CompactIn U) : CompactIn (U ∪ V) := ⟨K.1, K.2.1, K.2.2.trans Set.subset_union_left⟩
abbrev intCompactInUnionR {U V : Set M} (L : CompactIn V) : CompactIn (U ∪ V) := ⟨L.1, L.2.1, L.2.2.trans Set.subset_union_right⟩

omit [T2Space M] in
lemma intUCompl_union_eq_inter {U V : Set M} (K : CompactIn U) (L : CompactIn V) :
    uCompl (U ∪ V) (intCompactUnion K L) = uCompl (U ∪ V) (intCompactInUnionL K) ∩ uCompl (U ∪ V) (intCompactInUnionR L) := by
  ext x; simp [uCompl]

lemma intUCompl_inter_eq_union {U V : Set M} (K : CompactIn U) (L : CompactIn V) :
    uCompl (U ∪ V) ⟨(intCompactInter K L).1, (intCompactInter K L).2.1,
        (intCompactInter K L).2.2.trans (Set.inter_subset_left.trans Set.subset_union_left)⟩ =
      uCompl (U ∪ V) (intCompactInUnionL K) ∪ uCompl (U ∪ V) (intCompactInUnionR L) := by
  ext x; simp only [uCompl, Set.mem_preimage, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union, not_and_or]

lemma intUCompl_isOpen (W : Set M) (K : CompactIn W) : IsOpen (uCompl W K) :=
  K.2.1.isClosed.isOpen_compl.preimage continuous_subtype_val

/-- Levelwise connecting homomorphism `H^k(U ∪ V, (U ∪ V) \ (K ∪ L); ℤ) →ₗ[ℤ] H^{k+1}(U ∩ V, (U ∩ V) \ (K ∩ L); ℤ)`. -/
def intMvDeltaAt {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (K : CompactIn U) (L : CompactIn V) (k : ℕ) :
    IntTopRelCohomology ↥(U ∪ V : Set M) (uCompl (U ∪ V) (intCompactUnion K L)) k →ₗ[ℤ]
      IntTopRelCohomology ↥(U ∩ V : Set M) (uCompl (U ∩ V) (intCompactInter K L)) (k + 1) :=
  ((intOpenInclRelCohomologyEquiv (hU.inter hV) (Set.inter_subset_left.trans Set.subset_union_left)
      (intCompactInter K L) (k + 1)).toLinearMap.comp
    (intTopRelCohomologyCastSet (intUCompl_inter_eq_union K L).symm (k + 1)).toLinearMap).comp
    ((intRelCohMVDelta (intUCompl_isOpen (U ∪ V) (intCompactInUnionL K))
      (intUCompl_isOpen (U ∪ V) (intCompactInUnionR L)) k).comp
      (intTopRelCohomologyCastSet (intUCompl_union_eq_inter K L) k).toLinearMap)

private lemma intMvDeltaAt_natural {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) {K₁ K₂ : CompactIn U} {L₁ L₂ : CompactIn V}
    (hK : K₁ ≤ K₂) (hL : L₁ ≤ L₂) (k : ℕ) (α : IntTopRelCohomology ↥(U ∪ V : Set M) (uCompl (U ∪ V) (intCompactUnion K₁ L₁)) k) :
    intMvDeltaAt hU hV K₂ L₂ k (intCompactRes (U ∪ V) k (intCompactUnion K₁ L₁) (intCompactUnion K₂ L₂) (Set.union_subset_union hK hL) α) =
      intCompactRes (U ∩ V) (k + 1) (intCompactInter K₁ L₁) (intCompactInter K₂ L₂) (Set.inter_subset_inter hK hL) (intMvDeltaAt hU hV K₁ L₁ k α) := by
  have hA : uCompl (U ∪ V) (intCompactInUnionL K₂) ⊆ uCompl (U ∪ V) (intCompactInUnionL K₁) := fun _ hx h1 => hx (hK h1)
  have hB : uCompl (U ∪ V) (intCompactInUnionR L₂) ⊆ uCompl (U ∪ V) (intCompactInUnionR L₁) := fun _ hx h1 => hx (hL h1)
  let e1 := intOpenUnionRelEquiv (intUCompl_isOpen (U ∪ V) (intCompactInUnionL K₁)) (intUCompl_isOpen (U ∪ V) (intCompactInUnionR L₁)) (k + 1)
  let e2 := intOpenUnionRelEquiv (intUCompl_isOpen (U ∪ V) (intCompactInUnionL K₂)) (intUCompl_isOpen (U ∪ V) (intCompactInUnionR L₂)) (k + 1)
  have hSupNat : ∀ y, e2.symm (intRelCohomologyOfLe (A := subspaceSubcomplex _ (uCompl (U ∪ V) (intCompactInUnionL K₂)) ⊔ subspaceSubcomplex _ (uCompl (U ∪ V) (intCompactInUnionR L₂)))
      (B := subspaceSubcomplex _ (uCompl (U ∪ V) (intCompactInUnionL K₁)) ⊔ subspaceSubcomplex _ (uCompl (U ∪ V) (intCompactInUnionR L₁)))
      (sup_le (fun _ _ h => Or.inl (h.trans hA)) (fun _ _ h => Or.inr (h.trans hB))) (k + 1) y) =
      intTopRelCohomologyMap (ContinuousMap.id _) (Set.union_subset_union hA hB) (k + 1) (e1.symm y) := fun y => by
    rcases e1.surjective y with ⟨z, rfl⟩; apply e2.injective; rw [e2.apply_symm_apply, e1.symm_apply_apply]
    exact Quotient.inductionOn' z fun _ => rfl
  have hcast : ∀ {X : Type} [TopologicalSpace X] {S₁ S₂ T₁ T₂ : Set X} (h1 : S₁ = T₁) (h2 : S₂ = T₂)
      (hm : S₂ ⊆ S₁) (hm' : T₂ ⊆ T₁) (m : ℕ) (z : IntTopRelCohomology X S₁ m),
      intTopRelCohomologyCastSet h2 m (intTopRelCohomologyMap (ContinuousMap.id X) hm m z) =
        intTopRelCohomologyMap (ContinuousMap.id X) hm' m (intTopRelCohomologyCastSet h1 m z) := by rintro _ _ _ _ _ _ rfl rfl _ _ _ _; rfl
  dsimp only [intMvDeltaAt, intRelCohMVDelta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [show intTopRelCohomologyCastSet (intUCompl_union_eq_inter K₂ L₂) k
        (intCompactRes (U ∪ V) k (intCompactUnion K₁ L₁) (intCompactUnion K₂ L₂) (Set.union_subset_union hK hL) α) =
      intTopRelCohomologyMap (ContinuousMap.id _) (Set.inter_subset_inter hA hB) k
        (intTopRelCohomologyCastSet (intUCompl_union_eq_inter K₁ L₁) k α) from
      hcast (intUCompl_union_eq_inter K₁ L₁) (intUCompl_union_eq_inter K₂ L₂) _ (Set.inter_subset_inter hA hB) k α,
    intRelCohDeltaSup_natural hA hB k, hSupNat,
    hcast (intUCompl_inter_eq_union K₁ L₁).symm (intUCompl_inter_eq_union K₂ L₂).symm (Set.union_subset_union hA hB)
      (uCompl_mapsTo (U ∪ V) (Set.inter_subset_inter hK hL))]
  exact intOpenInclRelCohomologyEquiv_res (hU.inter hV) (Set.inter_subset_left.trans Set.subset_union_left) (Set.inter_subset_inter hK hL) (k + 1) _

/-- Compactly supported MV inclusion `H^k_c(U ∩ V; ℤ) →ₗ H^k_c(U; ℤ) × H^k_c(V; ℤ)`. -/
def intMvCompactIncl {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    IntCompactCohomology (U ∩ V) k →ₗ[ℤ] IntCompactCohomology U k × IntCompactCohomology V k :=
  LinearMap.prod (intCompactCohomologyPush (hU.inter hV) Set.inter_subset_left k)
    (intCompactCohomologyPush (hU.inter hV) Set.inter_subset_right k)

/-- Compactly supported MV difference `(a, b) ↦ push_U a - push_V b`. -/
def intMvCompactSum {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    IntCompactCohomology U k × IntCompactCohomology V k →ₗ[ℤ] IntCompactCohomology (U ∪ V) k where
  toFun p := intCompactCohomologyPush hU Set.subset_union_left k p.1 - intCompactCohomologyPush hV Set.subset_union_right k p.2
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' c p := by simp only [Prod.smul_fst, Prod.smul_snd, map_zsmul, RingHom.id_apply, smul_sub]

/-- Compactly supported MV connecting map `H^k_c(U ∪ V; ℤ) →ₗ H^{k+1}_c(U ∩ V; ℤ)`. -/
def intMvCompactDelta [LocallyCompactSpace M] {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    IntCompactCohomology (U ∪ V) k →ₗ[ℤ] IntCompactCohomology (U ∩ V) (k + 1) :=
  intCompactCohomologyLift (U ∪ V) k
    (fun C =>
      let K := (intCompact_union_decomp hU hV C).choose
      let L := (intCompact_union_decomp hU hV C).choose_spec.choose
      let hC : C ≤ intCompactUnion K L := (intCompact_union_decomp hU hV C).choose_spec.choose_spec
      ((intCompactCohomologyOf (U ∩ V) (k + 1) (intCompactInter K L)).comp (intMvDeltaAt hU hV K L k)).comp
        (intCompactRes (U ∪ V) k C (intCompactUnion K L) hC))
    (fun C₁ C₂ hC₁₂ α => by
      let K₁ := (intCompact_union_decomp hU hV C₁).choose; let L₁ := (intCompact_union_decomp hU hV C₁).choose_spec.choose
      let K₂ := (intCompact_union_decomp hU hV C₂).choose; let L₂ := (intCompact_union_decomp hU hV C₂).choose_spec.choose
      let K : CompactIn U := ⟨K₁.1 ∪ K₂.1, K₁.2.1.union K₂.2.1, Set.union_subset K₁.2.2 K₂.2.2⟩
      let L : CompactIn V := ⟨L₁.1 ∪ L₂.1, L₁.2.1.union L₂.2.1, Set.union_subset L₁.2.2 L₂.2.2⟩
      have hK₁ : K₁ ≤ K := Set.subset_union_left; have hK₂ : K₂ ≤ K := Set.subset_union_right
      have hL₁ : L₁ ≤ L := Set.subset_union_left; have hL₂ : L₂ ≤ L := Set.subset_union_right
      change intCompactCohomologyOf (U ∩ V) (k + 1) (intCompactInter K₂ L₂) _ = intCompactCohomologyOf (U ∩ V) (k + 1) (intCompactInter K₁ L₁) _
      rw [← intCompactCohomologyOf_res (K₁ := intCompactInter K₂ L₂) (K₂ := intCompactInter K L) (Set.inter_subset_inter hK₂ hL₂),
        ← intCompactCohomologyOf_res (K₁ := intCompactInter K₁ L₁) (K₂ := intCompactInter K L) (Set.inter_subset_inter hK₁ hL₁),
        ← intMvDeltaAt_natural hU hV hK₂ hL₂, ← intMvDeltaAt_natural hU hV hK₁ hL₁,
        intCompactRes_comp, intCompactRes_comp, intCompactRes_comp])

lemma intMvCompactDelta_of_union [LocallyCompactSpace M] {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (K : CompactIn U) (L : CompactIn V) (k : ℕ) (α : IntTopRelCohomology ↥(U ∪ V : Set M) (uCompl (U ∪ V) (intCompactUnion K L)) k) :
    intMvCompactDelta hU hV k (intCompactCohomologyOf (U ∪ V) k (intCompactUnion K L) α) =
      intCompactCohomologyOf (U ∩ V) (k + 1) (intCompactInter K L) (intMvDeltaAt hU hV K L k α) := by
  dsimp only [intMvCompactDelta]; rw [intCompactCohomologyLift_of]
  let K' := (intCompact_union_decomp hU hV (intCompactUnion K L)).choose
  let L' := (intCompact_union_decomp hU hV (intCompactUnion K L)).choose_spec.choose
  let K₂ : CompactIn U := ⟨K.1 ∪ K'.1, K.2.1.union K'.2.1, Set.union_subset K.2.2 K'.2.2⟩
  let L₂ : CompactIn V := ⟨L.1 ∪ L'.1, L.2.1.union L'.2.1, Set.union_subset L.2.2 L'.2.2⟩
  change intCompactCohomologyOf (U ∩ V) (k + 1) (intCompactInter K' L') _ = intCompactCohomologyOf (U ∩ V) (k + 1) (intCompactInter K L) _
  rw [← intCompactCohomologyOf_res (K₁ := intCompactInter K' L') (K₂ := intCompactInter K₂ L₂) (Set.inter_subset_inter Set.subset_union_right Set.subset_union_right),
    ← intCompactCohomologyOf_res (K₁ := intCompactInter K L) (K₂ := intCompactInter K₂ L₂) (Set.inter_subset_inter Set.subset_union_left Set.subset_union_left),
    ← intMvDeltaAt_natural hU hV Set.subset_union_right Set.subset_union_right,
    ← intMvDeltaAt_natural hU hV Set.subset_union_left Set.subset_union_left, intCompactRes_comp]

private lemma intMvSupIncl_zero_of_res {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    {D : CompactIn (U ∩ V)} {K : CompactIn U} {L : CompactIn V}
    (hDK : (⟨D.1, D.2.1, D.2.2.trans Set.inter_subset_left⟩ : CompactIn U) ≤ K)
    (hDL : (⟨D.1, D.2.1, D.2.2.trans Set.inter_subset_right⟩ : CompactIn V) ≤ L) (n : ℕ)
    (γ₀ : IntTopRelCohomology ↥(U ∩ V) (uCompl (U ∩ V) D) n)
    (hK0 : intCompactRes U n ⟨D.1, D.2.1, D.2.2.trans Set.inter_subset_left⟩ K hDK
      ((intOpenInclRelCohomologyEquiv (hU.inter hV) Set.inter_subset_left D n).symm γ₀) = 0)
    (hL0 : intCompactRes V n ⟨D.1, D.2.1, D.2.2.trans Set.inter_subset_right⟩ L hDL
      ((intOpenInclRelCohomologyEquiv (hU.inter hV) Set.inter_subset_right D n).symm γ₀) = 0) :
    let hDI : D ≤ intCompactInter K L := fun _ hp => ⟨hDK hp, hDL hp⟩
    let γI := intCompactRes (U ∩ V) n D (intCompactInter K L) hDI γ₀
    let γW := (intOpenInclRelCohomologyEquiv (hU.inter hV) (Set.inter_subset_left.trans Set.subset_union_left) (intCompactInter K L) n).symm γI
    intRelCohSupIncl (uCompl (U ∪ V) (intCompactInUnionL K)) (uCompl (U ∪ V) (intCompactInUnionR L)) n
      (intOpenUnionRelEquiv (intUCompl_isOpen (U ∪ V) (intCompactInUnionL K)) (intUCompl_isOpen (U ∪ V) (intCompactInUnionR L)) n
        (intTopRelCohomologyCastSet (intUCompl_inter_eq_union K L) n γW)) = 0 := by
  intro hDI γI γW
  have hwP : intRelCohSupIncl _ _ n (intOpenUnionRelEquiv (intUCompl_isOpen (U ∪ V) (intCompactInUnionL K))
      (intUCompl_isOpen (U ∪ V) (intCompactInUnionR L)) n (intTopRelCohomologyCastSet (intUCompl_inter_eq_union K L) n γW)) =
      (intTopRelCohomologyMap (ContinuousMap.id _) Set.subset_union_left n (intTopRelCohomologyCastSet (intUCompl_inter_eq_union K L) n γW),
       intTopRelCohomologyMap (ContinuousMap.id _) Set.subset_union_right n (intTopRelCohomologyCastSet (intUCompl_inter_eq_union K L) n γW)) :=
    Quotient.inductionOn' (intTopRelCohomologyCastSet (intUCompl_inter_eq_union K L) n γW) fun _ => rfl
  let KLI : CompactIn (U ∪ V) := ⟨(intCompactInter K L).1, (intCompactInter K L).2.1, (intCompactInter K L).2.2.trans (Set.inter_subset_left.trans Set.subset_union_left)⟩
  have hcast1 : ∀ (S : Set ↥(U ∪ V : Set M)) (hS : uCompl (U ∪ V) KLI = S) (h1 : uCompl (U ∪ V) (intCompactInUnionL K) ⊆ S) (h2 : uCompl (U ∪ V) (intCompactInUnionR L) ⊆ S),
      intTopRelCohomologyMap (ContinuousMap.id _) h1 n (intTopRelCohomologyCastSet hS n γW) = intCompactRes (U ∪ V) n KLI (intCompactInUnionL K) Set.inter_subset_left γW ∧
      intTopRelCohomologyMap (ContinuousMap.id _) h2 n (intTopRelCohomologyCastSet hS n γW) = intCompactRes (U ∪ V) n KLI (intCompactInUnionR L) Set.inter_subset_right γW := by rintro _ rfl _ _; exact ⟨rfl, rfl⟩
  have h12 := hcast1 _ (intUCompl_inter_eq_union K L) Set.subset_union_left Set.subset_union_right
  rw [hwP, h12.1, h12.2]
  refine Prod.ext ((intOpenInclRelCohomologyEquiv hU Set.subset_union_left K n).injective ?_)
    ((intOpenInclRelCohomologyEquiv hV Set.subset_union_right L n).injective ?_)
  · simp only [Prod.fst_zero, map_zero]
    rw [intOpenInclRelCohomologyEquiv_res hU (Set.subset_union_left (s := U) (t := V))
      (K₁ := ⟨(intCompactInter K L).1, (intCompactInter K L).2.1, (intCompactInter K L).2.2.trans Set.inter_subset_left⟩) (K₂ := K) Set.inter_subset_left n γW]
    have hcomp : intOpenInclRelCohomologyEquiv hU Set.subset_union_left ⟨(intCompactInter K L).1, (intCompactInter K L).2.1, (intCompactInter K L).2.2.trans Set.inter_subset_left⟩ n γW =
        (intOpenInclRelCohomologyEquiv (hU.inter hV) Set.inter_subset_left (intCompactInter K L) n).symm γI := by
      apply (intOpenInclRelCohomologyEquiv (hU.inter hV) Set.inter_subset_left (intCompactInter K L) n).injective
      rw [LinearEquiv.apply_symm_apply, intOpenInclRelCohomologyEquiv_comp]; exact LinearEquiv.apply_symm_apply _ γI
    rw [hcomp, intOpenInclRelCohomologyEquiv_symm_res, intCompactRes_comp]; exact hK0
  · simp only [Prod.snd_zero, map_zero]
    rw [intOpenInclRelCohomologyEquiv_res hV (Set.subset_union_right (s := U) (t := V))
      (K₁ := ⟨(intCompactInter K L).1, (intCompactInter K L).2.1, (intCompactInter K L).2.2.trans Set.inter_subset_right⟩) (K₂ := L) Set.inter_subset_right n γW]
    have hcomp : intOpenInclRelCohomologyEquiv hV Set.subset_union_right ⟨(intCompactInter K L).1, (intCompactInter K L).2.1, (intCompactInter K L).2.2.trans Set.inter_subset_right⟩ n γW =
        (intOpenInclRelCohomologyEquiv (hU.inter hV) Set.inter_subset_right (intCompactInter K L) n).symm γI := by
      apply (intOpenInclRelCohomologyEquiv (hU.inter hV) Set.inter_subset_right (intCompactInter K L) n).injective
      rw [LinearEquiv.apply_symm_apply, intOpenInclRelCohomologyEquiv_comp]; exact LinearEquiv.apply_symm_apply _ γI
    rw [hcomp, intOpenInclRelCohomologyEquiv_symm_res, intCompactRes_comp]; exact hL0

lemma intMvCompact_exact_j [LocallyCompactSpace M] {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    LinearMap.ker (intMvCompactSum hU hV k) = LinearMap.range (intMvCompactIncl hU hV k) := by
  ext ⟨x, y⟩; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro h0
    obtain ⟨K₀, α₀, rfl⟩ := intCompactCohomology_exists_of U k x; obtain ⟨L₀, β₀, rfl⟩ := intCompactCohomology_exists_of V k y
    let αW := (intOpenInclRelCohomologyEquiv hU (Set.subset_union_left (s := U) (t := V)) K₀ k).symm α₀
    let βW := (intOpenInclRelCohomologyEquiv hV (Set.subset_union_right (s := U) (t := V)) L₀ k).symm β₀
    have h0' : intCompactCohomologyOf (U ∪ V) k (intCompactUnion K₀ L₀)
        (intCompactRes (U ∪ V) k (intCompactInUnionL K₀) (intCompactUnion K₀ L₀) Set.subset_union_left αW -
         intCompactRes (U ∪ V) k (intCompactInUnionR L₀) (intCompactUnion K₀ L₀) Set.subset_union_right βW) = 0 := by
      rw [map_sub, intCompactCohomologyOf_res, intCompactCohomologyOf_res, ← intCompactCohomologyPush_of, ← intCompactCohomologyPush_of]; exact h0
    obtain ⟨C, hC, hC0⟩ := intCompactCohomologyOf_eq_zero_iff.mp h0'
    obtain ⟨K₁, L₁, hCL⟩ := intCompact_union_decomp hU hV C
    let K : CompactIn U := ⟨K₀.1 ∪ K₁.1, K₀.2.1.union K₁.2.1, Set.union_subset K₀.2.2 K₁.2.2⟩
    let L : CompactIn V := ⟨L₀.1 ∪ L₁.1, L₀.2.1.union L₁.2.1, Set.union_subset L₀.2.2 L₁.2.2⟩
    have hCKL : C ≤ intCompactUnion K L := hCL.trans (Set.union_subset_union Set.subset_union_right Set.subset_union_right)
    let αK := intCompactRes (U ∪ V) k (intCompactInUnionL K₀) (intCompactInUnionL K) Set.subset_union_left αW
    let βL := intCompactRes (U ∪ V) k (intCompactInUnionR L₀) (intCompactInUnionR L) Set.subset_union_left βW
    have hDiff0 : intRelCohInterDiff (uCompl (U ∪ V) (intCompactInUnionL K)) (uCompl (U ∪ V) (intCompactInUnionR L)) k (αK, βL) = 0 := by
      apply (intTopRelCohomologyCastSet (intUCompl_union_eq_inter K L).symm k).injective; rw [map_zero]
      have hcast : ∀ (S : Set ↥(U ∪ V : Set M)) (hS : S = uCompl (U ∪ V) (intCompactUnion K L))
          (h1 : S ⊆ uCompl (U ∪ V) (intCompactInUnionL K)) (h2 : S ⊆ uCompl (U ∪ V) (intCompactInUnionR L)),
          intTopRelCohomologyCastSet hS k (intTopRelCohomologyMap (ContinuousMap.id _) h1 k αK - intTopRelCohomologyMap (ContinuousMap.id _) h2 k βL) =
            intCompactRes (U ∪ V) k (intCompactInUnionL K) (intCompactUnion K L) Set.subset_union_left αK -
            intCompactRes (U ∪ V) k (intCompactInUnionR L) (intCompactUnion K L) Set.subset_union_right βL := by rintro _ rfl _ _; rfl
      change intTopRelCohomologyCastSet _ k (intTopRelCohomologyMap (ContinuousMap.id _) Set.inter_subset_left k αK -
        intTopRelCohomologyMap (ContinuousMap.id _) Set.inter_subset_right k βL) = 0
      rw [hcast _ (intUCompl_union_eq_inter K L).symm Set.inter_subset_left Set.inter_subset_right]
      have h := congrArg (intCompactRes (U ∪ V) k C (intCompactUnion K L) hCKL) hC0
      rw [map_zero, intCompactRes_comp, map_sub, intCompactRes_comp, intCompactRes_comp] at h
      dsimp only [αK, βL]; rw [intCompactRes_comp, intCompactRes_comp]; exact h
    have hw_range : (αK, βL) ∈ LinearMap.range (intRelCohSupIncl (uCompl (U ∪ V) (intCompactInUnionL K)) (uCompl (U ∪ V) (intCompactInUnionR L)) k) := by
      rw [← intRelCohSup_exact_diff]; exact LinearMap.mem_ker.mpr hDiff0
    rcases hw_range with ⟨w, hw⟩
    let γ := (intOpenUnionRelEquiv (intUCompl_isOpen (U ∪ V) (intCompactInUnionL K)) (intUCompl_isOpen (U ∪ V) (intCompactInUnionR L)) k).symm w
    let γI := intOpenInclRelCohomologyEquiv (hU.inter hV) (Set.inter_subset_left.trans (Set.subset_union_left (s := U) (t := V))) (intCompactInter K L) k
      (intTopRelCohomologyCastSet (intUCompl_inter_eq_union K L).symm k γ)
    let KLI : CompactIn (U ∪ V) := ⟨(intCompactInter K L).1, (intCompactInter K L).2.1, (intCompactInter K L).2.2.trans (Set.inter_subset_left.trans Set.subset_union_left)⟩
    refine ⟨intCompactCohomologyOf (U ∩ V) k (intCompactInter K L) γI, Prod.ext ?_ ?_⟩
    · change intCompactCohomologyPush (hU.inter hV) Set.inter_subset_left k _ = _
      rw [intCompactCohomologyPush_of, ← intCompactCohomologyOf_res (K₂ := K) Set.subset_union_left α₀,
        ← intCompactCohomologyOf_res (K₂ := K) Set.inter_subset_left]
      apply congrArg (intCompactCohomologyOf U k K); apply (intOpenInclRelCohomologyEquiv hU Set.subset_union_left K k).symm.injective
      rw [intOpenInclRelCohomologyEquiv_symm_res, intOpenInclRelCohomologyEquiv_symm_res]
      have hsym : (intOpenInclRelCohomologyEquiv hU Set.subset_union_left ⟨(intCompactInter K L).1, (intCompactInter K L).2.1, (intCompactInter K L).2.2.trans Set.inter_subset_left⟩ k).symm
          ((intOpenInclRelCohomologyEquiv (hU.inter hV) Set.inter_subset_left (intCompactInter K L) k).symm γI) =
          intTopRelCohomologyCastSet (intUCompl_inter_eq_union K L).symm k γ := by
        apply (intOpenInclRelCohomologyEquiv (hU.inter hV) (Set.inter_subset_left.trans Set.subset_union_left) (intCompactInter K L) k).injective
        rw [← intOpenInclRelCohomologyEquiv_comp (hU.inter hV) hU Set.inter_subset_left Set.subset_union_left (intCompactInter K L) k,
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rw [hsym]
      have h1 : ∀ (S : Set ↥(U ∪ V : Set M)) (hS : S = uCompl (U ∪ V) KLI)
          (hSub : uCompl (U ∪ V) (intCompactInUnionL K) ⊆ S) (z : IntTopRelCohomology ↥(U ∪ V : Set M) S k),
          intCompactRes (U ∪ V) k KLI (intCompactInUnionL K) Set.inter_subset_left (intTopRelCohomologyCastSet hS k z) =
            intTopRelCohomologyMap (ContinuousMap.id _) hSub k z := by rintro _ rfl _ _; rfl
      rw [h1 _ (intUCompl_inter_eq_union K L).symm Set.subset_union_left γ]
      have hEq : intTopRelCohomologyMap (ContinuousMap.id _) Set.subset_union_left k γ =
          intRelCohomologyOfLe le_sup_left k ((intOpenUnionRelEquiv (intUCompl_isOpen (U ∪ V) (intCompactInUnionL K))
            (intUCompl_isOpen (U ∪ V) (intCompactInUnionR L)) k) γ) := Quotient.inductionOn' γ fun _ => rfl
      rw [hEq, LinearEquiv.apply_symm_apply]; exact congrArg Prod.fst hw
    · change intCompactCohomologyPush (hU.inter hV) Set.inter_subset_right k _ = _
      rw [intCompactCohomologyPush_of, ← intCompactCohomologyOf_res (K₂ := L) Set.subset_union_left β₀,
        ← intCompactCohomologyOf_res (K₂ := L) Set.inter_subset_right]
      apply congrArg (intCompactCohomologyOf V k L); apply (intOpenInclRelCohomologyEquiv hV Set.subset_union_right L k).symm.injective
      rw [intOpenInclRelCohomologyEquiv_symm_res, intOpenInclRelCohomologyEquiv_symm_res]
      have hsym : (intOpenInclRelCohomologyEquiv hV Set.subset_union_right ⟨(intCompactInter K L).1, (intCompactInter K L).2.1, (intCompactInter K L).2.2.trans Set.inter_subset_right⟩ k).symm
          ((intOpenInclRelCohomologyEquiv (hU.inter hV) Set.inter_subset_right (intCompactInter K L) k).symm γI) =
          intTopRelCohomologyCastSet (intUCompl_inter_eq_union K L).symm k γ := by
        apply (intOpenInclRelCohomologyEquiv (hU.inter hV) (Set.inter_subset_left.trans Set.subset_union_left) (intCompactInter K L) k).injective
        rw [← intOpenInclRelCohomologyEquiv_comp (hU.inter hV) hV Set.inter_subset_right Set.subset_union_right (intCompactInter K L) k,
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rw [hsym]
      have h1 : ∀ (S : Set ↥(U ∪ V : Set M)) (hS : S = uCompl (U ∪ V) KLI)
          (hSub : uCompl (U ∪ V) (intCompactInUnionR L) ⊆ S) (z : IntTopRelCohomology ↥(U ∪ V : Set M) S k),
          intCompactRes (U ∪ V) k KLI (intCompactInUnionR L) Set.inter_subset_right (intTopRelCohomologyCastSet hS k z) =
            intTopRelCohomologyMap (ContinuousMap.id _) hSub k z := by rintro _ rfl _ _; rfl
      rw [h1 _ (intUCompl_inter_eq_union K L).symm Set.subset_union_right γ]
      have hEq : intTopRelCohomologyMap (ContinuousMap.id _) Set.subset_union_right k γ =
          intRelCohomologyOfLe le_sup_right k ((intOpenUnionRelEquiv (intUCompl_isOpen (U ∪ V) (intCompactInUnionL K))
            (intUCompl_isOpen (U ∪ V) (intCompactInUnionR L)) k) γ) := Quotient.inductionOn' γ fun _ => rfl
      rw [hEq, LinearEquiv.apply_symm_apply]; exact congrArg Prod.snd hw
  · rintro ⟨z, hz⟩; rw [← hz]
    change intCompactCohomologyPush hU Set.subset_union_left k (intCompactCohomologyPush (hU.inter hV) Set.inter_subset_left k z) -
      intCompactCohomologyPush hV Set.subset_union_right k (intCompactCohomologyPush (hU.inter hV) Set.inter_subset_right k z) = 0
    rw [intCompactCohomologyPush_comp, intCompactCohomologyPush_comp, sub_self]

lemma intMvCompact_exact_δ [LocallyCompactSpace M] {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    LinearMap.ker (intMvCompactDelta hU hV k) = LinearMap.range (intMvCompactSum hU hV k) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro h0
    obtain ⟨C, α₀, rfl⟩ := intCompactCohomology_exists_of (U ∪ V) k x
    obtain ⟨K₀, L₀, hC⟩ := intCompact_union_decomp hU hV C
    rw [← intCompactCohomologyOf_res (K₂ := intCompactUnion K₀ L₀) hC] at h0 ⊢
    generalize intCompactRes (U ∪ V) k C (intCompactUnion K₀ L₀) hC α₀ = α at h0 ⊢
    rw [intMvCompactDelta_of_union] at h0
    obtain ⟨D, hD, hD0⟩ := intCompactCohomologyOf_eq_zero_iff.mp h0
    let K : CompactIn U := ⟨K₀.1 ∪ D.1, K₀.2.1.union D.2.1, Set.union_subset K₀.2.2 (D.2.2.trans Set.inter_subset_left)⟩
    let L : CompactIn V := ⟨L₀.1 ∪ D.1, L₀.2.1.union D.2.1, Set.union_subset L₀.2.2 (D.2.2.trans Set.inter_subset_right)⟩
    have hK : K₀ ≤ K := Set.subset_union_left; have hL : L₀ ≤ L := Set.subset_union_left
    have hDI : D ≤ intCompactInter K L := fun p hp => ⟨Or.inr hp, Or.inr hp⟩
    let α' := intCompactRes (U ∪ V) k (intCompactUnion K₀ L₀) (intCompactUnion K L) (Set.union_subset_union hK hL) α
    have hδ0 : intRelCohDeltaSup (uCompl (U ∪ V) (intCompactInUnionL K)) (uCompl (U ∪ V) (intCompactInUnionR L)) k
        (intTopRelCohomologyCastSet (intUCompl_union_eq_inter K L) k α') = 0 := by
      have h1 : intMvDeltaAt hU hV K L k α' = 0 := by
        rw [intMvDeltaAt_natural hU hV hK hL, ← intCompactRes_comp hD hDI, hD0, map_zero]
      apply (intOpenUnionRelEquiv (intUCompl_isOpen (U ∪ V) (intCompactInUnionL K))
        (intUCompl_isOpen (U ∪ V) (intCompactInUnionR L)) (k + 1)).symm.injective; rw [map_zero]
      apply (intTopRelCohomologyCastSet (intUCompl_inter_eq_union K L).symm (k + 1)).injective; rw [map_zero]
      apply (intOpenInclRelCohomologyEquiv (hU.inter hV) (Set.inter_subset_left.trans Set.subset_union_left) (intCompactInter K L) (k + 1)).injective
      rw [map_zero]; exact h1
    have hα'_range : intTopRelCohomologyCastSet (intUCompl_union_eq_inter K L) k α' ∈
        LinearMap.range (intRelCohInterDiff (uCompl (U ∪ V) (intCompactInUnionL K)) (uCompl (U ∪ V) (intCompactInUnionR L)) k) := by
      rw [← intRelCohSup_exact_delta]; exact LinearMap.mem_ker.mpr hδ0
    rcases hα'_range with ⟨⟨a, b⟩, hab⟩
    refine ⟨(intCompactCohomologyOf U k K (intOpenInclRelCohomologyEquiv hU Set.subset_union_left K k a),
      intCompactCohomologyOf V k L (intOpenInclRelCohomologyEquiv hV Set.subset_union_right L k b)), ?_⟩
    change intCompactCohomologyPush hU Set.subset_union_left k _ - intCompactCohomologyPush hV Set.subset_union_right k _ = _
    rw [intCompactCohomologyPush_of, intCompactCohomologyPush_of, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      ← intCompactCohomologyOf_res (K₂ := intCompactUnion K L) Set.subset_union_left a,
      ← intCompactCohomologyOf_res (K₂ := intCompactUnion K L) Set.subset_union_right b,
      ← map_sub, ← intCompactCohomologyOf_res (K₂ := intCompactUnion K L) (Set.union_subset_union hK hL) α]
    apply congrArg (intCompactCohomologyOf (U ∪ V) k (intCompactUnion K L))
    apply (intTopRelCohomologyCastSet (intUCompl_union_eq_inter K L) k).injective
    have hcast : ∀ (S : Set ↥(U ∪ V : Set M)) (hS : uCompl (U ∪ V) (intCompactUnion K L) = S)
        (h1 : S ⊆ uCompl (U ∪ V) (intCompactInUnionL K)) (h2 : S ⊆ uCompl (U ∪ V) (intCompactInUnionR L)),
        intTopRelCohomologyCastSet hS k (intCompactRes (U ∪ V) k (intCompactInUnionL K) (intCompactUnion K L) Set.subset_union_left a -
          intCompactRes (U ∪ V) k (intCompactInUnionR L) (intCompactUnion K L) Set.subset_union_right b) =
          intTopRelCohomologyMap (ContinuousMap.id _) h1 k a - intTopRelCohomologyMap (ContinuousMap.id _) h2 k b := by rintro _ rfl _ _; rfl
    exact (hcast _ (intUCompl_union_eq_inter K L) Set.inter_subset_left Set.inter_subset_right).trans hab
  · rintro ⟨⟨x, y⟩, rfl⟩
    obtain ⟨K, α, rfl⟩ := intCompactCohomology_exists_of U k x; obtain ⟨L, β, rfl⟩ := intCompactCohomology_exists_of V k y
    let αW := (intOpenInclRelCohomologyEquiv hU (Set.subset_union_left (s := U) (t := V)) K k).symm α
    let βW := (intOpenInclRelCohomologyEquiv hV (Set.subset_union_right (s := U) (t := V)) L k).symm β
    change intMvCompactDelta hU hV k (intCompactCohomologyPush hU Set.subset_union_left k _ - intCompactCohomologyPush hV Set.subset_union_right k _) = 0
    rw [intCompactCohomologyPush_of, intCompactCohomologyPush_of,
      ← intCompactCohomologyOf_res (K₂ := intCompactUnion K L) Set.subset_union_left αW,
      ← intCompactCohomologyOf_res (K₂ := intCompactUnion K L) Set.subset_union_right βW,
      ← map_sub, intMvCompactDelta_of_union]
    have h0 : intMvDeltaAt hU hV K L k (intCompactRes (U ∪ V) k (intCompactInUnionL K) (intCompactUnion K L) Set.subset_union_left αW -
        intCompactRes (U ∪ V) k (intCompactInUnionR L) (intCompactUnion K L) Set.subset_union_right βW) = 0 := by
      dsimp only [intMvDeltaAt, intRelCohMVDelta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have hcast : ∀ (S : Set ↥(U ∪ V : Set M)) (hS : S = uCompl (U ∪ V) (intCompactInUnionL K) ∩ uCompl (U ∪ V) (intCompactInUnionR L))
          (h1 : S ⊆ uCompl (U ∪ V) (intCompactInUnionL K)) (h2 : S ⊆ uCompl (U ∪ V) (intCompactInUnionR L)),
          intTopRelCohomologyCastSet hS k (intTopRelCohomologyMap (ContinuousMap.id _) h1 k αW - intTopRelCohomologyMap (ContinuousMap.id _) h2 k βW) =
            intRelCohInterDiff (uCompl (U ∪ V) (intCompactInUnionL K)) (uCompl (U ∪ V) (intCompactInUnionR L)) k (αW, βW) := by rintro _ rfl _ _; rfl
      have hmem : intRelCohInterDiff (uCompl (U ∪ V) (intCompactInUnionL K)) (uCompl (U ∪ V) (intCompactInUnionR L)) k (αW, βW) ∈
          LinearMap.ker (intRelCohDeltaSup (uCompl (U ∪ V) (intCompactInUnionL K)) (uCompl (U ∪ V) (intCompactInUnionR L)) k) := by
        rw [intRelCohSup_exact_delta]; exact ⟨(αW, βW), rfl⟩
      dsimp only [intCompactRes]
      rw [hcast _ (intUCompl_union_eq_inter K L) (uCompl_mapsTo (U ∪ V) Set.subset_union_left) (uCompl_mapsTo (U ∪ V) Set.subset_union_right),
        LinearMap.mem_ker.mp hmem, map_zero, map_zero, map_zero]
    rw [h0, map_zero]

lemma intMvCompact_exact_i [LocallyCompactSpace M] {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    LinearMap.ker (intMvCompactIncl hU hV (k + 1)) = LinearMap.range (intMvCompactDelta hU hV k) := by
  ext z; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro h0
    obtain ⟨D, γ₀, rfl⟩ := intCompactCohomology_exists_of (U ∩ V) (k + 1) z
    have h0U : intCompactCohomologyPush (hU.inter hV) Set.inter_subset_left (k + 1) (intCompactCohomologyOf (U ∩ V) (k + 1) D γ₀) = 0 := congrArg Prod.fst h0
    have h0V : intCompactCohomologyPush (hU.inter hV) Set.inter_subset_right (k + 1) (intCompactCohomologyOf (U ∩ V) (k + 1) D γ₀) = 0 := congrArg Prod.snd h0
    rw [intCompactCohomologyPush_of] at h0U h0V
    obtain ⟨K, hDK, hK0⟩ := intCompactCohomologyOf_eq_zero_iff.mp h0U
    obtain ⟨L, hDL, hL0⟩ := intCompactCohomologyOf_eq_zero_iff.mp h0V
    have hDI : D ≤ intCompactInter K L := fun _ hp => ⟨hDK hp, hDL hp⟩
    let γI := intCompactRes (U ∩ V) (k + 1) D (intCompactInter K L) hDI γ₀
    let γW := (intOpenInclRelCohomologyEquiv (hU.inter hV) (Set.inter_subset_left.trans (Set.subset_union_left (s := U) (t := V))) (intCompactInter K L) (k + 1)).symm γI
    let w := intOpenUnionRelEquiv (intUCompl_isOpen (U ∪ V) (intCompactInUnionL K)) (intUCompl_isOpen (U ∪ V) (intCompactInUnionR L)) (k + 1)
      (intTopRelCohomologyCastSet (intUCompl_inter_eq_union K L) (k + 1) γW)
    have hw0 : intRelCohSupIncl (uCompl (U ∪ V) (intCompactInUnionL K)) (uCompl (U ∪ V) (intCompactInUnionR L)) (k + 1) w = 0 :=
      intMvSupIncl_zero_of_res hU hV hDK hDL (k + 1) γ₀ hK0 hL0
    have hw_range : w ∈ LinearMap.range (intRelCohDeltaSup (uCompl (U ∪ V) (intCompactInUnionL K)) (uCompl (U ∪ V) (intCompactInUnionR L)) k) := by
      rw [← intRelCohSup_exact_incl]; exact LinearMap.mem_ker.mpr hw0
    rcases hw_range with ⟨α', hα'⟩
    refine ⟨intCompactCohomologyOf (U ∪ V) k (intCompactUnion K L) (intTopRelCohomologyCastSet (intUCompl_union_eq_inter K L).symm k α'), ?_⟩
    rw [intMvCompactDelta_of_union, ← intCompactCohomologyOf_res hDI γ₀]
    apply congrArg (intCompactCohomologyOf (U ∩ V) (k + 1) (intCompactInter K L))
    dsimp only [intMvDeltaAt, intRelCohMVDelta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hcancel : ∀ (S T : Set ↥(U ∪ V : Set M)) (hST : S = T) (m : ℕ) (u : IntTopRelCohomology ↥(U ∪ V : Set M) T m),
        intTopRelCohomologyCastSet hST m (intTopRelCohomologyCastSet hST.symm m u) = u := by rintro _ _ rfl _ _; rfl
    rw [hcancel _ _ (intUCompl_union_eq_inter K L) k α', hα']
    have hcancel2 : intTopRelCohomologyCastSet (intUCompl_inter_eq_union K L).symm (k + 1)
        ((intOpenUnionRelEquiv (intUCompl_isOpen (U ∪ V) (intCompactInUnionL K)) (intUCompl_isOpen (U ∪ V) (intCompactInUnionR L)) (k + 1)).symm w) = γW := by
      dsimp only [w]; rw [LinearEquiv.symm_apply_apply]; exact hcancel _ _ (intUCompl_inter_eq_union K L).symm (k + 1) γW
    rw [hcancel2]; exact LinearEquiv.apply_symm_apply _ γI
  · rintro ⟨x, rfl⟩
    obtain ⟨C, α₀, rfl⟩ := intCompactCohomology_exists_of (U ∪ V) k x
    obtain ⟨K, L, hC⟩ := intCompact_union_decomp hU hV C
    rw [← intCompactCohomologyOf_res (K₂ := intCompactUnion K L) hC, intMvCompactDelta_of_union]
    let α := intCompactRes (U ∪ V) k C (intCompactUnion K L) hC α₀
    let w := intRelCohDeltaSup (uCompl (U ∪ V) (intCompactInUnionL K)) (uCompl (U ∪ V) (intCompactInUnionR L)) k
      (intTopRelCohomologyCastSet (intUCompl_union_eq_inter K L) k α)
    have hw0 : intRelCohSupIncl (uCompl (U ∪ V) (intCompactInUnionL K)) (uCompl (U ∪ V) (intCompactInUnionR L)) (k + 1) w = 0 :=
      LinearMap.mem_ker.mp (by rw [intRelCohSup_exact_incl]; exact ⟨_, rfl⟩)
    let γ := (intOpenUnionRelEquiv (intUCompl_isOpen (U ∪ V) (intCompactInUnionL K)) (intUCompl_isOpen (U ∪ V) (intCompactInUnionR L)) (k + 1)).symm w
    have hEq1 : intTopRelCohomologyMap (ContinuousMap.id _) Set.subset_union_left (k + 1) γ = 0 := by
      have h1 : intTopRelCohomologyMap (ContinuousMap.id _) Set.subset_union_left (k + 1) γ =
          intRelCohomologyOfLe le_sup_left (k + 1) ((intOpenUnionRelEquiv (intUCompl_isOpen (U ∪ V) (intCompactInUnionL K))
            (intUCompl_isOpen (U ∪ V) (intCompactInUnionR L)) (k + 1)) γ) := Quotient.inductionOn' γ fun _ => rfl
      rw [h1, LinearEquiv.apply_symm_apply]; exact congrArg Prod.fst hw0
    have hEq2 : intTopRelCohomologyMap (ContinuousMap.id _) Set.subset_union_right (k + 1) γ = 0 := by
      have h2 : intTopRelCohomologyMap (ContinuousMap.id _) Set.subset_union_right (k + 1) γ =
          intRelCohomologyOfLe le_sup_right (k + 1) ((intOpenUnionRelEquiv (intUCompl_isOpen (U ∪ V) (intCompactInUnionL K))
            (intUCompl_isOpen (U ∪ V) (intCompactInUnionR L)) (k + 1)) γ) := Quotient.inductionOn' γ fun _ => rfl
      rw [h2, LinearEquiv.apply_symm_apply]; exact congrArg Prod.snd hw0
    let KLU : CompactIn U := ⟨(intCompactInter K L).1, (intCompactInter K L).2.1, (intCompactInter K L).2.2.trans Set.inter_subset_left⟩
    let KLV : CompactIn V := ⟨(intCompactInter K L).1, (intCompactInter K L).2.1, (intCompactInter K L).2.2.trans Set.inter_subset_right⟩
    let KLI : CompactIn (U ∪ V) := ⟨(intCompactInter K L).1, (intCompactInter K L).2.1, (intCompactInter K L).2.2.trans (Set.inter_subset_left.trans Set.subset_union_left)⟩
    refine Prod.ext ?_ ?_
    · change intCompactCohomologyPush (hU.inter hV) Set.inter_subset_left (k + 1) _ = 0
      rw [intCompactCohomologyPush_of, ← intCompactCohomologyOf_res (K₂ := K) Set.inter_subset_left]
      have h1 : (intOpenInclRelCohomologyEquiv (hU.inter hV) Set.inter_subset_left (intCompactInter K L) (k + 1)).symm (intMvDeltaAt hU hV K L k α) =
          intOpenInclRelCohomologyEquiv hU (Set.subset_union_left (s := U) (t := V)) KLU (k + 1) (intTopRelCohomologyCastSet (intUCompl_inter_eq_union K L).symm (k + 1) γ) := by
        apply (intOpenInclRelCohomologyEquiv (hU.inter hV) Set.inter_subset_left (intCompactInter K L) (k + 1)).injective
        rw [LinearEquiv.apply_symm_apply]; dsimp only [intMvDeltaAt, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [intOpenInclRelCohomologyEquiv_apply, intOpenInclRelCohomologyEquiv_apply, intOpenInclRelCohomologyEquiv_apply]
        exact (intTopRelCohomologyMap_comp_apply (fun _ => rfl) (k + 1) _).symm
      have hcast : ∀ (S : Set ↥(U ∪ V : Set M)) (hS : S = uCompl (U ∪ V) KLI) (hSub : uCompl (U ∪ V) (intCompactInUnionL K) ⊆ S) (z : IntTopRelCohomology ↥(U ∪ V : Set M) S (k + 1)),
          intCompactRes (U ∪ V) (k + 1) KLI (intCompactInUnionL K) Set.inter_subset_left (intTopRelCohomologyCastSet hS (k + 1) z) =
            intTopRelCohomologyMap (ContinuousMap.id _) hSub (k + 1) z := by rintro _ rfl _ _; rfl
      rw [h1, ← intOpenInclRelCohomologyEquiv_res, hcast _ (intUCompl_inter_eq_union K L).symm Set.subset_union_left γ, hEq1, map_zero, map_zero]
    · change intCompactCohomologyPush (hU.inter hV) Set.inter_subset_right (k + 1) _ = 0
      rw [intCompactCohomologyPush_of, ← intCompactCohomologyOf_res (K₂ := L) Set.inter_subset_right]
      have h1 : (intOpenInclRelCohomologyEquiv (hU.inter hV) Set.inter_subset_right (intCompactInter K L) (k + 1)).symm (intMvDeltaAt hU hV K L k α) =
          intOpenInclRelCohomologyEquiv hV (Set.subset_union_right (s := U) (t := V)) KLV (k + 1) (intTopRelCohomologyCastSet (intUCompl_inter_eq_union K L).symm (k + 1) γ) := by
        apply (intOpenInclRelCohomologyEquiv (hU.inter hV) Set.inter_subset_right (intCompactInter K L) (k + 1)).injective
        rw [LinearEquiv.apply_symm_apply]; dsimp only [intMvDeltaAt, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [intOpenInclRelCohomologyEquiv_apply, intOpenInclRelCohomologyEquiv_apply, intOpenInclRelCohomologyEquiv_apply]
        exact (intTopRelCohomologyMap_comp_apply (fun _ => rfl) (k + 1) _).symm
      have hcast : ∀ (S : Set ↥(U ∪ V : Set M)) (hS : S = uCompl (U ∪ V) KLI) (hSub : uCompl (U ∪ V) (intCompactInUnionR L) ⊆ S) (z : IntTopRelCohomology ↥(U ∪ V : Set M) S (k + 1)),
          intCompactRes (U ∪ V) (k + 1) KLI (intCompactInUnionR L) Set.inter_subset_right (intTopRelCohomologyCastSet hS (k + 1) z) =
            intTopRelCohomologyMap (ContinuousMap.id _) hSub (k + 1) z := by rintro _ rfl _ _; rfl
      rw [h1, ← intOpenInclRelCohomologyEquiv_res, hcast _ (intUCompl_inter_eq_union K L).symm Set.subset_union_right γ, hEq2, map_zero, map_zero]

lemma intMvCompactIncl_zero_inj {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) :
    Function.Injective (intMvCompactIncl hU hV 0) :=
  LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun z hz => by
    obtain ⟨D, γ₀, rfl⟩ := intCompactCohomology_exists_of (U ∩ V) 0 z
    have h0U : intCompactCohomologyPush (hU.inter hV) Set.inter_subset_left 0 (intCompactCohomologyOf (U ∩ V) 0 D γ₀) = 0 := congrArg Prod.fst hz
    have h0V : intCompactCohomologyPush (hU.inter hV) Set.inter_subset_right 0 (intCompactCohomologyOf (U ∩ V) 0 D γ₀) = 0 := congrArg Prod.snd hz
    rw [intCompactCohomologyPush_of] at h0U h0V
    obtain ⟨K, hDK, hK0⟩ := intCompactCohomologyOf_eq_zero_iff.mp h0U
    obtain ⟨L, hDL, hL0⟩ := intCompactCohomologyOf_eq_zero_iff.mp h0V
    have hDI : D ≤ intCompactInter K L := fun _ hp => ⟨hDK hp, hDL hp⟩
    rw [← intCompactCohomologyOf_res hDI γ₀]
    let γI := intCompactRes (U ∩ V) 0 D (intCompactInter K L) hDI γ₀
    let γW := (intOpenInclRelCohomologyEquiv (hU.inter hV) (Set.inter_subset_left.trans (Set.subset_union_left (s := U) (t := V))) (intCompactInter K L) 0).symm γI
    have hw0 : intRelCohSupIncl (uCompl (U ∪ V) (intCompactInUnionL K)) (uCompl (U ∪ V) (intCompactInUnionR L)) 0
        (intOpenUnionRelEquiv (intUCompl_isOpen (U ∪ V) (intCompactInUnionL K)) (intUCompl_isOpen (U ∪ V) (intCompactInUnionR L)) 0
          (intTopRelCohomologyCastSet (intUCompl_inter_eq_union K L) 0 γW)) = 0 :=
      intMvSupIncl_zero_of_res hU hV hDK hDL 0 γ₀ hK0 hL0
    have hγW0 : γW = 0 := (intTopRelCohomologyCastSet (intUCompl_inter_eq_union K L) 0).injective
      ((intOpenUnionRelEquiv _ _ 0).injective (by rw [map_zero, map_zero]; exact intRelCohSupIncl_zero_inj _ _ (hw0.trans (map_zero _).symm)))
    have hγI0 : γI = 0 := by
      have := congrArg (intOpenInclRelCohomologyEquiv (hU.inter hV) (Set.inter_subset_left.trans (Set.subset_union_left (s := U) (t := V))) (intCompactInter K L) 0) hγW0
      rwa [LinearEquiv.apply_symm_apply, map_zero] at this
    change intCompactCohomologyOf (U ∩ V) 0 (intCompactInter K L) γI = 0; rw [hγI0, map_zero])

end CompactMV

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
