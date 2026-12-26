/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Compactness.LocallyCompact
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RelativeCohomologyMV

/-!
# Compactly Supported Cohomology Pushforward and Mayer–Vietoris Sequence

On any locally compact Hausdorff space `M`, this module constructs:

1. **Extension-by-zero pushforward:** `openInclRelCohomologyEquiv`, `compactCohomologyPush`,
   `compactCohomologyPush_comp`, and cap-product compatibility `dualityMap_compactCohomologyPush`.
2. **Local-compactness union cover:** `compact_union_decomp` covering any compact subset of
   open `U ∪ V` by `K ∪ L` with compact `K ⊆ U` and `L ⊆ V`.
3. **Compactly supported Mayer–Vietoris sequence:** `mvDeltaAt`, `mvCompactIncl`,
   `mvCompactSum`, `mvCompactDelta`, and exactness `mvCompact_exact_j`, `mvCompact_exact_δ`,
   and `mvCompact_exact_i`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open scoped BigOperators

/-! ### 1. Helpers and Extension-by-Zero `compactCohomologyPush` -/

/-- Linear equivalence `topRelCohomology X S k ≃ₗ topRelCohomology X T k` along a set equality. -/
def topRelCohomologyCastSet {X : Type} [TopologicalSpace X] {S T : Set X} (h : S = T) (k : ℕ) :
    topRelCohomology X S k ≃ₗ[ZMod 2] topRelCohomology X T k := h ▸ LinearEquiv.refl (ZMod 2) _

lemma castSet_topRelCohomologyMap {X : Type} [TopologicalSpace X] {S₁ S₂ T₁ T₂ : Set X}
    (h1 : S₁ = T₁) (h2 : S₂ = T₂) (hm : Set.MapsTo (ContinuousMap.id X) S₂ S₁)
    (hm' : Set.MapsTo (ContinuousMap.id X) T₂ T₁) (k : ℕ) (x : topRelCohomology X S₁ k) :
    topRelCohomologyCastSet h2 k (topRelCohomologyMap (ContinuousMap.id X) hm k x) =
      topRelCohomologyMap (ContinuousMap.id X) hm' k (topRelCohomologyCastSet h1 k x) := by subst h1; subst h2; rfl

lemma compactRes_castSet {M : Type} [TopologicalSpace M] {W : Set M} {K₁ K₂ : CompactIn W}
    {S : Set ↥W} (h1 : S = uCompl W K₁) (h : K₁ ≤ K₂)
    (hSub : Set.MapsTo (ContinuousMap.id ↥W) (uCompl W K₂) S) (k : ℕ) (w : topRelCohomology ↥W S k) :
    compactRes W k K₁ K₂ h (topRelCohomologyCastSet h1 k w) = topRelCohomologyMap (ContinuousMap.id _) hSub k w := by subst h1; rfl

lemma compactRes_comp {M : Type} [TopologicalSpace M] {W : Set M} {k : ℕ} {K₁ K₂ K₃ : CompactIn W}
    (h₁₂ : K₁ ≤ K₂) (h₂₃ : K₂ ≤ K₃) (α : topRelCohomology ↥W (uCompl W K₁) k) :
    compactRes W k K₂ K₃ h₂₃ (compactRes W k K₁ K₂ h₁₂ α) = compactRes W k K₁ K₃ (h₁₂.trans h₂₃) α := by
  dsimp only [compactRes]; rw [← topRelCohomologyMap_comp]; rfl

lemma compactCohomology_exists_of {M : Type} [TopologicalSpace M] (W : Set M) (k : ℕ) (x : CompactCohomology W k) :
    ∃ K α, x = compactCohomologyOf W k K α := by obtain ⟨K, α, h⟩ := Module.DirectLimit.exists_of x; exact ⟨K, α, h.symm⟩

lemma compactCohomologyOf_res {M : Type} [TopologicalSpace M] {W : Set M} {k : ℕ} {K₁ K₂ : CompactIn W}
    (h : K₁ ≤ K₂) (α : topRelCohomology ↥W (uCompl W K₁) k) :
    compactCohomologyOf W k K₂ (compactRes W k K₁ K₂ h α) = compactCohomologyOf W k K₁ α := Module.DirectLimit.of_f

lemma compactCohomologyOf_eq_zero_iff {M : Type} [TopologicalSpace M] {W : Set M} {k : ℕ}
    {K : CompactIn W} {α : topRelCohomology ↥W (uCompl W K) k} :
    compactCohomologyOf W k K α = 0 ↔ ∃ K' : CompactIn W, ∃ h : K ≤ K', compactRes W k K K' h α = 0 := by
  let _ : DirectedSystem (fun K : CompactIn W ↦ topRelCohomology ↥W (uCompl W K) k) (fun K₁ K₂ h ↦ compactRes W k K₁ K₂ h) :=
    ⟨fun _ _ ↦ topRelCohomologyMap_id _ _ k _, fun _ _ _ h₁₂ h₂₃ α ↦ compactRes_comp h₁₂ h₂₃ α⟩
  exact ⟨fun h0 ↦ Module.DirectLimit.of.zero_exact h0, fun ⟨K', h, h0⟩ ↦ by rw [← compactCohomologyOf_res h, h0, map_zero]⟩

/-- For open `U ⊆ V` in Hausdorff `M` and compact `K ⊆ U`, restriction
`H^k(V, V \ K; 𝔽₂) →ₗ H^k(U, U \ K; 𝔽₂)` is a linear equivalence by excision. -/
def openInclRelCohomologyEquiv {M : Type} [TopologicalSpace M] [T2Space M]
    {U V : Set M} (hU : IsOpen U) (hUV : U ⊆ V) (K : CompactIn U) (k : ℕ) :
    topRelCohomology ↥V (uCompl V ⟨K.1, K.2.1, K.2.2.trans hUV⟩) k ≃ₗ[ZMod 2]
      topRelCohomology ↥U (uCompl U K) k := by
  let KV : CompactIn V := ⟨K.1, K.2.1, K.2.2.trans hUV⟩
  let W : Set ↥V := Subtype.val ⁻¹' U
  have hWopen : IsOpen W := hU.preimage continuous_subtype_val
  have hWexc : Wᶜ ⊆ interior (uCompl V KV) := by
    have hopen : IsOpen (uCompl V KV) := K.2.1.isClosed.isOpen_compl.preimage continuous_subtype_val
    rw [hopen.interior_eq]; exact fun y hy hK ↦ hy (K.2.2 hK)
  let ef : C(↥U, ↥W) := ⟨fun u ↦ ⟨⟨u.1, hUV u.2⟩, u.2⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let eg : C(↥W, ↥U) := ⟨fun w ↦ ⟨w.1.1, w.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hfg : Set.MapsTo ef (uCompl U K) (Subtype.val ⁻¹' uCompl V KV) := fun _ hx ↦ hx
  have hgf : Set.MapsTo eg (Subtype.val ⁻¹' uCompl V KV) (uCompl U K) := fun _ hx ↦ hx
  have hincl : Set.MapsTo (Mod2RelativeHomology.subspaceInclusion W)
      (Subtype.val ⁻¹' uCompl V KV) (uCompl V KV) := fun _ hx ↦ hx
  let e1 := topRelCohomology_excision_open (A := uCompl V KV) hWopen hWexc k
  let e2 : topRelCohomology ↥W (Subtype.val ⁻¹' uCompl V KV) k ≃ₗ[ZMod 2] topRelCohomology ↥U (uCompl U K) k :=
    LinearEquiv.ofLinearMap (topRelCohomologyMap ef hfg k) (topRelCohomologyMap eg hgf k)
      (LinearMap.ext fun α ↦ by change topRelCohomologyMap ef hfg k (topRelCohomologyMap eg hgf k α) = α; rw [← topRelCohomologyMap_comp]; exact topRelCohomologyMap_id _ _ k α)
      (LinearMap.ext fun α ↦ by change topRelCohomologyMap eg hgf k (topRelCohomologyMap ef hfg k α) = α; rw [← topRelCohomologyMap_comp]; exact topRelCohomologyMap_id _ _ k α)
  refine LinearEquiv.ofBijective (topRelCohomologyMap (openIncl hUV) (uCompl_openIncl_mapsTo hUV K) k) ?_
  have hEq : (topRelCohomologyMap (openIncl hUV) (uCompl_openIncl_mapsTo hUV K) k : _ → _) = e2 ∘ e1 := funext fun α ↦ by
    have h1 : e1 α = topRelCohomologyMap (Mod2RelativeHomology.subspaceInclusion W) hincl k α := topRelCohomology_excision_open_apply hWopen hWexc k α
    change topRelCohomologyMap (openIncl hUV) (uCompl_openIncl_mapsTo hUV K) k α = topRelCohomologyMap ef hfg k (e1 α)
    rw [h1, ← topRelCohomologyMap_comp]; rfl
  rw [hEq]; exact e2.bijective.comp e1.bijective

@[simp] lemma openInclRelCohomologyEquiv_apply {M : Type} [TopologicalSpace M] [T2Space M]
    {U V : Set M} (hU : IsOpen U) (hUV : U ⊆ V) (K : CompactIn U) (k : ℕ)
    (β : topRelCohomology ↥V (uCompl V ⟨K.1, K.2.1, K.2.2.trans hUV⟩) k) :
    openInclRelCohomologyEquiv hU hUV K k β = topRelCohomologyMap (openIncl hUV) (uCompl_openIncl_mapsTo hUV K) k β := rfl

lemma openInclRelCohomologyEquiv_res {M : Type} [TopologicalSpace M] [T2Space M]
    {U V : Set M} (hU : IsOpen U) (hUV : U ⊆ V) {K₁ K₂ : CompactIn U} (h : K₁ ≤ K₂) (k : ℕ)
    (β : topRelCohomology ↥V (uCompl V ⟨K₁.1, K₁.2.1, K₁.2.2.trans hUV⟩) k) :
    openInclRelCohomologyEquiv hU hUV K₂ k (compactRes V k ⟨K₁.1, K₁.2.1, K₁.2.2.trans hUV⟩ ⟨K₂.1, K₂.2.1, K₂.2.2.trans hUV⟩ h β) =
      compactRes U k K₁ K₂ h (openInclRelCohomologyEquiv hU hUV K₁ k β) := by
  simp only [openInclRelCohomologyEquiv_apply, compactRes]; rw [← topRelCohomologyMap_comp, ← topRelCohomologyMap_comp]; rfl

lemma openInclRelCohomologyEquiv_symm_res {M : Type} [TopologicalSpace M] [T2Space M]
    {U V : Set M} (hU : IsOpen U) (hUV : U ⊆ V) {K₁ K₂ : CompactIn U} (h : K₁ ≤ K₂) (k : ℕ)
    (α : topRelCohomology ↥U (uCompl U K₁) k) :
    (openInclRelCohomologyEquiv hU hUV K₂ k).symm (compactRes U k K₁ K₂ h α) =
      compactRes V k ⟨K₁.1, K₁.2.1, K₁.2.2.trans hUV⟩ ⟨K₂.1, K₂.2.1, K₂.2.2.trans hUV⟩ h ((openInclRelCohomologyEquiv hU hUV K₁ k).symm α) := by
  apply (openInclRelCohomologyEquiv hU hUV K₂ k).injective
  rw [LinearEquiv.apply_symm_apply, openInclRelCohomologyEquiv_res, LinearEquiv.apply_symm_apply]

lemma openInclRelCohomologyEquiv_comp {M : Type} [TopologicalSpace M] [T2Space M]
    {U V W : Set M} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (hVW : V ⊆ W) (K : CompactIn U) (k : ℕ)
    (γ : topRelCohomology ↥W (uCompl W ⟨K.1, K.2.1, K.2.2.trans (hUV.trans hVW)⟩) k) :
    openInclRelCohomologyEquiv hU (hUV.trans hVW) K k γ =
      openInclRelCohomologyEquiv hU hUV K k (openInclRelCohomologyEquiv hV hVW ⟨K.1, K.2.1, K.2.2.trans hUV⟩ k γ) := by
  simp only [openInclRelCohomologyEquiv_apply]; rw [← topRelCohomologyMap_comp]; rfl

/-- Extension-by-zero pushforward `H^k_c(U; 𝔽₂) →ₗ H^k_c(V; 𝔽₂)` for open `U ⊆ V`. -/
def compactCohomologyPush {M : Type} [TopologicalSpace M] [T2Space M] {U V : Set M} (hU : IsOpen U) (hUV : U ⊆ V) (k : ℕ) :
    CompactCohomology U k →ₗ[ZMod 2] CompactCohomology V k :=
  Module.DirectLimit.lift (ZMod 2) (CompactIn U) (fun K ↦ topRelCohomology ↥U (uCompl U K) k) (compactRes U k)
    (fun K ↦ (compactCohomologyOf V k ⟨K.1, K.2.1, K.2.2.trans hUV⟩).comp (openInclRelCohomologyEquiv hU hUV K k).symm.toLinearMap)
    (fun K₁ K₂ h α ↦ by
      change compactCohomologyOf V k _ ((openInclRelCohomologyEquiv hU hUV K₂ k).symm (compactRes U k K₁ K₂ h α)) =
        compactCohomologyOf V k _ ((openInclRelCohomologyEquiv hU hUV K₁ k).symm α)
      rw [openInclRelCohomologyEquiv_symm_res, compactCohomologyOf_res])

@[simp] lemma compactCohomologyPush_of {M : Type} [TopologicalSpace M] [T2Space M] {U V : Set M}
    (hU : IsOpen U) (hUV : U ⊆ V) (K : CompactIn U) (k : ℕ) (α : topRelCohomology ↥U (uCompl U K) k) :
    compactCohomologyPush hU hUV k (compactCohomologyOf U k K α) =
      compactCohomologyOf V k ⟨K.1, K.2.1, K.2.2.trans hUV⟩ ((openInclRelCohomologyEquiv hU hUV K k).symm α) := by
  dsimp only [compactCohomologyPush, compactCohomologyOf]; exact Module.DirectLimit.lift_of _ _ _

lemma compactCohomologyPush_comp {M : Type} [TopologicalSpace M] [T2Space M] {U V W : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (hVW : V ⊆ W) (k : ℕ) (x : CompactCohomology U k) :
    compactCohomologyPush hV hVW k (compactCohomologyPush hU hUV k x) = compactCohomologyPush hU (hUV.trans hVW) k x := by
  obtain ⟨K, α, rfl⟩ := compactCohomology_exists_of U k x
  rw [compactCohomologyPush_of, compactCohomologyPush_of, compactCohomologyPush_of]
  apply congrArg (compactCohomologyOf W k _); apply (openInclRelCohomologyEquiv hU (hUV.trans hVW) K k).injective
  rw [LinearEquiv.apply_symm_apply, openInclRelCohomologyEquiv_comp hU hV hUV hVW, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Compatibility of `dualityMap` with extension-by-zero `compactCohomologyPush`. -/
theorem dualityMap_compactCohomologyPush {M : Type} [TopologicalSpace M] [T2Space M] {d : ℕ}
    (O : Mod2OrientationSystem M d) {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (k : ℕ)
    (x : CompactCohomology U k) :
    dualityMap O V hV k (compactCohomologyPush hU hUV k x) = zHomologyMap (openIncl hUV) ((d : ℤ) - k) (dualityMap O U hU k x) := by
  by_cases hk : k ≤ d
  · obtain ⟨K, α, rfl⟩ := compactCohomology_exists_of U k x
    let β := (openInclRelCohomologyEquiv hU hUV K k).symm α
    have hα : topRelCohomologyMap (openIncl hUV) (uCompl_openIncl_mapsTo hUV K) k β = α := (openInclRelCohomologyEquiv hU hUV K k).apply_symm_apply α
    apply (zHomologySubEquiv ↥V hk).injective
    have hZmap : ∀ (m : ℤ) (n : ℕ) (hm : m = (n : ℤ)) (z : ZHomology ↥U m),
        (hm.symm ▸ zHomologyOfNatEquiv ↥V n) (zHomologyMap (openIncl hUV) m z) =
          Mod2CapProduct.homologyMap (topSSetMap (openIncl hUV)) n ((hm.symm ▸ zHomologyOfNatEquiv ↥U n) z) := by rintro _ n rfl z; rfl
    have hEval : ∀ (W : Set M) (hW : IsOpen W) (S : CompactIn W) (γ : topRelCohomology ↥W (uCompl W S) k),
        zHomologySubEquiv ↥W hk (dualityMap O W hW k (compactCohomologyOf W k S γ)) =
          Mod2CapProduct.relCapRel (topSSet ↥W) (subspaceSubcomplex ↥W (uCompl W S))
            (Mod2CapProduct.relHomologyCast _ _ (Nat.sub_add_cancel hk).symm (O.fundClass W hW S)) γ := fun W hW S γ ↦ by
      simp only [dualityMap, hk, ↓reduceDIte, LinearMap.comp_apply, compactCohomologyLift, compactCohomologyOf, Module.DirectLimit.lift_of]
      exact (zHomologySubEquiv ↥W hk).apply_symm_apply _
    rw [compactCohomologyPush_of, hEval V hV _ β,
      show zHomologySubEquiv ↥V hk (zHomologyMap (openIncl hUV) ((d : ℤ) - k) _) =
        Mod2CapProduct.homologyMap (topSSetMap (openIncl hUV)) (d - k) (zHomologySubEquiv ↥U hk (dualityMap O U hU k (compactCohomologyOf U k K α))) from
        hZmap ((d : ℤ) - k) (d - k) (by omega) _, hEval U hU K α, ← hα, topRelCapRel_natural]; congr 1
    have hcast : ∀ (m : ℕ) (hm : d = m) (z : topRelHomology ↥U (uCompl U K) d),
        topRelHomologyMap (openIncl hUV) (uCompl_openIncl_mapsTo hUV K) m (Mod2CapProduct.relHomologyCast _ _ hm z) =
        Mod2CapProduct.relHomologyCast _ _ hm (topRelHomologyMap (openIncl hUV) (uCompl_openIncl_mapsTo hUV K) d z) := by rintro _ rfl _; rfl
    rw [hcast _ _ _, O.compat_open U V hU hV hUV K]
  · simp [dualityMap, hk]

/-! ### 2. Local-Compactness Union Cover and Levelwise Connecting Map -/

/-- In a locally compact space, every compact subset of `U ∪ V` (open `U, V`) is covered by
`K ∪ L` for compact `K ⊆ U` and `L ⊆ V`. -/
lemma compact_union_decomp {M : Type} [TopologicalSpace M] [LocallyCompactSpace M]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (C : CompactIn (U ∪ V)) :
    ∃ (K : CompactIn U) (L : CompactIn V), C.1 ⊆ K.1 ∪ L.1 := by
  classical
  have hpt : ∀ x ∈ C.1, ∃ N : Set M, IsCompact N ∧ x ∈ interior N ∧ (N ⊆ U ∨ N ⊆ V) := fun x hx ↦
    (C.2.2 hx).elim
      (fun hxU ↦ let ⟨N, h1, h2, h3⟩ := exists_compact_subset hU hxU; ⟨N, h1, h2, Or.inl h3⟩)
      (fun hxV ↦ let ⟨N, h1, h2, h3⟩ := exists_compact_subset hV hxV; ⟨N, h1, h2, Or.inr h3⟩)
  choose N hNc hNint hNsub using fun x : C.1 ↦ hpt x.1 x.2
  obtain ⟨t, ht⟩ := C.2.1.elim_finite_subcover (fun x : C.1 ↦ interior (N x)) (fun _ ↦ isOpen_interior)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hNint ⟨y, hy⟩⟩)
  let tU := t.filter fun x ↦ N x ⊆ U; let tV := t.filter fun x ↦ ¬(N x ⊆ U)
  refine ⟨⟨⋃ x ∈ tU, N x, tU.isCompact_biUnion fun x _ ↦ hNc x,
      Set.iUnion₂_subset fun x hx ↦ (Finset.mem_filter.mp hx).2⟩,
    ⟨⋃ x ∈ tV, N x, tV.isCompact_biUnion fun x _ ↦ hNc x,
      Set.iUnion₂_subset fun x hx ↦ (hNsub x).resolve_left (Finset.mem_filter.mp hx).2⟩, fun y hy ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (ht hy) with ⟨x, hxt, hyx⟩
  by_cases hxU : N x ⊆ U
  · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hxt, hxU⟩) (interior_subset hyx))
  · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hxt, hxU⟩) (interior_subset hyx))

abbrev compactUnion {M : Type} [TopologicalSpace M] {U V : Set M} (K : CompactIn U) (L : CompactIn V) :
    CompactIn (U ∪ V) := ⟨K.1 ∪ L.1, K.2.1.union L.2.1, Set.union_subset_union K.2.2 L.2.2⟩
abbrev compactInter {M : Type} [TopologicalSpace M] [T2Space M] {U V : Set M} (K : CompactIn U) (L : CompactIn V) :
    CompactIn (U ∩ V) := ⟨K.1 ∩ L.1, K.2.1.inter L.2.1, Set.inter_subset_inter K.2.2 L.2.2⟩
abbrev compactInUnionL {M : Type} [TopologicalSpace M] {U V : Set M} (K : CompactIn U) :
    CompactIn (U ∪ V) := ⟨K.1, K.2.1, K.2.2.trans Set.subset_union_left⟩
abbrev compactInUnionR {M : Type} [TopologicalSpace M] {U V : Set M} (L : CompactIn V) :
    CompactIn (U ∪ V) := ⟨L.1, L.2.1, L.2.2.trans Set.subset_union_right⟩

lemma uCompl_union_eq_inter {M : Type} [TopologicalSpace M] {U V : Set M} (K : CompactIn U) (L : CompactIn V) :
    uCompl (U ∪ V) (compactUnion K L) = uCompl (U ∪ V) (compactInUnionL K) ∩ uCompl (U ∪ V) (compactInUnionR L) := by
  ext x; simp [uCompl]

lemma uCompl_inter_eq_union {M : Type} [TopologicalSpace M] [T2Space M] {U V : Set M} (K : CompactIn U) (L : CompactIn V) :
    uCompl (U ∪ V) ⟨(compactInter K L).1, (compactInter K L).2.1,
        (compactInter K L).2.2.trans (Set.inter_subset_left.trans Set.subset_union_left)⟩ =
      uCompl (U ∪ V) (compactInUnionL K) ∪ uCompl (U ∪ V) (compactInUnionR L) := by
  ext x; simp only [uCompl, Set.mem_preimage, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union, not_and_or]

lemma uCompl_isOpen {M : Type} [TopologicalSpace M] [T2Space M] (W : Set M) (K : CompactIn W) :
    IsOpen (uCompl W K) := K.2.1.isClosed.isOpen_compl.preimage continuous_subtype_val

/-- Levelwise connecting homomorphism `H^k(U ∪ V, (U ∪ V) \ (K ∪ L)) →ₗ H^{k+1}(U ∩ V, (U ∩ V) \ (K ∩ L))`. -/
def mvDeltaAt {M : Type} [TopologicalSpace M] [T2Space M] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (K : CompactIn U) (L : CompactIn V) (k : ℕ) :
    topRelCohomology ↥(U ∪ V : Set M) (uCompl (U ∪ V) (compactUnion K L)) k →ₗ[ZMod 2]
      topRelCohomology ↥(U ∩ V : Set M) (uCompl (U ∩ V) (compactInter K L)) (k + 1) :=
  ((openInclRelCohomologyEquiv (hU.inter hV) (Set.inter_subset_left.trans Set.subset_union_left)
      (compactInter K L) (k + 1)).toLinearMap.comp
    (topRelCohomologyCastSet (uCompl_inter_eq_union K L).symm (k + 1)).toLinearMap).comp
    ((relCohMVDelta (uCompl_isOpen (U ∪ V) (compactInUnionL K))
      (uCompl_isOpen (U ∪ V) (compactInUnionR L)) k).comp
      (topRelCohomologyCastSet (uCompl_union_eq_inter K L) k).toLinearMap)

private lemma relCohSupIncl_comp_supEquiv {X : Type} [TopologicalSpace X] {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (k : ℕ) (w : topRelCohomology X (A ∪ B) k) :
    relCohSupIncl A B k (supRelCohomologyEquiv hA hB k w) =
      (topRelCohomologyMap (ContinuousMap.id X) Set.subset_union_left k w,
       topRelCohomologyMap (ContinuousMap.id X) Set.subset_union_right k w) :=
  Quotient.inductionOn' w fun _ ↦ rfl

private lemma relCohDeltaSup_natural {X : Type} [TopologicalSpace X] {A A' B B' : Set X}
    (hAA : A' ⊆ A) (hBB : B' ⊆ B) (k : ℕ) (x : topRelCohomology X (A ∩ B) k) :
    relCohDeltaSup A' B' k (topRelCohomologyMap (ContinuousMap.id X) (Set.inter_subset_inter hAA hBB) k x) =
      relCohMapSSet (𝟙 (topSSet X)) (A₁ := subspaceSubcomplex X A' ⊔ subspaceSubcomplex X B')
        (A₂ := subspaceSubcomplex X A ⊔ subspaceSubcomplex X B)
        (fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl (h1.trans hAA)) (fun h2 ↦ Or.inr (h2.trans hBB))) (k + 1)
        (relCohDeltaSup A B k x) := by
  classical
  refine Quotient.inductionOn' x fun α ↦ ?_
  change Mod2CapProduct.relCohomologyMk _ _ (k + 1) _ = Mod2CapProduct.relCohomologyMk _ _ (k + 1) _
  rw [← sub_eq_zero, ← map_sub]
  have hdiff : cochainSplitA A' k α.1 + cochainSplitA A k α.1 ∈
      Mod2CapProduct.relCochains (topSSet X) (subspaceSubcomplex X A' ⊔ subspaceSubcomplex X B') k := by
    rw [relCochains_sup_eq]
    refine ⟨Submodule.add_mem _ (cochainSplitA_mem A' k _)
      (funext fun ⟨σ, hσ⟩ ↦ congrFun (cochainSplitA_mem A k α.1) ⟨σ, hσ.trans hAA⟩), funext fun ⟨σ, hσB'⟩ ↦ ?_⟩
    change (if σ ∈ (subspaceSubcomplex X A').obj (op ⦋k⦌) then 0 else α.1 σ) +
      (if σ ∈ (subspaceSubcomplex X A).obj (op ⦋k⦌) then 0 else α.1 σ) = 0
    split_ifs with h1 h2 h2
    · exact add_zero 0
    · exact absurd (h1.trans hAA) h2
    · rw [add_zero]; exact congrFun α.2.1 ⟨σ, Set.subset_inter h2 (hσB'.trans hBB)⟩
    · exact Mod2CapProduct.zmod2_add_self _
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hdiff⟩, Subtype.ext (funext fun σ ↦ ?_)⟩
  change Mod2CapProduct.coboundary (topSSet X) k (cochainSplitA A' k α.1 + cochainSplitA A k α.1) σ =
    Mod2CapProduct.coboundary (topSSet X) k (cochainSplitA A' k α.1) σ -
      Mod2CapProduct.coboundary (topSSet X) k (cochainSplitA A k α.1) σ
  rw [map_add, Pi.add_apply, Mod2CapProduct.zmod2_sub_eq_add]

private lemma mvDeltaAt_natural {M : Type} [TopologicalSpace M] [T2Space M] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) {K₁ K₂ : CompactIn U} {L₁ L₂ : CompactIn V}
    (hK : K₁ ≤ K₂) (hL : L₁ ≤ L₂) (k : ℕ)
    (α : topRelCohomology ↥(U ∪ V : Set M) (uCompl (U ∪ V) (compactUnion K₁ L₁)) k) :
    mvDeltaAt hU hV K₂ L₂ k (compactRes (U ∪ V) k (compactUnion K₁ L₁) (compactUnion K₂ L₂)
        (Set.union_subset_union hK hL) α) =
      compactRes (U ∩ V) (k + 1) (compactInter K₁ L₁) (compactInter K₂ L₂)
        (Set.inter_subset_inter hK hL) (mvDeltaAt hU hV K₁ L₁ k α) := by
  have hA : uCompl (U ∪ V) (compactInUnionL K₂) ⊆ uCompl (U ∪ V) (compactInUnionL K₁) := fun _ hx h1 ↦ hx (hK h1)
  have hB : uCompl (U ∪ V) (compactInUnionR L₂) ⊆ uCompl (U ∪ V) (compactInUnionR L₁) := fun _ hx h1 ↦ hx (hL h1)
  have hAB : Set.MapsTo (ContinuousMap.id ↥(U ∪ V : Set M))
      (uCompl (U ∪ V) (compactInUnionL K₂) ∪ uCompl (U ∪ V) (compactInUnionR L₂))
      (uCompl (U ∪ V) (compactInUnionL K₁) ∪ uCompl (U ∪ V) (compactInUnionR L₁)) := Set.union_subset_union hA hB
  let e1 := supRelCohomologyEquiv (uCompl_isOpen (U ∪ V) (compactInUnionL K₁))
    (uCompl_isOpen (U ∪ V) (compactInUnionR L₁)) (k + 1)
  let e2 := supRelCohomologyEquiv (uCompl_isOpen (U ∪ V) (compactInUnionL K₂))
    (uCompl_isOpen (U ∪ V) (compactInUnionR L₂)) (k + 1)
  have hSupNat : ∀ y, e2.symm (relCohMapSSet (𝟙 (topSSet ↥(U ∪ V : Set M)))
          (A₁ := subspaceSubcomplex _ (uCompl (U ∪ V) (compactInUnionL K₂)) ⊔
            subspaceSubcomplex _ (uCompl (U ∪ V) (compactInUnionR L₂)))
          (A₂ := subspaceSubcomplex _ (uCompl (U ∪ V) (compactInUnionL K₁)) ⊔
            subspaceSubcomplex _ (uCompl (U ∪ V) (compactInUnionR L₁)))
          (fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl (h1.trans hA)) (fun h2 ↦ Or.inr (h2.trans hB))) (k + 1) y) =
      topRelCohomologyMap (ContinuousMap.id _) hAB (k + 1) (e1.symm y) := fun y ↦ by
    rcases e1.surjective y with ⟨z, rfl⟩; apply e2.injective
    rw [e2.apply_symm_apply, e1.symm_apply_apply]; exact Quotient.inductionOn' z fun _ ↦ rfl
  let α' := topRelCohomologyCastSet (uCompl_union_eq_inter K₁ L₁) k α
  have hδ := congrArg e2.symm (relCohDeltaSup_natural hA hB k α')
  rw [hSupNat] at hδ
  have hRes1 : topRelCohomologyCastSet (uCompl_union_eq_inter K₂ L₂) k
      (compactRes (U ∪ V) k (compactUnion K₁ L₁) (compactUnion K₂ L₂) (Set.union_subset_union hK hL) α) =
      topRelCohomologyMap (ContinuousMap.id _) (Set.inter_subset_inter hA hB) k α' :=
    castSet_topRelCohomologyMap (uCompl_union_eq_inter K₁ L₁) (uCompl_union_eq_inter K₂ L₂) _ _ k α
  dsimp only [mvDeltaAt, relCohMVDelta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hRes1, hδ, castSet_topRelCohomologyMap (uCompl_inter_eq_union K₁ L₁).symm
      (uCompl_inter_eq_union K₂ L₂).symm hAB (uCompl_mapsTo (U ∪ V) (Set.inter_subset_inter hK hL))]
  exact openInclRelCohomologyEquiv_res (hU.inter hV) _ (Set.inter_subset_inter hK hL) (k + 1) _

/-! ### 3. Compactly Supported Mayer–Vietoris Sequence and Exactness -/

/-- Compactly supported Mayer–Vietoris inclusion `H^k_c(U ∩ V) →ₗ H^k_c(U) × H^k_c(V)`. -/
def mvCompactIncl {M : Type} [TopologicalSpace M] [T2Space M] {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    CompactCohomology (U ∩ V) k →ₗ[ZMod 2] CompactCohomology U k × CompactCohomology V k :=
  LinearMap.prod (compactCohomologyPush (hU.inter hV) Set.inter_subset_left k) (compactCohomologyPush (hU.inter hV) Set.inter_subset_right k)

/-- Compactly supported Mayer–Vietoris sum `H^k_c(U) × H^k_c(V) →ₗ H^k_c(U ∪ V)`. -/
def mvCompactSum {M : Type} [TopologicalSpace M] [T2Space M] {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    CompactCohomology U k × CompactCohomology V k →ₗ[ZMod 2] CompactCohomology (U ∪ V) k :=
  LinearMap.coprod (compactCohomologyPush hU Set.subset_union_left k) (compactCohomologyPush hV Set.subset_union_right k)

private lemma mvDeltaAt_cohomOf_mono {M : Type} [TopologicalSpace M] [T2Space M] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) {C : CompactIn (U ∪ V)} {K₁ K₂ : CompactIn U} {L₁ L₂ : CompactIn V}
    (hK : K₁ ≤ K₂) (hL : L₁ ≤ L₂) (hC : C ≤ compactUnion K₁ L₁) (k : ℕ) (α : topRelCohomology ↥(U ∪ V : Set M) (uCompl (U ∪ V) C) k) :
    compactCohomologyOf (U ∩ V) (k + 1) (compactInter K₁ L₁) (mvDeltaAt hU hV K₁ L₁ k (compactRes (U ∪ V) k C (compactUnion K₁ L₁) hC α)) =
      compactCohomologyOf (U ∩ V) (k + 1) (compactInter K₂ L₂) (mvDeltaAt hU hV K₂ L₂ k (compactRes (U ∪ V) k C (compactUnion K₂ L₂) (hC.trans (Set.union_subset_union hK hL)) α)) := by
  rw [← compactCohomologyOf_res (K₂ := compactInter K₂ L₂) (Set.inter_subset_inter hK hL), ← mvDeltaAt_natural hU hV hK hL, compactRes_comp]

/-- Compactly supported Mayer–Vietoris connecting homomorphism `H^k_c(U ∪ V) →ₗ H^{k+1}_c(U ∩ V)`. -/
def mvCompactDelta {M : Type} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) : CompactCohomology (U ∪ V) k →ₗ[ZMod 2] CompactCohomology (U ∩ V) (k + 1) :=
  let Kc (C : CompactIn (U ∪ V)) : CompactIn U := (compact_union_decomp hU hV C).choose
  let Lc (C : CompactIn (U ∪ V)) : CompactIn V := (compact_union_decomp hU hV C).choose_spec.choose
  have hCL : ∀ C, C ≤ compactUnion (Kc C) (Lc C) := fun C ↦ (compact_union_decomp hU hV C).choose_spec.choose_spec
  Module.DirectLimit.lift (ZMod 2) (CompactIn (U ∪ V)) (fun C ↦ topRelCohomology ↥(U ∪ V : Set M) (uCompl (U ∪ V) C) k) (compactRes (U ∪ V) k)
    (fun C ↦ (compactCohomologyOf (U ∩ V) (k + 1) (compactInter (Kc C) (Lc C))).comp
      ((mvDeltaAt hU hV (Kc C) (Lc C) k).comp (compactRes (U ∪ V) k C (compactUnion (Kc C) (Lc C)) (hCL C))))
    (fun C₁ C₂ h α ↦ by
      simp only [LinearMap.comp_apply]
      have h1 := mvDeltaAt_cohomOf_mono hU hV (le_sup_left : Kc C₁ ≤ Kc C₁ ⊔ Kc C₂) (le_sup_left : Lc C₁ ≤ Lc C₁ ⊔ Lc C₂) (hCL C₁) k α
      have h2 := mvDeltaAt_cohomOf_mono hU hV (le_sup_right : Kc C₂ ≤ Kc C₁ ⊔ Kc C₂) (le_sup_right : Lc C₂ ≤ Lc C₁ ⊔ Lc C₂) (hCL C₂) k (compactRes (U ∪ V) k C₁ C₂ h α)
      rw [h2, compactRes_comp, ← h1])

lemma mvCompactDelta_of_union {M : Type} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (K : CompactIn U) (L : CompactIn V) (k : ℕ)
    (α : topRelCohomology ↥(U ∪ V : Set M) (uCompl (U ∪ V) (compactUnion K L)) k) :
    mvCompactDelta hU hV k (compactCohomologyOf (U ∪ V) k (compactUnion K L) α) =
      compactCohomologyOf (U ∩ V) (k + 1) (compactInter K L) (mvDeltaAt hU hV K L k α) := by
  let C := compactUnion K L
  let Kc : CompactIn U := (compact_union_decomp hU hV C).choose
  let Lc : CompactIn V := (compact_union_decomp hU hV C).choose_spec.choose
  have hCL : C ≤ compactUnion Kc Lc := (compact_union_decomp hU hV C).choose_spec.choose_spec
  have hlift : mvCompactDelta hU hV k (compactCohomologyOf (U ∪ V) k C α) =
      compactCohomologyOf (U ∩ V) (k + 1) (compactInter Kc Lc) (mvDeltaAt hU hV Kc Lc k (compactRes (U ∪ V) k C (compactUnion Kc Lc) hCL α)) := by
    dsimp only [mvCompactDelta, compactCohomologyOf]; exact Module.DirectLimit.lift_of _ _ _
  rw [hlift]
  have h1 := mvDeltaAt_cohomOf_mono hU hV (le_sup_right : Kc ≤ K ⊔ Kc) (le_sup_right : Lc ≤ L ⊔ Lc) hCL k α
  have h2 := mvDeltaAt_cohomOf_mono hU hV (le_sup_left : K ≤ K ⊔ Kc) (le_sup_left : L ≤ L ⊔ Lc) (le_refl C) k α
  have hrid : compactRes (U ∪ V) k C C (le_refl C) α = α := topRelCohomologyMap_id _ _ k α
  rw [hrid] at h2; exact h1.trans h2.symm

private lemma push_of_inter_eq_res {M : Type} [TopologicalSpace M] [T2Space M] {U V W : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W) (hIW : U ∩ V ⊆ W) (hWU : W ⊆ U ∪ V)
    (K : CompactIn U) (L : CompactIn V) (S : CompactIn W) (hIS : (compactInter K L).1 ⊆ S.1)
    (hSub : Set.MapsTo (ContinuousMap.id ↥(U ∪ V : Set M)) (uCompl (U ∪ V) ⟨S.1, S.2.1, S.2.2.trans hWU⟩)
      (uCompl (U ∪ V) (compactInUnionL K) ∪ uCompl (U ∪ V) (compactInUnionR L))) (k : ℕ)
    (w : topRelCohomology ↥(U ∪ V : Set M) (uCompl (U ∪ V) (compactInUnionL K) ∪ uCompl (U ∪ V) (compactInUnionR L)) k) :
    compactCohomologyPush (hU.inter hV) hIW k (compactCohomologyOf (U ∩ V) k (compactInter K L)
      (openInclRelCohomologyEquiv (hU.inter hV) (hIW.trans hWU) (compactInter K L) k (topRelCohomologyCastSet (uCompl_inter_eq_union K L).symm k w))) =
      compactCohomologyOf W k S (openInclRelCohomologyEquiv hW hWU S k (topRelCohomologyMap (ContinuousMap.id _) hSub k w)) := by
  let w' := topRelCohomologyCastSet (uCompl_inter_eq_union K L).symm k w
  let IW : CompactIn W := ⟨(compactInter K L).1, (compactInter K L).2.1, (compactInter K L).2.2.trans hIW⟩
  let y := topRelCohomologyMap (openIncl hWU) (uCompl_openIncl_mapsTo hWU IW) k w'
  rw [compactCohomologyPush_of, ← compactCohomologyOf_res (K₂ := S) hIS]; apply congrArg (compactCohomologyOf W k S)
  have h1 : (openInclRelCohomologyEquiv (hU.inter hV) hIW (compactInter K L) k).symm
      (openInclRelCohomologyEquiv (hU.inter hV) (hIW.trans hWU) (compactInter K L) k w') = y :=
    (LinearEquiv.symm_apply_eq _).mpr (by rw [openInclRelCohomologyEquiv_apply, openInclRelCohomologyEquiv_apply]; dsimp only [y]; rw [← topRelCohomologyMap_comp]; rfl)
  rw [h1, openInclRelCohomologyEquiv_apply, ← compactRes_castSet (uCompl_inter_eq_union K L).symm hIS hSub k w]
  dsimp only [compactRes, y]; rw [← topRelCohomologyMap_comp, ← topRelCohomologyMap_comp]; rfl

/-- Exactness of compactly supported MV at `H^k_c(U) × H^k_c(V)`. -/
theorem mvCompact_exact_j {M : Type} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    LinearMap.ker (mvCompactSum hU hV k) = LinearMap.range (mvCompactIncl hU hV k) := by
  ext ⟨x, y⟩; obtain ⟨K₀, α₀, rfl⟩ := compactCohomology_exists_of U k x
  obtain ⟨L₀, β₀, rfl⟩ := compactCohomology_exists_of V k y
  simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro h0
    have hsum : mvCompactSum hU hV k (compactCohomologyOf U k K₀ α₀, compactCohomologyOf V k L₀ β₀) =
        compactCohomologyOf (U ∪ V) k (compactUnion K₀ L₀)
          (compactRes (U ∪ V) k (compactInUnionL K₀) (compactUnion K₀ L₀) Set.subset_union_left
            ((openInclRelCohomologyEquiv hU Set.subset_union_left K₀ k).symm α₀) +
           compactRes (U ∪ V) k (compactInUnionR L₀) (compactUnion K₀ L₀) Set.subset_union_right
            ((openInclRelCohomologyEquiv hV Set.subset_union_right L₀ k).symm β₀)) := by
      simp only [mvCompactSum, LinearMap.coprod_apply, compactCohomologyPush_of, map_add, compactCohomologyOf_res]
    rw [hsum, compactCohomologyOf_eq_zero_iff] at h0
    obtain ⟨C₁, _, hzero⟩ := h0; obtain ⟨K₁, L₁, hC1⟩ := compact_union_decomp hU hV C₁
    let K := K₀ ⊔ K₁; let L := L₀ ⊔ L₁
    let α' := (openInclRelCohomologyEquiv hU (Set.subset_union_left (t := V)) K k).symm (compactRes U k K₀ K le_sup_left α₀)
    let β' := (openInclRelCohomologyEquiv hV (Set.subset_union_right (s := U)) L k).symm (compactRes V k L₀ L le_sup_left β₀)
    have h0' : relCohSupSum (uCompl (U ∪ V) (compactInUnionL K)) (uCompl (U ∪ V) (compactInUnionR L)) k (α', β') = 0 := by
      have h3 := congrArg (topRelCohomologyCastSet (uCompl_union_eq_inter K L) k)
        (congrArg (compactRes (U ∪ V) k C₁ (compactUnion K L)
          (hC1.trans (Set.union_subset_union le_sup_right le_sup_right))) hzero)
      rw [map_zero, compactRes_comp, map_add, compactRes_comp, compactRes_comp, map_add, map_zero] at h3
      have hcastRes : ∀ {W : Set M} (hW : IsOpen W) (hWU : W ⊆ U ∪ V) {S₀ S : CompactIn W} (hS : S₀ ≤ S)
          (hSU : S.1 ⊆ (compactUnion K L).1)
          (hM : Set.MapsTo (ContinuousMap.id ↥(U ∪ V : Set M))
            (uCompl (U ∪ V) (compactInUnionL K) ∩ uCompl (U ∪ V) (compactInUnionR L))
            (uCompl (U ∪ V) ⟨S.1, S.2.1, S.2.2.trans hWU⟩)) (γ : topRelCohomology ↥W (uCompl W S₀) k),
          topRelCohomologyCastSet (uCompl_union_eq_inter K L) k
              (compactRes (U ∪ V) k ⟨S₀.1, S₀.2.1, S₀.2.2.trans hWU⟩ (compactUnion K L) (Set.Subset.trans hS hSU)
                ((openInclRelCohomologyEquiv hW hWU S₀ k).symm γ)) =
            topRelCohomologyMap (ContinuousMap.id _) hM k
              ((openInclRelCohomologyEquiv hW hWU S k).symm (compactRes W k S₀ S hS γ)) :=
        fun {_} hW hWU {_ S} hS hSU hM γ ↦ by
          rw [← compactRes_comp (K₂ := ⟨S.1, S.2.1, S.2.2.trans hWU⟩) (h₁₂ := hS) (h₂₃ := hSU),
            ← openInclRelCohomologyEquiv_symm_res]
          exact castSet_topRelCohomologyMap rfl (uCompl_union_eq_inter K L) _ hM k _
      rw [hcastRes hU Set.subset_union_left (le_sup_left : K₀ ≤ K) Set.subset_union_left (fun _ h ↦ h.1),
        hcastRes hV Set.subset_union_right (le_sup_left : L₀ ≤ L) Set.subset_union_right (fun _ h ↦ h.2)] at h3
      exact h3
    obtain ⟨wSup, hwSup⟩ : (α', β') ∈ LinearMap.range (relCohSupIncl
        (uCompl (U ∪ V) (compactInUnionL K)) (uCompl (U ∪ V) (compactInUnionR L)) k) := by
      rw [← (exact_relCohSup_mv _ _ k).1]; exact h0'
    let eS := supRelCohomologyEquiv (uCompl_isOpen (U ∪ V) (compactInUnionL K))
      (uCompl_isOpen (U ∪ V) (compactInUnionR L)) k
    let w := eS.symm wSup
    have hw : (topRelCohomologyMap (ContinuousMap.id _) Set.subset_union_left k w,
        topRelCohomologyMap (ContinuousMap.id _) Set.subset_union_right k w) = (α', β') := by
      rw [← relCohSupIncl_comp_supEquiv (uCompl_isOpen _ _) (uCompl_isOpen _ _), eS.apply_symm_apply]; exact hwSup
    refine ⟨compactCohomologyOf (U ∩ V) k (compactInter K L)
        (openInclRelCohomologyEquiv (hU.inter hV) (Set.inter_subset_left.trans Set.subset_union_left)
          (compactInter K L) k (topRelCohomologyCastSet (uCompl_inter_eq_union K L).symm k w)), Prod.ext
      (by change compactCohomologyPush (hU.inter hV) Set.inter_subset_left k _ = _
          rw [push_of_inter_eq_res hU hV hU Set.inter_subset_left Set.subset_union_left K L K Set.inter_subset_left (fun _ hx ↦ Or.inl hx) k w]
          have h1 : topRelCohomologyMap (ContinuousMap.id ↥(U ∪ V : Set M)) (fun _ hx ↦ Or.inl hx) k w = α' := congrArg Prod.fst hw
          rw [h1, LinearEquiv.apply_symm_apply, compactCohomologyOf_res])
      (by change compactCohomologyPush (hU.inter hV) Set.inter_subset_right k _ = _
          rw [push_of_inter_eq_res hU hV hV Set.inter_subset_right Set.subset_union_right K L L Set.inter_subset_right (fun _ hx ↦ Or.inr hx) k w]
          have h2 : topRelCohomologyMap (ContinuousMap.id ↥(U ∪ V : Set M)) (fun _ hx ↦ Or.inr hx) k w = β' := congrArg Prod.snd hw
          rw [h2, LinearEquiv.apply_symm_apply, compactCohomologyOf_res])⟩
  · rintro ⟨z, hz⟩; rw [← hz]
    change compactCohomologyPush hU Set.subset_union_left k (compactCohomologyPush (hU.inter hV) Set.inter_subset_left k z) +
      compactCohomologyPush hV Set.subset_union_right k (compactCohomologyPush (hU.inter hV) Set.inter_subset_right k z) = 0
    rw [compactCohomologyPush_comp (hU.inter hV) hU, compactCohomologyPush_comp (hU.inter hV) hV,
      ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

/-- Exactness of compactly supported MV at `H^k_c(U ∪ V)`. -/
theorem mvCompact_exact_δ {M : Type} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    LinearMap.ker (mvCompactDelta hU hV k) = LinearMap.range (mvCompactSum hU hV k) := by
  ext x; obtain ⟨C₀, α₀, rfl⟩ := compactCohomology_exists_of (U ∪ V) k x
  obtain ⟨K₀, L₀, hC₀⟩ := compact_union_decomp hU hV C₀
  rw [← compactCohomologyOf_res (K₂ := compactUnion K₀ L₀) hC₀]
  set α₁ := compactRes (U ∪ V) k C₀ (compactUnion K₀ L₀) hC₀ α₀
  simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro h0; rw [mvCompactDelta_of_union, compactCohomologyOf_eq_zero_iff] at h0
    obtain ⟨I₁, hI₀₁, hzero⟩ := h0
    let K := K₀ ⊔ ⟨I₁.1, I₁.2.1, I₁.2.2.trans Set.inter_subset_left⟩
    let L := L₀ ⊔ ⟨I₁.1, I₁.2.1, I₁.2.2.trans Set.inter_subset_right⟩
    let α := compactRes (U ∪ V) k (compactUnion K₀ L₀) (compactUnion K L)
      (Set.union_subset_union le_sup_left le_sup_left) α₁
    have hδ0 : mvDeltaAt hU hV K L k α = 0 := by
      rw [mvDeltaAt_natural hU hV (le_sup_left : K₀ ≤ K) (le_sup_left : L₀ ≤ L),
        ← compactRes_comp (K₂ := I₁) (h₁₂ := hI₀₁) (h₂₃ := Set.subset_inter le_sup_right le_sup_right),
        hzero, map_zero]
    let α' := topRelCohomologyCastSet (uCompl_union_eq_inter K L) k α
    have hSup0 : relCohDeltaSup (uCompl (U ∪ V) (compactInUnionL K)) (uCompl (U ∪ V) (compactInUnionR L)) k α' = 0 := by
      dsimp only [mvDeltaAt, relCohMVDelta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hδ0
      simp only [EmbeddingLike.map_eq_zero_iff] at hδ0; exact hδ0
    obtain ⟨⟨a', b'⟩, hab'⟩ : α' ∈ LinearMap.range (relCohSupSum
        (uCompl (U ∪ V) (compactInUnionL K)) (uCompl (U ∪ V) (compactInUnionR L)) k) := by
      rw [← (exact_relCohSup_mv _ _ k).2.1]; exact hSup0
    refine ⟨(compactCohomologyOf U k K (openInclRelCohomologyEquiv hU Set.subset_union_left K k a'),
      compactCohomologyOf V k L (openInclRelCohomologyEquiv hV Set.subset_union_right L k b')), ?_⟩
    simp only [mvCompactSum, LinearMap.coprod_apply, compactCohomologyPush_of, LinearEquiv.symm_apply_apply]
    rw [← compactCohomologyOf_res (K₁ := compactInUnionL K) (K₂ := compactUnion K L) Set.subset_union_left,
      ← compactCohomologyOf_res (K₁ := compactInUnionR L) (K₂ := compactUnion K L) Set.subset_union_right, ← map_add,
      ← compactCohomologyOf_res (K₁ := compactUnion K₀ L₀) (K₂ := compactUnion K L)
        (Set.union_subset_union le_sup_left le_sup_left)]
    apply congrArg (compactCohomologyOf (U ∪ V) k (compactUnion K L))
    apply (topRelCohomologyCastSet (uCompl_union_eq_inter K L) k).injective
    rw [map_add]; dsimp only [compactRes]
    rw [castSet_topRelCohomologyMap rfl (uCompl_union_eq_inter K L) _ (fun _ h ↦ h.1),
      castSet_topRelCohomologyMap rfl (uCompl_union_eq_inter K L) _ (fun _ h ↦ h.2)]
    exact hab'
  · rintro ⟨⟨x₁, x₂⟩, hx⟩; rw [← hx]
    obtain ⟨K, α, rfl⟩ := compactCohomology_exists_of U k x₁
    obtain ⟨L, β, rfl⟩ := compactCohomology_exists_of V k x₂
    simp only [mvCompactSum, LinearMap.coprod_apply, compactCohomologyPush_of]
    rw [← compactCohomologyOf_res (K₁ := compactInUnionL K) (K₂ := compactUnion K L) Set.subset_union_left,
      ← compactCohomologyOf_res (K₁ := compactInUnionR L) (K₂ := compactUnion K L) Set.subset_union_right,
      ← map_add, mvCompactDelta_of_union, ← map_zero (compactCohomologyOf (U ∩ V) (k + 1) (compactInter K L))]
    apply congrArg (compactCohomologyOf (U ∩ V) (k + 1) (compactInter K L))
    dsimp only [mvDeltaAt, relCohMVDelta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, compactRes]
    rw [map_add, castSet_topRelCohomologyMap rfl (uCompl_union_eq_inter K L) _ (fun _ h ↦ h.1),
      castSet_topRelCohomologyMap rfl (uCompl_union_eq_inter K L) _ (fun _ h ↦ h.2)]
    have hmem : relCohSupSum (uCompl (U ∪ V) (compactInUnionL K)) (uCompl (U ∪ V) (compactInUnionR L)) k
        ((openInclRelCohomologyEquiv hU Set.subset_union_left K k).symm α,
         (openInclRelCohomologyEquiv hV Set.subset_union_right L k).symm β) ∈
        LinearMap.ker (relCohDeltaSup (uCompl (U ∪ V) (compactInUnionL K))
          (uCompl (U ∪ V) (compactInUnionR L)) k) := by
      rw [(exact_relCohSup_mv _ _ k).2.1]; exact ⟨_, rfl⟩
    simp only [EmbeddingLike.map_eq_zero_iff]
    exact LinearMap.mem_ker.mp hmem

/-- Exactness of compactly supported MV at `H^{k+1}_c(U ∩ V)`. -/
theorem mvCompact_exact_i {M : Type} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    LinearMap.ker (mvCompactIncl hU hV (k + 1)) = LinearMap.range (mvCompactDelta hU hV k) := by
  ext z; obtain ⟨I₀, γ₀, rfl⟩ := compactCohomology_exists_of (U ∩ V) (k + 1) z
  simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro h0
    obtain ⟨K, hIK, hK0⟩ := compactCohomologyOf_eq_zero_iff.mp
      (by rw [← compactCohomologyPush_of]; exact congrArg Prod.fst h0 :
        compactCohomologyOf U (k + 1) ⟨I₀.1, I₀.2.1, I₀.2.2.trans Set.inter_subset_left⟩ _ = 0)
    obtain ⟨L, hIL, hL0⟩ := compactCohomologyOf_eq_zero_iff.mp
      (by rw [← compactCohomologyPush_of]; exact congrArg Prod.snd h0 :
        compactCohomologyOf V (k + 1) ⟨I₀.1, I₀.2.1, I₀.2.2.trans Set.inter_subset_right⟩ _ = 0)
    let w' := (openInclRelCohomologyEquiv (hU.inter hV)
      (Set.inter_subset_left.trans (Set.subset_union_left (t := V))) (compactInter K L) (k + 1)).symm
      (compactRes (U ∩ V) (k + 1) I₀ (compactInter K L) (Set.subset_inter hIK hIL) γ₀)
    let w := (topRelCohomologyCastSet (uCompl_inter_eq_union K L).symm (k + 1)).symm w'
    let eS := supRelCohomologyEquiv (uCompl_isOpen (U ∪ V) (compactInUnionL K))
      (uCompl_isOpen (U ∪ V) (compactInUnionR L)) (k + 1)
    have hside : ∀ {W : Set M} (hW : IsOpen W) (hIW : U ∩ V ⊆ W) (hWU : W ⊆ U ∪ V)
        (S : CompactIn W) (hIS : I₀.1 ⊆ S.1) (hKS : (compactInter K L).1 ⊆ S.1)
        (hSub : Set.MapsTo (ContinuousMap.id ↥(U ∪ V : Set M)) (uCompl (U ∪ V) ⟨S.1, S.2.1, S.2.2.trans hWU⟩)
          (uCompl (U ∪ V) (compactInUnionL K) ∪ uCompl (U ∪ V) (compactInUnionR L))),
        compactRes W (k + 1) ⟨I₀.1, I₀.2.1, I₀.2.2.trans hIW⟩ S hIS
          ((openInclRelCohomologyEquiv (hU.inter hV) hIW I₀ (k + 1)).symm γ₀) = 0 →
        topRelCohomologyMap (ContinuousMap.id _) hSub (k + 1) w = 0 := fun hW hIW hWU S hIS hKS hSub hS0 ↦ by
      apply (openInclRelCohomologyEquiv hW hWU S (k + 1)).injective; rw [map_zero]
      rw [← compactRes_castSet (uCompl_inter_eq_union K L).symm hKS hSub (k + 1) w, LinearEquiv.apply_symm_apply]
      have hEq1 : compactRes (U ∪ V) (k + 1) _ ⟨S.1, S.2.1, S.2.2.trans hWU⟩ hKS w' =
          compactRes (U ∪ V) (k + 1) ⟨I₀.1, I₀.2.1, (I₀.2.2.trans hIW).trans hWU⟩ ⟨S.1, S.2.1, S.2.2.trans hWU⟩ hIS
            ((openInclRelCohomologyEquiv (hU.inter hV) (hIW.trans hWU) I₀ (k + 1)).symm γ₀) := by
        dsimp only [w']; rw [openInclRelCohomologyEquiv_symm_res, compactRes_comp]
      rw [hEq1, openInclRelCohomologyEquiv_res hW hWU (K₁ := ⟨I₀.1, I₀.2.1, I₀.2.2.trans hIW⟩) hIS]
      have hEq2 : openInclRelCohomologyEquiv hW hWU ⟨I₀.1, I₀.2.1, I₀.2.2.trans hIW⟩ (k + 1)
          ((openInclRelCohomologyEquiv (hU.inter hV) (hIW.trans hWU) I₀ (k + 1)).symm γ₀) =
          (openInclRelCohomologyEquiv (hU.inter hV) hIW I₀ (k + 1)).symm γ₀ := by
        apply (openInclRelCohomologyEquiv (hU.inter hV) hIW I₀ (k + 1)).injective
        rw [LinearEquiv.apply_symm_apply, ← openInclRelCohomologyEquiv_comp (hU.inter hV) hW, LinearEquiv.apply_symm_apply]
      rw [hEq2]; exact hS0
    have hw0 : relCohSupIncl (uCompl (U ∪ V) (compactInUnionL K)) (uCompl (U ∪ V) (compactInUnionR L)) (k + 1) (eS w) = 0 := by
      rw [relCohSupIncl_comp_supEquiv (uCompl_isOpen _ _) (uCompl_isOpen _ _)]
      exact Prod.ext
        (hside hU Set.inter_subset_left Set.subset_union_left K hIK Set.inter_subset_left (fun _ hx ↦ Or.inl hx) hK0)
        (hside hV Set.inter_subset_right Set.subset_union_right L hIL Set.inter_subset_right (fun _ hx ↦ Or.inr hx) hL0)
    obtain ⟨α', hα'⟩ : eS w ∈ LinearMap.range (relCohDeltaSup
        (uCompl (U ∪ V) (compactInUnionL K)) (uCompl (U ∪ V) (compactInUnionR L)) k) := by
      rw [← (exact_relCohSup_mv _ _ k).2.2]; exact hw0
    refine ⟨compactCohomologyOf (U ∪ V) k (compactUnion K L)
      ((topRelCohomologyCastSet (uCompl_union_eq_inter K L) k).symm α'), ?_⟩
    rw [mvCompactDelta_of_union, ← compactCohomologyOf_res (K₂ := compactInter K L) (Set.subset_inter hIK hIL)]
    apply congrArg (compactCohomologyOf (U ∩ V) (k + 1) (compactInter K L))
    dsimp only [mvDeltaAt, relCohMVDelta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.apply_symm_apply, hα', eS.symm_apply_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  · rintro ⟨x, hx⟩; rw [← hx]; obtain ⟨C, α, rfl⟩ := compactCohomology_exists_of (U ∪ V) k x
    obtain ⟨K, L, hC⟩ := compact_union_decomp hU hV C
    rw [← compactCohomologyOf_res (K₂ := compactUnion K L) hC, mvCompactDelta_of_union]
    let α' := topRelCohomologyCastSet (uCompl_union_eq_inter K L) k (compactRes (U ∪ V) k C (compactUnion K L) hC α)
    let eS := supRelCohomologyEquiv (uCompl_isOpen (U ∪ V) (compactInUnionL K))
      (uCompl_isOpen (U ∪ V) (compactInUnionR L)) (k + 1)
    let w := eS.symm (relCohDeltaSup _ _ k α')
    have hw : (topRelCohomologyMap (ContinuousMap.id _) Set.subset_union_left (k + 1) w,
        topRelCohomologyMap (ContinuousMap.id _) Set.subset_union_right (k + 1) w) = (0, 0) := by
      rw [← relCohSupIncl_comp_supEquiv (uCompl_isOpen _ _) (uCompl_isOpen _ _), eS.apply_symm_apply]
      change relCohSupIncl _ _ (k + 1) (relCohDeltaSup _ _ k α') = 0
      rw [← LinearMap.mem_ker, (exact_relCohSup_mv _ _ k).2.2]; exact ⟨α', rfl⟩
    exact Prod.ext
      (by change compactCohomologyPush (hU.inter hV) Set.inter_subset_left (k + 1) (compactCohomologyOf (U ∩ V) (k + 1) (compactInter K L)
            (openInclRelCohomologyEquiv (hU.inter hV) (Set.inter_subset_left.trans Set.subset_union_left) (compactInter K L) (k + 1)
              (topRelCohomologyCastSet (uCompl_inter_eq_union K L).symm (k + 1) w))) = 0
          rw [push_of_inter_eq_res hU hV hU Set.inter_subset_left Set.subset_union_left K L K Set.inter_subset_left (fun _ hx ↦ Or.inl hx) (k + 1) w]
          have h1 : topRelCohomologyMap (ContinuousMap.id ↥(U ∪ V : Set M)) (fun _ hx ↦ Or.inl hx) (k + 1) w = 0 := congrArg Prod.fst hw
          rw [h1, map_zero, map_zero])
      (by change compactCohomologyPush (hU.inter hV) Set.inter_subset_right (k + 1) (compactCohomologyOf (U ∩ V) (k + 1) (compactInter K L)
            (openInclRelCohomologyEquiv (hU.inter hV) (Set.inter_subset_left.trans Set.subset_union_left) (compactInter K L) (k + 1)
              (topRelCohomologyCastSet (uCompl_inter_eq_union K L).symm (k + 1) w))) = 0
          rw [push_of_inter_eq_res hU hV hV Set.inter_subset_right Set.subset_union_right K L L Set.inter_subset_right (fun _ hx ↦ Or.inr hx) (k + 1) w]
          have h2 : topRelCohomologyMap (ContinuousMap.id ↥(U ∪ V : Set M)) (fun _ hx ↦ Or.inr hx) (k + 1) w = 0 := congrArg Prod.snd hw
          rw [h2, map_zero, map_zero])

end

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
