/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.ManifoldLocalHomology

/-!
# Hatcher's Lemma 3.27 for Mod-2 Local Fundamental Classes

Building unconditionally on `ManifoldLocalHomology` and `Mod2RelativeMayerVietoris`, this module
proves Hatcher's Lemma 3.27 for any Hausdorff topological `d`-manifold `M`
(`ChartedSpace (EuclideanSpace ℝ (Fin d)) M`):

1. **Local fundamental class predicate (`HasLocalFundClass d M K`):** `H_k(M, M \ K; 𝔽₂) = 0` for
   all `k > d`, and `H_d(M, M \ K; 𝔽₂)` contains a unique class restricting to the nonzero
   generator of `H_d(M, M \ {x}; 𝔽₂) ≃ 𝔽₂` at every `x ∈ K`.
2. **Mayer–Vietoris gluing lemma (`hasLocalFundClass_union`):** If closed subsets `K₁, K₂ ⊆ M`
   and `K₁ ∩ K₂` satisfy `HasLocalFundClass`, then so does `K₁ ∪ K₂`.
3. **Steps A–C (`hasLocalFundClass_convex_in_chart`, `hasLocalFundClass_finset_convex_in_chart`,
   `hasLocalFundClass_compact_in_chart`):** Every compact subset `K` contained in a single chart
   domain `e.source` satisfies `HasLocalFundClass`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

noncomputable section

open CategoryTheory Limits
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology

section HatcherLemma

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]

/-- Hatcher's Lemma 3.27 property for a subset `K ⊆ M`: relative homology `H_k(M, M \ K; 𝔽₂)`
vanishes for `k > d`, and `H_d(M, M \ K; 𝔽₂)` contains a unique class restricting to the nonzero
generator of `H_d(M, M \ {x}; 𝔽₂) ≃ 𝔽₂` at every `x ∈ K`. -/
def HasLocalFundClass (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (K : Set M) : Prop :=
  (∀ k, d < k → Subsingleton (Mod2RelHomology M Kᶜ k)) ∧
    ∃! α : Mod2RelHomology M Kᶜ d, ∀ x (hx : x ∈ K), localRestrictMap x hx d α ≠ 0

/-- Linear equivalence on `Mod2RelHomology` induced by an equality of subspaces `A = B`. -/
private def relHomologyEquivOfEq {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A = B) (k : ℕ) :
    Mod2RelHomology X A k ≃ₗ[ZMod 2] Mod2RelHomology X B k :=
  LinearEquiv.ofLinearMap
    (relHomologyMap (relInclPairMap (le_of_eq hAB)) k)
    (relHomologyMap (relInclPairMap (le_of_eq hAB.symm)) k)
    (by rw [← relHomologyMap_comp]; exact relHomologyMap_id X B k)
    (by rw [← relHomologyMap_comp]; exact relHomologyMap_id X A k)

omit [T2Space M] in
private lemma localRestrictMap_comp {K L : Set M} (hKL : K ⊆ L) {x : M} (hx : x ∈ K) (k : ℕ)
    (z : Mod2RelHomology M Lᶜ k) :
    localRestrictMap x hx k (relHomologyMap (relInclPairMap (Set.compl_subset_compl.mpr hKL)) k z) =
      localRestrictMap x (hKL hx) k z := by
  dsimp only [localRestrictMap]; rw [← LinearMap.comp_apply, ← relHomologyMap_comp]; rfl

lemma hasLocalFundClass_empty : HasLocalFundClass d M ∅ := by
  have hUniv : ∀ k, Subsingleton (Mod2RelHomology M (∅ᶜ : Set M) k) := fun k ↦ ⟨fun a b ↦ by
    obtain ⟨z₁, rfl⟩ := relHomologyMk_surjective M ∅ᶜ k a
    obtain ⟨z₂, rfl⟩ := relHomologyMk_surjective M ∅ᶜ k b
    congr 1; apply Subtype.ext
    have h0 : ∀ q : Mod2RelChain M ∅ᶜ k, q = 0 := fun q ↦ by
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      let e : C(M, ↥(∅ᶜ : Set M)) :=
        ⟨fun x ↦ ⟨x, show x ∉ (∅ : Set M) from Set.notMem_empty x⟩, continuous_id.subtype_mk _⟩
      refine ⟨chainMap e k c, ?_⟩
      rw [← LinearMap.comp_apply, ← chainMap_comp]
      change chainMap (ContinuousMap.id M) k c = c; rw [chainMap_id, LinearMap.id_apply]
    rw [h0 z₁.1, h0 z₂.1]⟩
  exact ⟨fun k _ ↦ hUniv k, 0, fun _ hx ↦ hx.elim, fun _ _ ↦ (hUniv d).elim _ _⟩

/-- **Mayer–Vietoris Gluing Lemma:** If closed sets `K₁, K₂ ⊆ M` and `K₁ ∩ K₂` satisfy
`HasLocalFundClass`, then `K₁ ∪ K₂` also satisfies `HasLocalFundClass`. -/
theorem hasLocalFundClass_union {K₁ K₂ : Set M} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (h1 : HasLocalFundClass d M K₁) (h2 : HasLocalFundClass d M K₂)
    (h12 : HasLocalFundClass d M (K₁ ∩ K₂)) :
    HasLocalFundClass d M (K₁ ∪ K₂) := by
  have hU : IsOpen (K₁ᶜ : Set M) := hK₁.isOpen_compl
  have hV : IsOpen (K₂ᶜ : Set M) := hK₂.isOpen_compl
  have hInter : (K₁ ∪ K₂)ᶜ = K₁ᶜ ∩ K₂ᶜ := Set.compl_union K₁ K₂
  have hUnion : (K₁ ∩ K₂)ᶜ = K₁ᶜ ∪ K₂ᶜ := Set.compl_inter K₁ K₂
  have hvan : ∀ k, d < k → Subsingleton (Mod2RelHomology M (K₁ᶜ ∩ K₂ᶜ) k) := fun k hk ↦ ⟨fun a b ↦ by
    have := h1.1 k hk; have := h2.1 k hk
    have h12' : Subsingleton (Mod2RelHomology M (K₁ᶜ ∪ K₂ᶜ) (k + 1)) :=
      (relHomologyEquivOfEq hUnion.symm (k + 1)).toEquiv.subsingleton_congr.mpr
        (h12.1 (k + 1) (Nat.lt_succ_of_lt hk))
    have hsub : ∀ z : Mod2RelHomology M (K₁ᶜ ∩ K₂ᶜ) k, z = 0 := fun z ↦ by
      have hz : z ∈ LinearMap.ker (relMVIncl K₁ᶜ K₂ᶜ k) := by
        rw [LinearMap.mem_ker]; exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      rw [← relMV_exact_at_inter hU hV k] at hz
      obtain ⟨y, rfl⟩ := hz
      rw [h12'.elim y 0, map_zero]
    rw [hsub a, hsub b]⟩
  refine ⟨fun k hk ↦ (relHomologyEquivOfEq hInter k).toEquiv.subsingleton_congr.mpr (hvan k hk), ?_⟩
  obtain ⟨α₁, hα₁, hα₁u⟩ := h1.2
  obtain ⟨α₂, hα₂, hα₂u⟩ := h2.2
  obtain ⟨α₁₂, hα₁₂, hα₁₂u⟩ := h12.2
  let eUnion := relHomologyEquivOfEq hUnion.symm d
  let eInter := relHomologyEquivOfEq hInter.symm d
  have hcomp₁ : relHomologyMap (relInclPairMap Set.subset_union_left) d α₁ = eUnion.symm α₁₂ := by
    apply eUnion.injective; rw [LinearEquiv.apply_symm_apply]
    refine hα₁₂u _ fun x hx ↦ ?_
    have hfac : localRestrictMap x hx d (eUnion (relHomologyMap (relInclPairMap Set.subset_union_left) d α₁)) =
        localRestrictMap x hx.1 d α₁ := by
      change relHomologyMap _ d (relHomologyMap _ d (relHomologyMap _ d α₁)) = relHomologyMap _ d α₁
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relHomologyMap_comp, ← relHomologyMap_comp]; rfl
    rw [hfac]; exact hα₁ x hx.1
  have hcomp₂ : relHomologyMap (relInclPairMap Set.subset_union_right) d α₂ = eUnion.symm α₁₂ := by
    apply eUnion.injective; rw [LinearEquiv.apply_symm_apply]
    refine hα₁₂u _ fun x hx ↦ ?_
    have hfac : localRestrictMap x hx d (eUnion (relHomologyMap (relInclPairMap Set.subset_union_right) d α₂)) =
        localRestrictMap x hx.2 d α₂ := by
      change relHomologyMap _ d (relHomologyMap _ d (relHomologyMap _ d α₂)) = relHomologyMap _ d α₂
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relHomologyMap_comp, ← relHomologyMap_comp]; rfl
    rw [hfac]; exact hα₂ x hx.2
  have hsum0 : (α₁, α₂) ∈ LinearMap.ker (relMVSum K₁ᶜ K₂ᶜ d) := by
    rw [LinearMap.mem_ker]
    change relHomologyMap (relInclPairMap Set.subset_union_left) d α₁ +
      relHomologyMap (relInclPairMap Set.subset_union_right) d α₂ = 0
    rw [hcomp₁, hcomp₂, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  rw [← relMV_exact_at_prod hU hV d] at hsum0
  obtain ⟨α', hα'⟩ := hsum0
  refine ⟨eInter α', fun x hx ↦ ?_, fun β hβ ↦ ?_⟩
  · rcases hx with hx₁ | hx₂
    · have hfac : localRestrictMap x (Or.inl hx₁) d (eInter α') =
          localRestrictMap x hx₁ d (relMVIncl K₁ᶜ K₂ᶜ d α').1 := by
        change relHomologyMap _ d (relHomologyMap _ d α') = relHomologyMap _ d (relHomologyMap _ d α')
        rw [← LinearMap.comp_apply, ← relHomologyMap_comp, ← LinearMap.comp_apply, ← relHomologyMap_comp]; rfl
      rw [hfac, hα']; exact hα₁ x hx₁
    · have hfac : localRestrictMap x (Or.inr hx₂) d (eInter α') =
          localRestrictMap x hx₂ d (relMVIncl K₁ᶜ K₂ᶜ d α').2 := by
        change relHomologyMap _ d (relHomologyMap _ d α') = relHomologyMap _ d (relHomologyMap _ d α')
        rw [← LinearMap.comp_apply, ← relHomologyMap_comp, ← LinearMap.comp_apply, ← relHomologyMap_comp]; rfl
      rw [hfac, hα']; exact hα₂ x hx₂
  · apply eInter.symm.injective; rw [LinearEquiv.symm_apply_apply]
    have hβ₁ : (relMVIncl K₁ᶜ K₂ᶜ d (eInter.symm β)).1 = α₁ := hα₁u _ fun x hx₁ ↦ by
      have hfac : localRestrictMap x hx₁ d (relMVIncl K₁ᶜ K₂ᶜ d (eInter.symm β)).1 =
          localRestrictMap x (Or.inl hx₁) d β := by
        change relHomologyMap _ d (relHomologyMap _ d (relHomologyMap _ d β)) = relHomologyMap _ d β
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relHomologyMap_comp, ← relHomologyMap_comp]; rfl
      rw [hfac]; exact hβ x (Or.inl hx₁)
    have hβ₂ : (relMVIncl K₁ᶜ K₂ᶜ d (eInter.symm β)).2 = α₂ := hα₂u _ fun x hx₂ ↦ by
      have hfac : localRestrictMap x hx₂ d (relMVIncl K₁ᶜ K₂ᶜ d (eInter.symm β)).2 =
          localRestrictMap x (Or.inr hx₂) d β := by
        change relHomologyMap _ d (relHomologyMap _ d (relHomologyMap _ d β)) = relHomologyMap _ d β
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← relHomologyMap_comp, ← relHomologyMap_comp]; rfl
      rw [hfac]; exact hβ x (Or.inr hx₂)
    have hpair : relMVIncl K₁ᶜ K₂ᶜ d (eInter.symm β) = (α₁, α₂) := Prod.ext hβ₁ hβ₂
    have hdiff : eInter.symm β + α' ∈ LinearMap.ker (relMVIncl K₁ᶜ K₂ᶜ d) := by
      rw [LinearMap.mem_ker, map_add, hpair, hα',
        ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
    rw [← relMV_exact_at_inter hU hV d] at hdiff
    obtain ⟨y, hy⟩ := hdiff
    have h12' : Subsingleton (Mod2RelHomology M (K₁ᶜ ∪ K₂ᶜ) (d + 1)) :=
      (relHomologyEquivOfEq hUnion.symm (d + 1)).toEquiv.subsingleton_congr.mpr
        (h12.1 (d + 1) (Nat.lt_succ_self d))
    rw [h12'.elim y 0, map_zero] at hy
    calc eInter.symm β = (eInter.symm β + α') + α' := by
          rw [add_assoc, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul, add_zero]
      _ = α' := by rw [← hy, zero_add]

/-- Step A: Every compact convex subset `K` of a chart satisfies `HasLocalFundClass`. -/
theorem hasLocalFundClass_convex_in_chart
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {K : Set M}
    (hKc : IsCompact K) (hKU : K ⊆ e.source) (hKconv : Convex ℝ (e '' K)) :
    HasLocalFundClass d M K := by
  by_cases hne : K.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · let iso := LinearEquiv.ofBijective (localRestrictMap x₀ hx₀ k)
        (relHomology_chart_convex_iso_point e hKc hKU hKconv hx₀ k)
      exact iso.toEquiv.subsingleton_congr.mpr (localHomology_subsingleton_of_ne x₀ (ne_of_gt hk))
    · let iso₀ := (LinearEquiv.ofBijective (localRestrictMap x₀ hx₀ d)
        (relHomology_chart_convex_iso_point e hKc hKU hKconv hx₀ d)).trans
        (localHomologyEquivZMod2 x₀)
      refine ⟨iso₀.symm 1, fun x hx ↦ ?_, fun β hβ ↦ ?_⟩
      · intro h0
        have h1 : iso₀.symm 1 = 0 :=
          (relHomology_chart_convex_iso_point e hKc hKU hKconv hx d).1 (by rw [h0, map_zero])
        exact one_ne_zero (α := ZMod 2) (by simpa using congrArg iso₀ h1)
      · have h0 : localRestrictMap x₀ hx₀ d β ≠ 0 := hβ x₀ hx₀
        have h1 : localRestrictMap x₀ hx₀ d (iso₀.symm 1) ≠ 0 := fun h ↦
          one_ne_zero (α := ZMod 2) (by simpa [iso₀] using congrArg (localHomologyEquivZMod2 x₀) h)
        exact (relHomology_chart_convex_iso_point e hKc hKU hKconv hx₀ d).1
          (localHomology_eq_of_ne_zero h0 h1)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact hasLocalFundClass_empty

/-- Step B: Every finite union of compact convex chart subsets satisfies `HasLocalFundClass`. -/
theorem hasLocalFundClass_finset_convex_in_chart
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (C : ι → Set M)
    (hCc : ∀ i ∈ s, IsCompact (C i)) (hCU : ∀ i ∈ s, C i ⊆ e.source)
    (hCconv : ∀ i ∈ s, Convex ℝ (e '' C i)) :
    HasLocalFundClass d M (⋃ i ∈ s, C i) := by
  induction s using Finset.induction_on generalizing C with
  | empty => simpa using hasLocalFundClass_empty
  | @insert a s ha ih =>
    have hEq : (⋃ i ∈ insert a s, C i) = C a ∪ (⋃ i ∈ s, C i) := by ext x; simp
    rw [hEq]
    have h1 : HasLocalFundClass d M (C a) :=
      hasLocalFundClass_convex_in_chart e (hCc a (Finset.mem_insert_self a s))
        (hCU a (Finset.mem_insert_self a s)) (hCconv a (Finset.mem_insert_self a s))
    have h2 : HasLocalFundClass d M (⋃ i ∈ s, C i) :=
      ih C (fun i hi ↦ hCc i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hCU i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hCconv i (Finset.mem_insert_of_mem hi))
    have hInterEq : C a ∩ (⋃ i ∈ s, C i) = ⋃ i ∈ s, (C a ∩ C i) := Set.inter_iUnion₂ _ _
    have h12 : HasLocalFundClass d M (C a ∩ (⋃ i ∈ s, C i)) := by
      rw [hInterEq]
      refine ih (fun i ↦ C a ∩ C i)
        (fun i hi ↦ (hCc a (Finset.mem_insert_self a s)).inter (hCc i (Finset.mem_insert_of_mem hi)))
        (fun i hi ↦ Set.inter_subset_left.trans (hCU a (Finset.mem_insert_self a s)))
        (fun i hi ↦ ?_)
      have himg : e '' (C a ∩ C i) = (e '' C a) ∩ (e '' C i) := by
        ext y; constructor
        · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩; exact ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩
        · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hEq⟩⟩
          have := e.injOn (hCU a (Finset.mem_insert_self a s) hx₁)
            (hCU i (Finset.mem_insert_of_mem hi) hx₂) hEq.symm
          exact ⟨x₁, ⟨hx₁, this ▸ hx₂⟩, rfl⟩
      rw [himg]
      exact (hCconv a (Finset.mem_insert_self a s)).inter (hCconv i (Finset.mem_insert_of_mem hi))
    exact hasLocalFundClass_union (hCc a (Finset.mem_insert_self a s)).isClosed
      (s.isCompact_biUnion fun i hi ↦ hCc i (Finset.mem_insert_of_mem hi)).isClosed h1 h2 h12

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] in
private lemma chart_ball_cover {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))}
    {K W : Set M} (hKc : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) (hWU : W ⊆ e.source) :
    ∃ (s : Finset M) (r : M → ℝ),
      (∀ x ∈ s, x ∈ K ∧ 0 < r x ∧ Metric.closedBall (e x) (r x) ⊆ e.target ∧
        e.symm '' Metric.closedBall (e x) (r x) ⊆ W) ∧
      K ⊆ ⋃ x ∈ s, e.symm '' Metric.closedBall (e x) (r x) := by
  have hKU : K ⊆ e.source := hKW.trans hWU
  have hWopen : IsOpen (e '' W) := (e.isOpen_image_iff_of_subset_source hWU).mpr hW
  have hr : ∀ x : M, ∃ r > 0, x ∈ K →
      Metric.closedBall (e x) r ⊆ e.target ∧ e.symm '' Metric.closedBall (e x) r ⊆ W := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hWopen.inter e.open_target) (e x)
        ⟨⟨x, hKW hx, rfl⟩, e.map_source (hKU hx)⟩
      refine ⟨ε / 2, half_pos hε, fun _ ↦ ?_⟩
      have hsub : Metric.closedBall (e x) (ε / 2) ⊆ (e '' W) ∩ e.target :=
        (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
      refine ⟨hsub.trans Set.inter_subset_right, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hzW, rfl⟩ := (hsub hy).1
      rwa [e.left_inv (hWU hzW)]
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hx⟩
  choose r hr_pos hr_spec using hr
  have hUcov : K ⊆ ⋃ x ∈ K, e.source ∩ e ⁻¹' Metric.ball (e x) (r x) := fun x hx ↦
    Set.mem_biUnion hx ⟨hKU hx, Metric.mem_ball_self (hr_pos x)⟩
  obtain ⟨s, hsK, hsFin, hsCov⟩ := hKc.elim_finite_subcover_image
    (fun x _ ↦ e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball) hUcov
  refine ⟨hsFin.toFinset, r, fun x hx ↦ by
    have hxs : x ∈ s := hsFin.mem_toFinset.mp hx
    exact ⟨hsK hxs, hr_pos x, (hr_spec x (hsK hxs)).1, (hr_spec x (hsK hxs)).2⟩, ?_⟩
  intro y hy
  obtain ⟨x, hxs, hyU, hyB⟩ := Set.mem_iUnion₂.mp (hsCov hy)
  exact Set.mem_biUnion (hsFin.mem_toFinset.mpr hxs)
    ⟨e y, Metric.ball_subset_closedBall hyB, e.left_inv hyU⟩

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] in
private lemma chart_ball_props (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)))
    {x : M} {r : ℝ} (hrt : Metric.closedBall (e x) r ⊆ e.target) :
    IsCompact (e.symm '' Metric.closedBall (e x) r) ∧
      e.symm '' Metric.closedBall (e x) r ⊆ e.source ∧
      Convex ℝ (e '' (e.symm '' Metric.closedBall (e x) r)) := by
  refine ⟨(isCompact_closedBall (e x) r).image_of_continuousOn (e.continuousOn_symm.mono hrt),
    (e.mapsTo_symm.mono_left hrt).image_subset, ?_⟩
  have himg : e '' (e.symm '' Metric.closedBall (e x) r) = Metric.closedBall (e x) r := by
    ext y; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [e.right_inv (hrt hz)]
    · intro hy; exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.right_inv (hrt hy)⟩
  rw [himg]; exact convex_closedBall (e x) r

omit [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] in
private lemma exists_ball_cover_lift
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {K : Set M}
    (hKc : IsCompact K) (hKU : K ⊆ e.source) (m : ℕ) (z : Mod2RelHomology M Kᶜ (m + 1)) :
    ∃ (s : Finset M) (r : M → ℝ) (hKN : K ⊆ ⋃ x ∈ s, e.symm '' Metric.closedBall (e x) (r x))
      (zN : Mod2RelHomology M (⋃ x ∈ s, e.symm '' Metric.closedBall (e x) (r x))ᶜ (m + 1)),
      (∀ x ∈ s, x ∈ K ∧ 0 < r x ∧ Metric.closedBall (e x) (r x) ⊆ e.target) ∧
      relHomologyMap (relInclPairMap (Set.compl_subset_compl.mpr hKN)) (m + 1) zN = z := by
  classical
  obtain ⟨⟨q, hq⟩, rfl⟩ := relHomologyMk_surjective M Kᶜ (m + 1) z
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (subspaceChains M Kᶜ (m + 1)) q
  have hbd : boundary M m c ∈ subspaceChains M Kᶜ m := by
    have h0 : relBoundary M Kᶜ m (relChainMk M Kᶜ (m + 1) c) = 0 := hq
    rw [relBoundary_mk] at h0; exact (Submodule.Quotient.mk_eq_zero _).mp h0
  obtain ⟨a, ha⟩ := hbd
  let f := mod2ChainEquivFinsupp ↥(Kᶜ : Set M) m a
  let L : Set M := ⋃ τ ∈ f.support,
    Set.range (Subtype.val ∘ ((TopCat.of ↥(Kᶜ : Set M)).toSSetObjEquiv (.op (SimplexCategory.mk m)) τ))
  have hLc : IsCompact L := f.support.isCompact_biUnion fun τ _ ↦
    isCompact_range (continuous_subtype_val.comp
      (((TopCat.of ↥(Kᶜ : Set M)).toSSetObjEquiv (.op (SimplexCategory.mk m)) τ).continuous))
  have hLK : K ⊆ Lᶜ := by
    intro x hx hL; obtain ⟨τ, _, t, ht⟩ := Set.mem_iUnion₂.mp hL
    have ht' : ((TopCat.of ↥(Kᶜ : Set M)).toSSetObjEquiv (.op (SimplexCategory.mk m)) τ t).1 = x := ht
    exact ((TopCat.of ↥(Kᶜ : Set M)).toSSetObjEquiv (.op (SimplexCategory.mk m)) τ t).2 (ht' ▸ hx)
  obtain ⟨s, r, hspec, hKN⟩ := chart_ball_cover hKc (e.open_source.inter hLc.isClosed.isOpen_compl)
    (Set.subset_inter hKU hLK) Set.inter_subset_left
  let N : Set M := ⋃ x ∈ s, e.symm '' Metric.closedBall (e x) (r x)
  have hLN : L ⊆ Nᶜ := Set.subset_compl_comm.mp
    (Set.iUnion₂_subset fun x hx ↦ (hspec x hx).2.2.2.trans Set.inter_subset_right)
  have hbdN : boundary M m c ∈ subspaceChains M Nᶜ m := by
    have ha_eq : a = ∑ τ ∈ f.support.attach,
        f τ.1 • (mod2ChainEquivFinsupp ↥(Kᶜ : Set M) m).symm (Finsupp.single τ.1 1) := by
      apply (mod2ChainEquivFinsupp ↥(Kᶜ : Set M) m).injective
      rw [map_sum]; simp only [map_smul, LinearEquiv.apply_symm_apply]
      ext τ; simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      by_cases h : τ ∈ f.support
      · rw [Finset.sum_eq_single ⟨τ, h⟩
          (fun σ _ hσ ↦ by rw [Finsupp.single_eq_of_ne (fun h' : τ = σ.1 ↦ hσ (Subtype.ext h'.symm)), mul_zero])
          (fun h' ↦ absurd (Finset.mem_attach _ _) h'), Finsupp.single_eq_same, mul_one]
      · rw [Finset.sum_eq_zero fun σ _ ↦ by
            rw [Finsupp.single_eq_of_ne (fun h' : τ = σ.1 ↦ h (h' ▸ σ.2)), mul_zero]]
        exact Finsupp.notMem_support_iff.mp h
    rw [← ha, ha_eq, map_sum]
    refine Submodule.sum_mem _ fun τ _ ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    let σ := (TopCat.toSSet.map (TopCat.ofHom (subspaceInclusion Kᶜ))).app (.op (SimplexCategory.mk m)) τ.1
    have hσN : Set.range ((TopCat.of M).toSSetObjEquiv (.op (SimplexCategory.mk m)) σ) ⊆ Nᶜ := by
      rintro _ ⟨t, rfl⟩; exact hLN (Set.mem_biUnion τ.2 ⟨t, rfl⟩)
    let τN := liftSimplexToSubspace (X := TopCat.of M) (S := Nᶜ) σ hσN
    refine ⟨(mod2ChainEquivFinsupp ↥(Nᶜ : Set M) m).symm (Finsupp.single τN 1), ?_⟩
    apply (mod2ChainEquivFinsupp M m).injective
    rw [mod2ChainEquivFinsupp_chainMap, mod2ChainEquivFinsupp_chainMap,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    exact congrArg (fun u ↦ Finsupp.single u (1 : ZMod 2))
      (map_subspaceIncl_lift (X := TopCat.of M) σ hσN)
  refine ⟨s, r, hKN, relHomologyMk M Nᶜ (m + 1) ⟨relChainMk M Nᶜ (m + 1) c, by
      change relBoundary M Nᶜ m (relChainMk M Nᶜ (m + 1) c) = 0
      rw [relBoundary_mk]; exact (Submodule.Quotient.mk_eq_zero _).mpr hbdN⟩,
    fun x hx ↦ ⟨(hspec x hx).1, (hspec x hx).2.1, (hspec x hx).2.2.1⟩, ?_⟩
  change relHomologyMk M Kᶜ (m + 1) ⟨relChainMap (relInclPairMap _) (m + 1) (relChainMk M Nᶜ (m + 1) c), _⟩ = _
  congr 1; apply Subtype.ext
  change relChainMap (relInclPairMap _) (m + 1) (relChainMk M Nᶜ (m + 1) c) = relChainMk M Kᶜ (m + 1) c
  rw [relChainMap_mk]
  change relChainMk M Kᶜ (m + 1) (chainMap (ContinuousMap.id M) (m + 1) c) = _
  rw [chainMap_id, LinearMap.id_apply]

/-- Step C: Every compact subset `K` of a chart `e.source` satisfies `HasLocalFundClass`. -/
theorem hasLocalFundClass_compact_in_chart
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {K : Set M}
    (hKc : IsCompact K) (hKU : K ⊆ e.source) :
    HasLocalFundClass d M K := by
  classical
  have hvan_gt : ∀ k, d < k → Subsingleton (Mod2RelHomology M Kᶜ k) := fun k hk ↦ ⟨fun a b ↦ by
    cases k with
    | zero => exact absurd hk (Nat.not_lt_zero d)
    | succ m =>
      have h0 : ∀ z : Mod2RelHomology M Kᶜ (m + 1), z = 0 := fun z ↦ by
        obtain ⟨s, r, hKN, zN, hspec, hlift⟩ := exists_ball_cover_lift e hKc hKU m z
        have hN := hasLocalFundClass_finset_convex_in_chart e s
          (fun x ↦ e.symm '' Metric.closedBall (e x) (r x))
          (fun x hx ↦ (chart_ball_props e (hspec x hx).2.2).1)
          (fun x hx ↦ (chart_ball_props e (hspec x hx).2.2).2.1)
          (fun x hx ↦ (chart_ball_props e (hspec x hx).2.2).2.2)
        rw [← hlift, (hN.1 (m + 1) hk).elim zN 0, map_zero]
      rw [h0 a, h0 b]⟩
  have hvan_eq : ∀ z : Mod2RelHomology M Kᶜ d,
      (∀ x (hx : x ∈ K), localRestrictMap x hx d z = 0) → z = 0 := by
    intro z hloc
    cases d with
    | zero =>
      have hKconv : Convex ℝ (e '' K) := (Set.subsingleton_of_subsingleton (s := e '' K)).convex
      by_cases hne : K.Nonempty
      · obtain ⟨x, hx⟩ := hne
        exact (relHomology_chart_convex_iso_point e hKc hKU hKconv hx 0).1
          (by rw [hloc x hx, map_zero])
      · have hKemp : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        subst hKemp
        obtain ⟨α, _, hαu⟩ := (hasLocalFundClass_empty (d := 0) (M := M)).2
        exact (hαu z (fun _ h ↦ h.elim)).trans (hαu 0 (fun _ h ↦ h.elim)).symm
    | succ m =>
      obtain ⟨s, r, hKN, zN, hspec, hlift⟩ := exists_ball_cover_lift e hKc hKU m z
      let B : M → Set M := fun x ↦ e.symm '' Metric.closedBall (e x) (r x)
      let N : Set M := ⋃ x ∈ s, B x
      have hN := hasLocalFundClass_finset_convex_in_chart e s B
        (fun x hx ↦ (chart_ball_props e (hspec x hx).2.2).1)
        (fun x hx ↦ (chart_ball_props e (hspec x hx).2.2).2.1)
        (fun x hx ↦ (chart_ball_props e (hspec x hx).2.2).2.2)
      obtain ⟨αN, hαN, hαNu⟩ := hN.2
      have hlocN : ∀ y (hy : y ∈ N), localRestrictMap y hy (m + 1) zN = 0 := by
        intro y hy
        obtain ⟨x, hxs, hyB⟩ := Set.mem_iUnion₂.mp hy
        have hxB : x ∈ B x := ⟨e x, Metric.mem_closedBall_self (hspec x hxs).2.1.le,
          e.left_inv (hKU (hspec x hxs).1)⟩
        have hBsub : B x ⊆ N := Set.subset_biUnion_of_mem hxs
        have hBx0 : relHomologyMap (relInclPairMap (Set.compl_subset_compl.mpr hBsub)) (m + 1) zN = 0 := by
          apply (relHomology_chart_convex_iso_point e (chart_ball_props e (hspec x hxs).2.2).1
            (chart_ball_props e (hspec x hxs).2.2).2.1
            (chart_ball_props e (hspec x hxs).2.2).2.2 hxB (m + 1)).1
          rw [map_zero, localRestrictMap_comp hBsub hxB, ← localRestrictMap_comp hKN (hspec x hxs).1,
            hlift, hloc x (hspec x hxs).1]
        rw [← localRestrictMap_comp hBsub hyB, hBx0, map_zero]
      have hsum : αN + zN = αN := hαNu (αN + zN) fun y hy ↦ by
        rw [map_add, hlocN y hy, add_zero]; exact hαN y hy
      have hzN0 : zN = 0 := by
        calc zN = (αN + zN) + αN := by
              rw [add_comm αN zN, add_assoc, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul, add_zero]
          _ = αN + αN := by rw [hsum]
          _ = 0 := by rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
      rw [← hlift, hzN0, map_zero]
  obtain ⟨s, r, hspec, hKN⟩ := chart_ball_cover hKc e.open_source hKU subset_rfl
  let B : M → Set M := fun x ↦ e.symm '' Metric.closedBall (e x) (r x)
  have hN := hasLocalFundClass_finset_convex_in_chart e s B
    (fun x hx ↦ (chart_ball_props e (hspec x hx).2.2.1).1)
    (fun x hx ↦ (chart_ball_props e (hspec x hx).2.2.1).2.1)
    (fun x hx ↦ (chart_ball_props e (hspec x hx).2.2.1).2.2)
  obtain ⟨αN, hαN, _⟩ := hN.2
  let αK := relHomologyMap (relInclPairMap (Set.compl_subset_compl.mpr hKN)) d αN
  refine ⟨hvan_gt, αK, fun x hx ↦ by rw [localRestrictMap_comp hKN hx]; exact hαN x (hKN hx),
    fun β hβ ↦ ?_⟩
  have hdiff : β + αK = 0 := hvan_eq (β + αK) fun x hx ↦ by
    rw [map_add]
    have hαKx : localRestrictMap x hx d αK ≠ 0 := by
      rw [localRestrictMap_comp hKN hx]; exact hαN x (hKN hx)
    rw [localHomology_eq_of_ne_zero (hβ x hx) hαKx,
      ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  calc β = (β + αK) + αK := by
        rw [add_assoc, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul, add_zero]
    _ = αK := by rw [hdiff, zero_add]

end HatcherLemma

end

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
