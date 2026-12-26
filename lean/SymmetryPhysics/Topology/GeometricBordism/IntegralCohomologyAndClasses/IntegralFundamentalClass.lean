/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralManifoldOrientation

/-!
# Hatcher's Fundamental Class Theorem over `ℤ` and Canonical Orientation Systems

Builds unconditionally on `IntegralManifoldOrientation` to prove:
1. **Hatcher's Lemma 3.27 over `ℤ` (`IntHasLocalFundClass`):** Mayer–Vietoris gluing
   `intHasLocalFundClass_union`, convex-connected Step A (`intHasLocalFundClass_convex_in_chart`),
   and Steps B–D culminating in `intHasLocalFundClass_of_isCompact`.
2. **Canonical `IntOrientationSystem M d` (`intManifoldOrientationSystem O`):** compatible family
   of relative integral fundamental classes on every open `U ⊆ M` and compact `K ⊆ U`.
3. **Hatcher's Theorem 3.26 over `ℤ` (`intManifoldFundamentalClass d M O`):** unique global
   fundamental class `[M]_ℤ ∈ H_d(M; ℤ)`, top-degree homology vanishing
   (`intManifold_homology_subsingleton_of_gt`), orientation-reversal sign flip
   (`intManifoldFundamentalClass_reverse`), and disjoint-sum splitting
   (`intManifoldFundamentalClass_sum`).
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
open scoped BigOperators

private lemma intTopRelHomologyMap_incl_comp {X : Type} [TopologicalSpace X] {A B C : Set X}
    (hAB : A ⊆ B) (hBC : B ⊆ C) (k : ℕ) (z : IntTopRelHomology X A k) :
    intTopRelHomologyMap (ContinuousMap.id X) hBC k (intTopRelHomologyMap (ContinuousMap.id X) hAB k z) =
      intTopRelHomologyMap (ContinuousMap.id X) (hAB.trans hBC) k z :=
  intTopRelHomologyMap_comp_apply (fun _ => rfl) k z

/-! ### 1. Hatcher's Lemma 3.27 over `ℤ` -/

/-- Hatcher's Lemma 3.27 property over `ℤ` for a subset `K ⊆ M` and orientation `O`. -/
def IntHasLocalFundClass {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (O : IntManifoldOrientation d M) (K : Set M) : Prop :=
  (∀ k, d < k → Subsingleton (IntTopRelHomology M Kᶜ k)) ∧
    ∃! α : IntTopRelHomology M Kᶜ d, ∀ x (hx : x ∈ K), intLocalRestrictMap x hx d α = O.localGen x

section HatcherInt

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {O : IntManifoldOrientation d M}

lemma intHasLocalFundClass_empty : IntHasLocalFundClass O ∅ := by
  have hUniv : ∀ k, Subsingleton (IntTopRelHomology M (∅ᶜ : Set M) k) := fun k => ⟨fun a b =>
    Quotient.inductionOn₂' a b fun z₁ z₂ => by
      change intRelHomologyMk _ _ k z₁ = intRelHomologyMk _ _ k z₂; rw [← sub_eq_zero, ← map_sub]
      refine (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ⟨?_, Subtype.ext ?_⟩)
      · exact Finsupp.mapDomain (fun σ => ⟨σ, fun _ _ => Set.notMem_empty _⟩) (z₁.1 - z₂.1)
      · change Finsupp.mapDomain Subtype.val (Finsupp.mapDomain (fun σ => ⟨σ, _⟩) (z₁.1 - z₂.1)) = z₁.1 - z₂.1
        rw [← Finsupp.mapDomain_comp]; exact Finsupp.mapDomain_id⟩
  exact ⟨fun k _ => hUniv k, 0, fun _ hx => hx.elim, fun _ _ => (hUniv d).elim _ _⟩

/-- **Integral Mayer–Vietoris Gluing Lemma:** If closed `K₁, K₂ ⊆ M` and `K₁ ∩ K₂` satisfy
`IntHasLocalFundClass O`, then so does `K₁ ∪ K₂`. -/
theorem intHasLocalFundClass_union {K₁ K₂ : Set M} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (h1 : IntHasLocalFundClass O K₁) (h2 : IntHasLocalFundClass O K₂)
    (h12 : IntHasLocalFundClass O (K₁ ∩ K₂)) : IntHasLocalFundClass O (K₁ ∪ K₂) := by
  have hU : IsOpen (K₁ᶜ : Set M) := hK₁.isOpen_compl; have hV : IsOpen (K₂ᶜ : Set M) := hK₂.isOpen_compl
  have hInter : (K₁ ∪ K₂)ᶜ = K₁ᶜ ∩ K₂ᶜ := Set.compl_union K₁ K₂; have hUnion : (K₁ ∩ K₂)ᶜ = K₁ᶜ ∪ K₂ᶜ := Set.compl_inter K₁ K₂
  have hvan : ∀ k, d < k → Subsingleton (IntTopRelHomology M (K₁ᶜ ∩ K₂ᶜ) k) := fun k hk => ⟨fun a b => by
    have := h1.1 k hk; have := h2.1 k hk
    have h12' : Subsingleton (IntTopRelHomology M (K₁ᶜ ∪ K₂ᶜ) (k + 1)) :=
      (intTopRelHomologyEquivOfEq hUnion.symm (k + 1)).toEquiv.subsingleton_congr.mpr (h12.1 (k + 1) (Nat.lt_succ_of_lt hk))
    have hsub : ∀ z : IntTopRelHomology M (K₁ᶜ ∩ K₂ᶜ) k, z = 0 := fun z => by
      have hz : z ∈ LinearMap.ker (intRelMVIncl K₁ᶜ K₂ᶜ k) := LinearMap.mem_ker.mpr (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
      rw [intRelMV_exact_at_inter hU hV k] at hz; rcases hz with ⟨y, rfl⟩; rw [h12'.elim y 0, map_zero]
    rw [hsub a, hsub b]⟩
  refine ⟨fun k hk => (intTopRelHomologyEquivOfEq hInter k).toEquiv.subsingleton_congr.mpr (hvan k hk), ?_⟩
  obtain ⟨α₁, hα₁, hα₁u⟩ := h1.2; obtain ⟨α₂, hα₂, hα₂u⟩ := h2.2; obtain ⟨α₁₂, hα₁₂, hα₁₂u⟩ := h12.2
  let eUnion := intTopRelHomologyEquivOfEq hUnion.symm d; let eInter := intTopRelHomologyEquivOfEq hInter.symm d
  have hcomp_eq : ∀ {A S : Set M} (hS : S = (K₁ ∩ K₂)ᶜ) (hAS : A ⊆ S) {x : M} (hx : x ∈ K₁ ∩ K₂) (hAx : A ⊆ ({x}ᶜ : Set M)) (z : IntTopRelHomology M A d),
      intLocalRestrictMap x hx d (intTopRelHomologyEquivOfEq hS d (intTopRelHomologyMap (ContinuousMap.id M) hAS d z)) =
        intTopRelHomologyMap (ContinuousMap.id M) hAx d z := by rintro A _ rfl hAS x hx _ z; exact intTopRelHomologyMap_incl_comp hAS _ d z
  have hcomp₁ : intTopRelHomologyMap (ContinuousMap.id M) Set.subset_union_left d α₁ = eUnion.symm α₁₂ :=
    eUnion.injective (by rw [LinearEquiv.apply_symm_apply]; exact hα₁₂u _ fun x hx => (hcomp_eq hUnion.symm Set.subset_union_left hx (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx.1)) α₁).trans (hα₁ x hx.1))
  have hcomp₂ : intTopRelHomologyMap (ContinuousMap.id M) Set.subset_union_right d α₂ = eUnion.symm α₁₂ :=
    eUnion.injective (by rw [LinearEquiv.apply_symm_apply]; exact hα₁₂u _ fun x hx => (hcomp_eq hUnion.symm Set.subset_union_right hx (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx.2)) α₂).trans (hα₂ x hx.2))
  have hsum0 : (α₁, α₂) ∈ LinearMap.ker (intRelMVSum K₁ᶜ K₂ᶜ d) := by
    rw [LinearMap.mem_ker]; change intTopRelHomologyMap _ _ d α₁ - intTopRelHomologyMap _ _ d α₂ = 0; rw [hcomp₁, hcomp₂, sub_self]
  rw [intRelMV_exact_at_prod hU hV d] at hsum0; obtain ⟨α', hα'⟩ := hsum0
  have hres_eq : ∀ {S B : Set M} (hS : S = (K₁ ∪ K₂)ᶜ) (hSB : S ⊆ B) {x : M} (hxU : x ∈ K₁ ∪ K₂) (hBx : B ⊆ ({x}ᶜ : Set M)) (w : IntTopRelHomology M S d),
      intLocalRestrictMap x hxU d (intTopRelHomologyEquivOfEq hS d w) =
        intTopRelHomologyMap (ContinuousMap.id M) hBx d (intTopRelHomologyMap (ContinuousMap.id M) hSB d w) := by rintro _ B rfl hSB x hxU hBx w; exact (intTopRelHomologyMap_incl_comp hSB hBx d w).symm
  have hresL : ∀ w x (hx : x ∈ K₁), intLocalRestrictMap x (Or.inl hx) d (eInter w) = intLocalRestrictMap x hx d (intRelMVIncl K₁ᶜ K₂ᶜ d w).1 :=
    fun w x hx => hres_eq hInter.symm Set.inter_subset_left (Or.inl hx) (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)) w
  have hresR : ∀ w x (hx : x ∈ K₂), intLocalRestrictMap x (Or.inr hx) d (eInter w) = intLocalRestrictMap x hx d (intRelMVIncl K₁ᶜ K₂ᶜ d w).2 :=
    fun w x hx => hres_eq hInter.symm Set.inter_subset_right (Or.inr hx) (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)) w
  refine ⟨eInter α', fun x hx => hx.elim (fun hx₁ => by rw [hresL, hα']; exact hα₁ x hx₁)
      (fun hx₂ => by rw [hresR, hα']; exact hα₂ x hx₂), fun β hβ => ?_⟩
  apply eInter.symm.injective; rw [LinearEquiv.symm_apply_apply]
  have hpair : intRelMVIncl K₁ᶜ K₂ᶜ d (eInter.symm β) = (α₁, α₂) := Prod.ext
    (hα₁u _ fun x hx₁ => by rw [← hresL (eInter.symm β) x hx₁, eInter.apply_symm_apply]; exact hβ x (Or.inl hx₁))
    (hα₂u _ fun x hx₂ => by rw [← hresR (eInter.symm β) x hx₂, eInter.apply_symm_apply]; exact hβ x (Or.inr hx₂))
  have hdiff : eInter.symm β - α' ∈ LinearMap.ker (intRelMVIncl K₁ᶜ K₂ᶜ d) := by rw [LinearMap.mem_ker, map_sub, hpair, hα', sub_self]
  rw [intRelMV_exact_at_inter hU hV d] at hdiff; obtain ⟨y, hy⟩ := hdiff
  have h12' : Subsingleton (IntTopRelHomology M (K₁ᶜ ∪ K₂ᶜ) (d + 1)) :=
    (intTopRelHomologyEquivOfEq hUnion.symm (d + 1)).toEquiv.subsingleton_congr.mpr (h12.1 (d + 1) (Nat.lt_succ_self d))
  rw [h12'.elim y 0, map_zero] at hy; exact sub_eq_zero.mp hy.symm

/-- Step A: Every compact convex subset `K` of a chart satisfies `IntHasLocalFundClass O K`. -/
theorem intHasLocalFundClass_convex_in_chart
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {K : Set M}
    (hKc : IsCompact K) (hKU : K ⊆ e.source) (hKconv : Convex ℝ (e '' K)) :
    IntHasLocalFundClass O K := by
  by_cases hne : K.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨fun k hk => (LinearEquiv.ofBijective (intLocalRestrictMap x₀ hx₀ k)
        (intRelHomology_chart_convex_iso_point e hKc hKU hKconv hx₀ k)).toEquiv.subsingleton_congr.mpr
        (intLocalHomology_subsingleton_of_ne x₀ (ne_of_gt hk)), ?_⟩
    let iso₀ := LinearEquiv.ofBijective (intLocalRestrictMap x₀ hx₀ d) (intRelHomology_chart_convex_iso_point e hKc hKU hKconv hx₀ d)
    let α : IntTopRelHomology M Kᶜ d := iso₀.symm (O.localGen x₀)
    have hα_x₀ : intLocalRestrictMap x₀ hx₀ d α = O.localGen x₀ := iso₀.apply_symm_apply _
    have hα_all : ∀ x (hx : x ∈ K), intLocalRestrictMap x hx d α = O.localGen x := by
      have hconst : ∀ y (hy : y ∈ K), ∃ W : Set M, IsOpen W ∧ y ∈ W ∧
          ∀ z (hz : z ∈ K), z ∈ W → (intLocalRestrictMap y hy d α = O.localGen y ↔ intLocalRestrictMap z hz d α = O.localGen z) := by
        intro y hy
        obtain ⟨W, hW, hyW, β, hβ⟩ := O.local_compat y
        have hopen : IsOpen (e '' (W ∩ e.source)) := (e.isOpen_image_iff_of_subset_source Set.inter_subset_right).mpr (hW.inter e.open_source)
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (e y) ⟨y, ⟨hyW, hKU hy⟩, rfl⟩
        let B : Set M := e.source ∩ e ⁻¹' Metric.ball (e y) ε
        have hBW : B ⊆ W := fun z ⟨hzS, hzB⟩ => by
          obtain ⟨w, ⟨hwW, hwS⟩, hwEq⟩ := hball hzB; rwa [← e.injOn hwS hzS hwEq]
        refine ⟨B, e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball, ⟨hKU hy, Metric.mem_ball_self hε⟩, fun z hz hzB => ?_⟩
        let segE := segment ℝ (e y) (e z); let L : Set M := e.symm '' segE
        have hseg_sub : segE ⊆ e '' K ∩ Metric.ball (e y) ε := Set.subset_inter
          (hKconv.segment_subset ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩) ((convex_ball (e y) ε).segment_subset (Metric.mem_ball_self hε) hzB.2)
        have hseg_t : segE ⊆ e.target := fun w hw => by rcases (hseg_sub hw).1 with ⟨u, hu, rfl⟩; exact e.map_source (hKU hu)
        have hseg_c : IsCompact segE := by
          rw [show segE = (fun t : ℝ => (1 - t) • e y + t • e z) '' Set.Icc 0 1 from segment_eq_image ℝ (e y) (e z)]
          exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const))
        have hLc : IsCompact L := hseg_c.image_of_continuousOn (e.continuousOn_symm.mono hseg_t)
        have hLK : L ⊆ K := by rintro _ ⟨w, hw, rfl⟩; rcases (hseg_sub hw).1 with ⟨u, hu, rfl⟩; rwa [e.left_inv (hKU hu)]
        have hLW : L ⊆ W := fun u ⟨w, hw, hwEq⟩ =>
          hwEq ▸ hBW ⟨e.map_target (hseg_t hw), show e (e.symm w) ∈ Metric.ball (e y) ε by rw [e.right_inv (hseg_t hw)]; exact (hseg_sub hw).2⟩
        have hLconv : Convex ℝ (e '' L) := by
          have himg : e '' L = segE := Set.Subset.antisymm (by rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩; rwa [e.right_inv (hseg_t hv)])
            (fun w hw => ⟨e.symm w, ⟨w, hw, rfl⟩, e.right_inv (hseg_t hw)⟩)
          rw [himg]; exact convex_segment (e y) (e z)
        have hyL : y ∈ L := ⟨e y, left_mem_segment ℝ _ _, e.left_inv (hKU hy)⟩
        have hzL : z ∈ L := ⟨e z, right_mem_segment ℝ _ _, e.left_inv (hKU hz)⟩
        let resKL := intTopRelHomologyMap (ContinuousMap.id M) (Set.compl_subset_compl.mpr hLK) d
        let resWL := intTopRelHomologyMap (ContinuousMap.id M) (Set.compl_subset_compl.mpr hLW) d
        have hcomp : ∀ x (hxL : x ∈ L), intLocalRestrictMap x hxL d (resKL α) = intLocalRestrictMap x (hLK hxL) d α ∧
            intLocalRestrictMap x hxL d (resWL β) = O.localGen x := fun x hxL =>
          ⟨intTopRelHomologyMap_incl_comp _ _ d α, (intTopRelHomologyMap_incl_comp _ _ d β).trans (hβ x (hLW hxL))⟩
        exact ⟨fun hyEq => by
          have heq : resKL α = resWL β := (intRelHomology_chart_convex_iso_point e hLc (hLK.trans hKU) hLconv hyL d).1 (by rw [(hcomp y hyL).1, (hcomp y hyL).2, hyEq])
          rw [← (hcomp z hzL).1, heq, (hcomp z hzL).2],
          fun hzEq => by
          have heq : resKL α = resWL β := (intRelHomology_chart_convex_iso_point e hLc (hLK.trans hKU) hLconv hzL d).1 (by rw [(hcomp z hzL).1, (hcomp z hzL).2, hzEq])
          rw [← (hcomp y hyL).1, heq, (hcomp y hyL).2]⟩
      have hopenOf : ∀ (P : (p : K) → Prop), (∀ p q : K, (intLocalRestrictMap p.1 p.2 d α = O.localGen p.1 ↔ intLocalRestrictMap q.1 q.2 d α = O.localGen q.1) → (P p ↔ P q)) →
          ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ (e '' Set.ofPred (fun x : M => ∃ hx : x ∈ K, P ⟨x, hx⟩)) = (e '' K) ∩ U := by
        intro P hP
        choose W hW hyW hWiff using fun p : K => hconst p.1 p.2
        refine ⟨⋃ (p : K) (_ : P p), e '' (W p ∩ e.source),
          isOpen_iUnion fun p => isOpen_iUnion fun _ => (e.isOpen_image_iff_of_subset_source Set.inter_subset_right).mpr ((hW p).inter e.open_source), ?_⟩
        ext v; constructor
        · rintro ⟨x, ⟨hxK, hxP⟩, rfl⟩
          exact ⟨⟨x, hxK, rfl⟩, Set.mem_iUnion.mpr ⟨⟨x, hxK⟩, Set.mem_iUnion.mpr ⟨hxP, x, ⟨hyW ⟨x, hxK⟩, hKU hxK⟩, rfl⟩⟩⟩
        · rintro ⟨⟨x, hxK, rfl⟩, hv⟩
          rcases Set.mem_iUnion.mp hv with ⟨p, hp⟩; rcases Set.mem_iUnion.mp hp with ⟨hpP, u, ⟨huW, huS⟩, huEq⟩
          exact ⟨x, ⟨hxK, (hP p ⟨x, hxK⟩ (hWiff p x hxK ((e.injOn (hKU hxK) huS huEq.symm) ▸ huW))).mp hpP⟩, rfl⟩
      let S₁ : Set (EuclideanSpace ℝ (Fin d)) := e '' Set.ofPred (fun x : M => ∃ hx : x ∈ K, intLocalRestrictMap x hx d α = O.localGen x)
      let S₂ : Set (EuclideanSpace ℝ (Fin d)) := e '' Set.ofPred (fun x : M => ∃ hx : x ∈ K, intLocalRestrictMap x hx d α ≠ O.localGen x)
      obtain ⟨U₁, hU₁o, hS₁⟩ := hopenOf (fun p => intLocalRestrictMap p.1 p.2 d α = O.localGen p.1) (fun _ _ h => h)
      obtain ⟨U₂, hU₂o, hS₂⟩ := hopenOf (fun p => intLocalRestrictMap p.1 p.2 d α ≠ O.localGen p.1) (fun _ _ h => not_congr h)
      have hS₁' : S₁ = (e '' K) ∩ U₁ := hS₁; have hS₂' : S₂ = (e '' K) ∩ U₂ := hS₂
      have hcov : e '' K ⊆ U₁ ∪ U₂ := by
        rintro _ ⟨x, hxK, rfl⟩
        by_cases h : intLocalRestrictMap x hxK d α = O.localGen x
        · exact Or.inl ((by rw [← hS₁']; exact ⟨x, ⟨hxK, h⟩, rfl⟩ : e x ∈ (e '' K) ∩ U₁).2)
        · exact Or.inr ((by rw [← hS₂']; exact ⟨x, ⟨hxK, h⟩, rfl⟩ : e x ∈ (e '' K) ∩ U₂).2)
      have hne1 : (e '' K ∩ U₁).Nonempty := ⟨e x₀, by rw [← hS₁']; exact ⟨x₀, ⟨hx₀, hα_x₀⟩, rfl⟩⟩
      intro x hx; by_contra hne_x
      obtain ⟨v, hvK, hv1, hv2⟩ := hKconv.isPreconnected U₁ U₂ hU₁o hU₂o hcov hne1 ⟨e x, by rw [← hS₂']; exact ⟨x, ⟨hx, hne_x⟩, rfl⟩⟩
      rcases (by rw [hS₁']; exact ⟨hvK, hv1⟩ : v ∈ S₁) with ⟨x₁, ⟨hx₁K, hEq1⟩, rfl⟩
      rcases (by rw [hS₂']; exact ⟨hvK, hv2⟩ : e x₁ ∈ S₂) with ⟨x₂, ⟨hx₂K, hNe2⟩, hEqv⟩
      exact hNe2 ((e.injOn (hKU hx₂K) (hKU hx₁K) hEqv) ▸ hEq1)
    exact ⟨α, hα_all, fun β hβ => iso₀.injective (by change intLocalRestrictMap x₀ hx₀ d β = intLocalRestrictMap x₀ hx₀ d α; rw [hβ x₀ hx₀, hα_x₀])⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact intHasLocalFundClass_empty

/-- Step B: Every finite union of compact convex chart subsets satisfies `IntHasLocalFundClass O`. -/
theorem intHasLocalFundClass_finset_convex_in_chart
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (C : ι → Set M) (hCc : ∀ i ∈ s, IsCompact (C i))
    (hCU : ∀ i ∈ s, C i ⊆ e.source) (hCconv : ∀ i ∈ s, Convex ℝ (e '' C i)) :
    IntHasLocalFundClass O (⋃ i ∈ s, C i) := by
  induction s using Finset.induction_on generalizing C with
  | empty => simpa using intHasLocalFundClass_empty (O := O)
  | @insert a s ha ih =>
    have hEq : (⋃ i ∈ insert a s, C i) = C a ∪ (⋃ i ∈ s, C i) := by ext x; simp
    rw [hEq]
    have hL1 := intHasLocalFundClass_convex_in_chart (O := O) e (hCc a (Finset.mem_insert_self a s)) (hCU a (Finset.mem_insert_self a s)) (hCconv a (Finset.mem_insert_self a s))
    have h2 := ih C (fun i hi => hCc i (Finset.mem_insert_of_mem hi)) (fun i hi => hCU i (Finset.mem_insert_of_mem hi)) (fun i hi => hCconv i (Finset.mem_insert_of_mem hi))
    have h12 : IntHasLocalFundClass O (C a ∩ (⋃ i ∈ s, C i)) := by
      rw [Set.inter_iUnion₂]
      refine ih (fun i => C a ∩ C i) (fun i hi => (hCc a (Finset.mem_insert_self a s)).inter (hCc i (Finset.mem_insert_of_mem hi)))
        (fun i hi => Set.inter_subset_left.trans (hCU a (Finset.mem_insert_self a s))) (fun i hi => ?_)
      have himg : e '' (C a ∩ C i) = (e '' C a) ∩ (e '' C i) := Set.Subset.antisymm (Set.image_inter_subset _ _ _)
        (fun _ ⟨⟨x₁, hx₁, hEq1⟩, ⟨x₂, hx₂, hEq2⟩⟩ => ⟨x₁, ⟨hx₁, (e.injOn (hCU a (Finset.mem_insert_self a s) hx₁) (hCU i (Finset.mem_insert_of_mem hi) hx₂) (hEq1.trans hEq2.symm)) ▸ hx₂⟩, hEq1⟩)
      rw [himg]; exact (hCconv a (Finset.mem_insert_self a s)).inter (hCconv i (Finset.mem_insert_of_mem hi))
    exact intHasLocalFundClass_union (hCc a (Finset.mem_insert_self a s)).isClosed (s.isCompact_biUnion fun i hi => hCc i (Finset.mem_insert_of_mem hi)).isClosed hL1 h2 h12

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] in
private lemma int_chart_ball_cover {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))}
    {K W : Set M} (hKc : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) (hWU : W ⊆ e.source) :
    ∃ (s : Finset M) (r : M → ℝ),
      (∀ x ∈ s, x ∈ K ∧ 0 < r x ∧ Metric.closedBall (e x) (r x) ⊆ e.target ∧
        e.symm '' Metric.closedBall (e x) (r x) ⊆ W) ∧
      K ⊆ ⋃ x ∈ s, e.symm '' Metric.closedBall (e x) (r x) := by
  have hKU : K ⊆ e.source := hKW.trans hWU; have hWopen : IsOpen (e '' W) := (e.isOpen_image_iff_of_subset_source hWU).mpr hW
  have hr : ∀ x : M, ∃ r > 0, x ∈ K → Metric.closedBall (e x) r ⊆ e.target ∧ e.symm '' Metric.closedBall (e x) r ⊆ W := fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hWopen.inter e.open_target) (e x) ⟨⟨x, hKW hx, rfl⟩, e.map_source (hKU hx)⟩
      have hsub : Metric.closedBall (e x) (ε / 2) ⊆ (e '' W) ∩ e.target := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
      exact ⟨ε / 2, half_pos hε, fun _ => ⟨hsub.trans Set.inter_subset_right, by rintro _ ⟨y, hy, rfl⟩; obtain ⟨z, hzW, rfl⟩ := (hsub hy).1; rwa [e.left_inv (hWU hzW)]⟩⟩
    · exact ⟨1, zero_lt_one, fun h => absurd h hx⟩
  choose r hr_pos hr_spec using hr
  obtain ⟨s, hsK, hsFin, hsCov⟩ := hKc.elim_finite_subcover_image
    (fun x _ => e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball)
    (fun x hx => Set.mem_biUnion hx ⟨hKU hx, Metric.mem_ball_self (hr_pos x)⟩)
  refine ⟨hsFin.toFinset, r, fun x hx => ⟨hsK (hsFin.mem_toFinset.mp hx), hr_pos x, (hr_spec x (hsK (hsFin.mem_toFinset.mp hx))).1, (hr_spec x (hsK (hsFin.mem_toFinset.mp hx))).2⟩, fun y hy => ?_⟩
  obtain ⟨x, hxs, hyU, hyB⟩ := Set.mem_iUnion₂.mp (hsCov hy)
  exact Set.mem_biUnion (hsFin.mem_toFinset.mpr hxs) ⟨e y, Metric.ball_subset_closedBall hyB, e.left_inv hyU⟩

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] in
private lemma int_chart_ball_props (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)))
    {x : M} {r : ℝ} (hrt : Metric.closedBall (e x) r ⊆ e.target) :
    IsCompact (e.symm '' Metric.closedBall (e x) r) ∧ e.symm '' Metric.closedBall (e x) r ⊆ e.source ∧
      Convex ℝ (e '' (e.symm '' Metric.closedBall (e x) r)) := by
  refine ⟨(isCompact_closedBall (e x) r).image_of_continuousOn (e.continuousOn_symm.mono hrt),
    (e.mapsTo_symm.mono_left hrt).image_subset, ?_⟩
  have himg : e '' (e.symm '' Metric.closedBall (e x) r) = Metric.closedBall (e x) r := Set.Subset.antisymm
    (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [e.right_inv (hrt hz)])
    (fun y hy => ⟨e.symm y, ⟨y, hy, rfl⟩, e.right_inv (hrt hy)⟩)
  rw [himg]; exact convex_closedBall (e x) r

omit [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] in
private lemma exists_intBall_cover_lift (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {K : Set M}
    (hKc : IsCompact K) (hKU : K ⊆ e.source) (m : ℕ) (z : IntTopRelHomology M Kᶜ (m + 1)) :
    ∃ (s : Finset M) (r : M → ℝ) (hKN : K ⊆ ⋃ x ∈ s, e.symm '' Metric.closedBall (e x) (r x))
      (zN : IntTopRelHomology M (⋃ x ∈ s, e.symm '' Metric.closedBall (e x) (r x))ᶜ (m + 1)),
      (∀ x ∈ s, x ∈ K ∧ 0 < r x ∧ Metric.closedBall (e x) (r x) ⊆ e.target) ∧
      intTopRelHomologyMap (ContinuousMap.id M) (Set.compl_subset_compl.mpr hKN) (m + 1) zN = z := by
  classical
  refine Quotient.inductionOn' z fun c => ?_
  rcases c.2 with ⟨a, ha⟩
  let L : Set M := ⋃ τ ∈ a.support, Set.range ((TopCat.of M).toSSetObjEquiv (op ⦋m⦌) τ.1)
  have hLc : IsCompact L := a.support.isCompact_biUnion fun τ _ =>
    isCompact_range (((TopCat.of M).toSSetObjEquiv (op ⦋m⦌) τ.1).continuous)
  have hLK : K ⊆ Lᶜ := fun x hx hL => by obtain ⟨τ, _, t, ht⟩ := Set.mem_iUnion₂.mp hL; exact τ.2 ⟨t, ht⟩ hx
  obtain ⟨s, r, hspec, hKN⟩ := int_chart_ball_cover hKc (e.open_source.inter hLc.isClosed.isOpen_compl)
    (Set.subset_inter hKU hLK) Set.inter_subset_left
  let N : Set M := ⋃ x ∈ s, e.symm '' Metric.closedBall (e x) (r x)
  have hLN : L ⊆ Nᶜ := Set.subset_compl_comm.mp (Set.iUnion₂_subset fun x hx => (hspec x hx).2.2.2.trans Set.inter_subset_right)
  have hbdN : intBoundary (topSSet M) m c.1 ∈ intSubcomplexChains (topSSet M) (subspaceSubcomplex M Nᶜ) m := by
    let aN : IntChain (subspaceSubcomplex M Nᶜ : SSet.{0}) m :=
      Finsupp.sum a fun τ r => if h : τ ∈ a.support then
        Finsupp.single ⟨τ.1, fun _ ⟨t, ht⟩ => hLN (Set.mem_biUnion h ⟨t, ht⟩)⟩ r else 0
    refine ⟨aN, ?_⟩
    have ha_sum : intChainMap (subspaceSubcomplex M Kᶜ).ι m a =
        Finsupp.sum a fun τ r => intChainMap (subspaceSubcomplex M Kᶜ).ι m (Finsupp.single τ r) := by
      conv_lhs => rw [← Finsupp.sum_single a]
      exact map_finsuppSum (intChainMap (subspaceSubcomplex M Kᶜ).ι m) a _
    rw [← ha, ha_sum, map_finsuppSum]
    refine Finsupp.sum_congr fun τ hτ => ?_
    rw [dif_pos hτ]
    exact (intChainMap_single (subspaceSubcomplex M Nᶜ).ι m ⟨τ.1, fun _ ⟨t, ht⟩ => hLN (Set.mem_biUnion hτ ⟨t, ht⟩)⟩ (a τ)).trans
      (intChainMap_single (subspaceSubcomplex M Kᶜ).ι m τ (a τ)).symm
  refine ⟨s, r, hKN, intRelHomologyMk _ _ (m + 1) ⟨c.1, hbdN⟩, fun x hx => ⟨(hspec x hx).1, (hspec x hx).2.1, (hspec x hx).2.2.1⟩, ?_⟩
  change intRelHomologyMk _ _ (m + 1) _ = intRelHomologyMk _ _ (m + 1) c
  congr 1; apply Subtype.ext
  change intChainMap (topSSetMap (ContinuousMap.id M)) (m + 1) c.1 = c.1
  rw [show topSSetMap (ContinuousMap.id M) = 𝟙 (topSSet M) from TopCat.toSSet.map_id _, intChainMap_id]

/-- Step C: Every compact subset `K` of a chart `e.source` satisfies `IntHasLocalFundClass O K`. -/
theorem intHasLocalFundClass_compact_in_chart
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {K : Set M}
    (hKc : IsCompact K) (hKU : K ⊆ e.source) : IntHasLocalFundClass O K := by
  classical
  have hvan_gt : ∀ k, d < k → Subsingleton (IntTopRelHomology M Kᶜ k) := fun k hk => ⟨fun a b => by
    cases k with
    | zero => exact absurd hk (Nat.not_lt_zero d)
    | succ m =>
      have h0 : ∀ z : IntTopRelHomology M Kᶜ (m + 1), z = 0 := fun z => by
        obtain ⟨s, r, hKN, zN, hspec, hlift⟩ := exists_intBall_cover_lift e hKc hKU m z
        have hN := intHasLocalFundClass_finset_convex_in_chart (O := O) e s (fun x => e.symm '' Metric.closedBall (e x) (r x))
          (fun x hx => (int_chart_ball_props e (hspec x hx).2.2).1) (fun x hx => (int_chart_ball_props e (hspec x hx).2.2).2.1) (fun x hx => (int_chart_ball_props e (hspec x hx).2.2).2.2)
        rw [← hlift, (hN.1 (m + 1) hk).elim zN 0, map_zero]
      rw [h0 a, h0 b]⟩
  have hvan_eq : ∀ z : IntTopRelHomology M Kᶜ d, (∀ x (hx : x ∈ K), intLocalRestrictMap x hx d z = 0) → z = 0 := fun z hloc => by
    cases d with
    | zero =>
      by_cases hne : K.Nonempty
      · obtain ⟨x, hx⟩ := hne
        exact (intRelHomology_chart_convex_iso_point e hKc hKU (Set.subsingleton_of_subsingleton.convex) hx 0).1 (by rw [hloc x hx, map_zero])
      · have hKemp : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne; subst hKemp
        exact ((intHasLocalFundClass_empty (O := O)).2.choose_spec.2 z (fun _ h => h.elim)).trans ((intHasLocalFundClass_empty (O := O)).2.choose_spec.2 0 (fun _ h => h.elim)).symm
    | succ m =>
      obtain ⟨s, r, hKN, zN, hspec, hlift⟩ := exists_intBall_cover_lift e hKc hKU m z
      let B : M → Set M := fun x => e.symm '' Metric.closedBall (e x) (r x); let N : Set M := ⋃ x ∈ s, B x
      have hN := intHasLocalFundClass_finset_convex_in_chart (O := O) e s B
        (fun x hx => (int_chart_ball_props e (hspec x hx).2.2).1) (fun x hx => (int_chart_ball_props e (hspec x hx).2.2).2.1) (fun x hx => (int_chart_ball_props e (hspec x hx).2.2).2.2)
      obtain ⟨αN, hαN, hαNu⟩ := hN.2
      have hlocN : ∀ y (hy : y ∈ N), intLocalRestrictMap y hy (m + 1) zN = 0 := fun y hy => by
        obtain ⟨x, hxs, hyB⟩ := Set.mem_iUnion₂.mp hy
        have hxB : x ∈ B x := ⟨e x, Metric.mem_closedBall_self (hspec x hxs).2.1.le, e.left_inv (hKU (hspec x hxs).1)⟩
        have hBxN : B x ⊆ N := Set.subset_biUnion_of_mem hxs
        have hBx0 : intTopRelHomologyMap (ContinuousMap.id M) (Set.compl_subset_compl.mpr hBxN) (m + 1) zN = 0 := by
          apply (intRelHomology_chart_convex_iso_point e (int_chart_ball_props e (hspec x hxs).2.2).1 (int_chart_ball_props e (hspec x hxs).2.2).2.1 (int_chart_ball_props e (hspec x hxs).2.2).2.2 hxB (m + 1)).1
          rw [map_zero]; dsimp only [intLocalRestrictMap]
          rw [intTopRelHomologyMap_incl_comp (Set.compl_subset_compl.mpr hBxN) _,
            ← intTopRelHomologyMap_incl_comp (Set.compl_subset_compl.mpr hKN) (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr (hspec x hxs).1)), hlift]
          exact hloc x (hspec x hxs).1
        dsimp only [intLocalRestrictMap]
        rw [← intTopRelHomologyMap_incl_comp (Set.compl_subset_compl.mpr hBxN) (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hyB)), hBx0, map_zero]
      have hzN0 : zN = 0 := add_left_cancel (a := αN) ((hαNu (αN + zN) fun y hy => by rw [map_add, hαN y hy, hlocN y hy, add_zero]).trans (add_zero αN).symm)
      rw [← hlift, hzN0, map_zero]
  obtain ⟨s, r, hspec, hKN⟩ := int_chart_ball_cover hKc e.open_source hKU subset_rfl
  obtain ⟨αN, hαN, _⟩ := (intHasLocalFundClass_finset_convex_in_chart (O := O) e s (fun x => e.symm '' Metric.closedBall (e x) (r x))
    (fun x hx => (int_chart_ball_props e (hspec x hx).2.2.1).1) (fun x hx => (int_chart_ball_props e (hspec x hx).2.2.1).2.1) (fun x hx => (int_chart_ball_props e (hspec x hx).2.2.1).2.2)).2
  let α := intTopRelHomologyMap (ContinuousMap.id M) (Set.compl_subset_compl.mpr hKN) d αN
  have hα : ∀ x (hx : x ∈ K), intLocalRestrictMap x hx d α = O.localGen x := fun x hx => (intTopRelHomologyMap_incl_comp _ _ d αN).trans (hαN x (hKN hx))
  exact ⟨hvan_gt, α, hα, fun β hβ => sub_eq_zero.mp (hvan_eq (β - α) fun x hx => by rw [map_sub, hβ x hx, hα x hx, sub_self])⟩

/-- Step D: Every compact subset `K` of an oriented Hausdorff `d`-manifold satisfies `IntHasLocalFundClass O K`. -/
theorem intHasLocalFundClass_of_isCompact {K : Set M} (hK : IsCompact K) : IntHasLocalFundClass O K := by
  classical
  have hr : ∀ x : M, ∃ r > 0, Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin d)) x x) r ⊆ (chartAt (EuclideanSpace ℝ (Fin d)) x).target := fun x => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (chartAt (EuclideanSpace ℝ (Fin d)) x).open_target
      (chartAt (EuclideanSpace ℝ (Fin d)) x x) ((chartAt (EuclideanSpace ℝ (Fin d)) x).map_source (mem_chart_source _ x))
    exact ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  choose r hr_pos hr_sub using hr
  obtain ⟨s, hsCov⟩ := hK.elim_finite_subcover
    (fun x => (chartAt (EuclideanSpace ℝ (Fin d)) x).source ∩ chartAt (EuclideanSpace ℝ (Fin d)) x ⁻¹' Metric.ball (chartAt (EuclideanSpace ℝ (Fin d)) x x) (r x))
    (fun x => (chartAt (EuclideanSpace ℝ (Fin d)) x).continuousOn.isOpen_inter_preimage (chartAt (EuclideanSpace ℝ (Fin d)) x).open_source Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_chart_source _ x, Metric.mem_ball_self (hr_pos x)⟩)
  let C : M → Set M := fun x => K ∩ (chartAt (EuclideanSpace ℝ (Fin d)) x).symm '' Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin d)) x x) (r x)
  have hcov : (⋃ x ∈ s, C x) = K := Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left) fun y hy => by
    obtain ⟨x, hxs, hyU, hyB⟩ := Set.mem_iUnion₂.mp (hsCov hy)
    exact Set.mem_biUnion hxs ⟨hy, chartAt (EuclideanSpace ℝ (Fin d)) x y, Metric.ball_subset_closedBall hyB, (chartAt (EuclideanSpace ℝ (Fin d)) x).left_inv hyU⟩
  rw [← hcov]
  have hfin : ∀ (t : Finset M), (∀ x ∈ t, IsCompact (C x) ∧ C x ⊆ (chartAt (EuclideanSpace ℝ (Fin d)) x).source) →
      IntHasLocalFundClass O (⋃ x ∈ t, C x) := fun t => by
    induction t using Finset.induction_on with
    | empty => intro _; simpa using intHasLocalFundClass_empty (O := O)
    | @insert a t ha ih =>
      intro ht; have hEq : (⋃ x ∈ insert a t, C x) = C a ∪ (⋃ x ∈ t, C x) := by ext x; simp
      rw [hEq]
      have hCa := ht a (Finset.mem_insert_self a t)
      have hCt : IsCompact (⋃ x ∈ t, C x) := t.isCompact_biUnion fun x hx => (ht x (Finset.mem_insert_of_mem hx)).1
      exact intHasLocalFundClass_union hCa.1.isClosed hCt.isClosed
        (intHasLocalFundClass_compact_in_chart (chartAt (EuclideanSpace ℝ (Fin d)) a) hCa.1 hCa.2)
        (ih fun x hx => ht x (Finset.mem_insert_of_mem hx))
        (intHasLocalFundClass_compact_in_chart (chartAt (EuclideanSpace ℝ (Fin d)) a) (hCa.1.inter hCt) (Set.inter_subset_left.trans hCa.2))
  exact hfin s fun x _ => ⟨hK.inter_right ((isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt (EuclideanSpace ℝ (Fin d)) x).continuousOn_symm.mono (hr_sub x))).isClosed,
    Set.inter_subset_right.trans (((chartAt (EuclideanSpace ℝ (Fin d)) x).mapsTo_symm.mono_left (hr_sub x)).image_subset)⟩

end HatcherInt

/-! ### 2. Integral Orientation System and Global Fundamental Class `[M]_ℤ` -/

section OrientationSystem

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]

private def intOpenLocalGen (O : IntManifoldOrientation d M) {U : Set M} (hU : IsOpen U) (x : ↥U) :
    IntTopRelHomology ↥U ({x}ᶜ : Set ↥U) d :=
  @IntManifoldOrientation.localGen d ↥U _ _ (intOpenChartedSpace hU) (O.restrictOpen hU) x

private lemma intOpenLocalGen_excision (O : IntManifoldOrientation d M) {U : Set M} (hU : IsOpen U) (x : ↥U)
    (hExc : Uᶜ ⊆ interior ({x.1}ᶜ : Set M)) (hsub : Subtype.val ⁻¹' ({x.1}ᶜ : Set M) = ({x}ᶜ : Set ↥U)) :
    intTopRelHomology_excision_open hU hExc d (intTopRelHomologyEquivOfEq hsub.symm d (intOpenLocalGen O hU x)) = O.localGen x.1 :=
  ((intTopRelHomologyEquivOfEq hsub.symm d).trans (intTopRelHomology_excision_open hU hExc d)).apply_symm_apply (O.localGen x.1)

/-- Relative fundamental class `μ_{U, K} ∈ H_d(U, U \ K; ℤ)` on open `U ⊆ M` and compact `K ⊆ U`. -/
def intManifoldLocalFund (O : IntManifoldOrientation d M) (U : Set M) (hU : IsOpen U) (K : CompactIn U) :
    IntTopRelHomology ↥U (uCompl U K) d := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) ↥U := intOpenChartedSpace hU
  exact Classical.choose (intHasLocalFundClass_of_isCompact (O := O.restrictOpen hU) (intCompactIn_preimage_isCompact K)).2

lemma intManifoldLocalFund_spec (O : IntManifoldOrientation d M) {U : Set M} (hU : IsOpen U) (K : CompactIn U)
    (x : ↥U) (hx : x.1 ∈ K.1) :
    intLocalRestrictMap (K := Subtype.val ⁻¹' K.1) x hx d (intManifoldLocalFund O U hU K) = intOpenLocalGen O hU x := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) ↥U := intOpenChartedSpace hU
  exact (Classical.choose_spec (intHasLocalFundClass_of_isCompact (O := O.restrictOpen hU) (intCompactIn_preimage_isCompact K)).2).1 x hx

lemma intManifoldLocalFund_unique (O : IntManifoldOrientation d M) {U : Set M} (hU : IsOpen U) (K : CompactIn U)
    {α : IntTopRelHomology ↥U (uCompl U K) d}
    (hα : ∀ (x : ↥U) (hx : x.1 ∈ K.1), intLocalRestrictMap (K := Subtype.val ⁻¹' K.1) x hx d α = intOpenLocalGen O hU x) :
    α = intManifoldLocalFund O U hU K := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) ↥U := intOpenChartedSpace hU
  exact (Classical.choose_spec (intHasLocalFundClass_of_isCompact (O := O.restrictOpen hU) (intCompactIn_preimage_isCompact K)).2).2 α hα

/-- Canonical `IntOrientationSystem M d` induced by an integral manifold orientation `O`. -/
def intManifoldOrientationSystem (O : IntManifoldOrientation d M) : IntOrientationSystem M d where
  fundClass U hU K := intManifoldLocalFund O U hU K
  compat_compact U hU K₁ K₂ h := intManifoldLocalFund_unique O hU K₁ fun x hx =>
    (intTopRelHomologyMap_incl_comp _ _ d _).trans (intManifoldLocalFund_spec O hU K₂ x (h hx))
  compat_open U V hU hV hUV K := by
    let KV : CompactIn V := ⟨K.1, K.2.1, K.2.2.trans hUV⟩
    refine intManifoldLocalFund_unique O hV KV fun y hy => ?_
    let x : ↥U := ⟨y.1, K.2.2 hy⟩
    have hExcV : Vᶜ ⊆ interior ({y.1}ᶜ : Set M) := by rw [isOpen_compl_singleton.interior_eq]; intro z hz hEq; exact hz (Set.mem_singleton_iff.mp hEq ▸ y.2)
    have hExcU : Uᶜ ⊆ interior ({y.1}ᶜ : Set M) := by rw [isOpen_compl_singleton.interior_eq]; intro z hz hEq; exact hz (Set.mem_singleton_iff.mp hEq ▸ x.2)
    have hsubV : Subtype.val ⁻¹' ({y.1}ᶜ : Set M) = ({y}ᶜ : Set ↥V) := by ext z; simp [Subtype.ext_iff]
    have hsubU : Subtype.val ⁻¹' ({y.1}ᶜ : Set M) = ({x}ᶜ : Set ↥U) := by ext z; simp [x, Subtype.ext_iff]
    let eV := (intTopRelHomologyEquivOfEq hsubV.symm d).trans (intTopRelHomology_excision_open hV hExcV d)
    let eU := (intTopRelHomologyEquivOfEq hsubU.symm d).trans (intTopRelHomology_excision_open hU hExcU d)
    apply eV.injective
    have haux : ∀ (SV : Set ↥V) (SU : Set ↥U) (hSV : SV = ({y}ᶜ : Set ↥V)) (hSU : SU = ({x}ᶜ : Set ↥U))
        (hMV : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, M)) SV ({y.1}ᶜ : Set M))
        (hMU : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M)) SU ({y.1}ᶜ : Set M))
        (w : IntTopRelHomology ↥U (uCompl U K) d),
        intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ hMV d (intTopRelHomologyEquivOfEq hSV.symm d
          (intLocalRestrictMap (K := Subtype.val ⁻¹' KV.1) y hy d (intTopRelHomologyMap (openIncl hUV) (uCompl_openIncl_mapsTo hUV K) d w))) =
        intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ hMU d (intTopRelHomologyEquivOfEq hSU.symm d
          (intLocalRestrictMap (K := Subtype.val ⁻¹' K.1) x hy d w)) := by
      rintro _ _ rfl rfl hMV hMU w
      have hhh : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M)) (uCompl U K) ({y.1}ᶜ : Set M) :=
        fun u hu hEq => hu (show u.1 ∈ K.1 from (Set.mem_singleton_iff.mp hEq : u.1 = y.1).symm ▸ hy)
      have hUy : Set.MapsTo (openIncl hUV) (uCompl U K) ({y}ᶜ : Set ↥V) :=
        fun u hu hEq => hu (show u.1 ∈ K.1 from (congrArg Subtype.val (Set.mem_singleton_iff.mp hEq) : u.1 = y.1).symm ▸ hy)
      have hL1 : intLocalRestrictMap (K := Subtype.val ⁻¹' KV.1) y hy d (intTopRelHomologyMap (openIncl hUV) (uCompl_openIncl_mapsTo hUV K) d w) =
          intTopRelHomologyMap (openIncl hUV) hUy d w := intTopRelHomologyMap_comp_apply (fun _ => rfl) d w
      have hL2 : intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ hMV d (intTopRelHomologyMap (openIncl hUV) hUy d w) =
          intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ hhh d w := intTopRelHomologyMap_comp_apply (fun _ => rfl) d w
      have hR : intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ hMU d (intLocalRestrictMap (K := Subtype.val ⁻¹' K.1) x hy d w) =
          intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ hhh d w := intTopRelHomologyMap_comp_apply (fun _ => rfl) d w
      simp only [intTopRelHomologyEquivOfEq, LinearEquiv.refl_apply]; rw [hL1, hL2, hR]
    change _ = eV (intOpenLocalGen O hV y)
    rw [show eV _ = eU _ from haux (Subtype.val ⁻¹' ({y.1}ᶜ : Set M)) (Subtype.val ⁻¹' ({y.1}ᶜ : Set M)) hsubV hsubU (fun _ h => h) (fun _ h => h) _,
      intManifoldLocalFund_spec O hU K x hy]
    exact (intOpenLocalGen_excision O hU x hExcU hsubU).trans (intOpenLocalGen_excision O hV y hExcV hsubV).symm
  fundClass_singleton_generates U hU x hx := by
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) ↥U := intOpenChartedSpace hU
    let Kx : CompactIn U := ⟨{x}, isCompact_singleton, Set.singleton_subset_iff.mpr hx⟩
    have hEq : uCompl U Kx = ({(⟨x, hx⟩ : ↥U)}ᶜ : Set ↥U) := by ext y; simp [uCompl, Kx, Subtype.ext_iff]
    let eEq := intTopRelHomologyEquivOfEq hEq d
    have hgen : eEq (intManifoldLocalFund O U hU Kx) = intOpenLocalGen O hU ⟨x, hx⟩ := by
      have haux : ∀ (S : Set ↥U) (hS : S = ({(⟨x, hx⟩ : ↥U)}ᶜ : Set ↥U)) (hsub : Set.MapsTo (ContinuousMap.id ↥U) S ({(⟨x, hx⟩ : ↥U)}ᶜ : Set ↥U))
          (w : IntTopRelHomology ↥U S d), intTopRelHomologyEquivOfEq hS d w = intTopRelHomologyMap (ContinuousMap.id ↥U) hsub d w := by
        rintro _ rfl _ w; exact (intTopRelHomologyMap_id_apply d w).symm
      exact (haux _ hEq _ _).trans (intManifoldLocalFund_spec O hU Kx ⟨x, hx⟩ (Set.mem_singleton x))
    have hfac : (LinearMap.toSpanSingleton ℤ _ (intManifoldLocalFund O U hU Kx) : ℤ → _) =
        eEq.symm ∘ (LinearMap.toSpanSingleton ℤ _ (intOpenLocalGen O hU ⟨x, hx⟩)) := funext fun c => by
      change c • intManifoldLocalFund O U hU Kx = eEq.symm (c • intOpenLocalGen O hU ⟨x, hx⟩)
      rw [← hgen, map_zsmul, eEq.symm_apply_apply]
    rw [hfac]; exact eEq.symm.bijective.comp ((O.restrictOpen hU).generates ⟨x, hx⟩)

end OrientationSystem

private def intGlobalToUnivRelEquiv (M : Type) [TopologicalSpace M] (k : ℕ) :
    IntTopHomology M k ≃ₗ[ℤ] IntTopRelHomology M (Set.univ : Set M)ᶜ k :=
  (intTopRelHomologyEmptyEquiv M k).symm.trans (intTopRelHomologyEquivOfEq Set.compl_univ.symm k)

private lemma intLocalRestrictMap_globalToUnivRelEquiv {M : Type} [TopologicalSpace M] (x : M) (k : ℕ)
    (μ : IntTopHomology M k) :
    intLocalRestrictMap x (Set.mem_univ x) k (intGlobalToUnivRelEquiv M k μ) = intLocalHomologyMap M x k μ := by
  have haux : ∀ (S : Set M) (hS : ∅ = S) (hsub : Set.MapsTo (ContinuousMap.id M) S ({x}ᶜ : Set M)) (w : IntTopHomology M k),
      intTopRelHomologyMap (ContinuousMap.id M) hsub k (intTopRelHomologyEquivOfEq hS k ((intTopRelHomologyEmptyEquiv M k).symm w)) =
        intLocalHomologyMap M x k w := by
    rintro _ rfl _ w
    refine Quotient.inductionOn' w fun z => congrArg (intRelHomologyMk _ _ k) (Subtype.ext ?_)
    change intChainMap (topSSetMap (ContinuousMap.id M)) k z.1 = z.1
    rw [show topSSetMap (ContinuousMap.id M) = 𝟙 (topSSet M) from TopCat.toSSet.map_id _, intChainMap_id]
  exact haux (Set.univ : Set M)ᶜ Set.compl_univ.symm _ μ

section CompactManifold

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]

/-- **Top-Degree Vanishing (Integral Homology):** `H_k(M; ℤ) = 0` for `k > d`. -/
theorem intManifold_homology_subsingleton_of_gt (O : IntManifoldOrientation d M) {k : ℕ} (hk : d < k) :
    Subsingleton (IntTopHomology M k) :=
  (intGlobalToUnivRelEquiv M k).toEquiv.subsingleton_congr.mpr
    ((intHasLocalFundClass_of_isCompact (O := O) isCompact_univ).1 k hk)

/-- **Hatcher's Theorem 3.26 over `ℤ`:** Unique global fundamental class `[M]_ℤ ∈ H_d(M; ℤ)`. -/
theorem intManifold_existsUnique_fundamentalClass (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (O : IntManifoldOrientation d M) :
    ∃! μ : IntTopHomology M d, ∀ x : M, intLocalHomologyMap M x d μ = O.localGen x := by
  obtain ⟨α, hα, hαu⟩ := (intHasLocalFundClass_of_isCompact (O := O) isCompact_univ).2
  let e := intGlobalToUnivRelEquiv M d
  refine ⟨e.symm α, fun x => by rw [← intLocalRestrictMap_globalToUnivRelEquiv, e.apply_symm_apply]; exact hα x (Set.mem_univ x),
    fun μ hμ => e.injective ((hαu (e μ) fun x _ => by rw [intLocalRestrictMap_globalToUnivRelEquiv]; exact hμ x).trans (e.apply_symm_apply α).symm)⟩

/-- The integral fundamental class `[M]_ℤ ∈ H_d(M; ℤ)` of a compact oriented `d`-manifold `(M, O)`. -/
def intManifoldFundamentalClass (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (O : IntManifoldOrientation d M) : IntTopHomology M d :=
  Classical.choose (intManifold_existsUnique_fundamentalClass M O)

lemma intLocalHomologyMap_fundamentalClass (O : IntManifoldOrientation d M) (x : M) :
    intLocalHomologyMap M x d (intManifoldFundamentalClass d M O) = O.localGen x :=
  (Classical.choose_spec (intManifold_existsUnique_fundamentalClass M O)).1 x

lemma intManifoldFundamentalClass_unique {O : IntManifoldOrientation d M} {μ : IntTopHomology M d}
    (hμ : ∀ x : M, intLocalHomologyMap M x d μ = O.localGen x) :
    μ = intManifoldFundamentalClass d M O :=
  (Classical.choose_spec (intManifold_existsUnique_fundamentalClass M O)).2 μ hμ

/-- Reversing the orientation negates the fundamental class: `[M, -O]_ℤ = -[M, O]_ℤ`. -/
theorem intManifoldFundamentalClass_reverse (O : IntManifoldOrientation d M) :
    intManifoldFundamentalClass d M O.reverse = -intManifoldFundamentalClass d M O :=
  (intManifoldFundamentalClass_unique (O := O.reverse) fun x => by
    rw [map_neg, intLocalHomologyMap_fundamentalClass]; rfl).symm

/-- `intGlobalFundClass (intManifoldOrientationSystem O)` equals `intManifoldFundamentalClass d M O`. -/
theorem intGlobalFundClass_manifoldOrientationSystem (O : IntManifoldOrientation d M) :
    intGlobalFundClass (intManifoldOrientationSystem O) = intManifoldFundamentalClass d M O := by
  refine intManifoldFundamentalClass_unique fun x => ?_
  have hExcU : (Set.univ : Set M)ᶜ ⊆ interior ({x}ᶜ : Set M) := by simp
  have hsubU : Subtype.val ⁻¹' ({x}ᶜ : Set M) = ({(⟨x, Set.mem_univ x⟩ : ↥(Set.univ : Set M))}ᶜ : Set _) := by ext z; simp [Subtype.ext_iff]
  let eU := (intTopRelHomologyEquivOfEq hsubU.symm d).trans (intTopRelHomology_excision_open isOpen_univ hExcU d)
  have h1 : eU (intLocalRestrictMap (K := Subtype.val ⁻¹' (univCompact M).1) ⟨x, Set.mem_univ x⟩ (Set.mem_univ x) d
      (intManifoldLocalFund O Set.univ isOpen_univ (univCompact M))) = O.localGen x := by
    rw [intManifoldLocalFund_spec O isOpen_univ (univCompact M) ⟨x, Set.mem_univ x⟩ (Set.mem_univ x)]
    exact intOpenLocalGen_excision O isOpen_univ ⟨x, Set.mem_univ x⟩ hExcU hsubU
  refine Eq.trans ?_ h1
  have huEmpty : uCompl (Set.univ : Set M) (univCompact M) = ∅ := by ext y; simp [uCompl, univCompact]
  have haux : ∀ (A : Set ↥(Set.univ : Set M)) (hA : A = ∅) (B : Set ↥(Set.univ : Set M))
      (hB : B = ({(⟨x, Set.mem_univ x⟩ : ↥(Set.univ : Set M))}ᶜ : Set _))
      (hAB : Set.MapsTo (ContinuousMap.id _) A ({(⟨x, Set.mem_univ x⟩ : ↥(Set.univ : Set M))}ᶜ : Set _))
      (hBM : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Set.univ : Set M), M)) B ({x}ᶜ : Set M))
      (w : IntTopRelHomology ↥(Set.univ : Set M) A d),
      intLocalHomologyMap M x d (intTopHomologyEquivOfHomeomorph (Homeomorph.Set.univ M) d (intTopRelHomologyEmptyEquiv _ d (hA ▸ w))) =
        intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ hBM d (intTopRelHomologyEquivOfEq hB.symm d
          (intTopRelHomologyMap (ContinuousMap.id _) hAB d w)) := by
    rintro _ rfl _ rfl _ _ w
    refine Quotient.inductionOn' w fun z => congrArg (intRelHomologyMk _ _ d) (Subtype.ext ?_)
    change intChainMap (topSSetMap ⟨Homeomorph.Set.univ M, _⟩) d z.1 = intChainMap _ d (intChainMap (topSSetMap (ContinuousMap.id _)) d z.1)
    rw [← intChainMap_comp, show topSSetMap (ContinuousMap.id ↥(Set.univ : Set M)) ≫ topSSetMap ⟨Subtype.val, continuous_subtype_val⟩ =
        topSSetMap ⟨Homeomorph.Set.univ M, (Homeomorph.Set.univ M).continuous⟩ from by ext m σ; apply ((TopCat.of M).toSSetObjEquiv m).injective; ext t; rfl]
  exact haux _ huEmpty (Subtype.val ⁻¹' ({x}ᶜ : Set M)) hsubU _ (fun _ h => h) (intManifoldLocalFund O Set.univ isOpen_univ (univCompact M))

end CompactManifold

/-- The fundamental class of a disjoint sum `M₁ ⊕ M₂` splits as `([M₁]_ℤ, [M₂]_ℤ)`. -/
theorem intManifoldFundamentalClass_sum {d : ℕ} {M₁ M₂ : Type}
    [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₁]
    [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₂]
    (O₁ : IntManifoldOrientation d M₁) (O₂ : IntManifoldOrientation d M₂) :
    intTopHomologySumEquiv M₁ M₂ d (intManifoldFundamentalClass d (M₁ ⊕ M₂) (O₁.sum O₂)) =
      (intManifoldFundamentalClass d M₁ O₁, intManifoldFundamentalClass d M₂ O₂) := by
  let inlC : C(M₁, M₁ ⊕ M₂) := ⟨Sum.inl, continuous_inl⟩; let inrC : C(M₂, M₁ ⊕ M₂) := ⟨Sum.inr, continuous_inr⟩
  apply (intTopHomologySumEquiv M₁ M₂ d).symm.injective; rw [LinearEquiv.symm_apply_apply]
  refine (intManifoldFundamentalClass_unique (O := O₁.sum O₂) fun p => ?_).symm
  have hsum : (intTopHomologySumEquiv M₁ M₂ d).symm (intManifoldFundamentalClass d M₁ O₁, intManifoldFundamentalClass d M₂ O₂) =
      intTopHomologyMap inlC d (intManifoldFundamentalClass d M₁ O₁) + intTopHomologyMap inrC d (intManifoldFundamentalClass d M₂ O₂) := rfl
  rw [hsum, map_add]
  have hnat : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (A : Set X) (B : Set Y)
      (hf : Set.MapsTo f A B) (w : IntTopHomology X d),
      intHomQuot (topSSet Y) (subspaceSubcomplex Y B) d (intTopHomologyMap f d w) =
        intTopRelHomologyMap f hf d (intHomQuot (topSSet X) (subspaceSubcomplex X A) d w) := by
    intro X Y _ _ f A B hf w; exact Quotient.inductionOn' w fun _ => rfl
  have hzero : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (B : Set Y)
      (hB : ∀ x, f x ∈ B) (w : IntTopHomology X d),
      intHomQuot (topSSet Y) (subspaceSubcomplex Y B) d (intTopHomologyMap f d w) = 0 := by
    intro X Y _ _ f B hB w
    exact Quotient.inductionOn' w fun c => (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right
      ⟨Finsupp.mapDomain (fun σ => ⟨(topSSetMap f).app (op ⦋d⦌) σ, by rintro _ ⟨t, rfl⟩; exact hB _⟩) c.1,
       Subtype.ext (by
         change Finsupp.mapDomain Subtype.val (Finsupp.mapDomain _ c.1) = Finsupp.mapDomain _ c.1
         rw [← Finsupp.mapDomain_comp]; rfl)⟩)
  cases p with
  | inl x₁ =>
    rw [intLocalHomologyMap, hnat inlC ({x₁}ᶜ : Set M₁) ({Sum.inl x₁}ᶜ : Set (M₁ ⊕ M₂))
        (fun _ h hEq => h (Set.mem_singleton_iff.mpr (Sum.inl.inj (Set.mem_singleton_iff.mp hEq)))),
      hzero inrC ({Sum.inl x₁}ᶜ : Set (M₁ ⊕ M₂)) (fun _ hEq => Sum.inr_ne_inl (Set.mem_singleton_iff.mp hEq)), add_zero]
    exact congrArg _ (intLocalHomologyMap_fundamentalClass O₁ x₁)
  | inr x₂ =>
    rw [intLocalHomologyMap, hzero inlC ({Sum.inr x₂}ᶜ : Set (M₁ ⊕ M₂)) (fun _ hEq => Sum.inl_ne_inr (Set.mem_singleton_iff.mp hEq)), zero_add,
      hnat inrC ({x₂}ᶜ : Set M₂) ({Sum.inr x₂}ᶜ : Set (M₁ ⊕ M₂))
        (fun _ h hEq => h (Set.mem_singleton_iff.mpr (Sum.inr.inj (Set.mem_singleton_iff.mp hEq))))]
    exact congrArg _ (intLocalHomologyMap_fundamentalClass O₂ x₂)

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
