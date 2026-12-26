/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2KunnethEuclidean
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.SmoothBordismProduct

/-!
# Mod-2 Künneth Isomorphism and Product Fundamental Class for Compact Manifolds

Combining `Mod2KunnethGlue` and `Mod2KunnethEuclidean`, this module proves:
1. `kunnethCompactMap_euclideanOpen_bijective`: bijectivity of `kunnethCompactMap` on every open
   subset `U ⊆ ℝ^d` via rational open boxes.
2. `kunnethCompactMap_manifold_bijective`: bijectivity of `kunnethCompactMap` on every open subset
   of any Hausdorff topological `d`-manifold `M`.
3. `kunnethEquiv`: the mod-2 Künneth linear equivalence
   `⨁_{i=0}^n H^i(M; 𝔽₂) ⊗_{𝔽₂} H^{n-i}(Y; 𝔽₂) ≃ₗ H^n(M × Y; 𝔽₂)` for every compact Hausdorff
   `d`-manifold `M` and compact Hausdorff space `Y`.
4. `prod_manifoldFundamentalClass_crossProd`: multiplicativity of the mod-2 fundamental class on
   products of compact manifolds `⟨a × b, [M₁ × M₂]⟩ = ⟨a, [M₁]⟩ · ⟨b, [M₂]⟩`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.Kunneth

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open scoped BigOperators TensorProduct

section ManifoldKunneth

private lemma exists_ratBox_in_open {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin d)} (hxU : x ∈ U) :
    ∃ (a b : Fin d → ℚ), (∀ i, (a i : ℝ) < (b i : ℝ)) ∧
      x ∈ openBox (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) ∧
      openBox (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  have hδ : 0 < ε / (2 * (d + 1 : ℝ)) := div_pos hε (by positivity)
  have hq : ∀ i : Fin d, ∃ (ai bi : ℚ), (ai : ℝ) < x.ofLp i ∧ x.ofLp i < (bi : ℝ) ∧
      x.ofLp i - (ai : ℝ) < ε / (2 * (d + 1 : ℝ)) ∧ (bi : ℝ) - x.ofLp i < ε / (2 * (d + 1 : ℝ)) := fun i => by
    obtain ⟨ai, ha1, ha2⟩ := exists_rat_btwn (show x.ofLp i - ε / (2 * (d + 1 : ℝ)) < x.ofLp i by linarith)
    obtain ⟨bi, hb1, hb2⟩ := exists_rat_btwn (show x.ofLp i < x.ofLp i + ε / (2 * (d + 1 : ℝ)) by linarith)
    exact ⟨ai, bi, ha2, hb1, by linarith, by linarith⟩
  choose a b ha1 hb1 ha2 hb2 using hq
  refine ⟨a, b, fun i => (ha1 i).trans (hb1 i), fun i => ⟨ha1 i, hb1 i⟩, fun z hz => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖z - x‖ ^ 2 < ε ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d, ‖(z - x).ofLp i‖ ^ 2 ≤ (ε / (2 * (d + 1 : ℝ))) ^ 2 := fun i => by
      have hlt : |(z - x).ofLp i| < ε / (2 * (d + 1 : ℝ)) := by
        rw [PiLp.sub_apply, abs_lt]; constructor <;> linarith [(hz i).1, (hz i).2, ha2 i, hb2 i]
      have hlt' : ‖(z - x).ofLp i‖ < ε / (2 * (d + 1 : ℝ)) := by rwa [Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [norm_nonneg ((z - x).ofLp i)]) hlt'.le
    have hsum : (∑ i : Fin d, ‖(z - x).ofLp i‖ ^ 2) ≤ (d : ℝ) * (ε / (2 * (d + 1 : ℝ))) ^ 2 :=
      (Finset.sum_le_sum fun i _ => hterm i).trans (by simp)
    have hlt2 : (d : ℝ) * (ε / (2 * (d + 1 : ℝ))) ^ 2 < ε ^ 2 := by
      have h1 : (d : ℝ) < (2 * ((d : ℝ) + 1)) ^ 2 := by nlinarith
      have h2 : 0 < (ε / (2 * ((d : ℝ) + 1))) ^ 2 := sq_pos_of_pos hδ
      have h3 : (2 * ((d : ℝ) + 1)) ^ 2 * (ε / (2 * ((d : ℝ) + 1))) ^ 2 = ε ^ 2 := by field_simp
      nlinarith
    exact lt_of_le_of_lt hsum hlt2
  nlinarith [norm_nonneg (z - x)]

theorem kunnethCompactMap_euclideanOpen_bijective {d : ℕ} {Y : Type}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (n : ℕ) :
    Function.Bijective (kunnethCompactMap U Y n) := by
  classical
  by_cases hne : U.Nonempty
  · let RatBox := {p : (Fin d → ℚ) × (Fin d → ℚ) // openBox (fun i => (p.1 i : ℝ)) (fun i => (p.2 i : ℝ)) ⊆ U}
    have hneR : Nonempty RatBox := by
      obtain ⟨x, hx⟩ := hne; obtain ⟨a, b, _, _, hsub⟩ := exists_ratBox_in_open hU hx; exact ⟨⟨(a, b), hsub⟩⟩
    let B : RatBox → Set (EuclideanSpace ℝ (Fin d)) := fun p => openBox (fun i => (p.1.1 i : ℝ)) (fun i => (p.1.2 i : ℝ))
    let Fam : Finset RatBox → Set (EuclideanSpace ℝ (Fin d)) := fun s => ⋃ p ∈ s, B p
    have hFam_open : ∀ s, IsOpen (Fam s) := fun s => isOpen_biUnion fun p _ => isOpen_openBox _ _
    have hFam_dir : Directed (· ⊆ ·) Fam := fun s₁ s₂ => ⟨s₁ ∪ s₂,
      Set.iUnion₂_subset fun p hp => Set.subset_biUnion_of_mem (Finset.mem_union_left s₂ hp),
      Set.iUnion₂_subset fun p hp => Set.subset_biUnion_of_mem (Finset.mem_union_right s₁ hp)⟩
    have hFam_eq : (⋃ s : Finset RatBox, Fam s) = U := by
      refine Set.Subset.antisymm (Set.iUnion_subset fun _ => Set.iUnion₂_subset fun p _ => p.2) fun x hx => ?_
      obtain ⟨a, b, _, hxB, hsub⟩ := exists_ratBox_in_open hU hx
      exact Set.mem_iUnion.mpr ⟨{⟨(a, b), hsub⟩}, Set.mem_biUnion (Finset.mem_singleton_self _) hxB⟩
    have hFam_bij : ∀ s, Function.Bijective (kunnethCompactMap (Fam s) Y n) := fun s =>
      kunnethCompactMap_biUnion_bijective s.card s rfl B (fun _ _ => isOpen_openBox _ _) (fun t _ htn k => by
        let aMax : Fin d → ℝ := fun i => t.sup' htn fun p => (p.1.1 i : ℝ)
        let bMin : Fin d → ℝ := fun i => t.inf' htn fun p => (p.1.2 i : ℝ)
        have hEqT : (⋂ p ∈ t, B p) = openBox aMax bMin := by
          ext x; simp only [Set.mem_iInter, B, openBox, Set.mem_ofPred_eq, aMax, bMin,
            Finset.sup'_lt_iff, Finset.lt_inf'_iff, forall_and]
          exact ⟨fun ⟨h1, h2⟩ => ⟨fun i p hp => h1 p hp i, fun i p hp => h2 p hp i⟩,
            fun ⟨h1, h2⟩ => ⟨fun p hp i => h1 i p hp, fun p hp i => h2 i p hp⟩⟩
        refine kunnethCompactMap_bijective_of_eq hEqT.symm k ?_
        by_cases hab : ∀ i, aMax i < bMin i
        · exact kunnethCompactMap_bijective_of_openHomeomorph
            ((openBoxHomeoFin hab).trans (Homeomorph.Set.univ (Fin d → ℝ)).symm) k
            (kunnethCompactMap_finReal_bijective d k)
        · push Not at hab; obtain ⟨i₀, hi₀⟩ := hab
          have hemp : openBox aMax bMin = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
            linarith [(hx i₀).1, (hx i₀).2]
          exact kunnethCompactMap_bijective_of_eq hemp.symm k (kunnethCompactMap_empty_bijective k)) n
    exact kunnethCompactMap_bijective_of_eq hFam_eq n
      (kunnethCompactMap_directedUnion_bijective hFam_open hFam_dir n hFam_bij)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact kunnethCompactMap_bijective_of_eq hne.symm n (kunnethCompactMap_empty_bijective n)

/-- **Compactly Supported Mod-2 Künneth Theorem on Any Hausdorff `d`-Manifold:**
`kunnethCompactMap U Y n` is bijective for every open `U ⊆ M`, every compact Hausdorff `Y`, and every `n : ℕ`. -/
theorem kunnethCompactMap_manifold_bijective {d : ℕ} (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {U : Set M} (hU : IsOpen U) (n : ℕ) :
    Function.Bijective (kunnethCompactMap U Y n) := by
  classical
  let _ : LocallyCompactSpace M := manifoldLocallyCompactSpace (d := d) M
  have hChart : ∀ (W : Set M) (hW : IsOpen W) (x : M)
      (hWe : W ⊆ (chartAt (EuclideanSpace ℝ (Fin d)) x).source) (m : ℕ),
      Function.Bijective (kunnethCompactMap W Y m) := by
    intro W hW x hWe m
    let e := chartAt (EuclideanSpace ℝ (Fin d)) x
    have heW : IsOpen (e '' W) := e.isOpen_image_of_subset_source hW hWe
    let φ : ↥W ≃ₜ ↥(e '' W) :=
      { toFun := fun w => ⟨e w.1, ⟨w.1, w.2, rfl⟩⟩
        invFun := fun y => ⟨e.symm y.1, by obtain ⟨w, hw, hwy⟩ := y.2; rw [← hwy, e.left_inv (hWe hw)]; exact hw⟩
        left_inv := fun w => Subtype.ext (e.left_inv (hWe w.2))
        right_inv := fun y => Subtype.ext (by dsimp only; obtain ⟨w, hw, hwy⟩ := y.2; rw [← hwy, e.right_inv (e.map_source (hWe hw))])
        continuous_toFun := ((e.continuousOn.mono hWe).comp_continuous continuous_subtype_val fun w => w.2).subtype_mk _
        continuous_invFun := ((e.continuousOn_symm.mono (by rintro _ ⟨w, hw, rfl⟩; exact e.map_source (hWe hw))).comp_continuous
          continuous_subtype_val fun y => y.2).subtype_mk fun y => by
            obtain ⟨w, hw, hwy⟩ := y.2; change e.symm y.1 ∈ W; rw [← hwy, e.left_inv (hWe hw)]; exact hw }
    exact kunnethCompactMap_bijective_of_openHomeomorph φ m (kunnethCompactMap_euclideanOpen_bijective heW m)
  let ChartOpen := {W : Set M // IsOpen W ∧ W ⊆ U ∧ ∃ x : M, W ⊆ (chartAt (EuclideanSpace ℝ (Fin d)) x).source}
  let Fam : Finset ChartOpen → Set M := fun s => ⋃ W ∈ s, W.1
  have hFam_open : ∀ s, IsOpen (Fam s) := fun s => isOpen_biUnion fun W _ => W.2.1
  have hFam_dir : Directed (· ⊆ ·) Fam := fun s₁ s₂ => ⟨s₁ ∪ s₂,
    Set.iUnion₂_subset fun W hW => Set.subset_biUnion_of_mem (Finset.mem_union_left s₂ hW),
    Set.iUnion₂_subset fun W hW => Set.subset_biUnion_of_mem (Finset.mem_union_right s₁ hW)⟩
  have hFam_eq : (⋃ s : Finset ChartOpen, Fam s) = U := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun _ => Set.iUnion₂_subset fun W _ => W.2.2.1) fun x hxU => ?_
    let Wx : ChartOpen := ⟨U ∩ (chartAt (EuclideanSpace ℝ (Fin d)) x).source,
      hU.inter (chartAt _ x).open_source, Set.inter_subset_left, ⟨x, Set.inter_subset_right⟩⟩
    exact Set.mem_iUnion.mpr ⟨{Wx}, Set.mem_biUnion (Finset.mem_singleton_self Wx) ⟨hxU, mem_chart_source _ x⟩⟩
  have hFam_bij : ∀ s, Function.Bijective (kunnethCompactMap (Fam s) Y n) := fun s =>
    kunnethCompactMap_biUnion_bijective s.card s rfl (fun W => W.1) (fun W _ => W.2.1) (fun t _ htne m => by
      obtain ⟨W₀, hW₀⟩ := htne; obtain ⟨x, hx⟩ := W₀.2.2.2
      exact hChart (⋂ W ∈ t, W.1) (t.finite_toSet.isOpen_biInter fun W _ => W.2.1) x
        ((Set.biInter_subset_of_mem hW₀).trans hx) m) n
  exact kunnethCompactMap_bijective_of_eq hFam_eq n
    (kunnethCompactMap_directedUnion_bijective hFam_open hFam_dir n hFam_bij)

/-- The ordinary mod-2 Künneth cross-product map
`⨁_{i=0}^n H^i(X; 𝔽₂) ⊗_{𝔽₂} H^{n-i}(Y; 𝔽₂) →ₗ H^n(X × Y; 𝔽₂)`. -/
def kunnethMap (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    (∀ i : Fin (n + 1), topCohomology X i.val ⊗[ZMod 2] topCohomology Y (n - i.val)) →ₗ[ZMod 2]
      topCohomology (X × Y) n :=
  ∑ i : Fin (n + 1),
    (Mod2CapProduct.cohomologyCast (topSSet (X × Y)) (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).comp
      ((TensorProduct.lift (crossProd (X := X) (Y := Y))).comp (LinearMap.proj i))

@[simp] lemma kunnethMap_apply (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ)
    (x : ∀ i : Fin (n + 1), topCohomology X i.val ⊗[ZMod 2] topCohomology Y (n - i.val)) :
    kunnethMap X Y n x =
      ∑ i : Fin (n + 1), Mod2CapProduct.cohomologyCast (topSSet (X × Y))
        (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))
        (TensorProduct.lift (crossProd (X := X) (Y := Y)) (x i)) := by
  simp [kunnethMap]

/-- **Mod-2 Künneth Bijectivity for Compact Hausdorff Manifolds:**
for every compact Hausdorff `d`-manifold `M`, every compact Hausdorff space `Y`, and every `n : ℕ`,
`kunnethMap M Y n` is bijective. -/
theorem kunnethMap_bijective (d : ℕ) (M Y : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (n : ℕ) :
    Function.Bijective (kunnethMap M Y n) := by
  let eDom : KunnethCompactDomain (Set.univ : Set M) Y n ≃ₗ[ZMod 2]
      (∀ i : Fin (n + 1), topCohomology M i.val ⊗[ZMod 2] topCohomology Y (n - i.val)) :=
    LinearEquiv.piCongrRight fun i => LinearEquiv.rTensor (topCohomology Y (n - i.val)) (compactCohomologyUnivEquiv M i.val)
  have hUniv : (Set.univ : Set M) ×ˢ (Set.univ : Set Y) = (Set.univ : Set (M × Y)) := Set.univ_prod_univ
  let eCod : CompactCohomology ((Set.univ : Set M) ×ˢ (Set.univ : Set Y)) n ≃ₗ[ZMod 2] topCohomology (M × Y) n :=
    (compactCohomologyCastSet hUniv n).trans (compactCohomologyUnivEquiv (M × Y) n)
  have hcomm_cross : ∀ {p q : ℕ} (a : CompactCohomology (Set.univ : Set M) p) (b : topCohomology Y q),
      compactCohomologyUnivEquiv (M × Y) (p + q) (compactCohomologyCastSet hUniv (p + q) (compactCrossProd Set.univ Y a b)) =
        crossProd (compactCohomologyUnivEquiv M p a) b := by
    intro p q a b
    obtain ⟨K, α, rfl⟩ := compactCohomology_exists_of (Set.univ : Set M) p a
    rw [← compactCohomologyOf_res (K₂ := univCompact M) (fun _ _ => trivial)]
    set α' := compactRes (Set.univ : Set M) p K (univCompact M) (fun _ _ => trivial) α
    have hcast_of : ∀ {W₁ W₂ : Set (M × Y)} (hW : W₁ = W₂) (C₁ : CompactIn W₁) (C₂ : CompactIn W₂)
        (hC : C₁.1 = C₂.1) (k : ℕ) (z : topRelCohomology ↥W₁ (uCompl W₁ C₁) k),
        compactCohomologyCastSet hW k (compactCohomologyOf W₁ k C₁ z) =
          compactCohomologyOf W₂ k C₂ (topRelCohomologyMap ⟨fun p : ↥W₂ => ⟨p.1, hW.symm ▸ p.2⟩, continuous_subtype_val.subtype_mk _⟩
            (fun p hp => by simpa [uCompl, hC] using hp) k z) := by
      rintro W₁ _ rfl C₁ C₂ hC k z
      have hCe : C₁ = C₂ := Subtype.ext hC; subst hCe
      change compactCohomologyOf W₁ k C₁ z = compactCohomologyOf W₁ k C₁ (topRelCohomologyMap (ContinuousMap.id _) _ k z)
      rw [topRelCohomologyMap_id]
    have hUnivApp : ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] (k : ℕ)
        (z : topRelCohomology ↥(Set.univ : Set Z) (uCompl Set.univ (univCompact Z)) k),
        compactCohomologyUnivEquiv Z k (compactCohomologyOf Set.univ k (univCompact Z) z) =
          Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun x => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩) k
            (relToAbs (topSSet ↥(Set.univ : Set Z)) (subspaceSubcomplex _ (uCompl Set.univ (univCompact Z))) k z) := by
      intro Z _ _ k z
      refine Quotient.inductionOn' z fun c => ?_
      change Mod2CapProduct.cohomologyMap (topSSetMap ⟨(Homeomorph.Set.univ Z).symm, _⟩) k _ = _
      have huEmpty : uCompl (Set.univ : Set Z) (univCompact Z) = ∅ := by ext x; simp [uCompl, univCompact]
      have hstep : ∀ {A : Set ↥(Set.univ : Set Z)} (hA : A = ∅) (c' : relCocycles (topSSet ↥(Set.univ : Set Z)) (subspaceSubcomplex _ A) k),
          (hA.symm ▸ topRelCohomologyEmptyEquiv ↥(Set.univ : Set Z) k) (relCohomologyMk _ _ k c') =
            cohomologyMk _ k ⟨c'.1, c'.2.2⟩ := by rintro _ rfl _; rfl
      have h1 : compactCohomologyLift Set.univ k (fun K => compactRes Set.univ k K (univCompact Z) (fun _ _ => trivial))
          (fun _ K₂ h _ => compactRes_comp h (show K₂ ≤ univCompact Z from fun _ _ => trivial) _)
          (compactCohomologyOf Set.univ k (univCompact Z) (relCohomologyMk _ _ k c)) = relCohomologyMk _ _ k c := by
        simp only [compactCohomologyLift, compactCohomologyOf, Module.DirectLimit.lift_of]
        exact topRelCohomologyMap_id _ _ k _
      change Mod2CapProduct.cohomologyMap _ k ((huEmpty.symm ▸ topRelCohomologyEmptyEquiv _ k)
        (compactCohomologyLift Set.univ k (fun K => compactRes Set.univ k K (univCompact Z) (fun _ _ => trivial))
          (fun _ K₂ h _ => compactRes_comp h (show K₂ ≤ univCompact Z from fun _ _ => trivial) _)
          (compactCohomologyOf Set.univ k (univCompact Z) (relCohomologyMk _ _ k c)))) = _
      rw [h1, hstep huEmpty c]; rfl
    rw [compactCrossProd_of,
      hcast_of hUniv (compactProd (univCompact M)) (univCompact (M × Y)) (by simp [compactProd, univCompact]),
      hUnivApp (p + q), hUnivApp p]
    refine Quotient.inductionOn₂' α' b fun cA cB => ?_
    let fU : C(↥(Set.univ : Set (M × Y)), ↥((Set.univ : Set M) ×ˢ (Set.univ : Set Y))) :=
      ⟨fun p => ⟨p.1, hUniv.symm ▸ p.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hfU : Set.MapsTo fU (uCompl (Set.univ : Set (M × Y)) (univCompact (M × Y)))
        (uCompl ((Set.univ : Set M) ×ˢ (Set.univ : Set Y)) (compactProd (univCompact M))) :=
      fun p hp => by simp [uCompl, univCompact] at hp
    have hL : Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun x : M × Y => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩) (p + q)
        (relToAbs (topSSet ↥(Set.univ : Set (M × Y)))
          (subspaceSubcomplex ↥(Set.univ : Set (M × Y)) (uCompl (Set.univ : Set (M × Y)) (univCompact (M × Y)))) (p + q)
          (topRelCohomologyMap fU hfU (p + q)
            (relCrossProdRight (univCompact M) (relCohomologyMk _ _ p cA) (cohomologyMk _ q cB)))) =
        Mod2CapProduct.cohomologyCast (topSSet (M × Y)) (Nat.add_comm q p)
          (cup (topSSet (M × Y))
            (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) q (cohomologyMk _ q cB))
            (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) p
              (Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun x : M => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩) p
                (cohomologyMk _ p ⟨cA.1, cA.2.2⟩)))) := by
      have hrel : ∀ {k l : ℕ} (hk : k = l) (z : topRelCohomology ↥(Set.univ : Set (M × Y))
            (uCompl (Set.univ : Set (M × Y)) (univCompact (M × Y))) k),
          relToAbs _ _ l (relCohomologyCast _ _ hk z) = Mod2CapProduct.cohomologyCast _ hk (relToAbs _ _ k z) := by
        rintro _ _ rfl _; rfl
      have hmap_cast : ∀ {k l : ℕ} (hk : k = l) (z : topRelCohomology _ (uCompl _ (compactProd (univCompact M))) k),
          topRelCohomologyMap fU hfU l (relCohomologyCast _ _ hk z) =
            relCohomologyCast _ _ hk (topRelCohomologyMap fU hfU k z) := by
        rintro _ _ rfl _; rfl
      have hcoh_cast : ∀ {k l : ℕ} (hk : k = l) (z : topCohomology ↥(Set.univ : Set (M × Y)) k),
          Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun x : M × Y => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩) l
            (Mod2CapProduct.cohomologyCast _ hk z) =
          Mod2CapProduct.cohomologyCast _ hk
            (Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun x : M × Y => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩) k z) := by
        rintro _ _ rfl _; rfl
      dsimp only [relCrossProdRight, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hmap_cast, hrel, hcoh_cast]
      congr 1
    refine hL.trans ?_
    rw [← cup_comm_sset, cohomologyCast_trans_sset, cohomologyCast_rfl_sset]; rfl
  have hfac : (kunnethMap M Y n : _ → _) = eCod ∘ kunnethCompactMap Set.univ Y n ∘ eDom.symm := funext fun x => by
    have hcast_cod : ∀ {k l : ℕ} (hk : k = l) (z : CompactCohomology ((Set.univ : Set M) ×ˢ (Set.univ : Set Y)) k),
        compactCohomologyUnivEquiv (M × Y) l (compactCohomologyCastSet hUniv l (compactCohomologyCast hk z)) =
          Mod2CapProduct.cohomologyCast (topSSet (M × Y)) hk
            (compactCohomologyUnivEquiv (M × Y) k (compactCohomologyCastSet hUniv k z)) := by
      rintro _ _ rfl _; rfl
    have hx : x = eDom (eDom.symm x) := (eDom.apply_symm_apply x).symm
    conv_lhs => rw [hx]
    dsimp only [Function.comp_apply, eCod, LinearEquiv.trans_apply]
    rw [kunnethMap_apply]
    change ∑ i : Fin (n + 1), Mod2CapProduct.cohomologyCast (topSSet (M × Y)) _
        (TensorProduct.lift (crossProd (X := M) (Y := Y)) ((compactCohomologyUnivEquiv M i.val).rTensor _ ((eDom.symm x) i))) =
      compactCohomologyUnivEquiv (M × Y) n (compactCohomologyCastSet hUniv n
        (∑ i : Fin (n + 1), compactCohomologyCast _ (TensorProduct.lift (compactCrossProd Set.univ Y) ((eDom.symm x) i))))
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcast_cod]; congr 1
    exact TensorProduct.induction_on ((eDom.symm x) i) (by simp)
      (fun a b => by rw [LinearEquiv.rTensor_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul, hcomm_cross])
      (fun _ _ h1 h2 => by simp [map_add, h1, h2])
  rw [hfac]; exact eCod.bijective.comp ((kunnethCompactMap_manifold_bijective (d := d) M isOpen_univ n).comp eDom.symm.bijective)

/-- **Mod-2 Künneth Linear Equivalence for Compact Hausdorff Manifolds:**
for every compact Hausdorff `d`-manifold `M`, every compact Hausdorff space `Y`, and every `n : ℕ`,
`kunnethMap M Y n` is a linear equivalence `⨁_{i=0}^n H^i(M; 𝔽₂) ⊗_{𝔽₂} H^{n-i}(Y; 𝔽₂) ≃ₗ H^n(M × Y; 𝔽₂)`. -/
def kunnethEquiv (d : ℕ) (M Y : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (n : ℕ) :
    (∀ i : Fin (n + 1), topCohomology M i.val ⊗[ZMod 2] topCohomology Y (n - i.val)) ≃ₗ[ZMod 2]
      topCohomology (M × Y) n :=
  LinearEquiv.ofBijective (kunnethMap M Y n) (kunnethMap_bijective d M Y n)

@[simp] lemma kunnethEquiv_apply (d : ℕ) (M Y : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (n : ℕ)
    (x : ∀ i : Fin (n + 1), topCohomology M i.val ⊗[ZMod 2] topCohomology Y (n - i.val)) :
    kunnethEquiv d M Y n x = kunnethMap M Y n x := rfl

/-- Concrete non-vacuous sanity check: `H^0(ℝ^0 × PUnit; 𝔽₂)` satisfies the Künneth isomorphism. -/
lemma kunneth_punit_sanity :
    Function.Bijective (kunnethMap (EuclideanSpace ℝ (Fin 0)) PUnit.{1} 0) :=
  kunnethMap_bijective 0 (EuclideanSpace ℝ (Fin 0)) PUnit.{1} 0

end ManifoldKunneth

/-! ### 4. Product Fundamental Class Pairing -/

section ProductFundamentalClass

/-- Compatibility between relative Kronecker evaluation on `quotHomologyMap` and absolute Kronecker
evaluation on `relToAbs`. -/
lemma relKroneckerEval_quotHomologyMap {X : Type} [TopologicalSpace X] (A : Set X) (k : ℕ)
    (α : topRelCohomology X A k) (z : topHomology X k) :
    Mod2RelativeHomology.relKroneckerEval X A k (topRelCohomologyEquivMod2 X A k α)
        (Mod2RelativeHomology.quotHomologyMap X A k (topHomologyEquivMod2 X k z)) =
      Mod2CapProduct.homologyKronecker (topSSet X) k
        (relToAbs (topSSet X) (subspaceSubcomplex X A) k α) z := by
  refine Quotient.inductionOn' α fun c => Quotient.inductionOn' z fun w => ?_
  change Mod2CapProduct.kronecker (topSSet X) k c.1
    (mod2ChainToTop X k ((mod2ChainToTop X k).symm w.1)) =
    Mod2CapProduct.kronecker (topSSet X) k c.1 w.1
  rw [LinearEquiv.apply_symm_apply]

/-- On any space `X` whose `k`-th mod-2 homology is finite-dimensional, every linear functional
`φ : H^k(X; 𝔽₂) →ₗ 𝔽₂` is represented by Kronecker evaluation against a unique homology class
`μ ∈ Mod2Homology X k`. -/
lemma exists_homology_of_functional {X : Type} [TopologicalSpace X] (k : ℕ)
    (hfin : Module.Finite (ZMod 2) (Mod2Homology X k))
    (φ : topCohomology X k →ₗ[ZMod 2] ZMod 2) :
    ∃ μ : Mod2Homology X k, ∀ α : topCohomology X k,
      Mod2CapProduct.homologyKronecker (topSSet X) k α ((topHomologyEquivMod2 X k).symm μ) = φ α := by
  have := hfin
  let eH : Mod2Homology X k ≃ₗ[ZMod 2] Mod2RelativeHomology.Mod2RelHomology X ∅ k :=
    ((topHomologyEquivMod2 X k).symm.trans (topRelHomologyEmptyEquiv X k).symm).trans
      (topRelHomologyEquivMod2 X ∅ k)
  let eC : topCohomology X k ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Mod2Homology X k) :=
    ((topRelCohomologyEmptyEquiv X k).symm.trans (topRelCohomologyEquivMod2 X ∅ k)).trans
      ((Mod2RelativeHomology.relUniversalCoeffEquiv X ∅ k).trans eH.dualMap)
  have heC : ∀ (α : topCohomology X k) (z : Mod2Homology X k),
      eC α z = Mod2CapProduct.homologyKronecker (topSSet X) k α ((topHomologyEquivMod2 X k).symm z) := fun α z => by
    obtain ⟨z', rfl⟩ := (topHomologyEquivMod2 X k).surjective z
    rw [LinearEquiv.symm_apply_apply]
    change Mod2RelativeHomology.relKroneckerEval X ∅ k
      (topRelCohomologyEquivMod2 X ∅ k ((topRelCohomologyEmptyEquiv X k).symm α))
      (topRelHomologyEquivMod2 X ∅ k ((topRelHomologyEmptyEquiv X k).symm ((topHomologyEquivMod2 X k).symm (topHomologyEquivMod2 X k z')))) = _
    rw [LinearEquiv.symm_apply_apply, topRelCohomologyEquivMod2_kronecker]
    exact Quotient.inductionOn' α fun _ => Quotient.inductionOn' z' fun _ => rfl
  let μ : Mod2Homology X k := (Module.evalEquiv (ZMod 2) (Mod2Homology X k)).symm (φ.comp eC.symm.toLinearMap)
  refine ⟨μ, fun α => ?_⟩
  rw [← heC α μ]
  change (Module.evalEquiv (ZMod 2) (Mod2Homology X k) μ) (eC α) = φ α
  rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

/-- For a nonempty open pair `(P, Q)` in `X`, `relToAbs` sends `openRelCup a b` to `relToAbs a ⌣ relToAbs b`. -/
lemma relToAbs_openRelCup {X : Type} [TopologicalSpace X] {P Q : Set X} (hP : IsOpen P) (hQ : IsOpen Q)
    {p q : ℕ} (a : topRelCohomology X P p) (b : topRelCohomology X Q q) :
    relToAbs (topSSet X) (subspaceSubcomplex X (P ∪ Q)) (p + q) (openRelCup hP hQ a b) =
      cup (topSSet X) (relToAbs (topSSet X) (subspaceSubcomplex X P) p a)
        (relToAbs (topSSet X) (subspaceSubcomplex X Q) q b) := by
  have hle : subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q ≤ subspaceSubcomplex X (P ∪ Q) :=
    sup_le (fun _ _ h => h.trans Set.subset_union_left) (fun _ _ h => h.trans Set.subset_union_right)
  have h1 : relToAbs (topSSet X) (subspaceSubcomplex X (P ∪ Q)) (p + q) (openRelCup hP hQ a b) =
      relToAbs (topSSet X) (subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q) (p + q)
        (openUnionRelEquiv hP hQ (p + q) (openRelCup hP hQ a b)) :=
    Quotient.inductionOn' (openRelCup hP hQ a b) fun _ => rfl
  rw [h1, openUnionRelEquiv_openRelCup]
  exact Quotient.inductionOn₂' a b fun _ _ => rfl

/-- On any compact Hausdorff `d`-manifold `M` and any point `x : M`, there exists a local relative
cohomology class `α ∈ H^d(M, M \ {x}; 𝔽₂)` whose absolute image evaluates to `1` on `[M]`. -/
lemma exists_local_relClass_eval_one {d : ℕ} (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] (x : M) :
    ∃ α : topRelCohomology M ({x}ᶜ : Set M) d,
      Mod2CapProduct.homologyKronecker (topSSet M) d
        (relToAbs (topSSet M) (subspaceSubcomplex M ({x}ᶜ : Set M)) d α)
        (globalFundClass (manifoldOrientationSystem d M)) = 1 := by
  have hne := localHomologyMap_manifoldFundamentalClass_ne_zero (d := d) (M := M) x
  rw [← topHomologyEquivMod2_globalFundClass M] at hne
  let c := (Mod2RelativeHomology.relUniversalCoeffEquiv M ({x}ᶜ) d).symm (localHomologyEquivZMod2 x).toLinearMap
  let α := (topRelCohomologyEquivMod2 M ({x}ᶜ) d).symm c
  refine ⟨α, ?_⟩
  have hev : Mod2CapProduct.homologyKronecker (topSSet M) d (relToAbs _ _ d α)
      (globalFundClass (manifoldOrientationSystem d M)) ≠ 0 := by
    rw [← relKroneckerEval_quotHomologyMap ({x}ᶜ) d α, LinearEquiv.apply_symm_apply]
    have hc : Mod2RelativeHomology.relKroneckerEval M ({x}ᶜ) d c
        (localHomologyMap M x d (topHomologyEquivMod2 M d (globalFundClass (manifoldOrientationSystem d M)))) =
        localHomologyEquivZMod2 x
          (localHomologyMap M x d (topHomologyEquivMod2 M d (globalFundClass (manifoldOrientationSystem d M)))) :=
      LinearMap.congr_fun ((Mod2RelativeHomology.relUniversalCoeffEquiv M ({x}ᶜ) d).apply_symm_apply _) _
    change Mod2RelativeHomology.relKroneckerEval M ({x}ᶜ) d c
      (localHomologyMap M x d (topHomologyEquivMod2 M d (globalFundClass (manifoldOrientationSystem d M)))) ≠ 0
    rw [hc]
    exact fun h0 => hne ((localHomologyEquivZMod2 x).injective (h0.trans (map_zero _).symm))
  generalize hv : Mod2CapProduct.homologyKronecker (topSSet M) d (relToAbs _ _ d α)
      (globalFundClass (manifoldOrientationSystem d M)) = v at hev ⊢
  fin_cases v
  · exact (hev rfl).elim
  · rfl

/-- **Product Fundamental Class Pairing:** on `M₁ × M₂` equipped with the transported product
manifold structure `ProdModelTransport (finAddCLE d₁ d₂) (M₁ × M₂)`, Kronecker evaluation of a
top-degree cross product against `[M₁ × M₂]` factors as the product of evaluations against
`[M₁]` and `[M₂]`. -/
theorem prod_globalFundClass_crossProd {d₁ d₂ : ℕ}
    (M₁ : Type) [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) M₁] [CompactSpace M₁]
    (M₂ : Type) [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) M₂] [CompactSpace M₂]
    (a : topCohomology M₁ d₁) (b : topCohomology M₂ d₂) :
    Mod2CapProduct.homologyKronecker (topSSet (M₁ × M₂)) (d₁ + d₂) (crossProd a b)
        (globalFundClass (manifoldOrientationSystem (d₁ + d₂) (ProdModelTransport (finAddCLE d₁ d₂) (M₁ × M₂)))) =
      Mod2CapProduct.homologyKronecker (topSSet M₁) d₁ a (globalFundClass (manifoldOrientationSystem d₁ M₁)) *
      Mod2CapProduct.homologyKronecker (topSSet M₂) d₂ b (globalFundClass (manifoldOrientationSystem d₂ M₂)) := by
  let P := ProdModelTransport (finAddCLE d₁ d₂) (M₁ × M₂)
  let ev₁ : topCohomology M₁ d₁ →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => Mod2CapProduct.homologyKronecker (topSSet M₁) d₁ x (globalFundClass (manifoldOrientationSystem d₁ M₁))
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun r x => by simp [map_smul] }
  let ev₂ : topCohomology M₂ d₂ →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun y => Mod2CapProduct.homologyKronecker (topSSet M₂) d₂ y (globalFundClass (manifoldOrientationSystem d₂ M₂))
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun r x => by simp [map_smul] }
  let d₁Fin : Fin (d₁ + d₂ + 1) := ⟨d₁, by omega⟩
  have hsub_d₂ : d₁ + d₂ - d₁ = d₂ := Nat.add_sub_cancel_left d₁ d₂
  let eSub : topCohomology M₂ (d₁ + d₂ - d₁) ≃ₗ[ZMod 2] topCohomology M₂ d₂ :=
    { toFun := Mod2CapProduct.cohomologyCast (topSSet M₂) hsub_d₂
      invFun := Mod2CapProduct.cohomologyCast (topSSet M₂) hsub_d₂.symm
      map_add' := map_add _, map_smul' := map_smul _,
      left_inv := fun z => by rw [cohomologyCast_trans_sset, cohomologyCast_rfl_sset]
      right_inv := fun z => by rw [cohomologyCast_trans_sset, cohomologyCast_rfl_sset] }
  let bil : topCohomology M₁ d₁ →ₗ[ZMod 2] topCohomology M₂ (d₁ + d₂ - d₁) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => ev₁ x • (ev₂.comp eSub.toLinearMap)
      map_add' := fun x₁ x₂ => by ext y; simp [add_mul]
      map_smul' := fun r x => by ext y; simp [mul_assoc] }
  let φ : topCohomology (M₁ × M₂) (d₁ + d₂) →ₗ[ZMod 2] ZMod 2 :=
    (TensorProduct.lift bil).comp ((LinearMap.proj d₁Fin).comp (kunnethEquiv d₁ M₁ M₂ (d₁ + d₂)).symm.toLinearMap)
  have hφ_cross : ∀ (x : topCohomology M₁ d₁) (y : topCohomology M₂ d₂),
      φ (crossProd x y) = ev₁ x * ev₂ y := fun x y => by
    let v : ∀ i : Fin (d₁ + d₂ + 1), topCohomology M₁ i.val ⊗[ZMod 2] topCohomology M₂ (d₁ + d₂ - i.val) :=
      fun i => if h : i = d₁Fin then h ▸ (x ⊗ₜ[ZMod 2] eSub.symm y) else 0
    have hv : kunnethEquiv d₁ M₁ M₂ (d₁ + d₂) v = crossProd x y := by
      rw [kunnethEquiv_apply, kunnethMap_apply, Finset.sum_eq_single d₁Fin (fun i _ hi => by
          have : v i = 0 := dif_neg hi; rw [this, map_zero, map_zero]) (fun h => (h (Finset.mem_univ _)).elim)]
      have hvd : v d₁Fin = x ⊗ₜ[ZMod 2] eSub.symm y := dif_pos rfl
      rw [hvd, TensorProduct.lift.tmul]
      have hcc : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂) (z : topCohomology M₂ q₁),
          Mod2CapProduct.cohomologyCast (topSSet (M₁ × M₂)) (congrArg (d₁ + ·) hq) (crossProd x z) =
            crossProd x (Mod2CapProduct.cohomologyCast (topSSet M₂) hq z) := by rintro _ _ rfl _; rfl
      rw [hcc hsub_d₂ (eSub.symm y)]; exact congrArg (crossProd x) (eSub.apply_symm_apply y)
    change TensorProduct.lift bil ((kunnethEquiv d₁ M₁ M₂ (d₁ + d₂)).symm (crossProd x y) d₁Fin) = ev₁ x * ev₂ y
    rw [← hv, LinearEquiv.symm_apply_apply]
    have hvd : v d₁Fin = x ⊗ₜ[ZMod 2] eSub.symm y := dif_pos rfl
    rw [hvd, TensorProduct.lift.tmul]
    change ev₁ x * ev₂ (eSub (eSub.symm y)) = ev₁ x * ev₂ y
    rw [eSub.apply_symm_apply]
  obtain ⟨μ, hμ⟩ := exists_homology_of_functional (X := P) (d₁ + d₂)
    (manifold_homology_finite (d₁ + d₂) (M := P) (d₁ + d₂)) φ
  have hμ_eq : μ = manifoldFundamentalClass (d₁ + d₂) P := by
    refine manifoldFundamentalClass_unique fun ⟨x, y⟩ => ?_
    obtain ⟨α, hα⟩ := exists_local_relClass_eval_one (d := d₁) M₁ x
    obtain ⟨β, hβ⟩ := exists_local_relClass_eval_one (d := d₂) M₂ y
    let U₁ : Set (M₁ × M₂) := ({x}ᶜ : Set M₁) ×ˢ Set.univ
    let U₂ : Set (M₁ × M₂) := Set.univ ×ˢ ({y}ᶜ : Set M₂)
    have hU₁ : IsOpen U₁ := isOpen_compl_singleton.prod isOpen_univ
    have hU₂ : IsOpen U₂ := isOpen_univ.prod isOpen_compl_singleton
    have hUn : U₁ ∪ U₂ = ({(x, y)}ᶜ : Set (M₁ × M₂)) := by
      ext ⟨u, v⟩; simp only [U₁, U₂, Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_univ, and_true, true_and, Prod.mk.injEq, not_and_or]
    let γ₀ : topRelCohomology (M₁ × M₂) (U₁ ∪ U₂) (d₁ + d₂) :=
      openRelCup hU₁ hU₂
        (topRelCohomologyMap (A := U₁) (B := ({x}ᶜ : Set M₁)) ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) d₁ α)
        (topRelCohomologyMap (A := U₂) (B := ({y}ᶜ : Set M₂)) ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) d₂ β)
    let γ : topRelCohomology P ({(x, y)}ᶜ : Set P) (d₁ + d₂) := topRelCohomologyCastSet (X := M₁ × M₂) hUn (d₁ + d₂) γ₀
    intro h0
    have hev0 : Mod2RelativeHomology.relKroneckerEval P ({(x, y)}ᶜ : Set P) (d₁ + d₂)
        (topRelCohomologyEquivMod2 P ({(x, y)}ᶜ : Set P) (d₁ + d₂) γ) (localHomologyMap P (x, y) (d₁ + d₂) μ) = 0 := by
      rw [h0, map_zero]
    have hμ' : topHomologyEquivMod2 P (d₁ + d₂) ((topHomologyEquivMod2 P (d₁ + d₂)).symm μ) = μ :=
      (topHomologyEquivMod2 P (d₁ + d₂)).apply_symm_apply μ
    rw [← hμ'] at hev0
    change Mod2RelativeHomology.relKroneckerEval P ({(x, y)}ᶜ : Set P) (d₁ + d₂)
      (topRelCohomologyEquivMod2 P ({(x, y)}ᶜ : Set P) (d₁ + d₂) γ)
      (Mod2RelativeHomology.quotHomologyMap P ({(x, y)}ᶜ : Set P) (d₁ + d₂)
        (topHomologyEquivMod2 P (d₁ + d₂) ((topHomologyEquivMod2 P (d₁ + d₂)).symm μ))) = 0 at hev0
    rw [relKroneckerEval_quotHomologyMap, hμ] at hev0
    have htoAbs : relToAbs (topSSet P) (subspaceSubcomplex P ({(x, y)}ᶜ : Set P)) (d₁ + d₂) γ =
        crossProd (relToAbs (topSSet M₁) (subspaceSubcomplex M₁ ({x}ᶜ : Set M₁)) d₁ α)
          (relToAbs (topSSet M₂) (subspaceSubcomplex M₂ ({y}ᶜ : Set M₂)) d₂ β) := by
      have hcast_abs : ∀ {A B : Set (M₁ × M₂)} (hAB : A = B) (z : topRelCohomology (M₁ × M₂) A (d₁ + d₂)),
          relToAbs (topSSet (M₁ × M₂)) (subspaceSubcomplex (M₁ × M₂) B) (d₁ + d₂)
            (topRelCohomologyCastSet (X := M₁ × M₂) hAB (d₁ + d₂) z) =
          relToAbs (topSSet (M₁ × M₂)) (subspaceSubcomplex (M₁ × M₂) A) (d₁ + d₂) z := by
        rintro _ _ rfl _; rfl
      have h1 : relToAbs (topSSet (M₁ × M₂)) (subspaceSubcomplex (M₁ × M₂) ({(x, y)}ᶜ : Set (M₁ × M₂))) (d₁ + d₂)
          (topRelCohomologyCastSet (X := M₁ × M₂) hUn (d₁ + d₂) γ₀) =
          relToAbs (topSSet (M₁ × M₂)) (subspaceSubcomplex (M₁ × M₂) (U₁ ∪ U₂)) (d₁ + d₂) γ₀ :=
        hcast_abs hUn γ₀
      have hnat1 : relToAbs (topSSet (M₁ × M₂)) (subspaceSubcomplex (M₁ × M₂) U₁) d₁
            (topRelCohomologyMap (A := U₁) (B := ({x}ᶜ : Set M₁)) ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) d₁ α) =
          Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) d₁
            (relToAbs (topSSet M₁) (subspaceSubcomplex M₁ ({x}ᶜ : Set M₁)) d₁ α) :=
        Quotient.inductionOn' α fun _ => rfl
      have hnat2 : relToAbs (topSSet (M₁ × M₂)) (subspaceSubcomplex (M₁ × M₂) U₂) d₂
            (topRelCohomologyMap (A := U₂) (B := ({y}ᶜ : Set M₂)) ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) d₂ β) =
          Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) d₂
            (relToAbs (topSSet M₂) (subspaceSubcomplex M₂ ({y}ᶜ : Set M₂)) d₂ β) :=
        Quotient.inductionOn' β fun _ => rfl
      refine h1.trans ((relToAbs_openRelCup hU₁ hU₂ _ _).trans ?_)
      rw [hnat1, hnat2]; rfl
    have hev1 : φ (crossProd (relToAbs (topSSet M₁) (subspaceSubcomplex M₁ ({x}ᶜ : Set M₁)) d₁ α)
        (relToAbs (topSSet M₂) (subspaceSubcomplex M₂ ({y}ᶜ : Set M₂)) d₂ β)) = 0 :=
      (congrArg φ htoAbs).symm.trans hev0
    have hev2 : ev₁ (relToAbs _ _ d₁ α) * ev₂ (relToAbs _ _ d₂ β) = 0 :=
      (hφ_cross _ _).symm.trans hev1
    change Mod2CapProduct.homologyKronecker (topSSet M₁) d₁ (relToAbs _ _ d₁ α)
        (globalFundClass (manifoldOrientationSystem d₁ M₁)) *
      Mod2CapProduct.homologyKronecker (topSSet M₂) d₂ (relToAbs _ _ d₂ β)
        (globalFundClass (manifoldOrientationSystem d₂ M₂)) = 0 at hev2
    rw [hα, hβ, mul_one] at hev2
    exact one_ne_zero hev2
  have hfund : (topHomologyEquivMod2 P (d₁ + d₂)).symm μ =
      globalFundClass (manifoldOrientationSystem (d₁ + d₂) P) := by
    rw [hμ_eq, ← topHomologyEquivMod2_globalFundClass P, LinearEquiv.symm_apply_apply]
  exact (congrArg (Mod2CapProduct.homologyKronecker (topSSet P) (d₁ + d₂) (crossProd a b)) hfund.symm).trans
    ((hμ (crossProd a b)).trans (hφ_cross a b))

end ProductFundamentalClass

end

end SymmetryPhysics.Topology.GeometricBordism.Kunneth
