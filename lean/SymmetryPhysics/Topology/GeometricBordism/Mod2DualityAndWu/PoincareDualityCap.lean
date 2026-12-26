/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.CompactCohomology
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.LocalEuclideanHomotopy

/-!
# Mod-2 Poincaré Duality via Cap Product, Mayer–Vietoris Five-Lemma Induction, and Cup Nondegeneracy

Building on `CompactCohomology` and `LocalEuclideanHomotopy`, this module proves Hatcher's
Theorem 3.26 proof architecture for mod-2 Poincaré duality:

1. **Five Lemma:** `fourLemma_injective`, `fourLemma_surjective`, and `fiveLemma` for
   `ZMod 2`-linear maps (proved directly on `LinearMap` over `AddCommMonoid` to avoid `ModuleCat`
   wrapping and `AddCommGroup` coercion overhead on `Module.DirectLimit` compactly supported
   cohomology).
2. **Mayer–Vietoris duality glue & finite-cover induction:** `MVDualityData`,
   `dualityMap_union_bijective`, and `dualityMap_biUnion_bijective` (proved conditional on the
   explicit Mayer–Vietoris exactness and cap-compatibility package `MVDualityData`, to be supplied
   by excision/Mayer–Vietoris assembly).
3. **Euclidean convex-open base case:** unconditional `topHomology_convex_zero_equiv` and
   `topHomology_convex_succ_subsingleton`, and `dualityMap_convexOpen_bijective` via
   `kronecker_relCapRel`.
4. **Closed-manifold Poincaré duality & cup nondegeneracy:** unconditional
   `dualityMap_univ_eq_cap`, and `poincareDualityEquiv`, `poincareDuality_above_dim`, and
   `poincare_duality_cup_nondeg` conditional on bijectivity `hPD` of `dualityMap O Set.univ`
   (discharged unconditionally for `PUnit` in `PoincareLefschetzSanity`, and for general closed
   smooth manifolds once fundamental-class and Mayer–Vietoris assembly are combined).
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
open scoped BigOperators

/-! ### 1. Four Lemmas and the Five Lemma over `ZMod 2` -/

-- Direct `LinearMap` 4-/5-lemmas over `AddCommMonoid` avoid `ModuleCat` wrapping/unwrapping and
-- `AddCommGroup` coercion overhead on `Module.DirectLimit` compactly supported cohomology.

section FiveLemma

variable {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
  [AddCommMonoid A₁] [Module (ZMod 2) A₁] [AddCommMonoid A₂] [Module (ZMod 2) A₂]
  [AddCommMonoid A₃] [Module (ZMod 2) A₃] [AddCommMonoid A₄] [Module (ZMod 2) A₄]
  [AddCommMonoid A₅] [Module (ZMod 2) A₅] [AddCommGroup B₁] [Module (ZMod 2) B₁]
  [AddCommGroup B₂] [Module (ZMod 2) B₂] [AddCommGroup B₃] [Module (ZMod 2) B₃]
  [AddCommGroup B₄] [Module (ZMod 2) B₄] [AddCommGroup B₅] [Module (ZMod 2) B₅]

/-- Four Lemma (injectivity half): if `f₁` is surjective, `f₂` and `f₄` are injective, and
the two rows are exact at `A₂, A₃` and `B₂`, then `f₃` is injective. -/
theorem fourLemma_injective
    (a₁ : A₁ →ₗ[ZMod 2] A₂) (a₂ : A₂ →ₗ[ZMod 2] A₃) (a₃ : A₃ →ₗ[ZMod 2] A₄)
    (b₁ : B₁ →ₗ[ZMod 2] B₂) (b₂ : B₂ →ₗ[ZMod 2] B₃) (b₃ : B₃ →ₗ[ZMod 2] B₄)
    (f₁ : A₁ →ₗ[ZMod 2] B₁) (f₂ : A₂ →ₗ[ZMod 2] B₂)
    (f₃ : A₃ →ₗ[ZMod 2] B₃) (f₄ : A₄ →ₗ[ZMod 2] B₄)
    (hc₁ : ∀ x, f₂ (a₁ x) = b₁ (f₁ x)) (hc₂ : ∀ x, f₃ (a₂ x) = b₂ (f₂ x))
    (hc₃ : ∀ x, f₄ (a₃ x) = b₃ (f₃ x))
    (hexA₂ : LinearMap.ker a₂ = LinearMap.range a₁)
    (hexA₃ : LinearMap.ker a₃ = LinearMap.range a₂)
    (hexB₂ : LinearMap.ker b₂ = LinearMap.range b₁)
    (hf₁ : Function.Surjective f₁) (hf₂ : Function.Injective f₂) (hf₄ : Function.Injective f₄) :
    Function.Injective f₃ := by
  intro x₁ x₂ hx
  have h12 : ∀ u : A₃, f₃ u = 0 → u = 0 := fun x hx0 => by
    have ha3x : a₃ x = 0 := hf₄ (by rw [hc₃, hx0, map_zero, map_zero])
    have hxker : x ∈ LinearMap.range a₂ := by rw [← hexA₃]; exact ha3x
    rcases hxker with ⟨y, rfl⟩
    have hb2 : b₂ (f₂ y) = 0 := by rw [← hc₂, hx0]
    have hyb : f₂ y ∈ LinearMap.range b₁ := by rw [← hexB₂]; exact hb2
    rcases hyb with ⟨z, hz⟩
    rcases hf₁ z with ⟨w, rfl⟩
    have haw : a₁ w = y := hf₂ (by rw [hc₁, hz])
    rw [← haw]
    have hmem : a₁ w ∈ LinearMap.ker a₂ := by rw [hexA₂]; exact ⟨w, rfl⟩
    exact hmem
  have hadd : x₁ + x₂ = 0 := h12 (x₁ + x₂) (by
    rw [map_add, hx]
    have h2 : ∀ b : B₃, b + b = 0 := fun b => by
      have : (1 + 1 : ZMod 2) • b = 0 := by
        have h0 : (1 + 1 : ZMod 2) = 0 := by decide
        rw [h0, zero_smul]
      simpa [add_smul, one_smul] using this
    exact h2 (f₃ x₂))
  have hself : x₂ + x₂ = 0 := by
    have : (1 + 1 : ZMod 2) • x₂ = 0 := by
      have h0 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [h0, zero_smul]
    simpa [add_smul, one_smul] using this
  calc x₁ = x₁ + (x₂ + x₂) := by rw [hself, add_zero]
    _ = (x₁ + x₂) + x₂ := (add_assoc x₁ x₂ x₂).symm
    _ = x₂ := by rw [hadd, zero_add]

/-- Four Lemma (surjectivity half): if `f₂` and `f₄` are surjective, `f₅` is injective, and
the two rows are exact at `A₄` and `B₃, B₄`, then `f₃` is surjective. -/
theorem fourLemma_surjective
    (a₂ : A₂ →ₗ[ZMod 2] A₃) (a₃ : A₃ →ₗ[ZMod 2] A₄) (a₄ : A₄ →ₗ[ZMod 2] A₅)
    (b₂ : B₂ →ₗ[ZMod 2] B₃) (b₃ : B₃ →ₗ[ZMod 2] B₄) (b₄ : B₄ →ₗ[ZMod 2] B₅)
    (f₂ : A₂ →ₗ[ZMod 2] B₂) (f₃ : A₃ →ₗ[ZMod 2] B₃)
    (f₄ : A₄ →ₗ[ZMod 2] B₄) (f₅ : A₅ →ₗ[ZMod 2] B₅)
    (hc₂ : ∀ x, f₃ (a₂ x) = b₂ (f₂ x)) (hc₃ : ∀ x, f₄ (a₃ x) = b₃ (f₃ x))
    (hc₄ : ∀ x, f₅ (a₄ x) = b₄ (f₄ x))
    (hexA₄ : LinearMap.ker a₄ = LinearMap.range a₃)
    (hexB₃ : LinearMap.ker b₃ = LinearMap.range b₂)
    (hexB₄ : LinearMap.ker b₄ = LinearMap.range b₃)
    (hf₂ : Function.Surjective f₂) (hf₄ : Function.Surjective f₄) (hf₅ : Function.Injective f₅) :
    Function.Surjective f₃ := by
  intro y
  rcases hf₄ (b₃ y) with ⟨x₄, hx₄⟩
  have ha₄ : a₄ x₄ = 0 := hf₅ (by
    rw [hc₄, hx₄, map_zero]
    have hmem : b₃ y ∈ LinearMap.ker b₄ := by rw [hexB₄]; exact ⟨y, rfl⟩
    exact hmem)
  have hx₄r : x₄ ∈ LinearMap.range a₃ := by rw [← hexA₄]; exact ha₄
  rcases hx₄r with ⟨x₃, rfl⟩
  have hdiff : b₃ (y - f₃ x₃) = 0 := by rw [map_sub, ← hc₃, hx₄, sub_self]
  have hdiffr : y - f₃ x₃ ∈ LinearMap.range b₂ := by rw [← hexB₃]; exact hdiff
  rcases hdiffr with ⟨u₂, hu₂⟩
  rcases hf₂ u₂ with ⟨x₂, rfl⟩
  refine ⟨x₃ + a₂ x₂, ?_⟩
  rw [map_add, hc₂, hu₂, add_sub_cancel]

/-- The Five Lemma over `ZMod 2`: if `f₁, f₂, f₄, f₅` are bijective on a morphism of 5-term
exact sequences, then `f₃` is bijective. -/
theorem fiveLemma
    (a₁ : A₁ →ₗ[ZMod 2] A₂) (a₂ : A₂ →ₗ[ZMod 2] A₃)
    (a₃ : A₃ →ₗ[ZMod 2] A₄) (a₄ : A₄ →ₗ[ZMod 2] A₅)
    (b₁ : B₁ →ₗ[ZMod 2] B₂) (b₂ : B₂ →ₗ[ZMod 2] B₃)
    (b₃ : B₃ →ₗ[ZMod 2] B₄) (b₄ : B₄ →ₗ[ZMod 2] B₅)
    (f₁ : A₁ →ₗ[ZMod 2] B₁) (f₂ : A₂ →ₗ[ZMod 2] B₂) (f₃ : A₃ →ₗ[ZMod 2] B₃)
    (f₄ : A₄ →ₗ[ZMod 2] B₄) (f₅ : A₅ →ₗ[ZMod 2] B₅)
    (hc₁ : ∀ x, f₂ (a₁ x) = b₁ (f₁ x)) (hc₂ : ∀ x, f₃ (a₂ x) = b₂ (f₂ x))
    (hc₃ : ∀ x, f₄ (a₃ x) = b₃ (f₃ x)) (hc₄ : ∀ x, f₅ (a₄ x) = b₄ (f₄ x))
    (hexA₂ : LinearMap.ker a₂ = LinearMap.range a₁)
    (hexA₃ : LinearMap.ker a₃ = LinearMap.range a₂)
    (hexA₄ : LinearMap.ker a₄ = LinearMap.range a₃)
    (hexB₂ : LinearMap.ker b₂ = LinearMap.range b₁)
    (hexB₃ : LinearMap.ker b₃ = LinearMap.range b₂)
    (hexB₄ : LinearMap.ker b₄ = LinearMap.range b₃)
    (hf₁ : Function.Bijective f₁) (hf₂ : Function.Bijective f₂)
    (hf₄ : Function.Bijective f₄) (hf₅ : Function.Bijective f₅) :
    Function.Bijective f₃ :=
  ⟨fourLemma_injective a₁ a₂ a₃ b₁ b₂ b₃ f₁ f₂ f₃ f₄ hc₁ hc₂ hc₃ hexA₂ hexA₃ hexB₂
      hf₁.2 hf₂.1 hf₄.1,
   fourLemma_surjective a₂ a₃ a₄ b₂ b₃ b₄ f₂ f₃ f₄ f₅ hc₂ hc₃ hc₄ hexA₄ hexB₃ hexB₄
      hf₂.2 hf₄.2 hf₅.1⟩

end FiveLemma

/-! ### 2. Mayer–Vietoris Duality Glue Lemma and Finite-Cover Induction -/

/-- Mayer–Vietoris exact sequences in compactly supported cohomology and `ℤ`-graded homology
for a pair of open sets `U, V ⊆ M`, together with commutativity with the cap-product
duality maps `dualityMap O`. -/
structure MVDualityData {M : Type} [TopologicalSpace M] {d : ℕ}
    (O : Mod2OrientationSystem M d) (U V : Set M) (hU : IsOpen U) (hV : IsOpen V) where
  iC : ∀ k, CompactCohomology (U ∩ V) k →ₗ[ZMod 2] CompactCohomology U k × CompactCohomology V k
  jC : ∀ k, CompactCohomology U k × CompactCohomology V k →ₗ[ZMod 2] CompactCohomology (U ∪ V) k
  δC : ∀ k, CompactCohomology (U ∪ V) k →ₗ[ZMod 2] CompactCohomology (U ∩ V) (k + 1)
  exactC_j : ∀ k, LinearMap.ker (jC k) = LinearMap.range (iC k)
  exactC_δ : ∀ k, LinearMap.ker (δC k) = LinearMap.range (jC k)
  exactC_i : ∀ k, LinearMap.ker (iC (k + 1)) = LinearMap.range (δC k)
  iH : ∀ k, ZHomology (U ∩ V : Set M) ((d : ℤ) - k) →ₗ[ZMod 2]
    ZHomology U ((d : ℤ) - k) × ZHomology V ((d : ℤ) - k)
  jH : ∀ k, ZHomology U ((d : ℤ) - k) × ZHomology V ((d : ℤ) - k) →ₗ[ZMod 2]
    ZHomology (U ∪ V : Set M) ((d : ℤ) - k)
  δH : ∀ k, ZHomology (U ∪ V : Set M) ((d : ℤ) - k) →ₗ[ZMod 2]
    ZHomology (U ∩ V : Set M) ((d : ℤ) - (k + 1))
  exactH_j : ∀ k, LinearMap.ker (jH k) = LinearMap.range (iH k)
  exactH_δ : ∀ k, LinearMap.ker (δH k) = LinearMap.range (jH k)
  exactH_i : ∀ k, LinearMap.ker (iH (k + 1)) = LinearMap.range (δH k)
  comm_i : ∀ k x,
    (LinearMap.prodMap (dualityMap O U hU k) (dualityMap O V hV k)) (iC k x) =
      iH k (dualityMap O (U ∩ V) (hU.inter hV) k x)
  comm_j : ∀ k x,
    dualityMap O (U ∪ V) (hU.union hV) k (jC k x) =
      jH k ((LinearMap.prodMap (dualityMap O U hU k) (dualityMap O V hV k)) x)
  comm_δ : ∀ k x,
    dualityMap O (U ∩ V) (hU.inter hV) (k + 1) (δC k x) =
      δH k (dualityMap O (U ∪ V) (hU.union hV) k x)

private lemma prodMap_bijective {R A B C D : Type*} [CommRing R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D]
    {f : A →ₗ[R] C} {g : B →ₗ[R] D}
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective (LinearMap.prodMap f g) :=
  ⟨fun _ _ h => Prod.ext (hf.1 (congrArg Prod.fst h)) (hg.1 (congrArg Prod.snd h)),
   fun ⟨c, d⟩ => let ⟨a, ha⟩ := hf.2 c; let ⟨b, hb⟩ := hg.2 d; ⟨(a, b), Prod.ext ha hb⟩⟩

/-- **Duality Glue Lemma:** if `dualityMap O` is bijective on open sets `U`, `V`, and `U ∩ V`
for all `k`, then it is bijective on `U ∪ V` for all `k`. -/
theorem dualityMap_union_bijective {M : Type} [TopologicalSpace M] {d : ℕ}
    (O : Mod2OrientationSystem M d) {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (mv : MVDualityData O U V hU hV)
    (hDU : ∀ k, Function.Bijective (dualityMap O U hU k))
    (hDV : ∀ k, Function.Bijective (dualityMap O V hV k))
    (hDUV : ∀ k, Function.Bijective (dualityMap O (U ∩ V) (hU.inter hV) k)) (k : ℕ) :
    Function.Bijective (dualityMap O (U ∪ V) (hU.union hV) k) :=
  fiveLemma
    (mv.iC k) (mv.jC k) (mv.δC k) (mv.iC (k + 1))
    (mv.iH k) (mv.jH k) (mv.δH k) (mv.iH (k + 1))
    (dualityMap O (U ∩ V) (hU.inter hV) k)
    (LinearMap.prodMap (dualityMap O U hU k) (dualityMap O V hV k))
    (dualityMap O (U ∪ V) (hU.union hV) k)
    (dualityMap O (U ∩ V) (hU.inter hV) (k + 1))
    (LinearMap.prodMap (dualityMap O U hU (k + 1)) (dualityMap O V hV (k + 1)))
    (mv.comm_i k) (mv.comm_j k) (mv.comm_δ k) (mv.comm_i (k + 1))
    (mv.exactC_j k) (mv.exactC_δ k) (mv.exactC_i k)
    (mv.exactH_j k) (mv.exactH_δ k) (mv.exactH_i k)
    (hDUV k) (prodMap_bijective (hDU k) (hDV k))
    (hDUV (k + 1)) (prodMap_bijective (hDU (k + 1)) (hDV (k + 1)))

private lemma dualityMap_bijective_congr {M : Type} [TopologicalSpace M] {d : ℕ}
    (O : Mod2OrientationSystem M d) {U V : Set M} (hEq : U = V) (hU : IsOpen U) (hV : IsOpen V)
    {k : ℕ} (h : Function.Bijective (dualityMap O U hU k)) :
    Function.Bijective (dualityMap O V hV k) := by
  subst hEq; exact h

/-- **Finite-Cover Induction (Hatcher Theorem 3.26, Case 2):** if `dualityMap O` is bijective
on every nonempty finite intersection of a finite family `{U_i}_{i ∈ s}` of open sets, and
Mayer–Vietoris duality data holds for open pairs, then `dualityMap O` is bijective on
`⋃ i ∈ s, U_i`. -/
theorem dualityMap_biUnion_bijective {M : Type} [TopologicalSpace M] {d : ℕ}
    (O : Mod2OrientationSystem M d)
    (hMV : ∀ (U V : Set M) (hU : IsOpen U) (hV : IsOpen V), Nonempty (MVDualityData O U V hU hV)) :
    ∀ (n : ℕ) {ι : Type*} [DecidableEq ι] (s : Finset ι) (_hs : s.card = n)
      (U : ι → Set M) (hU : ∀ i ∈ s, IsOpen (U i))
      (_hInter : ∀ (t : Finset ι) (ht : t ⊆ s), t.Nonempty →
        ∀ k, Function.Bijective (dualityMap O (⋂ i ∈ t, U i)
          (isOpen_biInter_finset fun i hi => hU i (ht hi)) k)) (k : ℕ),
      Function.Bijective (dualityMap O (⋃ i ∈ s, U i)
        (isOpen_biUnion fun i hi => hU i hi) k) := by
  intro n
  induction n with
  | zero =>
    intro ι _ s hs U hU _ k
    have hemp : s = ∅ := Finset.card_eq_zero.mp hs
    have hEq : (∅ : Set M) = ⋃ i ∈ s, U i := by simp [hemp]
    exact dualityMap_bijective_congr O hEq isOpen_empty _ (dualityMap_empty_bijective O k)
  | succ m ih =>
    intro ι _ s hs U hU hInter k
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨a, ha⟩
    let s' := s.erase a
    have hs' : s'.card = m := by rw [Finset.card_erase_of_mem ha, hs]; omega
    have hs'sub : s' ⊆ s := Finset.erase_subset a s
    have hUs' : ∀ i ∈ s', IsOpen (U i) := fun i hi => hU i (hs'sub hi)
    have hU' : ∀ i ∈ s', IsOpen (U a ∩ U i) := fun i hi => (hU a ha).inter (hUs' i hi)
    have hD_a : ∀ j, Function.Bijective (dualityMap O (U a) (hU a ha) j) := fun j => by
      have hEq : (⋂ i ∈ ({a} : Finset ι), U i) = U a := by simp
      exact dualityMap_bijective_congr O hEq _ _
        (hInter {a} (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a) j)
    have hD_s' : ∀ j, Function.Bijective
        (dualityMap O (⋃ i ∈ s', U i) (isOpen_biUnion hUs') j) := fun j =>
      ih s' hs' U hUs' (fun t ht htn j' => hInter t (ht.trans hs'sub) htn j') j
    have hD_inter : ∀ j, Function.Bijective
        (dualityMap O (U a ∩ ⋃ i ∈ s', U i) ((hU a ha).inter (isOpen_biUnion hUs')) j) := fun j => by
      have hEq : (⋃ i ∈ s', (U a ∩ U i)) = U a ∩ ⋃ i ∈ s', U i := by
        ext x; simp [Set.mem_iUnion, exists_and_left]
      refine dualityMap_bijective_congr O hEq (isOpen_biUnion hU') _ ?_
      refine ih s' hs' (fun i => U a ∩ U i) hU' (fun t ht htn j' => ?_) j
      have hEqT : (⋂ i ∈ insert a t, U i) = ⋂ i ∈ t, (U a ∩ U i) := by
        ext x; simp only [Set.mem_iInter, Finset.mem_insert]
        constructor
        · intro h i hi; exact ⟨h a (Or.inl rfl), h i (Or.inr hi)⟩
        · rintro h i (rfl | hi)
          · rcases htn with ⟨b, hb⟩; exact (h b hb).1
          · exact (h i hi).2
      exact dualityMap_bijective_congr O hEqT _ _
        (hInter (insert a t) (Finset.insert_subset_iff.mpr ⟨ha, ht.trans hs'sub⟩)
          (Finset.insert_nonempty a t) j')
    have hEqU : (U a ∪ ⋃ i ∈ s', U i) = ⋃ i ∈ s, U i := by
      ext x; simp only [Set.mem_union, Set.mem_iUnion, s', Finset.mem_erase]
      constructor
      · rintro (hx | ⟨i, ⟨_, hi⟩, hxi⟩)
        · exact ⟨a, ha, hx⟩
        · exact ⟨i, hi, hxi⟩
      · rintro ⟨i, hi, hxi⟩
        by_cases hia : i = a
        · subst hia; exact Or.inl hxi
        · exact Or.inr ⟨i, ⟨hia, hi⟩, hxi⟩
    obtain ⟨mv⟩ := hMV (U a) (⋃ i ∈ s', U i) (hU a ha) (isOpen_biUnion hUs')
    exact dualityMap_bijective_congr O hEqU _ _
      (dualityMap_union_bijective O (hU a ha) (isOpen_biUnion hUs') mv hD_a hD_s' hD_inter k)

/-! ### 3. Euclidean Convex-Open Base Case -/

/-- Equivalence identifying `ZHomology X ((d : ℤ) - k)` with `topHomology X (d - k)` for `k ≤ d`. -/
noncomputable def zHomologySubEquiv (X : Type) [TopologicalSpace X] {d k : ℕ} (hk : k ≤ d) :
    ZHomology X ((d : ℤ) - k) ≃ₗ[ZMod 2] topHomology X (d - k) :=
  (show ((d : ℤ) - k) = ((d - k : ℕ) : ℤ) by omega).symm ▸ zHomologyOfNatEquiv X (d - k)

/-- Unconditional degree-`0` homology of any nonempty convex subset `U ⊆ ℝ^d`:
`H_0(U; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂`. -/
noncomputable def topHomology_convex_zero_equiv {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ U) (hne : U.Nonempty) :
    topHomology U 0 ≃ₗ[ZMod 2] ZMod 2 :=
  (isoToLinearEquiv (singularHomologyIsoMathlib (TopCat.of U) 0)).trans
    (HMod2ZeroEquivOfContractible (convex_isContractible hconv hne.some_mem))

/-- Unconditional positive-degree homology vanishing of any nonempty convex subset `U ⊆ ℝ^d`:
`H_{m+1}(U; 𝔽₂) = 0`. -/
theorem topHomology_convex_succ_subsingleton {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ U) (hne : U.Nonempty) (m : ℕ) :
    Subsingleton (topHomology U (m + 1)) := by
  have := HMod2SubsingletonOfContractible (convex_isContractible hconv hne.some_mem)
    (Nat.succ_ne_zero m)
  exact (isoToLinearEquiv (singularHomologyIsoMathlib (TopCat.of U) (m + 1))).injective.subsingleton

/-- Any nonzero `𝔽₂`-linear map between 1-dimensional `𝔽₂`-vector spaces is bijective. -/
lemma bijective_of_ne_zero_f2 {V W : Type*} [AddCommMonoid V] [Module (ZMod 2) V]
    [AddCommMonoid W] [Module (ZMod 2) W]
    (eV : V ≃ₗ[ZMod 2] ZMod 2) (eW : W ≃ₗ[ZMod 2] ZMod 2)
    (f : V →ₗ[ZMod 2] W) {v : V} (hv : f v ≠ 0) : Function.Bijective f := by
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a => by revert a; decide
  have hv1 : eV v = 1 := (h2 (eV v)).resolve_left fun h0 => by
    have : v = 0 := eV.injective (by simpa using h0)
    rw [this, map_zero] at hv; exact hv rfl
  have hfv1 : eW (f v) = 1 := (h2 (eW (f v))).resolve_left fun h0 =>
    hv (eW.injective (by simpa using h0))
  have hfeq : ∀ x : V, eW (f x) = eV x := fun x => by
    rcases h2 (eV x) with h0 | h1
    · have hx : x = 0 := eV.injective (by simpa using h0)
      rw [hx, map_zero, map_zero, map_zero]
    · have hx : x = v := eV.injective (by rw [h1, hv1])
      rw [hx, hfv1, hv1]
  refine ⟨fun x₁ x₂ h => eV.injective (by rw [← hfeq x₁, ← hfeq x₂, h]),
    fun y => ⟨eV.symm (eW y), eW.injective (by rw [hfeq, LinearEquiv.apply_symm_apply])⟩⟩

/-- **Euclidean Convex-Open Base Case (Hatcher Theorem 3.26, Case 1):** on any nonempty convex
open subset `U ⊆ ℝ^d`, if `H^d_c(U; 𝔽₂) ≃ₗ 𝔽₂` is generated by a class `[α_d]` pairing
nontrivially `⟨α_d, μ_{U, K}⟩ = 1` and `H^k_c(U; 𝔽₂) = 0` for `k ≠ d`, then `dualityMap O U hU k`
is bijective for ALL `k : ℕ`. -/
theorem dualityMap_convexOpen_bijective {d : ℕ}
    (O : Mod2OrientationSystem (EuclideanSpace ℝ (Fin d)) d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U) (hne : U.Nonempty)
    (eTop : CompactCohomology U d ≃ₗ[ZMod 2] ZMod 2)
    (K : CompactIn U) (α : topRelCohomology U (uCompl U K) d)
    (hpair : relKronecker (topSSet U) (subspaceSubcomplex U (uCompl U K)) d α (O.fundClass U hU K) = 1)
    (hvan : ∀ k, k ≠ d → Subsingleton (CompactCohomology U k)) (k : ℕ) :
    Function.Bijective (dualityMap O U hU k) := by
  by_cases hkd : k = d
  · subst hkd
    let eDeg : ZHomology U ((k : ℤ) - k) ≃ₗ[ZMod 2] topHomology U 0 :=
      (zHomologySubEquiv U (le_refl k)).trans (homologyCast (topSSet U) (Nat.sub_self k))
    let eH0 : ZHomology U ((k : ℤ) - k) ≃ₗ[ZMod 2] ZMod 2 :=
      eDeg.trans (topHomology_convex_zero_equiv hconv hne)
    refine bijective_of_ne_zero_f2 eTop eH0 (dualityMap O U hU k)
      (v := compactCohomologyOf U k K α) ?_
    intro h0
    have hD0 : relCapRel (topSSet U) (subspaceSubcomplex U (uCompl U K))
        (relHomologyCast (topSSet U) (subspaceSubcomplex U (uCompl U K))
          (Nat.sub_add_cancel (le_refl k)).symm (O.fundClass U hU K)) α = 0 := by
      have h1 : zHomologySubEquiv U (le_refl k)
          (dualityMap O U hU k (compactCohomologyOf U k K α)) = 0 := by rw [h0, map_zero]
      have h2 : zHomologySubEquiv U (le_refl k)
          (dualityMap O U hU k (compactCohomologyOf U k K α)) =
          relCapRel (topSSet U) (subspaceSubcomplex U (uCompl U K))
            (relHomologyCast (topSSet U) (subspaceSubcomplex U (uCompl U K))
              (Nat.sub_add_cancel (le_refl k)).symm (O.fundClass U hU K)) α := by
        simp only [dualityMap, le_refl, ↓reduceDIte, LinearMap.comp_apply,
          compactCohomologyLift, compactCohomologyOf, Module.DirectLimit.lift_of]
        exact LinearEquiv.apply_symm_apply (zHomologySubEquiv U (le_refl k)) _
      rw [← h2]; exact h1
    have hD0' : relCapRel (topSSet U) (subspaceSubcomplex U (uCompl U K))
        (relHomologyCast (topSSet U) (subspaceSubcomplex U (uCompl U K))
          (Nat.zero_add k).symm (O.fundClass U hU K)) α = 0 := by
      have hcast := congrArg (homologyCast (topSSet U) (Nat.sub_self k)) hD0
      rw [map_zero] at hcast
      have hswap : ∀ (m : ℕ) (hm : m = 0) (z : topRelHomology U (uCompl U K) (m + k)),
          homologyCast (topSSet U) hm (relCapRel _ _ z α) =
            relCapRel _ _ (relHomologyCast _ _ (congrArg (· + k) hm) z) α := by
        rintro _ rfl _; rfl
      rw [hswap _ (Nat.sub_self k)] at hcast
      have htr : relHomologyCast (topSSet U) (subspaceSubcomplex U (uCompl U K))
          (congrArg (· + k) (Nat.sub_self k))
          (relHomologyCast _ _ (Nat.sub_add_cancel (le_refl k)).symm (O.fundClass U hU K)) =
          relHomologyCast _ _ (Nat.zero_add k).symm (O.fundClass U hU K) := by
        have hc : ∀ (a b c : ℕ) (h₁ : a = b) (h₂ : b = c)
            (w : topRelHomology U (uCompl U K) a),
            relHomologyCast _ _ h₂ (relHomologyCast _ _ h₁ w) =
              relHomologyCast _ _ (h₁.trans h₂) w := by rintro _ _ _ rfl rfl _; rfl
        exact hc _ _ _ _ _ _
      rw [htr] at hcast; exact hcast
    have hkr := congrArg (homologyKronecker (topSSet U) 0 (cohomologyOne (topSSet U))) hD0'
    rw [map_zero, kronecker_relCapRel] at hkr
    have hcup : relKronecker (topSSet U) (subspaceSubcomplex U (uCompl U K)) (0 + k)
        (cupRelRight (topSSet U) (subspaceSubcomplex U (uCompl U K))
          (cohomologyOne (topSSet U)) α)
        (relHomologyCast (topSSet U) (subspaceSubcomplex U (uCompl U K))
          (Nat.zero_add k).symm (O.fundClass U hU K)) =
        relKronecker (topSSet U) (subspaceSubcomplex U (uCompl U K)) k α (O.fundClass U hU K) := by
      refine Quotient.inductionOn' α (fun α => ?_)
      refine Quotient.inductionOn' (O.fundClass U hU K) (fun z => ?_)
      change relKronecker _ _ (0 + k) _ (relHomologyCast _ _ (Nat.zero_add k).symm
        (relHomologyMk _ _ k z)) = _
      rw [relHomologyCast_mk]
      change kronecker (topSSet U) (0 + k) (cochainCup _ (cochainOne _) α.1)
        (chainCast _ (Nat.zero_add k).symm z.1) = kronecker (topSSet U) k α.1 z.1
      rw [kronecker_chainCast]
      have hL := cochainCup_one_left (topSSet U) α.1
      simpa using congrArg (fun c => kronecker (topSSet U) k c z.1) hL
    rw [hcup, hpair] at hkr
    exact one_ne_zero hkr
  · have hdom : Subsingleton (CompactCohomology U k) := hvan k hkd
    have hcod : Subsingleton (ZHomology U ((d : ℤ) - k)) := by
      by_cases hlt : k < d
      · have hsub : Subsingleton (topHomology U (d - k)) := by
          have heq : d - k = (d - k - 1) + 1 := by omega
          have := topHomology_convex_succ_subsingleton hconv hne (d - k - 1)
          exact (homologyCast (topSSet U) heq).injective.subsingleton
        exact (zHomologySubEquiv U (le_of_lt hlt)).injective.subsingleton
      · have hInt : ((d : ℤ) - k) = Int.negSucc (k - d - 1) := by omega
        rw [hInt]; exact zHomologyNeg_subsingleton U (k - d - 1)
    exact ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩

/-! ### 4. Closed-Manifold Poincaré Duality and Cup-Product Nondegeneracy -/

private lemma topRelCapRel_empty_eq_cap (X : Type) [TopologicalSpace X] {p q : ℕ}
    (z : topRelHomology X ∅ (p + q)) (α : topRelCohomology X ∅ q) :
    relCapRel (topSSet X) (subspaceSubcomplex X ∅) z α =
      cap (topSSet X) (topRelHomologyEmptyEquiv X (p + q) z)
        (topRelCohomologyEmptyEquiv X q α) :=
  Quotient.inductionOn' z fun _ => Quotient.inductionOn' α fun _ => rfl

/-- On a compact space `M`, the compactly supported duality map `dualityMap O Set.univ`
agrees with the ordinary cap product `α ↦ [M] ∩ α`. -/
theorem dualityMap_univ_eq_cap {M : Type} [TopologicalSpace M] [CompactSpace M] {d : ℕ}
    (O : Mod2OrientationSystem M d) {k : ℕ} (hk : k ≤ d) (α : topCohomology M k) :
    topHomologyEquivOfHomeomorph (Homeomorph.Set.univ M) (d - k)
      (zHomologySubEquiv (Set.univ : Set M) hk
        (dualityMap O Set.univ isOpen_univ k ((compactCohomologyUnivEquiv M k).symm α))) =
      cap (topSSet M) (homologyCast (topSSet M) (Nat.sub_add_cancel hk).symm (globalFundClass O)) α := by
  have huEmpty : uCompl (Set.univ : Set M) (univCompact M) = ∅ := by
    ext x; simp [uCompl, univCompact]
  let eU := Homeomorph.Set.univ M
  let α₀ : topRelCohomology (Set.univ : Set M) ∅ k :=
    (topRelCohomologyEmptyEquiv (Set.univ : Set M) k).symm
      ((topCohomologyEquivOfHomeomorph eU k).symm α)
  have hsymm : (compactCohomologyUnivEquiv M k).symm α =
      compactCohomologyOf Set.univ k (univCompact M) (huEmpty.symm ▸ α₀) := by
    apply (compactCohomologyUnivEquiv M k).injective
    rw [LinearEquiv.apply_symm_apply]
    have heval : compactCohomologyUnivEquiv M k
        (compactCohomologyOf Set.univ k (univCompact M) (huEmpty.symm ▸ α₀)) =
        topCohomologyEquivOfHomeomorph eU k
          ((huEmpty.symm ▸ topRelCohomologyEmptyEquiv (Set.univ : Set M) k) (huEmpty.symm ▸ α₀)) := by
      simp only [compactCohomologyUnivEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofLinearMap,
        compactCohomologyLift, compactCohomologyOf, Module.DirectLimit.lift_of]
      exact congrArg (fun x => topCohomologyEquivOfHomeomorph eU k
        ((huEmpty.symm ▸ topRelCohomologyEmptyEquiv (Set.univ : Set M) k) x))
        (topRelCohomologyMap_id (Set.univ : Set M) (uCompl Set.univ (univCompact M)) k _)
    rw [heval]
    have htr : ∀ (A : Set (Set.univ : Set M)) (hA : A = ∅)
        (β : topRelCohomology (Set.univ : Set M) ∅ k),
        (hA.symm ▸ topRelCohomologyEmptyEquiv (Set.univ : Set M) k) (hA.symm ▸ β) =
          topRelCohomologyEmptyEquiv (Set.univ : Set M) k β := by rintro _ rfl _; rfl
    rw [htr _ huEmpty, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [hsymm]
  have hdu : zHomologySubEquiv (Set.univ : Set M) hk
      (dualityMap O Set.univ isOpen_univ k
        (compactCohomologyOf Set.univ k (univCompact M) (huEmpty.symm ▸ α₀))) =
      relCapRel (topSSet (Set.univ : Set M))
        (subspaceSubcomplex (Set.univ : Set M) (uCompl Set.univ (univCompact M)))
        (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm
          (O.fundClass Set.univ isOpen_univ (univCompact M))) (huEmpty.symm ▸ α₀) := by
    simp only [dualityMap, hk, ↓reduceDIte, LinearMap.comp_apply, compactCohomologyLift,
      compactCohomologyOf, Module.DirectLimit.lift_of]
    exact LinearEquiv.apply_symm_apply (zHomologySubEquiv (Set.univ : Set M) hk) _
  rw [hdu]
  have hrelEq : relCapRel (topSSet (Set.univ : Set M))
      (subspaceSubcomplex (Set.univ : Set M) (uCompl Set.univ (univCompact M)))
      (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm
        (O.fundClass Set.univ isOpen_univ (univCompact M))) (huEmpty.symm ▸ α₀) =
      cap (topSSet (Set.univ : Set M))
        (homologyCast (topSSet (Set.univ : Set M)) (Nat.sub_add_cancel hk).symm
          (topRelHomologyEmptyEquiv (Set.univ : Set M) d
            (huEmpty ▸ O.fundClass Set.univ isOpen_univ (univCompact M))))
        ((topCohomologyEquivOfHomeomorph eU k).symm α) := by
    have hcastEmpty : ∀ (A : Set (Set.univ : Set M)) (hA : A = ∅)
        (z : topRelHomology (Set.univ : Set M) A d)
        (β : topRelCohomology (Set.univ : Set M) ∅ k),
        relCapRel (topSSet (Set.univ : Set M)) (subspaceSubcomplex (Set.univ : Set M) A)
          (relHomologyCast _ _ (Nat.sub_add_cancel hk).symm z) (hA.symm ▸ β) =
        cap (topSSet (Set.univ : Set M))
          (homologyCast (topSSet (Set.univ : Set M)) (Nat.sub_add_cancel hk).symm
            (topRelHomologyEmptyEquiv (Set.univ : Set M) d (hA ▸ z)))
          (topRelCohomologyEmptyEquiv (Set.univ : Set M) k β) := by
      rintro _ rfl z β
      rw [topRelCapRel_empty_eq_cap]; congr 2
      have hc : ∀ (m : ℕ) (heq : d = m) (z : topRelHomology (Set.univ : Set M) ∅ d),
          topRelHomologyEmptyEquiv (Set.univ : Set M) m (relHomologyCast _ _ heq z) =
            homologyCast (topSSet (Set.univ : Set M)) heq
              (topRelHomologyEmptyEquiv (Set.univ : Set M) d z) := by rintro _ rfl _; rfl
      exact hc _ _ z
    rw [hcastEmpty _ huEmpty, LinearEquiv.apply_symm_apply]
  rw [hrelEq]
  let ef : C((Set.univ : Set M), M) := ⟨eU, eU.continuous⟩
  have hnat := homologyMap_cap (topSSetMap ef)
    (homologyCast (topSSet (Set.univ : Set M)) (Nat.sub_add_cancel hk).symm
      (topRelHomologyEmptyEquiv (Set.univ : Set M) d
        (huEmpty ▸ O.fundClass Set.univ isOpen_univ (univCompact M)))) α
  change homologyMap (topSSetMap ef) (d - k)
    (cap (topSSet (Set.univ : Set M)) _ (cohomologyMap (topSSetMap ef) k α)) = _
  rw [hnat]
  have hcastH : ∀ (m : ℕ) (heq : d = m) (z : topHomology (Set.univ : Set M) d),
      homologyMap (topSSetMap ef) m (homologyCast _ heq z) =
        homologyCast _ heq (homologyMap (topSSetMap ef) d z) := by rintro _ rfl _; rfl
  exact congrArg (fun z => cap (topSSet M) z α) (hcastH _ _ _)

/-- **Closed-Manifold Poincaré Duality Isomorphism (`H^k(M; 𝔽₂) ≃ₗ H_{d-k}(M; 𝔽₂)`):**
whenever `dualityMap O Set.univ` is bijective (e.g. from `dualityMap_biUnion_bijective` on a
finite cover), cap product with `[M] = globalFundClass O` is a linear equivalence. -/
noncomputable def poincareDualityEquiv {M : Type} [TopologicalSpace M] [CompactSpace M] {d : ℕ}
    (O : Mod2OrientationSystem M d)
    (hPD : ∀ k, Function.Bijective (dualityMap O Set.univ isOpen_univ k))
    {k : ℕ} (hk : k ≤ d) :
    topCohomology M k ≃ₗ[ZMod 2] topHomology M (d - k) := by
  let f : topCohomology M k →ₗ[ZMod 2] topHomology M (d - k) :=
    cap (topSSet M) (homologyCast (topSSet M) (Nat.sub_add_cancel hk).symm (globalFundClass O))
  have hbij : Function.Bijective f := by
    let eH := topHomologyEquivOfHomeomorph (Homeomorph.Set.univ M) (d - k)
    let eDeg := zHomologySubEquiv (Set.univ : Set M) hk
    have hcomp : (f : topCohomology M k → topHomology M (d - k)) =
        eH ∘ eDeg ∘ dualityMap O Set.univ isOpen_univ k ∘ (compactCohomologyUnivEquiv M k).symm :=
      funext fun α => (dualityMap_univ_eq_cap O hk α).symm
    rw [hcomp]
    exact eH.bijective.comp (eDeg.bijective.comp
      ((hPD k).comp (compactCohomologyUnivEquiv M k).symm.bijective))
  exact LinearEquiv.ofBijective f hbij

@[simp]
lemma poincareDualityEquiv_apply {M : Type} [TopologicalSpace M] [CompactSpace M] {d : ℕ}
    (O : Mod2OrientationSystem M d)
    (hPD : ∀ k, Function.Bijective (dualityMap O Set.univ isOpen_univ k))
    {k : ℕ} (hk : k ≤ d) (α : topCohomology M k) :
    poincareDualityEquiv O hPD hk α =
      cap (topSSet M) (homologyCast (topSSet M) (Nat.sub_add_cancel hk).symm (globalFundClass O)) α :=
  rfl

/-- Above dimension `d`, `H^k(M; 𝔽₂) = 0`. -/
theorem poincareDuality_above_dim {M : Type} [TopologicalSpace M] [CompactSpace M] {d : ℕ}
    (O : Mod2OrientationSystem M d)
    (hPD : ∀ k, Function.Bijective (dualityMap O Set.univ isOpen_univ k))
    {k : ℕ} (hk : d < k) : Subsingleton (topCohomology M k) := by
  have hInt : ((d : ℤ) - k) = Int.negSucc (k - d - 1) := by omega
  have hsub : Subsingleton (ZHomology (Set.univ : Set M) ((d : ℤ) - k)) := by
    rw [hInt]; exact zHomologyNeg_subsingleton _ _
  exact ((hPD k).1.comp (compactCohomologyUnivEquiv M k).symm.injective).subsingleton

/-- **Poincaré Duality Cup-Product Nondegeneracy (conditional on `hPD`):** if
`dualityMap O Set.univ` is bijective in every degree and `⟨x ⌣ y, [M]⟩ = 0` for all
`y ∈ H^{d - k}(M; 𝔽₂)`, then `x = 0` in `H^k(M; 𝔽₂)`. -/
theorem poincare_duality_cup_nondeg {M : Type} [TopologicalSpace M] [CompactSpace M] {d : ℕ}
    (O : Mod2OrientationSystem M d)
    (hPD : ∀ k, Function.Bijective (dualityMap O Set.univ isOpen_univ k))
    {k : ℕ} (hk : k ≤ d) (x : topCohomology M k)
    (hzero : ∀ y : topCohomology M (d - k),
      homologyKronecker (topSSet M) (k + (d - k)) (cup (topSSet M) x y)
        (homologyCast (topSSet M) (Nat.add_sub_of_le hk).symm (globalFundClass O)) = 0) :
    x = 0 := by
  apply kronecker_injective (topSSet M) k
  rw [map_zero]
  refine LinearMap.ext fun z => ?_
  have hsub : d - k ≤ d := Nat.sub_le d k
  have hdk : d - (d - k) = k := Nat.sub_sub_self hk
  obtain ⟨y, hy⟩ := (poincareDualityEquiv O hPD hsub).surjective
    (homologyCast (topSSet M) hdk.symm z)
  have hz : cap (topSSet M)
      (homologyCast (topSSet M) (Nat.add_sub_of_le hk).symm (globalFundClass O)) y = z := by
    have h1 := congrArg (homologyCast (topSSet M) hdk) hy
    simp only [poincareDualityEquiv_apply] at h1
    have hcast : ∀ (m : ℕ) (heq : m = k) (w : topHomology M (m + (d - k))),
        homologyCast (topSSet M) heq (cap (topSSet M) w y) =
          cap (topSSet M) (homologyCast (topSSet M) (congrArg (· + (d - k)) heq) w) y := by
      rintro _ rfl _; rfl
    rw [hcast _ hdk] at h1
    have htrans : homologyCast (topSSet M) (congrArg (· + (d - k)) hdk)
        (homologyCast (topSSet M) (Nat.sub_add_cancel hsub).symm (globalFundClass O)) =
        homologyCast (topSSet M) (Nat.add_sub_of_le hk).symm (globalFundClass O) := by
      have hcomp : ∀ (a b c : ℕ) (h₁ : a = b) (h₂ : b = c) (w : topHomology M a),
          homologyCast (topSSet M) h₂ (homologyCast (topSSet M) h₁ w) =
            homologyCast (topSSet M) (h₁.trans h₂) w := by rintro _ _ _ rfl rfl _; rfl
      exact hcomp _ _ _ _ _ _
    rw [htrans] at h1
    have hid : ∀ (m : ℕ) (heq : m = k),
        homologyCast (topSSet M) heq (homologyCast (topSSet M) heq.symm z) = z := by
      rintro _ rfl; rfl
    rw [hid _ hdk] at h1; exact h1
  rw [← hz, kronecker_cap, hzero y]; rfl

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
