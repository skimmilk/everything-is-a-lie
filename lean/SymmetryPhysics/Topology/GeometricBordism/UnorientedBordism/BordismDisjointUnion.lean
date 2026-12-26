/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.PontryaginBordismCore
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.CompactCohomology

/-!
# Disjoint-Union Cohomology Isomorphism and Additivity of Stiefel–Whitney Numbers

For any topological spaces `X` and `Y`, this module proves that the inclusions `Sum.inl : X → X ⊕ Y`
and `Sum.inr : Y → X ⊕ Y` induce a mod-2 singular cohomology isomorphism
`topCohomology (X ⊕ Y) k ≃ₗ[ZMod 2] topCohomology X k × topCohomology Y k` preserving the unit,
graded cup product, and Steenrod squares `Sq^k`, and deduces the disjoint-union additivity of Wu
classes, Stiefel–Whitney classes, and Stiefel–Whitney numbers.

## Main Definitions and Theorems

1. **Simplex and cohomology decomposition:** `topSSetSumEquiv`, `topCochainSumEquiv`,
   `topCohomologySumEquiv`, `topCohomologySumEquiv_one`, `topCohomologySumEquiv_cup`, and
   `topCohomologySumEquiv_ssetSq`.
2. **Wu and Stiefel–Whitney additivity:** `sumFundClass`, `isWuClass_sum_of_components`,
   `isWuClass_sum_fst`, `isWuClass_sum_snd`, `swOfWu_sum`, and `swNumber_sum_add`.
3. **Non-vacuous sanity check:** `punitSum_swNumber_sanity` on `PUnit ⊕ PUnit` (`1 + 1 = 0`).
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginBordism

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open scoped BigOperators

section DisjointUnion

variable (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]

/-- Continuous inclusion `X → X ⊕ Y`. -/
def sumInl : C(X, X ⊕ Y) := ⟨Sum.inl, continuous_inl⟩

/-- Continuous inclusion `Y → X ⊕ Y`. -/
def sumInr : C(Y, X ⊕ Y) := ⟨Sum.inr, continuous_inr⟩

private lemma stdSimplex_line_mem {n : ℕ} (x y : stdSimplex ℝ (Fin (n + 1))) (t : unitInterval) :
    (fun i => (1 - (t : ℝ)) * x.1 i + (t : ℝ) * y.1 i) ∈ stdSimplex ℝ (Fin (n + 1)) := by
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (x.2.1 i))
    (mul_nonneg t.2.1 (y.2.1 i)), ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, x.2.2, y.2.2]; ring

private lemma stdSimplex_sum_dichotomy {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), X ⊕ Y)) :
    (∀ t, f t ∈ Set.range (Sum.inl : X → X ⊕ Y)) ∨
      (∀ t, f t ∈ Set.range (Sum.inr : Y → X ⊕ Y)) := by
  have hstep : ∀ (x y : stdSimplex ℝ (Fin (n + 1))) (U : Set (X ⊕ Y)),
      IsClopen U → f x ∈ U → f y ∈ U := fun x y U hU hfx => by
    let γ : unitInterval → stdSimplex ℝ (Fin (n + 1)) :=
      fun t => ⟨fun i => (1 - (t : ℝ)) * x.1 i + (t : ℝ) * y.1 i, stdSimplex_line_mem x y t⟩
    have hγ : Continuous γ := Continuous.subtype_mk (continuous_pi fun i =>
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)) _
    have hclop : IsClopen ((f ∘ γ) ⁻¹' U) :=
      ⟨hU.1.preimage (f.continuous.comp hγ), hU.2.preimage (f.continuous.comp hγ)⟩
    have h0 : (0 : unitInterval) ∈ (f ∘ γ) ⁻¹' U := by
      have hγ0 : γ 0 = x := Subtype.ext (funext fun i => by simp [γ])
      simpa [Set.mem_preimage, hγ0] using hfx
    have huniv : (f ∘ γ) ⁻¹' U = Set.univ :=
      (isClopen_iff.mp hclop).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h0⟩)
    have h1 : (1 : unitInterval) ∈ (f ∘ γ) ⁻¹' U := by rw [huniv]; trivial
    have hγ1 : γ 1 = y := Subtype.ext (funext fun i => by simp [γ])
    simpa [Set.mem_preimage, hγ1] using h1
  cases h0 : f (stdSimplexZeroVertex n) with
  | inl x₀ =>
    exact Or.inl fun t =>
      hstep (stdSimplexZeroVertex n) t _ ⟨isClosed_range_inl, isOpen_range_inl⟩ ⟨x₀, h0.symm⟩
  | inr y₀ =>
    exact Or.inr fun t =>
      hstep (stdSimplexZeroVertex n) t _ ⟨isClosed_range_inr, isOpen_range_inr⟩ ⟨y₀, h0.symm⟩

private lemma topSSetMap_sumInl_injective (n : ℕ) :
    Function.Injective ((topSSetMap (sumInl X Y)).app (op ⦋n⦌)) := fun _ _ h =>
  ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).injective <| ContinuousMap.ext fun t =>
    Sum.inl_injective (congrArg (fun τ => ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋n⦌) τ) t) h)

private lemma topSSetMap_sumInr_injective (n : ℕ) :
    Function.Injective ((topSSetMap (sumInr X Y)).app (op ⦋n⦌)) := fun _ _ h =>
  ((TopCat.of Y).toSSetObjEquiv (op ⦋n⦌)).injective <| ContinuousMap.ext fun t =>
    Sum.inr_injective (congrArg (fun τ => ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋n⦌) τ) t) h)

private lemma topSSetMap_sumInl_ne_sumInr (n : ℕ)
    (σ : (topSSet X) _⦋n⦌) (τ : (topSSet Y) _⦋n⦌) :
    (topSSetMap (sumInl X Y)).app (op ⦋n⦌) σ ≠ (topSSetMap (sumInr X Y)).app (op ⦋n⦌) τ := fun h =>
  Sum.inl_ne_inr <| congrArg
    (fun s => ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋n⦌) s) (stdSimplexZeroVertex n)) h

/-- Every singular `n`-simplex in `X ⊕ Y` factors uniquely through `X` or `Y`. -/
noncomputable def topSSetSumEquiv (n : ℕ) :
    ((topSSet X) _⦋n⦌) ⊕ ((topSSet Y) _⦋n⦌) ≃ (topSSet (X ⊕ Y)) _⦋n⦌ :=
  Equiv.ofBijective
    (Sum.elim ((topSSetMap (sumInl X Y)).app (op ⦋n⦌)) ((topSSetMap (sumInr X Y)).app (op ⦋n⦌)))
    ⟨by
      rintro (σ₁ | τ₁) (σ₂ | τ₂) h
      · exact congrArg Sum.inl (topSSetMap_sumInl_injective X Y n h)
      · exact absurd h (topSSetMap_sumInl_ne_sumInr X Y n σ₁ τ₂)
      · exact absurd h.symm (topSSetMap_sumInl_ne_sumInr X Y n σ₂ τ₁)
      · exact congrArg Sum.inr (topSSetMap_sumInr_injective X Y n h),
     by
      intro σ
      let f : C(stdSimplex ℝ (Fin (n + 1)), X ⊕ Y) :=
        (TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋n⦌) σ
      rcases stdSimplex_sum_dichotomy X Y f with hL | hR
      · let g : stdSimplex ℝ (Fin (n + 1)) → X := fun t => Classical.choose (hL t)
        have hg_cont : Continuous g := Topology.IsOpenEmbedding.inl.isInducing.continuous_iff.mpr
          (by rw [show Sum.inl ∘ g = f from funext fun t => Classical.choose_spec (hL t)]; exact f.continuous)
        refine ⟨Sum.inl (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm ⟨g, hg_cont⟩),
          ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋n⦌)).injective <| ContinuousMap.ext fun t =>
            Classical.choose_spec (hL t)⟩
      · let g : stdSimplex ℝ (Fin (n + 1)) → Y := fun t => Classical.choose (hR t)
        have hg_cont : Continuous g := Topology.IsOpenEmbedding.inr.isInducing.continuous_iff.mpr
          (by rw [show Sum.inr ∘ g = f from funext fun t => Classical.choose_spec (hR t)]; exact f.continuous)
        refine ⟨Sum.inr (((TopCat.of Y).toSSetObjEquiv (op ⦋n⦌)).symm ⟨g, hg_cont⟩),
          ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋n⦌)).injective <| ContinuousMap.ext fun t =>
            Classical.choose_spec (hR t)⟩⟩

/-- Cochain decomposition `C^n(X ⊕ Y; 𝔽₂) ≃ₗ[𝔽₂] C^n(X; 𝔽₂) × C^n(Y; 𝔽₂)`. -/
noncomputable def topCochainSumEquiv (n : ℕ) :
    Mod2Cochain (topSSet (X ⊕ Y)) n ≃ₗ[ZMod 2]
      Mod2Cochain (topSSet X) n × Mod2Cochain (topSSet Y) n where
  toFun α := (cochainMap (topSSetMap (sumInl X Y)) n α, cochainMap (topSSetMap (sumInr X Y)) n α)
  invFun p σ := Sum.elim p.1 p.2 ((topSSetSumEquiv X Y n).symm σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv α := funext fun σ => by
    obtain ⟨s, rfl⟩ := (topSSetSumEquiv X Y n).surjective σ
    change Sum.elim (cochainMap (topSSetMap (sumInl X Y)) n α)
      (cochainMap (topSSetMap (sumInr X Y)) n α)
      ((topSSetSumEquiv X Y n).symm (topSSetSumEquiv X Y n s)) = α (topSSetSumEquiv X Y n s)
    rw [Equiv.symm_apply_apply]; cases s <;> rfl
  right_inv p := Prod.ext
    (funext fun σ => by
      change Sum.elim p.1 p.2 ((topSSetSumEquiv X Y n).symm (topSSetSumEquiv X Y n (Sum.inl σ))) = p.1 σ
      rw [Equiv.symm_apply_apply]; rfl)
    (funext fun τ => by
      change Sum.elim p.1 p.2 ((topSSetSumEquiv X Y n).symm (topSSetSumEquiv X Y n (Sum.inr τ))) = p.2 τ
      rw [Equiv.symm_apply_apply]; rfl)

private lemma topCochainSumEquiv_symm_coboundary (n : ℕ)
    (p : Mod2Cochain (topSSet X) n × Mod2Cochain (topSSet Y) n) :
    coboundary (topSSet (X ⊕ Y)) n ((topCochainSumEquiv X Y n).symm p) =
      (topCochainSumEquiv X Y (n + 1)).symm
        (coboundary (topSSet X) n p.1, coboundary (topSSet Y) n p.2) := by
  apply (topCochainSumEquiv X Y (n + 1)).injective
  rw [LinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · change cochainMap (topSSetMap (sumInl X Y)) (n + 1) _ = coboundary (topSSet X) n p.1
    rw [cochainMap_coboundary,
      show cochainMap (topSSetMap (sumInl X Y)) n ((topCochainSumEquiv X Y n).symm p) = p.1 from
        congrArg Prod.fst ((topCochainSumEquiv X Y n).apply_symm_apply p)]
  · change cochainMap (topSSetMap (sumInr X Y)) (n + 1) _ = coboundary (topSSet Y) n p.2
    rw [cochainMap_coboundary,
      show cochainMap (topSSetMap (sumInr X Y)) n ((topCochainSumEquiv X Y n).symm p) = p.2 from
        congrArg Prod.snd ((topCochainSumEquiv X Y n).apply_symm_apply p)]

private noncomputable def sumCohomologyInl (n : ℕ) :
    topCohomology X n →ₗ[ZMod 2] topCohomology (X ⊕ Y) n :=
  Submodule.mapQ (coboundaries (topSSet X) n) (coboundaries (topSSet (X ⊕ Y)) n)
    (((topCochainSumEquiv X Y n).symm.toLinearMap.comp (LinearMap.inl (ZMod 2) _ _)).restrict
      fun α hα => by
        change coboundary (topSSet (X ⊕ Y)) n ((topCochainSumEquiv X Y n).symm (α, 0)) = 0
        rw [topCochainSumEquiv_symm_coboundary, show coboundary (topSSet X) n α = 0 from hα,
          map_zero]; exact map_zero _)
    (by
      cases n with
      | zero => simp [coboundaries]
      | succ k =>
        rintro _ ⟨β, rfl⟩
        exact ⟨(topCochainSumEquiv X Y k).symm (β, 0), Subtype.ext <| by
          change coboundary (topSSet (X ⊕ Y)) k ((topCochainSumEquiv X Y k).symm (β, 0)) =
            (topCochainSumEquiv X Y (k + 1)).symm (coboundary (topSSet X) k β, 0)
          rw [topCochainSumEquiv_symm_coboundary, map_zero]⟩)

private noncomputable def sumCohomologyInr (n : ℕ) :
    topCohomology Y n →ₗ[ZMod 2] topCohomology (X ⊕ Y) n :=
  Submodule.mapQ (coboundaries (topSSet Y) n) (coboundaries (topSSet (X ⊕ Y)) n)
    (((topCochainSumEquiv X Y n).symm.toLinearMap.comp (LinearMap.inr (ZMod 2) _ _)).restrict
      fun β hβ => by
        change coboundary (topSSet (X ⊕ Y)) n ((topCochainSumEquiv X Y n).symm (0, β)) = 0
        rw [topCochainSumEquiv_symm_coboundary, show coboundary (topSSet Y) n β = 0 from hβ,
          map_zero]; exact map_zero _)
    (by
      cases n with
      | zero => simp [coboundaries]
      | succ k =>
        rintro _ ⟨β, rfl⟩
        exact ⟨(topCochainSumEquiv X Y k).symm (0, β), Subtype.ext <| by
          change coboundary (topSSet (X ⊕ Y)) k ((topCochainSumEquiv X Y k).symm (0, β)) =
            (topCochainSumEquiv X Y (k + 1)).symm (0, coboundary (topSSet Y) k β)
          rw [topCochainSumEquiv_symm_coboundary, map_zero]⟩)

/-- Mod-2 singular cohomology isomorphism for a disjoint union:
`H^k(X ⊕ Y; 𝔽₂) ≃ₗ[𝔽₂] H^k(X; 𝔽₂) × H^k(Y; 𝔽₂)` induced by `(inl^*, inr^*)`. -/
noncomputable def topCohomologySumEquiv (k : ℕ) :
    topCohomology (X ⊕ Y) k ≃ₗ[ZMod 2] topCohomology X k × topCohomology Y k :=
  LinearEquiv.ofLinearMap
    (LinearMap.prod (cohomologyMap (topSSetMap (sumInl X Y)) k)
      (cohomologyMap (topSSetMap (sumInr X Y)) k))
    (LinearMap.coprod (sumCohomologyInl X Y k) (sumCohomologyInr X Y k))
    (LinearMap.ext fun ⟨x, y⟩ => Quotient.inductionOn' x fun α => Quotient.inductionOn' y fun β => by
      have hpair : ((topCochainSumEquiv X Y k).symm (α.1, 0) +
          (topCochainSumEquiv X Y k).symm (0, β.1)) = (topCochainSumEquiv X Y k).symm (α.1, β.1) := by
        rw [← map_add]; congr 1; exact Prod.ext (add_zero _) (zero_add _)
      refine Prod.ext ?_ ?_
      · change cohomologyMap (topSSetMap (sumInl X Y)) k
            (sumCohomologyInl X Y k (cohomologyMk _ k α) +
              sumCohomologyInr X Y k (cohomologyMk _ k β)) = cohomologyMk _ k α
        rw [map_add]; change cohomologyMk _ k _ + cohomologyMk _ k _ = cohomologyMk _ k α
        rw [← map_add]; congr 1; refine Subtype.ext ?_
        change cochainMap (topSSetMap (sumInl X Y)) k ((topCochainSumEquiv X Y k).symm (α.1, 0)) +
          cochainMap (topSSetMap (sumInl X Y)) k ((topCochainSumEquiv X Y k).symm (0, β.1)) = α.1
        rw [← map_add, hpair]
        exact congrArg Prod.fst ((topCochainSumEquiv X Y k).apply_symm_apply (α.1, β.1))
      · change cohomologyMap (topSSetMap (sumInr X Y)) k
            (sumCohomologyInl X Y k (cohomologyMk _ k α) +
              sumCohomologyInr X Y k (cohomologyMk _ k β)) = cohomologyMk _ k β
        rw [map_add]; change cohomologyMk _ k _ + cohomologyMk _ k _ = cohomologyMk _ k β
        rw [← map_add]; congr 1; refine Subtype.ext ?_
        change cochainMap (topSSetMap (sumInr X Y)) k ((topCochainSumEquiv X Y k).symm (α.1, 0)) +
          cochainMap (topSSetMap (sumInr X Y)) k ((topCochainSumEquiv X Y k).symm (0, β.1)) = β.1
        rw [← map_add, hpair]
        exact congrArg Prod.snd ((topCochainSumEquiv X Y k).apply_symm_apply (α.1, β.1)))
    (LinearMap.ext fun x => Quotient.inductionOn' x fun α => by
      change cohomologyMk _ k _ + cohomologyMk _ k _ = cohomologyMk _ k α
      rw [← map_add]; congr 1; refine Subtype.ext ?_
      change (topCochainSumEquiv X Y k).symm (cochainMap (topSSetMap (sumInl X Y)) k α.1, 0) +
        (topCochainSumEquiv X Y k).symm (0, cochainMap (topSSetMap (sumInr X Y)) k α.1) = α.1
      rw [← map_add]
      have hmk : (cochainMap (topSSetMap (sumInl X Y)) k α.1, (0 : Mod2Cochain (topSSet Y) k)) +
          (0, cochainMap (topSSetMap (sumInr X Y)) k α.1) = topCochainSumEquiv X Y k α.1 :=
        Prod.ext (add_zero _) (zero_add _)
      rw [hmk]; exact (topCochainSumEquiv X Y k).symm_apply_apply α.1)

@[simp] lemma topCohomologySumEquiv_apply (k : ℕ) (x : topCohomology (X ⊕ Y) k) :
    topCohomologySumEquiv X Y k x =
      (cohomologyMap (topSSetMap (sumInl X Y)) k x,
       cohomologyMap (topSSetMap (sumInr X Y)) k x) := rfl

lemma cohomologyMap_sumInl_symm (k : ℕ) (x : topCohomology X k) (y : topCohomology Y k) :
    cohomologyMap (topSSetMap (sumInl X Y)) k ((topCohomologySumEquiv X Y k).symm (x, y)) = x :=
  congrArg Prod.fst ((topCohomologySumEquiv X Y k).apply_symm_apply (x, y))

lemma cohomologyMap_sumInr_symm (k : ℕ) (x : topCohomology X k) (y : topCohomology Y k) :
    cohomologyMap (topSSetMap (sumInr X Y)) k ((topCohomologySumEquiv X Y k).symm (x, y)) = y :=
  congrArg Prod.snd ((topCohomologySumEquiv X Y k).apply_symm_apply (x, y))

/-- `topCohomologySumEquiv` preserves the cup-product unit `1`. -/
theorem topCohomologySumEquiv_one :
    topCohomologySumEquiv X Y 0 (cohomologyOne (topSSet (X ⊕ Y))) =
      (cohomologyOne (topSSet X), cohomologyOne (topSSet Y)) := rfl

/-- `topCohomologySumEquiv` preserves the graded cup product. -/
theorem topCohomologySumEquiv_cup {p q : ℕ}
    (x : topCohomology (X ⊕ Y) p) (y : topCohomology (X ⊕ Y) q) :
    topCohomologySumEquiv X Y (p + q) (cup (topSSet (X ⊕ Y)) x y) =
      (cup (topSSet X) (topCohomologySumEquiv X Y p x).1 (topCohomologySumEquiv X Y q y).1,
       cup (topSSet Y) (topCohomologySumEquiv X Y p x).2 (topCohomologySumEquiv X Y q y).2) :=
  Prod.ext (cohomologyMap_cup (topSSetMap (sumInl X Y)) x y)
    (cohomologyMap_cup (topSSetMap (sumInr X Y)) x y)

/-- `topCohomologySumEquiv` commutes with Steenrod squares `Sq^k`. -/
theorem topCohomologySumEquiv_ssetSq (n k : ℕ) (x : topCohomology (X ⊕ Y) n) :
    topCohomologySumEquiv X Y (n + k) (ssetSq (topSSet (X ⊕ Y)) n k x) =
      (ssetSq (topSSet X) n k (topCohomologySumEquiv X Y n x).1,
       ssetSq (topSSet Y) n k (topCohomologySumEquiv X Y n x).2) :=
  Prod.ext (cohomologyMap_ssetSq (topSSetMap (sumInl X Y)) n k x)
    (cohomologyMap_ssetSq (topSSetMap (sumInr X Y)) n k x)

/-- Combined fundamental homology class `inl_* μX + inr_* μY ∈ H_d(X ⊕ Y; 𝔽₂)`. -/
noncomputable def sumFundClass {d : ℕ} (μX : topHomology X d) (μY : topHomology Y d) :
    topHomology (X ⊕ Y) d :=
  homologyMap (topSSetMap (sumInl X Y)) d μX + homologyMap (topSSetMap (sumInr X Y)) d μY

lemma homologyKronecker_sumFundClass {d : ℕ} (μX : topHomology X d) (μY : topHomology Y d)
    (x : topCohomology (X ⊕ Y) d) :
    homologyKronecker (topSSet (X ⊕ Y)) d x (sumFundClass X Y μX μY) =
      homologyKronecker (topSSet X) d (cohomologyMap (topSSetMap (sumInl X Y)) d x) μX +
        homologyKronecker (topSSet Y) d (cohomologyMap (topSSetMap (sumInr X Y)) d x) μY := by
  rw [sumFundClass, map_add, homologyKronecker_homologyMap, homologyKronecker_homologyMap]

/-- Wu classes combine componentwise on a disjoint union `X ⊕ Y`. -/
theorem isWuClass_sum_of_components {d k : ℕ} (hk : k ≤ d)
    (μX : topHomology X d) (μY : topHomology Y d)
    (vX : topCohomology X k) (vY : topCohomology Y k)
    (hX : IsWuClass (topSSet X) hk μX vX) (hY : IsWuClass (topSSet Y) hk μY vY) :
    IsWuClass (topSSet (X ⊕ Y)) hk (sumFundClass X Y μX μY)
      ((topCohomologySumEquiv X Y k).symm (vX, vY)) := fun y => by
  rw [homologyKronecker_sumFundClass, homologyKronecker_sumFundClass,
    cohomologyMap_cast, cohomologyMap_cast, cohomologyMap_cast, cohomologyMap_cast,
    cohomologyMap_cup, cohomologyMap_cup, cohomologyMap_sumInl_symm, cohomologyMap_sumInr_symm,
    cohomologyMap_ssetSq, cohomologyMap_ssetSq, hX, hY]

/-- Restricting a Wu class on `X ⊕ Y` to `X` yields a Wu class on `(X, μX)`. -/
theorem isWuClass_sum_fst {d k : ℕ} (hk : k ≤ d) (μX : topHomology X d) (μY : topHomology Y d)
    (vXY : topCohomology (X ⊕ Y) k)
    (hXY : IsWuClass (topSSet (X ⊕ Y)) hk (sumFundClass X Y μX μY) vXY) :
    IsWuClass (topSSet X) hk μX (cohomologyMap (topSSetMap (sumInl X Y)) k vXY) := fun yX => by
  have h := hXY ((topCohomologySumEquiv X Y (d - k)).symm (yX, 0))
  rw [homologyKronecker_sumFundClass, homologyKronecker_sumFundClass,
    cohomologyMap_cast, cohomologyMap_cast, cohomologyMap_cast, cohomologyMap_cast,
    cohomologyMap_cup, cohomologyMap_cup, cohomologyMap_ssetSq, cohomologyMap_ssetSq,
    cohomologyMap_sumInl_symm, cohomologyMap_sumInr_symm] at h
  simpa using h

/-- Restricting a Wu class on `X ⊕ Y` to `Y` yields a Wu class on `(Y, μY)`. -/
theorem isWuClass_sum_snd {d k : ℕ} (hk : k ≤ d) (μX : topHomology X d) (μY : topHomology Y d)
    (vXY : topCohomology (X ⊕ Y) k)
    (hXY : IsWuClass (topSSet (X ⊕ Y)) hk (sumFundClass X Y μX μY) vXY) :
    IsWuClass (topSSet Y) hk μY (cohomologyMap (topSSetMap (sumInr X Y)) k vXY) := fun yY => by
  have h := hXY ((topCohomologySumEquiv X Y (d - k)).symm (0, yY))
  rw [homologyKronecker_sumFundClass, homologyKronecker_sumFundClass,
    cohomologyMap_cast, cohomologyMap_cast, cohomologyMap_cast, cohomologyMap_cast,
    cohomologyMap_cup, cohomologyMap_cup, cohomologyMap_ssetSq, cohomologyMap_ssetSq,
    cohomologyMap_sumInl_symm, cohomologyMap_sumInr_symm] at h
  simpa using h

/-- Stiefel–Whitney classes decompose componentwise under `topCohomologySumEquiv`. -/
theorem swOfWu_sum (vXY : ∀ k, topCohomology (X ⊕ Y) k)
    (vX : ∀ k, topCohomology X k) (vY : ∀ k, topCohomology Y k)
    (hX : ∀ k, cohomologyMap (topSSetMap (sumInl X Y)) k (vXY k) = vX k)
    (hY : ∀ k, cohomologyMap (topSSetMap (sumInr X Y)) k (vXY k) = vY k) (n : ℕ) :
    topCohomologySumEquiv X Y n (swOfWu (topSSet (X ⊕ Y)) vXY n) =
      (swOfWu (topSSet X) vX n, swOfWu (topSSet Y) vY n) :=
  Prod.ext (swOfWu_natural (topSSetMap (sumInl X Y)) vX vXY hX n)
    (swOfWu_natural (topSSetMap (sumInr X Y)) vY vXY hY n)

/-- **Disjoint-union additivity of Stiefel–Whitney numbers:**
`swNumber (X ⊕ Y, inl_* μX + inr_* μY, I) = swNumber (X, μX, I) + swNumber (Y, μY, I)`. -/
theorem swNumber_sum_add {d : ℕ} (μX : topHomology X d) (μY : topHomology Y d)
    (vXY : ∀ k, topCohomology (X ⊕ Y) k)
    (vX : ∀ k, topCohomology X k) (vY : ∀ k, topCohomology Y k)
    (hX : ∀ k, cohomologyMap (topSSetMap (sumInl X Y)) k (vXY k) = vX k)
    (hY : ∀ k, cohomologyMap (topSSetMap (sumInr X Y)) k (vXY k) = vY k)
    (I : List ℕ) (hI : I.sum = d) :
    swNumber (topSSet (X ⊕ Y)) vXY (sumFundClass X Y μX μY) I hI =
      swNumber (topSSet X) vX μX I hI + swNumber (topSSet Y) vY μY I hI := by
  unfold swNumber
  rw [homologyKronecker_sumFundClass, cohomologyMap_cast, cohomologyMap_cast,
    swProdOfWu_natural (topSSetMap (sumInl X Y)) vX vXY hX I,
    swProdOfWu_natural (topSSetMap (sumInr X Y)) vY vXY hY I]

end DisjointUnion

/-! ### Non-Vacuous Sanity Check on `PUnit ⊕ PUnit` -/

/-- Fundamental 0-homology class of `PUnit`. -/
noncomputable def punitFundClass : topHomology PUnit 0 :=
  homologyMk (topSSet PUnit) 0
    ⟨simplexChain (topSSet PUnit)
      (((TopCat.of PUnit).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ PUnit.unit)),
     trivial⟩

/-- Concrete non-vacuous check of `swNumber_sum_add` on `PUnit ⊕ PUnit` (`d = 0`):
each `PUnit` has Stiefel–Whitney number `1`, and their disjoint union has `1 + 1 = 0`. -/
theorem punitSum_swNumber_sanity :
    let vP : ∀ k, topCohomology PUnit k := fun k =>
      match k with
      | 0 => cohomologyOne (topSSet PUnit)
      | _ + 1 => 0
    let vS : ∀ k, topCohomology (PUnit ⊕ PUnit) k := fun k =>
      match k with
      | 0 => cohomologyOne (topSSet (PUnit ⊕ PUnit))
      | _ + 1 => 0
    swNumber (topSSet PUnit) vP punitFundClass [] rfl = 1 ∧
      swNumber (topSSet (PUnit ⊕ PUnit)) vS
        (sumFundClass PUnit PUnit punitFundClass punitFundClass) [] rfl = 0 := by
  intro vP vS
  have h1 : swNumber (topSSet PUnit) vP punitFundClass [] rfl = 1 :=
    kronecker_simplexChain (topSSet PUnit) 0 (cochainOne (topSSet PUnit)) _
  refine ⟨h1, ?_⟩
  have hadd := swNumber_sum_add PUnit PUnit punitFundClass punitFundClass vS vP vP
    (fun k => by cases k <;> simp [vS, vP, cohomologyMap_one])
    (fun k => by cases k <;> simp [vS, vP, cohomologyMap_one]) [] rfl
  rw [hadd, h1]; decide

end SymmetryPhysics.Topology.GeometricBordism.PontryaginBordism
