/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RealProjProdCohomology

/-!
# Mod-2 Cohomology of Real Grassmannians and Algebraic Independence of Stiefel–Whitney Classes

This module proves the algebraic independence of the universal Stiefel–Whitney classes
`w₁(γ_k), …, w_k(γ_k)` of the tautological `k`-plane bundle over `Gr_k(ℝ^{k(M+1)})` up to weighted
degree `M`:

1. **Splitting map (`splitMap k M`):** continuous map `(Fin k → ℝℙ^M) → Grassmannian k (k * (M + 1))`
   sending `(L₁, …, L_k)` to the block-diagonal orthogonal projector onto `L₁ ⊕ ⋯ ⊕ L_k`.
2. **Pullback bundle splitting (`splitMap_pullback_tautBundle_equiv` & `splitBundleStepMap`):**
   identifies `(splitMap k M)^*(TautFiber k (k * (M + 1)))` with the external direct sum
   `⨁_{i : Fin k} pr_i^*(TautLineFiber M)`.
3. **Elementary symmetric polynomial identity (`splitMap_pullback_swClass_eq_esymm`):**
   proves `(splitMap k M)^*(w_n(γ_k)) = σ_n(x_1, …, x_k)` in `H^*((ℝℙ^M)^k; 𝔽₂)` via
   `bundleSWClass_whitney_product` and `bundleSWClassGen_pullback`.
4. **Algebraic independence (`grassmannian_sw_classes_algIndependent`) and `Gr_2(ℝ^{10})` witness:**
   proves that `swPolynomialMap k M : MvPolynomial (Fin k) (ZMod 2) →+* Mod2CohomologyRing (TopCat.of (Gr_k(ℝ^{k(M+1)})))`
   is injective on all polynomials of weighted degree `≤ M`, and verifies that
   `w₁(γ₂), w₂(γ₂), w₁(γ₂)², w₁(γ₂) w₂(γ₂), w₂(γ₂)²` are nonzero and linearly independent in
   `H^*(Gr_2(ℝ^{10}); 𝔽₂)`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology Matrix Set Function
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. The Block-Diagonal Splitting Map `(ℝℙ^M)^k → Gr_k(ℝ^{k(M+1)})` -/

/-- Block-diagonal orthogonal projector matrix of `L₁ ⊕ ⋯ ⊕ L_k ⊆ (ℝ^{M+1})^k ≃ ℝ^{k(M+1)}`. -/
def splitMat (k M : ℕ) (p : Fin k → RealProjManifold M) :
    Matrix (Fin (k * (M + 1))) (Fin (k * (M + 1))) ℝ :=
  fun i j =>
    let pi := finProdFinEquiv.symm i
    let pj := finProdFinEquiv.symm j
    if pi.1 = pj.1 then (realProjHomeomorphGrassmannian M (p pi.1)).1 pi.2 pj.2 else 0

/-- The splitting map `splitMap k M : (Fin k → ℝℙ^M) → Grassmannian k (k * (M + 1))`. -/
def splitMap (k M : ℕ) : C(Fin k → RealProjManifold M, Grassmannian k (k * (M + 1))) :=
  ⟨fun p => ⟨splitMat k M p, by
    refine ⟨?_, ?_, ?_⟩
    · ext i j; simp only [Matrix.transpose_apply, splitMat]
      by_cases h : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
      · simp only [if_pos h, if_pos h.symm]
        rw [h]; exact congrFun (congrFun (realProjHomeomorphGrassmannian M (p (finProdFinEquiv.symm j).1)).2.1 _) _
      · simp only [if_neg h, if_neg (Ne.symm h)]
    · ext i j; simp only [Matrix.mul_apply, splitMat]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single (finProdFinEquiv.symm i).1]
      · by_cases hij : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
        · simp only [if_pos hij]
          exact congrFun (congrFun (realProjHomeomorphGrassmannian M (p (finProdFinEquiv.symm i).1)).2.2.1 _) _
        · simp only [if_neg hij, mul_zero, Finset.sum_const_zero]
      · intro a _ ha; simp only [if_neg ha.symm, zero_mul, Finset.sum_const_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Matrix.trace, Matrix.diag_apply, splitMat, ↓reduceIte]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      have htr : ∀ a : Fin k, ∑ b : Fin (M + 1), (realProjHomeomorphGrassmannian M (p a)).1 b b = 1 := fun a => by
        simpa [Matrix.trace, Matrix.diag_apply] using (realProjHomeomorphGrassmannian M (p a)).2.2.2
      simp [htr]⟩,
    Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by
      dsimp only [splitMat]; split_ifs
      · exact (continuous_apply _).comp ((continuous_apply _).comp (continuous_grassmannian_val.comp
          ((realProjHomeomorphGrassmannian M).continuous.comp (continuous_apply _))))
      · exact continuous_const) _⟩

/-- Fiberwise isometric homeomorphism identifying the fiber of `(splitMap k M)^*(γ_k)` at `p`
with the external direct sum `∀ a : Fin k, TautLineFiber M (p a)`. -/
def splitMap_pullback_tautBundle_equiv (k M : ℕ) (p : Fin k → RealProjManifold M) :
    TautFiber k (k * (M + 1)) (splitMap k M p) ≃ₜ (∀ a : Fin k, TautLineFiber M (p a)) where
  toFun v a := ⟨WithLp.toLp 2 fun m => v.1 (finProdFinEquiv (a, m)), by
    funext m; have hv := congrFun v.2 (finProdFinEquiv (a, m))
    change (splitMat k M p *ᵥ v.1) (finProdFinEquiv (a, m)) = v.1 (finProdFinEquiv (a, m)) at hv
    symm; rw [← hv]; change ∑ l, splitMat k M p (finProdFinEquiv (a, m)) l * v.1 l = _
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · exact Finset.sum_congr rfl fun m' _ => by simp only [splitMat, Equiv.symm_apply_apply]; rfl
    · intro a' _ ha'; exact Finset.sum_eq_zero fun m' _ => by
        simp only [splitMat, Equiv.symm_apply_apply, if_neg ha'.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h⟩
  invFun f := ⟨WithLp.toLp 2 fun idx => (f (finProdFinEquiv.symm idx).1).1 (finProdFinEquiv.symm idx).2, by
    funext idx; change ∑ l, splitMat k M p idx l * (f (finProdFinEquiv.symm l).1).1 (finProdFinEquiv.symm l).2 = _
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hdep1 : ∀ (a : Fin k) (m' : Fin (M + 1)) (q : Fin k × Fin (M + 1)), q.1 = a →
        (f q.1).1 m' = (f a).1 m' := by rintro _ _ _ rfl; rfl
    rw [Finset.sum_eq_single (finProdFinEquiv.symm idx).1]
    · have hf := congrFun (f (finProdFinEquiv.symm idx).1).2 (finProdFinEquiv.symm idx).2
      rw [← hf]; exact Finset.sum_congr rfl fun m' _ => by
        simp only [splitMat, Equiv.symm_apply_apply, ↓reduceIte]
        rw [hdep1 _ _ _ (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _))]
    · intro a' _ ha'; exact Finset.sum_eq_zero fun m' _ => by
        simp only [splitMat, Equiv.symm_apply_apply, if_neg ha'.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h⟩
  left_inv v := Subtype.ext (PiLp.ext fun idx => by
    change v.1 (finProdFinEquiv (finProdFinEquiv.symm idx)) = v.1 idx; rw [Equiv.apply_symm_apply])
  right_inv f := funext fun a => Subtype.ext (PiLp.ext fun m => by
    have hdep : ∀ (q : Fin k × Fin (M + 1)), q = (a, m) → (f q.1).1 q.2 = (f a).1 m := by rintro _ rfl; rfl
    exact hdep _ (Equiv.symm_apply_apply finProdFinEquiv (a, m)))
  continuous_toFun := continuous_pi fun a =>
    ((EuclideanSpace.equiv (Fin (M + 1)) ℝ).symm.continuous.comp (continuous_pi fun m =>
      (EuclideanSpace.proj (finProdFinEquiv (a, m))).continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((EuclideanSpace.equiv (Fin (k * (M + 1))) ℝ).symm.continuous.comp (continuous_pi fun idx =>
      (EuclideanSpace.proj (finProdFinEquiv.symm idx).2).continuous.comp
        (continuous_subtype_val.comp (continuous_apply (finProdFinEquiv.symm idx).1)))).subtype_mk _

/-! ### 2. Inductive Bundle Splitting and Whitney Product Formula for `splitMap^*(w_n(γ_k))` -/

private def initProj (k M : ℕ) : C(Fin (k + 1) → RealProjManifold M, Fin k → RealProjManifold M) :=
  ⟨fun p a => p a.castSucc, continuous_pi fun a => continuous_apply a.castSucc⟩

private def lastProj (k M : ℕ) : C(Fin (k + 1) → RealProjManifold M, RealProjManifold M) :=
  ⟨fun p => p (Fin.last k), continuous_apply (Fin.last k)⟩

private def pullbackFiberHomeomorph {B B' : Type} {E : B → Type}
    [∀ b, TopologicalSpace (E b)] (f : B' → B) (b : B') :
    (f *ᵖ E) b ≃ₜ E (f b) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_def.mpr fun _ h => h
  continuous_invFun := continuous_def.mpr fun _ h => h

private abbrev splitE1 (k M : ℕ) : (Fin (k + 1) → RealProjManifold M) → Type :=
  Bundle.Pullback ((splitMap k M).comp (initProj k M)) (TautFiber k (k * (M + 1)))

private abbrev splitE2 (k M : ℕ) : (Fin (k + 1) → RealProjManifold M) → Type :=
  Bundle.Pullback (lastProj k M) (TautLineFiber M)

private abbrev splitE3 (k M : ℕ) : (Fin (k + 1) → RealProjManifold M) → Type :=
  Bundle.Pullback (splitMap (k + 1) M) (TautFiber (k + 1) ((k + 1) * (M + 1)))

local instance instAddCommGroupSplitE1 (k M : ℕ) (p : Fin (k + 1) → RealProjManifold M) :
    AddCommGroup (splitE1 k M p) :=
  { (inferInstanceAs (AddCommGroup (TautFiber k (k * (M + 1)) _)) : AddCommGroup (splitE1 k M p)) with
    toAddCommMonoid := instAddCommMonoidPullback (TautFiber k (k * (M + 1))) ((splitMap k M).comp (initProj k M)) p }

local instance instModuleSplitE1 (k M : ℕ) (p : Fin (k + 1) → RealProjManifold M) :
    Module ℝ (splitE1 k M p) :=
  inferInstanceAs (Module ℝ (TautFiber k (k * (M + 1)) _))

local instance instAddCommGroupSplitE2 (k M : ℕ) (p : Fin (k + 1) → RealProjManifold M) :
    AddCommGroup (splitE2 k M p) :=
  { (inferInstanceAs (AddCommGroup (TautLineFiber M _)) : AddCommGroup (splitE2 k M p)) with
    toAddCommMonoid := instAddCommMonoidPullback (TautLineFiber M) (lastProj k M) p }

local instance instModuleSplitE2 (k M : ℕ) (p : Fin (k + 1) → RealProjManifold M) :
    Module ℝ (splitE2 k M p) :=
  inferInstanceAs (Module ℝ (TautLineFiber M _))

local instance instAddCommGroupSplitE3 (k M : ℕ) (p : Fin (k + 1) → RealProjManifold M) :
    AddCommGroup (splitE3 k M p) :=
  { (inferInstanceAs (AddCommGroup (TautFiber (k + 1) ((k + 1) * (M + 1)) _)) : AddCommGroup (splitE3 k M p)) with
    toAddCommMonoid := instAddCommMonoidPullback (TautFiber (k + 1) ((k + 1) * (M + 1))) (splitMap (k + 1) M) p }

local instance instModuleSplitE3 (k M : ℕ) (p : Fin (k + 1) → RealProjManifold M) :
    Module ℝ (splitE3 k M p) :=
  inferInstanceAs (Module ℝ (TautFiber (k + 1) ((k + 1) * (M + 1)) _))

private lemma bundleSWClass_splitE3 (k M n : ℕ) :
    bundleSWClass (k + 1) (splitE3 k M) n =
      Mod2CapProduct.cohomologyMap (topSSetMap (splitMap (k + 1) M)) n
        (bundleSWClass (k + 1) (TautFiber (k + 1) ((k + 1) * (M + 1))) n) :=
  bundleSWClassGen_pullback (E₁ := splitE3 k M) (E₂ := TautFiber (k + 1) ((k + 1) * (M + 1)))
    (eucEquivFin (k + 1)) (eucEquivFin_nonzero _) (eucEquivFin (k + 1)) (eucEquivFin_nonzero _)
    (splitMap (k + 1) M) ⟨Bundle.Pullback.lift (splitMap (k + 1) M), Pullback.continuous_lift _ _ _⟩
    (fun _ => rfl) (fun b => ⟨pullbackFiberHomeomorph (splitMap (k + 1) M) b, fun _ => rfl, fun _ => Iff.rfl⟩) n

private lemma bundleSWClass_splitE1 (k M i : ℕ) :
    bundleSWClass k (splitE1 k M) i =
      Mod2CapProduct.cohomologyMap (topSSetMap ((splitMap k M).comp (initProj k M))) i
        (bundleSWClass k (TautFiber k (k * (M + 1))) i) :=
  bundleSWClassGen_pullback (E₁ := splitE1 k M) (E₂ := TautFiber k (k * (M + 1)))
    (eucEquivFin k) (eucEquivFin_nonzero _) (eucEquivFin k) (eucEquivFin_nonzero _)
    ((splitMap k M).comp (initProj k M)) ⟨Bundle.Pullback.lift _, Pullback.continuous_lift _ _ _⟩
    (fun _ => rfl) (fun b => ⟨pullbackFiberHomeomorph ((splitMap k M).comp (initProj k M)) b, fun _ => rfl, fun _ => Iff.rfl⟩) i

private lemma bundleSWClass_splitE2 (k M j : ℕ) :
    bundleSWClass 1 (splitE2 k M) j =
      Mod2CapProduct.cohomologyMap (topSSetMap (lastProj k M)) j (bundleSWClass 1 (TautLineFiber M) j) :=
  bundleSWClassGen_pullback (E₁ := splitE2 k M) (E₂ := TautLineFiber M)
    (eucEquivFin 1) (eucEquivFin_nonzero _) (eucEquivFin 1) (eucEquivFin_nonzero _)
    (lastProj k M) ⟨Bundle.Pullback.lift _, Pullback.continuous_lift _ _ _⟩
    (fun _ => rfl) (fun b => ⟨pullbackFiberHomeomorph (lastProj k M) b, fun _ => rfl, fun _ => Iff.rfl⟩) j

/-- Fiberwise homeomorphism splitting `(splitMap (k + 1) M)^*(γ_{k+1})` into
`((splitMap k M) ∘ init)^*(γ_k) × last^*(γ_1)`. -/
private def splitFibEquiv (k M : ℕ) (p : Fin (k + 1) → RealProjManifold M) :
    splitE3 k M p ≃ₜ splitE1 k M p × splitE2 k M p where
  toFun v :=
    ((splitMap_pullback_tautBundle_equiv k M (initProj k M p)).symm fun a =>
        splitMap_pullback_tautBundle_equiv (k + 1) M p v a.castSucc,
     splitMap_pullback_tautBundle_equiv (k + 1) M p v (Fin.last k))
  invFun uv :=
    (splitMap_pullback_tautBundle_equiv (k + 1) M p).symm fun a =>
      Fin.lastCases uv.2 (fun j => splitMap_pullback_tautBundle_equiv k M (initProj k M p) uv.1 j) a
  left_inv v := by
    apply (splitMap_pullback_tautBundle_equiv (k + 1) M p).injective
    rw [Homeomorph.apply_symm_apply]; funext a
    refine Fin.lastCases ?_ (fun j => ?_) a
    · exact Fin.lastCases_last
    · exact (Fin.lastCases_castSucc j).trans
        (congrFun ((splitMap_pullback_tautBundle_equiv k M (initProj k M p)).apply_symm_apply _) j)
  right_inv uv := Prod.ext
    ((splitMap_pullback_tautBundle_equiv k M (initProj k M p)).injective (by
      change (splitMap_pullback_tautBundle_equiv k M (initProj k M p))
        ((splitMap_pullback_tautBundle_equiv k M (initProj k M p)).symm _) = _
      rw [Homeomorph.apply_symm_apply]; funext j
      change (splitMap_pullback_tautBundle_equiv (k + 1) M p)
        ((splitMap_pullback_tautBundle_equiv (k + 1) M p).symm _) j.castSucc = _
      rw [Homeomorph.apply_symm_apply]; exact Fin.lastCases_castSucc j))
    (by
      change (splitMap_pullback_tautBundle_equiv (k + 1) M p)
        ((splitMap_pullback_tautBundle_equiv (k + 1) M p).symm _) (Fin.last k) = uv.2
      rw [Homeomorph.apply_symm_apply]; exact Fin.lastCases_last)
  continuous_toFun :=
    ((splitMap_pullback_tautBundle_equiv k M (initProj k M p)).symm.continuous.comp
      (continuous_pi fun a => (continuous_apply a.castSucc).comp
        (splitMap_pullback_tautBundle_equiv (k + 1) M p).continuous)).prodMk
      ((continuous_apply (Fin.last k)).comp (splitMap_pullback_tautBundle_equiv (k + 1) M p).continuous)
  continuous_invFun := (splitMap_pullback_tautBundle_equiv (k + 1) M p).symm.continuous.comp
    (continuous_pi fun a => Fin.lastCases
      (by
        have hlast : (fun x : splitE1 k M p × splitE2 k M p =>
            Fin.lastCases (motive := fun i => TautLineFiber M (p i)) x.2
              (fun j => splitMap_pullback_tautBundle_equiv k M (initProj k M p) x.1 j) (Fin.last k)) = Prod.snd :=
          funext fun _ => Fin.lastCases_last
        rw [hlast]; exact continuous_snd)
      (fun j => by
        have hcast : (fun x : splitE1 k M p × splitE2 k M p =>
            Fin.lastCases (motive := fun i => TautLineFiber M (p i)) x.2
              (fun j => splitMap_pullback_tautBundle_equiv k M (initProj k M p) x.1 j) j.castSucc) =
            fun x => splitMap_pullback_tautBundle_equiv k M (initProj k M p) x.1 j :=
          funext fun _ => Fin.lastCases_castSucc j
        rw [hcast]
        exact (continuous_apply j).comp ((splitMap_pullback_tautBundle_equiv k M (initProj k M p)).continuous.comp continuous_fst)) a)

private def splitBundleMap (k M : ℕ) :
    C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin (k + 1))) (splitE3 k M),
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) (fun p => splitE1 k M p × splitE2 k M p)) :=
  ⟨fun q => Bundle.TotalSpace.mk q.1 (splitFibEquiv k M q.1 q.2), by
    rw [(FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin k)) (splitE1 k M)
      (EuclideanSpace ℝ (Fin 1)) (splitE2 k M)).continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k)) (TautFiber k (k * (M + 1)))
          ((splitMap k M).comp (initProj k M))).continuous_iff]
      refine (Pullback.continuous_proj _ _ _).prodMk ?_
      rw [(isInducing_tautEmbed k (k * (M + 1))).continuous_iff]
      refine (((splitMap k M).comp (initProj k M)).continuous.comp (Pullback.continuous_proj _ _ _)).prodMk ?_
      refine (EuclideanSpace.equiv (Fin (k * (M + 1))) ℝ).symm.continuous.comp (continuous_pi fun idx => ?_)
      exact (EuclideanSpace.proj (finProdFinEquiv ((finProdFinEquiv.symm idx).1.castSucc, (finProdFinEquiv.symm idx).2))).continuous.comp
        (continuous_snd.comp ((isInducing_tautEmbed (k + 1) ((k + 1) * (M + 1))).continuous.comp (Pullback.continuous_lift _ _ _)))
    · rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 1)) (TautLineFiber M) (lastProj k M)).continuous_iff]
      refine (Pullback.continuous_proj _ _ _).prodMk ?_
      rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 1)) (TautFiber 1 (M + 1))
          (realProjHomeomorphGrassmannian M)).continuous_iff]
      refine ((lastProj k M).continuous.comp (Pullback.continuous_proj _ _ _)).prodMk ?_
      rw [(isInducing_tautEmbed 1 (M + 1)).continuous_iff]
      refine ((realProjHomeomorphGrassmannian M).continuous.comp ((lastProj k M).continuous.comp (Pullback.continuous_proj _ _ _))).prodMk ?_
      refine (EuclideanSpace.equiv (Fin (M + 1)) ℝ).symm.continuous.comp (continuous_pi fun m => ?_)
      exact (EuclideanSpace.proj (finProdFinEquiv (Fin.last k, m))).continuous.comp
        (continuous_snd.comp ((isInducing_tautEmbed (k + 1) ((k + 1) * (M + 1))).continuous.comp (Pullback.continuous_lift _ _ _)))⟩

/-- Inductive bundle isomorphism
`(splitMap (k + 1) M)^*(γ_{k+1}) ≅ ((splitMap k M) ∘ init)^*(γ_k) ×ᵇ last^*(γ_1)`. -/
private lemma splitMap_pullback_swClass_succ_step (k M n : ℕ) :
    Mod2CapProduct.cohomologyMap (topSSetMap (splitMap (k + 1) M)) n
        (bundleSWClass (k + 1) (TautFiber (k + 1) ((k + 1) * (M + 1))) n) =
      ∑ i : Fin (n + 1), topCohomologyCast (by have := i.isLt; omega : i.val + (n - i.val) = n)
        (Mod2CapProduct.cup (topSSet (Fin (k + 1) → RealProjManifold M))
          (Mod2CapProduct.cohomologyMap (topSSetMap (initProj k M)) i.val
            (Mod2CapProduct.cohomologyMap (topSSetMap (splitMap k M)) i.val
              (bundleSWClass k (TautFiber k (k * (M + 1))) i.val)))
          (Mod2CapProduct.cohomologyMap (topSSetMap (lastProj k M)) (n - i.val)
            (bundleSWClass 1 (TautLineFiber M) (n - i.val)))) := by
  have hfst : ∀ (p : Fin (k + 1) → RealProjManifold M) (v : splitE3 k M p) (idx : Fin (k * (M + 1))),
      ((splitFibEquiv k M p v).1).1 idx =
        v.1 (finProdFinEquiv ((finProdFinEquiv.symm idx).1.castSucc, (finProdFinEquiv.symm idx).2)) := fun _ _ _ => rfl
  have hsnd : ∀ (p : Fin (k + 1) → RealProjManifold M) (v : splitE3 k M p) (m : Fin (M + 1)),
      ((splitFibEquiv k M p v).2).1 m = v.1 (finProdFinEquiv (Fin.last k, m)) := fun _ _ _ => rfl
  have hfib_nz : ∀ (p : Fin (k + 1) → RealProjManifold M) (v : splitE3 k M p),
      v ≠ 0 ↔ splitFibEquiv k M p v ≠ 0 := fun p v => by
    constructor <;> intro h h0
    · apply h; apply Subtype.ext; apply PiLp.ext; intro idx
      rcases hidx : finProdFinEquiv.symm idx with ⟨a, m⟩
      have hidx' : finProdFinEquiv (a, m) = idx := by rw [← hidx, Equiv.apply_symm_apply]
      rw [← hidx']; refine Fin.lastCases ?_ (fun j => ?_) a
      · have h2 := congrArg (fun z : splitE2 k M p => z.1 m) (congrArg Prod.snd h0)
        rw [hsnd] at h2; exact h2
      · have h1 := congrArg (fun z : splitE1 k M p => z.1 (finProdFinEquiv (j, m))) (congrArg Prod.fst h0)
        rw [hfst, Equiv.symm_apply_apply] at h1; exact h1
    · apply h; exact Prod.ext
        (Subtype.ext (PiLp.ext fun idx => by rw [hfst, h0]; rfl))
        (Subtype.ext (PiLp.ext fun m => by rw [hsnd, h0]; rfl))
  rw [← bundleSWClass_splitE3 k M n,
    bundleSWClass_whitney_product (splitE1 k M) (splitE2 k M) (splitE3 k M) (splitBundleMap k M)
      (fun _ => rfl) (fun p => ⟨splitFibEquiv k M p, fun _ => rfl, hfib_nz p⟩) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bundleSWClass_splitE1 k M i.val, bundleSWClass_splitE2 k M (n - i.val),
    topCohomologyMap_comp_eq_t (h := (splitMap k M).comp (initProj k M)) (fun _ => rfl)]

/-- Pascal recurrence for elementary symmetric polynomials over `Fin (k + 1)`. -/
private lemma esymm_fin_succ (k m : ℕ) :
    MvPolynomial.esymm (Fin (k + 1)) (ZMod 2) (m + 1) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin k) (ZMod 2) (m + 1)) +
      MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin k) (ZMod 2) m) * MvPolynomial.X (Fin.last k) := by
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.rename_X, Finset.sum_mul]
  let S := (Finset.univ : Finset (Fin (k + 1))).powersetCard (m + 1)
  let emb : Fin k ↪ Fin (k + 1) := ⟨Fin.castSucc, Fin.castSucc_injective k⟩
  have hsplit : ∑ s ∈ S, ∏ a ∈ s, (MvPolynomial.X a : MvPolynomial (Fin (k + 1)) (ZMod 2)) =
      ∑ s ∈ S.filter (fun s => Fin.last k ∉ s), ∏ a ∈ s, MvPolynomial.X a +
      ∑ s ∈ S.filter (fun s => Fin.last k ∈ s), ∏ a ∈ s, MvPolynomial.X a :=
    (Finset.sum_filter_add_sum_filter_not S (fun s => Fin.last k ∈ s) _).symm.trans (add_comm _ _)
  rw [hsplit]; congr 1
  · symm; refine Finset.sum_bij (fun t _ => t.map emb) ?_ ?_ ?_ ?_
    · intro t ht; simp only [S, emb, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.card_map, Finset.mem_map, Function.Embedding.coeFn_mk] at ht ⊢
      exact ⟨ht, fun ⟨a, _, ha⟩ => Fin.castSucc_ne_last a ha⟩
    · intro t₁ _ t₂ _ h; exact Finset.map_injective emb h
    · intro s hs; simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      refine ⟨s.preimage Fin.castSucc (fun _ _ _ _ h => Fin.castSucc_injective k h), ?_, ?_⟩
      · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
        have hmap : (s.preimage Fin.castSucc (fun _ _ _ _ h => Fin.castSucc_injective k h)).map emb = s := by
          ext x; simp only [emb, Finset.mem_map, Function.Embedding.coeFn_mk]
          refine ⟨fun ⟨a, ha, hax⟩ => hax ▸ Finset.mem_preimage.mp ha, fun hx => ?_⟩
          refine Fin.lastCases (fun h => absurd h hs.2) (fun a ha => ⟨a, Finset.mem_preimage.mpr ha, rfl⟩) x hx
        rw [← Finset.card_map emb, hmap]; exact hs.1
      · ext x; simp only [emb, Finset.mem_map, Function.Embedding.coeFn_mk]
        refine ⟨fun ⟨a, ha, hax⟩ => hax ▸ Finset.mem_preimage.mp ha,
          fun hx => Fin.lastCases (fun h => absurd h hs.2) (fun a ha => ⟨a, Finset.mem_preimage.mpr ha, rfl⟩) x hx⟩
    · intro t _; rw [Finset.prod_map]; rfl
  · symm; refine Finset.sum_bij (fun t _ => insert (Fin.last k) (t.map emb)) ?_ ?_ ?_ ?_
    · intro t ht; simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at ht ⊢
      have hnot : Fin.last k ∉ t.map emb := by
        simp only [emb, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        exact fun a _ ha => Fin.castSucc_ne_last a ha
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, ht]; exact ⟨rfl, Finset.mem_insert_self _ _⟩
    · intro t₁ _ t₂ _ h
      have h1 : Fin.last k ∉ t₁.map emb := by
        simp only [emb, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]; exact fun a _ ha => Fin.castSucc_ne_last a ha
      have h2 : Fin.last k ∉ t₂.map emb := by
        simp only [emb, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]; exact fun a _ ha => Fin.castSucc_ne_last a ha
      have heq := congrArg (fun u => u.erase (Fin.last k)) h
      rw [Finset.erase_insert h1, Finset.erase_insert h2] at heq
      exact Finset.map_injective emb heq
    · intro s hs; simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      let s' := s.erase (Fin.last k)
      have hs'_not : Fin.last k ∉ s' := Finset.notMem_erase _ _
      have hmap : (s'.preimage Fin.castSucc (fun _ _ _ _ h => Fin.castSucc_injective k h)).map emb = s' := by
        ext x; simp only [emb, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ Finset.mem_preimage.mp ha,
          fun hx => Fin.lastCases (fun h => absurd h hs'_not) (fun a ha => ⟨a, Finset.mem_preimage.mpr ha, rfl⟩) x hx⟩
      refine ⟨s'.preimage Fin.castSucc (fun _ _ _ _ h => Fin.castSucc_injective k h), ?_, ?_⟩
      · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
        rw [← Finset.card_map emb, hmap]
        have hc1 : s'.card = s.card - 1 := Finset.card_erase_of_mem hs.2
        have hc2 : s.card = m + 1 := hs.1
        omega
      · rw [hmap, Finset.insert_erase hs.2]
    · intro t _
      have hnot : Fin.last k ∉ t.map emb := by
        simp only [emb, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]; exact fun a _ ha => Fin.castSucc_ne_last a ha
      rw [Finset.prod_insert hnot, Finset.prod_map, mul_comm]; rfl

/-- **Splitting principle formula:** pulling back `w_n(γ_k)` along `splitMap k M` produces the
`n`-th elementary symmetric polynomial `σ_n(x_1, …, x_k)` in `H^*((ℝℙ^M)^k; 𝔽₂)`. -/
theorem splitMap_pullback_swClass_eq_esymm (k M n : ℕ) :
    pullbackAlgHom (TopCat.ofHom (splitMap k M))
        (topToRing (Grassmannian k (k * (M + 1))) n (bundleSWClass k (TautFiber k (k * (M + 1))) n)) =
      evalRP k M (MvPolynomial.esymm (Fin k) (ZMod 2) n) := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero =>
      rw [bundleSWClass_zero, topToRing_one, map_one, MvPolynomial.esymm_zero, map_one]
    | succ m =>
      rw [bundleSWClass_of_gt 0 _ (Nat.succ_pos m), map_zero, map_zero, MvPolynomial.esymm,
        Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty, map_zero]
  | succ k ih =>
    cases n with
    | zero =>
      rw [bundleSWClass_zero, topToRing_one, map_one, MvPolynomial.esymm_zero, map_one]
    | succ m =>
      rw [topToRing_pullback, splitMap_pullback_swClass_succ_step k M (m + 1), map_sum]
      have hterm : ∀ i : Fin (m + 2),
          topToRing (Fin (k + 1) → RealProjManifold M) (m + 1)
            (topCohomologyCast (by have := i.isLt; omega : i.val + ((m + 1) - i.val) = m + 1)
              (Mod2CapProduct.cup (topSSet _)
                (Mod2CapProduct.cohomologyMap (topSSetMap (initProj k M)) i.val
                  (Mod2CapProduct.cohomologyMap (topSSetMap (splitMap k M)) i.val (bundleSWClass k _ i.val)))
                (Mod2CapProduct.cohomologyMap (topSSetMap (lastProj k M)) ((m + 1) - i.val) (bundleSWClass 1 (TautLineFiber M) ((m + 1) - i.val))))) =
          pullbackAlgHom (TopCat.ofHom (initProj k M)) (evalRP k M (MvPolynomial.esymm (Fin k) (ZMod 2) i.val)) *
          pullbackAlgHom (TopCat.ofHom (lastProj k M)) (topToRing (RealProjManifold M) ((m + 1) - i.val) (bundleSWClass 1 (TautLineFiber M) ((m + 1) - i.val))) := fun i => by
        rw [topToRing_cast, ← topToRing_mul, ← topToRing_pullback, ← topToRing_pullback, ← topToRing_pullback, ih i.val]
      simp_rw [hterm]
      -- Only `i = m` (`m + 1 - i = 1`) and `i = m + 1` (`m + 1 - i = 0`) survive since `w_r(γ_1) = 0` for `r ≥ 2`.
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hzero_rest : ∑ i : Fin m,
          pullbackAlgHom (TopCat.ofHom (initProj k M)) (evalRP k M (MvPolynomial.esymm (Fin k) (ZMod 2) i.val)) *
          pullbackAlgHom (TopCat.ofHom (lastProj k M)) (topToRing (RealProjManifold M) ((m + 1) - i.val)
            (bundleSWClass 1 (TautLineFiber M) ((m + 1) - i.val))) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [bundleSWClass_of_gt 1 (TautLineFiber M) (by have := i.isLt; omega : 1 < (m + 1) - i.val), map_zero, map_zero, mul_zero]
      simp only [Fin.val_castSucc, Fin.val_last, hzero_rest, zero_add]
      have hw1 : ∀ r, r = 1 → topToRing (RealProjManifold M) r (bundleSWClass 1 (TautLineFiber M) r) = rpRingGen M := by
        rintro _ rfl; rfl
      have hw0 : ∀ r, r = 0 → topToRing (RealProjManifold M) r (bundleSWClass 1 (TautLineFiber M) r) = 1 := by
        rintro _ rfl; rw [bundleSWClass_zero, topToRing_one]
      rw [hw1 (m + 1 - m) (by omega), hw0 (m + 1 - (m + 1)) (Nat.sub_self _), map_one, mul_one]
      have hrename : ∀ P : MvPolynomial (Fin k) (ZMod 2),
          pullbackAlgHom (TopCat.ofHom (initProj k M)) (evalRP k M P) = evalRP (k + 1) M (MvPolynomial.rename Fin.castSucc P) := by
        intro P; induction P using MvPolynomial.induction_on with
        | C r => simp
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p a hp =>
          rw [map_mul, map_mul, map_mul, MvPolynomial.rename_X, map_mul, hp]; congr 1
          simp only [evalRP, MvPolynomial.aeval_X, ← AlgHom.comp_apply, ← pullbackAlgHom_comp]; rfl
      rw [hrename, hrename, esymm_fin_succ, map_add, map_mul]
      rw [add_comm (evalRP (k + 1) M (MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin k) (ZMod 2) (m + 1))))]
      simp only [evalRP, MvPolynomial.aeval_X]; rfl

/-! ### 3. Algebraic Independence of `w₁(γ_k), …, w_k(γ_k)` and Concrete `Gr_2(ℝ^{10})` Witness -/

/-- Ring homomorphism `MvPolynomial (Fin k) (ZMod 2) →+* Mod2CohomologyRing (TopCat.of (Gr_k(ℝ^{k(M+1)})))`
sending `X_j ↦ w_{j+1}(γ_k)`. -/
def swPolynomialMap (k M : ℕ) :
    MvPolynomial (Fin k) (ZMod 2) →+* Mod2CohomologyRing (TopCat.of (Grassmannian k (k * (M + 1)))) :=
  (MvPolynomial.aeval fun j : Fin k =>
    topToRing (Grassmannian k (k * (M + 1))) (j.val + 1)
      (bundleSWClass k (TautFiber k (k * (M + 1))) (j.val + 1))).toRingHom

/-- Weighted degree of a monomial `∏_j X_j^{e_j}` where `X_j` carries degree `j + 1`. -/
def swWeightedDeg {k : ℕ} (m : Fin k →₀ ℕ) : ℕ := ∑ j : Fin k, (j.val + 1) * m j

private lemma esymmAlgHom_support_totalDeg_le {k M : ℕ} (P : MvPolynomial (Fin k) (ZMod 2))
    (hP : ∀ m ∈ P.support, swWeightedDeg m ≤ M) :
    ∀ d ∈ (MvPolynomial.esymmAlgHom (Fin k) (ZMod 2) k P).val.support, ∑ a : Fin k, d a ≤ M := by
  have hdeg_esymm : ∀ (n : ℕ) (d : Fin k →₀ ℕ), d ∈ (MvPolynomial.esymm (Fin k) (ZMod 2) n).support →
      ∑ a : Fin k, d a ≤ n := fun n d hd => by
    rw [MvPolynomial.support_esymm] at hd
    rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
    rw [Finset.mem_powersetCard] at hs
    exact le_of_eq <| calc ∑ a : Fin k, (∑ i ∈ s, Finsupp.single i 1) a
        = ∑ i ∈ s, ∑ a : Fin k, (Finsupp.single i (1 : ℕ)) a := by simp only [Finsupp.finsetSum_apply]; rw [Finset.sum_comm]
      _ = ∑ _i ∈ s, 1 := Finset.sum_congr rfl fun i _ => by simp
      _ = s.card := by simp
      _ = n := hs.2
  have hdeg_mul : ∀ {p q : MvPolynomial (Fin k) (ZMod 2)} {a b : ℕ},
      (∀ d ∈ p.support, ∑ i : Fin k, d i ≤ a) → (∀ d ∈ q.support, ∑ i : Fin k, d i ≤ b) →
      ∀ d ∈ (p * q).support, ∑ i : Fin k, d i ≤ a + b := fun {p q a b} hp hq d hd => by
    have hmem := MvPolynomial.support_mul p q hd
    rcases Finset.mem_add.mp hmem with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    have h1 := hp d₁ hd₁; have h2 := hq d₂ hd₂
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]; omega
  have hdeg_pow : ∀ {p : MvPolynomial (Fin k) (ZMod 2)} {a r : ℕ},
      (∀ d ∈ p.support, ∑ i : Fin k, d i ≤ a) → ∀ d ∈ (p ^ r).support, ∑ i : Fin k, d i ≤ a * r := by
    intro p a r hp; induction r with
    | zero => intro d hd; simp only [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hd; subst hd; simp
    | succ r ih => intro d hd; rw [pow_succ] at hd; rw [Nat.mul_succ]; exact hdeg_mul ih hp d hd
  have hdeg_mon : ∀ (m : Fin k →₀ ℕ) (c : ZMod 2),
      ∀ d ∈ (MvPolynomial.esymmAlgHom (Fin k) (ZMod 2) k (MvPolynomial.monomial m c)).val.support,
        ∑ a : Fin k, d a ≤ swWeightedDeg m := fun m c => by
    rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    have hprod : ∀ (s : Finset (Fin k)),
        ∀ d ∈ (∏ j ∈ s, MvPolynomial.esymm (Fin k) (ZMod 2) (j.val + 1) ^ m j).support,
          ∑ a : Fin k, d a ≤ ∑ j ∈ s, (j.val + 1) * m j := by
      intro s; induction s using Finset.induction_on with
      | empty => intro d hd; simp only [Finset.prod_empty, MvPolynomial.support_one, Finset.mem_singleton] at hd; subst hd; simp
      | @insert j s hj ih =>
        intro d hd; rw [Finset.prod_insert hj] at hd; rw [Finset.sum_insert hj]
        exact hdeg_mul (hdeg_pow (hdeg_esymm (j.val + 1))) ih d hd
    have hC : ∀ d ∈ (MvPolynomial.C c : MvPolynomial (Fin k) (ZMod 2)).support, ∑ a : Fin k, d a ≤ 0 := fun d hd => by
      have hd0 : d = 0 := by
        by_contra h0; exact (MvPolynomial.mem_support_iff.mp hd) (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm h0)])
      subst hd0; simp
    have hfin : ∀ d ∈ (MvPolynomial.C c * ∏ j : Fin k, MvPolynomial.esymm (Fin k) (ZMod 2) (j.val + 1) ^ m j).support,
        ∑ a : Fin k, d a ≤ 0 + swWeightedDeg m := hdeg_mul hC (hprod Finset.univ)
    intro d hd; simpa using hfin d (by
      have hprod_eq : m.prod (fun j e => MvPolynomial.esymm (Fin k) (ZMod 2) (j.val + 1) ^ e) =
          ∏ j : Fin k, MvPolynomial.esymm (Fin k) (ZMod 2) (j.val + 1) ^ m j := by
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      rwa [← hprod_eq])
  intro d hd
  rw [P.as_sum, map_sum, AddSubmonoidClass.coe_finsetSum] at hd
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd) with ⟨m, hm, hdm⟩
  exact (hdeg_mon m (MvPolynomial.coeff m P) d hdm).trans (hP m hm)

/-- **Algebraic independence of universal Stiefel–Whitney classes:** `swPolynomialMap k M` is
injective on all polynomials of weighted degree `≤ M`. -/
theorem grassmannian_sw_classes_algIndependent (k M : ℕ)
    (P Q : MvPolynomial (Fin k) (ZMod 2))
    (hP : ∀ m ∈ P.support, swWeightedDeg m ≤ M)
    (hQ : ∀ m ∈ Q.support, swWeightedDeg m ≤ M)
    (heq : swPolynomialMap k M P = swPolynomialMap k M Q) : P = Q := by
  have hsub0 : swPolynomialMap k M (P - Q) = 0 := by rw [map_sub, heq, sub_self]
  have hdegPQ : ∀ m ∈ (P - Q).support, swWeightedDeg m ≤ M := fun m hm => by
    by_cases h1 : m ∈ P.support
    · exact hP m h1
    · exact hQ m (MvPolynomial.mem_support_iff.mpr fun h2 => (MvPolynomial.mem_support_iff.mp hm)
        (by rw [MvPolynomial.coeff_sub, MvPolynomial.notMem_support_iff.mp h1, h2, sub_self]))
  have hcomp : ∀ R : MvPolynomial (Fin k) (ZMod 2),
      pullbackAlgHom (TopCat.ofHom (splitMap k M)) (swPolynomialMap k M R) =
        evalRP k M (MvPolynomial.esymmAlgHom (Fin k) (ZMod 2) k R).val := by
    intro R; induction R using MvPolynomial.induction_on with
    | C r => simp [swPolynomialMap]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a j ha =>
      rw [map_mul, map_mul, map_mul, Subalgebra.coe_mul, map_mul, ha]; congr 1
      simp only [swPolynomialMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, MvPolynomial.esymmAlgHom_apply]
      rw [splitMap_pullback_swClass_eq_esymm k M (j.val + 1)]
  have hesymm0 : (MvPolynomial.esymmAlgHom (Fin k) (ZMod 2) k (P - Q)).val = 0 :=
    rpPi_mvPoly_eval_injective k M _ (fun d hd a =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans
        (esymmAlgHom_support_totalDeg_le (P - Q) hdegPQ d hd)) (by rw [← hcomp (P - Q), hsub0, map_zero])
  exact sub_eq_zero.mp (MvPolynomial.esymmAlgHom_fin_injective (ZMod 2) le_rfl (Subtype.ext (by simpa using hesymm0)))

/-- **Concrete witness in `H^*(Gr_2(ℝ^{10}); 𝔽₂)`:** the five universal Stiefel–Whitney monomials
`w₁(γ₂), w₂(γ₂), w₁(γ₂)², w₁(γ₂) w₂(γ₂), w₂(γ₂)²` are nonzero and linearly independent over `𝔽₂`. -/
theorem grassmannian_gr2_sw_witness :
    let w₁ := topToRing (Grassmannian 2 (2 * (4 + 1))) 1 (bundleSWClass 2 (TautFiber 2 (2 * (4 + 1))) 1)
    let w₂ := topToRing (Grassmannian 2 (2 * (4 + 1))) 2 (bundleSWClass 2 (TautFiber 2 (2 * (4 + 1))) 2)
    let v : Fin 5 → Mod2CohomologyRing (TopCat.of (Grassmannian 2 (2 * (4 + 1)))) :=
      ![w₁, w₂, w₁ ^ 2, w₁ * w₂, w₂ ^ 2]
    (∀ i : Fin 5, v i ≠ 0) ∧ LinearIndependent (ZMod 2) v := by
  intro w₁ w₂ v
  let m : Fin 5 → (Fin 2 →₀ ℕ) :=
    ![Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 0 2,
      Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2]
  have hm_deg : ∀ i : Fin 5, swWeightedDeg (m i) ≤ 4 := fun i => by
    fin_cases i <;> simp [m, swWeightedDeg, Fin.sum_univ_two]
  have hm_inj : Function.Injective m := fun i j hij => by
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hij
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hij
      simp [m] at h0 h1
  have hm_val : ∀ i : Fin 5, swPolynomialMap 2 4 (MvPolynomial.monomial (m i) 1) = v i := by
    have hX0 : swPolynomialMap 2 4 (MvPolynomial.X 0) = w₁ := by simp [swPolynomialMap, w₁]
    have hX1 : swPolynomialMap 2 4 (MvPolynomial.X 1) = w₂ := by simp [swPolynomialMap, w₂]
    intro i; fin_cases i
    · change swPolynomialMap 2 4 (MvPolynomial.monomial (Finsupp.single 0 1) 1) = w₁; rw [← MvPolynomial.X_pow_eq_monomial, pow_one, hX0]
    · change swPolynomialMap 2 4 (MvPolynomial.monomial (Finsupp.single 1 1) 1) = w₂; rw [← MvPolynomial.X_pow_eq_monomial, pow_one, hX1]
    · change swPolynomialMap 2 4 (MvPolynomial.monomial (Finsupp.single 0 2) 1) = w₁ ^ 2; rw [← MvPolynomial.X_pow_eq_monomial, map_pow, hX0]
    · change swPolynomialMap 2 4 (MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1) = w₁ * w₂
      rw [show MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (1 : ZMod 2) =
        MvPolynomial.X 0 * MvPolynomial.X 1 by rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one], map_mul, hX0, hX1]
    · change swPolynomialMap 2 4 (MvPolynomial.monomial (Finsupp.single 1 2) 1) = w₂ ^ 2; rw [← MvPolynomial.X_pow_eq_monomial, map_pow, hX1]
  have hlin : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    let P : MvPolynomial (Fin 2) (ZMod 2) := ∑ i : Fin 5, MvPolynomial.monomial (m i) (c i)
    have hP_deg : ∀ d ∈ P.support, swWeightedDeg d ≤ 4 := fun d hd => by
      rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd) with ⟨i, _, hdi⟩
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hdi)]; exact hm_deg i
    have hP0 : swPolynomialMap 2 4 P = 0 := by
      have hterm : ∀ i : Fin 5, swPolynomialMap 2 4 (MvPolynomial.monomial (m i) (c i)) = c i • v i := fun i => by
        rw [show MvPolynomial.monomial (m i) (c i) = MvPolynomial.C (c i) * MvPolynomial.monomial (m i) 1 by
          rw [MvPolynomial.C_mul_monomial, mul_one], map_mul, hm_val i,
          show swPolynomialMap 2 4 (MvPolynomial.C (c i)) = algebraMap (ZMod 2) _ (c i) by simp [swPolynomialMap], Algebra.smul_def]
      simpa [P, map_sum, hterm] using hc
    have hP_eq0 : P = 0 := grassmannian_sw_classes_algIndependent 2 4 P 0 hP_deg (by simp) (by rw [hP0, map_zero])
    intro i; have hcoeff := congrArg (MvPolynomial.coeff (m i)) hP_eq0
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum,
      Finset.sum_eq_single i (fun _ _ hji => by rw [MvPolynomial.coeff_monomial, if_neg (fun h => hji (hm_inj h))])
        (fun h => absurd (Finset.mem_univ _) h)] at hcoeff
    simpa [MvPolynomial.coeff_monomial] using hcoeff
  exact ⟨fun i => hlin.ne_zero i, hlin⟩

end SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
