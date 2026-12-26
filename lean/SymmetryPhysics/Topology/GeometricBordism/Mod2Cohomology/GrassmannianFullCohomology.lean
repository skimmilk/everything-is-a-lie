/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.FlagManifoldCohomology

/-!
# Full Mod-2 Cohomology of Real Grassmannians below `N - k`

Establishes the complete mod-2 cohomology ring of `Grassmannian k N` in degrees `< N - k`:

1. **Flag splitting (`orthoFlagsSumProj_pullback_swClass_eq_esymm`):** pulling back `w_n(γ_k)`
   along `orthoFlagsSumProj k N : OrthoFlags k N → Gr_k(ℝ^N)` yields the `n`-th elementary
   symmetric polynomial `σ_n(x₁, …, x_k)`.
2. **Full Grassmannian cohomology (`grassmannian_swPoly_bijective`):** via Euclidean-division
   monomial counting and `partialFlagsStep_lerayHirsch_bijective`, the weighted-degree-`m`
   Stiefel–Whitney polynomial map `swPolyDeg k m →ₗ[ZMod 2] H^m(Gr_k(ℝ^N); 𝔽₂)` is bijective
   for every `m < N - k`.
-/

noncomputable section

open CategoryTheory Matrix Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.GrassmannianFull

open SymmetryPhysics.Topology.GeometricBordism.FlagCohomology
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Splitting of `TautFiber k N` over `OrthoFlags k N` -/

private abbrev orthoE1 (k N : ℕ) : OrthoFlags (k + 1) N → Type := Bundle.Pullback ((orthoFlagsSumProj k N).comp (orthoFlagsDrop k N)) (TautFiber k N)
private abbrev orthoE2 (k N : ℕ) : OrthoFlags (k + 1) N → Type := Bundle.Pullback (orthoFlagsLine (k + 1) N (Fin.last k)) (TautFiber 1 N)
private abbrev orthoE3 (k N : ℕ) : OrthoFlags (k + 1) N → Type := Bundle.Pullback (orthoFlagsSumProj (k + 1) N) (TautFiber (k + 1) N)

local instance instAddCommGroupOrthoE1 (k N : ℕ) (p : OrthoFlags (k + 1) N) : AddCommGroup (orthoE1 k N p) :=
  { (inferInstanceAs (AddCommGroup (TautFiber k N _)) : AddCommGroup (orthoE1 k N p)) with
    toAddCommMonoid := instAddCommMonoidPullback (TautFiber k N) ((orthoFlagsSumProj k N).comp (orthoFlagsDrop k N)) p }
local instance instModuleOrthoE1 (k N : ℕ) (p : OrthoFlags (k + 1) N) : Module ℝ (orthoE1 k N p) := inferInstanceAs (Module ℝ (TautFiber k N _))
local instance instAddCommGroupOrthoE2 (k N : ℕ) (p : OrthoFlags (k + 1) N) : AddCommGroup (orthoE2 k N p) :=
  { (inferInstanceAs (AddCommGroup (TautFiber 1 N _)) : AddCommGroup (orthoE2 k N p)) with
    toAddCommMonoid := instAddCommMonoidPullback (TautFiber 1 N) (orthoFlagsLine (k + 1) N (Fin.last k)) p }
local instance instModuleOrthoE2 (k N : ℕ) (p : OrthoFlags (k + 1) N) : Module ℝ (orthoE2 k N p) := inferInstanceAs (Module ℝ (TautFiber 1 N _))
local instance instAddCommGroupOrthoE3 (k N : ℕ) (p : OrthoFlags (k + 1) N) : AddCommGroup (orthoE3 k N p) :=
  { (inferInstanceAs (AddCommGroup (TautFiber (k + 1) N _)) : AddCommGroup (orthoE3 k N p)) with
    toAddCommMonoid := instAddCommMonoidPullback (TautFiber (k + 1) N) (orthoFlagsSumProj (k + 1) N) p }
local instance instModuleOrthoE3 (k N : ℕ) (p : OrthoFlags (k + 1) N) : Module ℝ (orthoE3 k N p) := inferInstanceAs (Module ℝ (TautFiber (k + 1) N _))

private lemma orthoFlagsSumProj_succ_val (k N : ℕ) (p : OrthoFlags (k + 1) N) :
    (orthoFlagsSumProj (k + 1) N p).1 = (orthoFlagsSumProj k N (orthoFlagsDrop k N p)).1 + (p.1 (Fin.last k)).1 :=
  Fin.sum_univ_castSucc (fun i : Fin (k + 1) => (p.1 i).1)

private lemma orthoFlags_sum_mul_last (k N : ℕ) (p : OrthoFlags (k + 1) N) :
    (orthoFlagsSumProj k N (orthoFlagsDrop k N p)).1 * (p.1 (Fin.last k)).1 = 0 ∧
    (p.1 (Fin.last k)).1 * (orthoFlagsSumProj k N (orthoFlagsDrop k N p)).1 = 0 :=
  ⟨by change (∑ i : Fin k, (p.1 i.castSucc).1) * (p.1 (Fin.last k)).1 = 0
      rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ => p.2 i.castSucc (Fin.last k) (Fin.castSucc_ne_last i),
   by change (p.1 (Fin.last k)).1 * (∑ i : Fin k, (p.1 i.castSucc).1) = 0
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun i _ => p.2 (Fin.last k) i.castSucc (Fin.castSucc_ne_last i).symm⟩

private def orthoSplitFib (k N : ℕ) (p : OrthoFlags (k + 1) N) : orthoE3 k N p ≃ₜ orthoE1 k N p × orthoE2 k N p := by
  let P := (orthoFlagsSumProj k N).comp (orthoFlagsDrop k N) p
  let L := orthoFlagsLine (k + 1) N (Fin.last k) p
  have hPL : P.1 * L.1 = 0 ∧ L.1 * P.1 = 0 := orthoFlags_sum_mul_last k N p
  have h1 : ∀ v : orthoE3 k N p, P.1 *ᵥ (P.1 *ᵥ (v : TautFiber (k + 1) N _).1) = P.1 *ᵥ (v : TautFiber (k + 1) N _).1 := fun v => by rw [Matrix.mulVec_mulVec, P.2.2.1]
  have h2 : ∀ v : orthoE3 k N p, L.1 *ᵥ (L.1 *ᵥ (v : TautFiber (k + 1) N _).1) = L.1 *ᵥ (v : TautFiber (k + 1) N _).1 := fun v => by rw [Matrix.mulVec_mulVec, L.2.2.1]
  have h3 : ∀ uw : orthoE1 k N p × orthoE2 k N p,
      (orthoFlagsSumProj (k + 1) N p).1 *ᵥ ((uw.1 : TautFiber k N P).1 + (uw.2 : TautFiber 1 N L).1 : Fin N → ℝ) =
        ((uw.1 : TautFiber k N P).1 + (uw.2 : TautFiber 1 N L).1 : Fin N → ℝ) := fun ⟨u, w⟩ => by
    have hu : P.1 *ᵥ (u : TautFiber k N P).1 = (u : TautFiber k N P).1 := u.2
    have hw : L.1 *ᵥ (w : TautFiber 1 N L).1 = (w : TautFiber 1 N L).1 := w.2
    have hPw : P.1 *ᵥ (w : TautFiber 1 N L).1 = 0 := by rw [← hw, Matrix.mulVec_mulVec, hPL.1, Matrix.zero_mulVec]
    have hLu : L.1 *ᵥ (u : TautFiber k N P).1 = 0 := by rw [← hu, Matrix.mulVec_mulVec, hPL.2, Matrix.zero_mulVec]
    change (orthoFlagsSumProj (k + 1) N p).1 *ᵥ ((u : TautFiber k N P).1 + (w : TautFiber 1 N L).1 : Fin N → ℝ) = _
    rw [orthoFlagsSumProj_succ_val]
    change (P.1 + L.1) *ᵥ ((u : TautFiber k N P).1 + (w : TautFiber 1 N L).1 : Fin N → ℝ) = _
    rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, hu, hw, hPw, hLu, add_zero, zero_add]
  have hprojCont : ∀ (M : Matrix (Fin N) (Fin N) ℝ), Continuous (fun v : orthoE3 k N p => (EuclideanSpace.equiv (Fin N) ℝ).symm (M *ᵥ (v : TautFiber (k + 1) N _).1)) := fun M =>
    (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul ((EuclideanSpace.proj j).continuous.comp (continuous_subtype_val : Continuous (fun v : TautFiber (k + 1) N _ => v.1))))
  exact
    { toFun := fun v => (⟨(EuclideanSpace.equiv (Fin N) ℝ).symm (P.1 *ᵥ (v : TautFiber (k + 1) N _).1), h1 v⟩,
        ⟨(EuclideanSpace.equiv (Fin N) ℝ).symm (L.1 *ᵥ (v : TautFiber (k + 1) N _).1), h2 v⟩)
      invFun := fun uw => ⟨(uw.1 : TautFiber k N P).1 + (uw.2 : TautFiber 1 N L).1, h3 uw⟩
      left_inv := fun v => Subtype.ext (PiLp.ext fun i => by have hv := congrFun v.2 i; rw [orthoFlagsSumProj_succ_val, Matrix.add_mulVec] at hv; exact hv)
      right_inv := fun ⟨u, w⟩ => by
        have hu : P.1 *ᵥ (u : TautFiber k N P).1 = (u : TautFiber k N P).1 := u.2
        have hw : L.1 *ᵥ (w : TautFiber 1 N L).1 = (w : TautFiber 1 N L).1 := w.2
        have hPw : P.1 *ᵥ (w : TautFiber 1 N L).1 = 0 := by rw [← hw, Matrix.mulVec_mulVec, hPL.1, Matrix.zero_mulVec]
        have hLu : L.1 *ᵥ (u : TautFiber k N P).1 = 0 := by rw [← hu, Matrix.mulVec_mulVec, hPL.2, Matrix.zero_mulVec]
        refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) (Subtype.ext (PiLp.ext fun i => ?_))
        · change (P.1 *ᵥ ((u : TautFiber k N P).1 + (w : TautFiber 1 N L).1 : Fin N → ℝ)) i = (u : TautFiber k N P).1 i; rw [Matrix.mulVec_add, hu, hPw]; simp
        · change (L.1 *ᵥ ((u : TautFiber k N P).1 + (w : TautFiber 1 N L).1 : Fin N → ℝ)) i = (w : TautFiber 1 N L).1 i; rw [Matrix.mulVec_add, hw, hLu]; simp
      continuous_toFun :=
        (continuous_induced_rng.mpr (hprojCont P.1) : Continuous fun v : orthoE3 k N p =>
          (⟨(EuclideanSpace.equiv (Fin N) ℝ).symm (P.1 *ᵥ (v : TautFiber (k + 1) N _).1), h1 v⟩ : TautFiber k N P)).prodMk
        (continuous_induced_rng.mpr (hprojCont L.1) : Continuous fun v : orthoE3 k N p =>
          (⟨(EuclideanSpace.equiv (Fin N) ℝ).symm (L.1 *ᵥ (v : TautFiber (k + 1) N _).1), h2 v⟩ : TautFiber 1 N L))
      continuous_invFun :=
        (continuous_induced_rng.mpr (((continuous_subtype_val : Continuous (fun u : TautFiber k N P => u.1)).comp continuous_fst).add
          ((continuous_subtype_val : Continuous (fun w : TautFiber 1 N L => w.1)).comp continuous_snd)) :
          Continuous fun uw : orthoE1 k N p × orthoE2 k N p =>
            (⟨(uw.1 : TautFiber k N P).1 + (uw.2 : TautFiber 1 N L).1, h3 uw⟩ : TautFiber (k + 1) N (orthoFlagsSumProj (k + 1) N p))) }

private lemma orthoFlags_sw_succ_step (k N n : ℕ) :
    Mod2CapProduct.cohomologyMap (topSSetMap (orthoFlagsSumProj (k + 1) N)) n (bundleSWClass (k + 1) (TautFiber (k + 1) N) n) =
      ∑ i : Fin (n + 1), topCohomologyCast (by have := i.isLt; omega : i.val + (n - i.val) = n)
        (Mod2CapProduct.cup (topSSet (OrthoFlags (k + 1) N))
          (Mod2CapProduct.cohomologyMap (topSSetMap (orthoFlagsDrop k N)) i.val
            (Mod2CapProduct.cohomologyMap (topSSetMap (orthoFlagsSumProj k N)) i.val (bundleSWClass k (TautFiber k N) i.val)))
          (Mod2CapProduct.cohomologyMap (topSSetMap (orthoFlagsLine (k + 1) N (Fin.last k))) (n - i.val)
            (bundleSWClass 1 (TautFiber 1 N) (n - i.val)))) := by
  let pE := fun {B B' : Type} {E : B → Type} [∀ b, TopologicalSpace (E b)] (f : B' → B) (b : B') =>
    ({ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
       continuous_toFun := continuous_def.mpr fun _ h => h, continuous_invFun := continuous_def.mpr fun _ h => h } : (f *ᵖ E) b ≃ₜ E (f b))
  have hE3 : bundleSWClass (k + 1) (orthoE3 k N) n =
      Mod2CapProduct.cohomologyMap (topSSetMap (orthoFlagsSumProj (k + 1) N)) n (bundleSWClass (k + 1) (TautFiber (k + 1) N) n) :=
    bundleSWClassGen_pullback (E₁ := orthoE3 k N) (E₂ := TautFiber (k + 1) N) (eucEquivFin (k + 1)) (eucEquivFin_nonzero _)
      (eucEquivFin (k + 1)) (eucEquivFin_nonzero _) (orthoFlagsSumProj (k + 1) N) ⟨Bundle.Pullback.lift _, Pullback.continuous_lift _ _ _⟩
      (fun _ => rfl) (fun b => ⟨pE _ b, fun _ => rfl, fun _ => Iff.rfl⟩) n
  have hE1 : ∀ i, bundleSWClass k (orthoE1 k N) i =
      Mod2CapProduct.cohomologyMap (topSSetMap ((orthoFlagsSumProj k N).comp (orthoFlagsDrop k N))) i (bundleSWClass k (TautFiber k N) i) := fun i =>
    bundleSWClassGen_pullback (E₁ := orthoE1 k N) (E₂ := TautFiber k N) (eucEquivFin k) (eucEquivFin_nonzero _)
      (eucEquivFin k) (eucEquivFin_nonzero _) ((orthoFlagsSumProj k N).comp (orthoFlagsDrop k N))
      ⟨Bundle.Pullback.lift _, Pullback.continuous_lift _ _ _⟩ (fun _ => rfl) (fun b => ⟨pE _ b, fun _ => rfl, fun _ => Iff.rfl⟩) i
  have hE2 : ∀ j, bundleSWClass 1 (orthoE2 k N) j =
      Mod2CapProduct.cohomologyMap (topSSetMap (orthoFlagsLine (k + 1) N (Fin.last k))) j (bundleSWClass 1 (TautFiber 1 N) j) := fun j =>
    bundleSWClassGen_pullback (E₁ := orthoE2 k N) (E₂ := TautFiber 1 N) (eucEquivFin 1) (eucEquivFin_nonzero _)
      (eucEquivFin 1) (eucEquivFin_nonzero _) (orthoFlagsLine (k + 1) N (Fin.last k))
      ⟨Bundle.Pullback.lift _, Pullback.continuous_lift _ _ _⟩ (fun _ => rfl) (fun b => ⟨pE _ b, fun _ => rfl, fun _ => Iff.rfl⟩) j
  let φ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin (k + 1))) (orthoE3 k N),
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) (fun p => orthoE1 k N p × orthoE2 k N p)) :=
    ⟨fun q => Bundle.TotalSpace.mk q.1 (orthoSplitFib k N q.1 q.2), by
      rw [(FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin k)) (orthoE1 k N) (EuclideanSpace ℝ (Fin 1)) (orthoE2 k N)).continuous_iff]
      have hvec : Continuous (fun q : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (k + 1))) (orthoE3 k N) => q.2.1) :=
        continuous_snd.comp ((isInducing_tautEmbed (k + 1) N).continuous.comp (Pullback.continuous_lift _ _ _))
      refine Continuous.prodMk ?_ ?_
      · rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k)) (TautFiber k N) ((orthoFlagsSumProj k N).comp (orthoFlagsDrop k N))).continuous_iff]
        refine (Pullback.continuous_proj _ _ _).prodMk ((isInducing_tautEmbed k N).continuous_iff.mpr ?_)
        refine (((orthoFlagsSumProj k N).comp (orthoFlagsDrop k N)).continuous.comp (Pullback.continuous_proj _ _ _)).prodMk
          ((EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
            ((continuous_apply j).comp ((continuous_apply i).comp (continuous_grassmannian_val.comp
              (((orthoFlagsSumProj k N).comp (orthoFlagsDrop k N)).continuous.comp (Pullback.continuous_proj _ _ _))))).mul
              ((EuclideanSpace.proj j).continuous.comp hvec)))
      · rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 1)) (TautFiber 1 N) (orthoFlagsLine (k + 1) N (Fin.last k))).continuous_iff]
        refine (Pullback.continuous_proj _ _ _).prodMk ((isInducing_tautEmbed 1 N).continuous_iff.mpr ?_)
        refine ((orthoFlagsLine (k + 1) N (Fin.last k)).continuous.comp (Pullback.continuous_proj _ _ _)).prodMk
          ((EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
            ((continuous_apply j).comp ((continuous_apply i).comp (continuous_grassmannian_val.comp
              ((orthoFlagsLine (k + 1) N (Fin.last k)).continuous.comp (Pullback.continuous_proj _ _ _))))).mul
              ((EuclideanSpace.proj j).continuous.comp hvec)))⟩
  have hnz : ∀ p (v : orthoE3 k N p), v ≠ 0 ↔ orthoSplitFib k N p v ≠ 0 := fun p v => by
    constructor <;> intro h h0
    · apply h; have h1 := congrArg (orthoSplitFib k N p).symm h0
      rw [(orthoSplitFib k N p).symm_apply_apply] at h1; exact h1.trans (Subtype.ext (by change (0 : EuclideanSpace ℝ (Fin N)) + 0 = 0; simp))
    · apply h; subst h0; exact Prod.ext (Subtype.ext (PiLp.ext fun i => by change (_ *ᵥ (0 : Fin N → ℝ)) i = 0; simp))
        (Subtype.ext (PiLp.ext fun i => by change (_ *ᵥ (0 : Fin N → ℝ)) i = 0; simp))
  rw [← hE3, bundleSWClass_whitney_product (orthoE1 k N) (orthoE2 k N) (orthoE3 k N) φ (fun _ => rfl)
    (fun p => ⟨orthoSplitFib k N p, fun _ => rfl, hnz p⟩) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hE1 i.val, hE2 (n - i.val), topCohomologyMap_comp_eq_t (f := orthoFlagsDrop k N) (g := orthoFlagsSumProj k N)
    (h := (orthoFlagsSumProj k N).comp (orthoFlagsDrop k N)) (fun _ => rfl)]

lemma esymm_fin_succ_zmod2 (k m : ℕ) :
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
  · symm; refine Finset.sum_bij (fun t _ => t.map emb) ?_ (fun _ _ _ _ h => Finset.map_injective emb h) ?_ (fun t _ => by rw [Finset.prod_map]; rfl)
    · intro t ht; simp only [S, emb, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_map, Finset.mem_map, Function.Embedding.coeFn_mk] at ht ⊢
      exact ⟨ht, fun ⟨a, _, ha⟩ => Fin.castSucc_ne_last a ha⟩
    · intro s hs; simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      have hmap : (s.preimage Fin.castSucc (fun _ _ _ _ h => Fin.castSucc_injective k h)).map emb = s := by
        ext x; simp only [emb, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ Finset.mem_preimage.mp ha, fun hx => Fin.lastCases (fun h => absurd h hs.2) (fun a ha => ⟨a, Finset.mem_preimage.mpr ha, rfl⟩) x hx⟩
      exact ⟨s.preimage Fin.castSucc (fun _ _ _ _ h => Fin.castSucc_injective k h),
        by simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]; rw [← Finset.card_map emb, hmap]; exact hs.1, hmap⟩
  · symm; refine Finset.sum_bij (fun t _ => insert (Fin.last k) (t.map emb)) ?_ ?_ ?_ ?_
    · intro t ht; simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at ht ⊢
      have hnot : Fin.last k ∉ t.map emb := by simp only [emb, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]; exact fun a _ ha => Fin.castSucc_ne_last a ha
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, ht]; exact ⟨rfl, Finset.mem_insert_self _ _⟩
    · intro t₁ _ t₂ _ h
      have h1 : Fin.last k ∉ t₁.map emb := by simp only [emb, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]; exact fun a _ ha => Fin.castSucc_ne_last a ha
      have h2 : Fin.last k ∉ t₂.map emb := by simp only [emb, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]; exact fun a _ ha => Fin.castSucc_ne_last a ha
      have heq := congrArg (fun u => u.erase (Fin.last k)) h; rw [Finset.erase_insert h1, Finset.erase_insert h2] at heq; exact Finset.map_injective emb heq
    · intro s hs; simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      let s' := s.erase (Fin.last k); have hs'_not : Fin.last k ∉ s' := Finset.notMem_erase _ _
      have hmap : (s'.preimage Fin.castSucc (fun _ _ _ _ h => Fin.castSucc_injective k h)).map emb = s' := by
        ext x; simp only [emb, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ Finset.mem_preimage.mp ha, fun hx => Fin.lastCases (fun h => absurd h hs'_not) (fun a ha => ⟨a, Finset.mem_preimage.mpr ha, rfl⟩) x hx⟩
      exact ⟨s'.preimage Fin.castSucc (fun _ _ _ _ h => Fin.castSucc_injective k h),
        by simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]; rw [← Finset.card_map emb, hmap]
           have hcard : s'.card = s.card - 1 := Finset.card_erase_of_mem hs.2
           have hs1 := hs.1; omega,
        by rw [hmap, Finset.insert_erase hs.2]⟩
    · intro t _
      have hnot : Fin.last k ∉ t.map emb := by simp only [emb, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]; exact fun a _ ha => Fin.castSucc_ne_last a ha
      rw [Finset.prod_insert hnot, Finset.prod_map, mul_comm]; rfl

/-- **Flag splitting formula:** pulling back `w_n(γ_k)` along `orthoFlagsSumProj k N` yields
the `n`-th elementary symmetric polynomial `σ_n(x₁, …, x_k)`. -/
theorem orthoFlagsSumProj_pullback_swClass_eq_esymm (k N n : ℕ) :
    pullbackAlgHom (TopCat.ofHom (orthoFlagsSumProj k N))
        (topToRing (Grassmannian k N) n (bundleSWClass k (TautFiber k N) n)) =
      evalOrthoFlagsRing k N (MvPolynomial.esymm (Fin k) (ZMod 2) n) := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => rw [bundleSWClass_zero, topToRing_one, map_one, MvPolynomial.esymm_zero, map_one]
    | succ m => rw [bundleSWClass_of_gt 0 _ (Nat.succ_pos m), map_zero, map_zero, MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty, map_zero]
  | succ k ih =>
    cases n with
    | zero => rw [bundleSWClass_zero, topToRing_one, map_one, MvPolynomial.esymm_zero, map_one]
    | succ m =>
      rw [topToRing_pullback, orthoFlags_sw_succ_step k N (m + 1), map_sum]
      have hterm : ∀ i : Fin (m + 2),
          topToRing (OrthoFlags (k + 1) N) (m + 1)
            (topCohomologyCast (by have := i.isLt; omega : i.val + ((m + 1) - i.val) = m + 1)
              (Mod2CapProduct.cup (topSSet _)
                (Mod2CapProduct.cohomologyMap (topSSetMap (orthoFlagsDrop k N)) i.val
                  (Mod2CapProduct.cohomologyMap (topSSetMap (orthoFlagsSumProj k N)) i.val (bundleSWClass k _ i.val)))
                (Mod2CapProduct.cohomologyMap (topSSetMap (orthoFlagsLine (k + 1) N (Fin.last k))) ((m + 1) - i.val)
                  (bundleSWClass 1 (TautFiber 1 N) ((m + 1) - i.val))))) =
          pullbackAlgHom (TopCat.ofHom (orthoFlagsDrop k N)) (evalOrthoFlagsRing k N (MvPolynomial.esymm (Fin k) (ZMod 2) i.val)) *
          pullbackAlgHom (TopCat.ofHom (orthoFlagsLine (k + 1) N (Fin.last k)))
            (topToRing (Grassmannian 1 N) ((m + 1) - i.val) (bundleSWClass 1 (TautFiber 1 N) ((m + 1) - i.val))) := fun i => by
        rw [topToRing_cast, ← topToRing_mul, ← topToRing_pullback, ← topToRing_pullback, ← topToRing_pullback, ih i.val]
      simp_rw [hterm]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hrest : ∑ i : Fin m, pullbackAlgHom (TopCat.ofHom (orthoFlagsDrop k N)) (evalOrthoFlagsRing k N (MvPolynomial.esymm (Fin k) (ZMod 2) i.val)) *
          pullbackAlgHom (TopCat.ofHom (orthoFlagsLine (k + 1) N (Fin.last k))) (topToRing (Grassmannian 1 N) ((m + 1) - i.val) (bundleSWClass 1 (TautFiber 1 N) ((m + 1) - i.val))) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [bundleSWClass_of_gt 1 (TautFiber 1 N) (by have := i.isLt; omega : 1 < (m + 1) - i.val), map_zero, map_zero, mul_zero]
      simp only [Fin.val_castSucc, Fin.val_last, hrest, zero_add]
      have hw0 : ∀ r, r = 0 → topToRing (Grassmannian 1 N) r (bundleSWClass 1 (TautFiber 1 N) r) = 1 := by rintro _ rfl; rw [bundleSWClass_zero, topToRing_one]
      have hw1 : ∀ r, r = 1 → pullbackAlgHom (TopCat.ofHom (orthoFlagsLine (k + 1) N (Fin.last k)))
          (topToRing (Grassmannian 1 N) r (bundleSWClass 1 (TautFiber 1 N) r)) = evalOrthoFlagsRing (k + 1) N (MvPolynomial.X (Fin.last k)) := by
        rintro _ rfl; rw [topToRing_pullback]; simp [evalOrthoFlagsRing, orthoFlagsXi]
      rw [hw1 (m + 1 - m) (by omega), hw0 (m + 1 - (m + 1)) (Nat.sub_self _), map_one, mul_one]
      have hren : ∀ P : MvPolynomial (Fin k) (ZMod 2),
          pullbackAlgHom (TopCat.ofHom (orthoFlagsDrop k N)) (evalOrthoFlagsRing k N P) = evalOrthoFlagsRing (k + 1) N (MvPolynomial.rename Fin.castSucc P) := fun P => by
        induction P using MvPolynomial.induction_on with
        | C r => simp [evalOrthoFlagsRing]
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a j ha =>
          rw [map_mul, map_mul, map_mul, MvPolynomial.rename_X, map_mul, ha]; congr 1
          simp only [evalOrthoFlagsRing, MvPolynomial.aeval_X]; rw [topToRing_pullback]
          exact congrArg (topToRing _ 1) (topCohomologyMap_comp_eq_t (f := orthoFlagsDrop k N) (g := orthoFlagsLine k N j)
            (h := orthoFlagsLine (k + 1) N j.castSucc) (fun _ => rfl) 1 (bundleSWClass 1 (TautFiber 1 N) 1))
      rw [hren, hren, esymm_fin_succ_zmod2, map_add, map_mul]; exact add_comm _ _

/-! ### 2. Full Grassmannian Cohomology below `N - k` -/

/-- Weighted-degree-`m` Stiefel–Whitney polynomials in `𝔽₂[w₁, …, w_k]`. -/
def swPolyDeg (k m : ℕ) : Submodule (ZMod 2) (MvPolynomial (Fin k) (ZMod 2)) where
  carrier := Set.ofPred fun P => ∀ d ∈ P.support, ∑ j : Fin k, (j.1 + 1) * d j = m
  add_mem' {P Q} hP hQ d hd := (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim (hP d) (hQ d)
  zero_mem' d hd := by simp at hd
  smul_mem' c {P} hP d hd := hP d (MvPolynomial.support_smul hd)

/-- Ring homomorphism `𝔽₂[w₁, …, w_k] →ₐ[ZMod 2] H^*(Gr_k(ℝ^N); 𝔽₂)` sending `X j ↦ w_{j+1}(γ_k)`. -/
def swRingMap (k N : ℕ) : MvPolynomial (Fin k) (ZMod 2) →ₐ[ZMod 2] Mod2CohomologyRing (TopCat.of (Grassmannian k N)) :=
  MvPolynomial.aeval fun j : Fin k => topToRing (Grassmannian k N) (j.1 + 1) (bundleSWClass k (TautFiber k N) (j.1 + 1))

/-- Degree-`m` evaluation `swPolyDeg k m →ₗ[ZMod 2] H^m(Gr_k(ℝ^N); 𝔽₂)`. -/
def swPolyMapDeg (k N m : ℕ) : swPolyDeg k m →ₗ[ZMod 2] topCohomology (Grassmannian k N) m where
  toFun P := (topCohomologyEquivSingular (Grassmannian k N) m).symm (swRingMap k N P.1 m)
  map_add' P Q := by simp [map_add, DirectSum.add_apply]
  map_smul' c P := by simp [map_smul, DirectSum.smul_apply]

lemma topToRing_swPolyMapDeg (k N m : ℕ) (P : swPolyDeg k m) :
    topToRing (Grassmannian k N) m (swPolyMapDeg k N m P) = swRingMap k N P.1 := by
  have hhom : ∀ (d : Fin k →₀ ℕ) (c : ZMod 2), ∑ j : Fin k, (j.1 + 1) * d j = m →
      ∃ y : topCohomology (Grassmannian k N) m, swRingMap k N (MvPolynomial.monomial d c) = topToRing (Grassmannian k N) m y := by
    intro d c hd
    have hpow : ∀ (a : ℕ) (x : topCohomology (Grassmannian k N) a) (e : ℕ),
        ∃ y : topCohomology (Grassmannian k N) (a * e), topToRing _ a x ^ e = topToRing _ (a * e) y := fun a x e => by
      induction e with
      | zero => exact ⟨topCohomologyCast (Nat.mul_zero a).symm (cohomologyOne _), by rw [pow_zero, topToRing_cast, topToRing_one]⟩
      | succ e ihe => rcases ihe with ⟨ye, hye⟩; exact ⟨topCohomologyCast (Nat.mul_succ a e).symm (cup (topSSet _) ye x), by rw [pow_succ, hye, topToRing_cast, topToRing_mul]⟩
    have hprod : ∀ (s : Finset (Fin k)), ∃ y : topCohomology (Grassmannian k N) (∑ j ∈ s, (j.1 + 1) * d j),
        ∏ j ∈ s, topToRing (Grassmannian k N) (j.1 + 1) (bundleSWClass k (TautFiber k N) (j.1 + 1)) ^ d j = topToRing _ _ y := by
      intro s; induction s using Finset.induction_on with
      | empty => exact ⟨topCohomologyCast (Finset.sum_empty (f := fun j : Fin k => (j.1 + 1) * d j)).symm (cohomologyOne _), by rw [Finset.prod_empty, topToRing_cast, topToRing_one]⟩
      | @insert a s ha ih =>
        rcases ih with ⟨ys, hys⟩; rcases hpow (a.1 + 1) (bundleSWClass k (TautFiber k N) (a.1 + 1)) (d a) with ⟨ya, hya⟩
        exact ⟨topCohomologyCast (Finset.sum_insert ha).symm (cup (topSSet _) ya ys), by rw [Finset.prod_insert ha, hya, hys, topToRing_cast, topToRing_mul]⟩
    rcases hprod Finset.univ with ⟨y, hy⟩
    refine ⟨c • topCohomologyCast hd y, ?_⟩
    rw [swRingMap, MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _), hy, map_smul, topToRing_cast, Algebra.smul_def]
  have hP : ∃ y : topCohomology (Grassmannian k N) m, swRingMap k N P.1 = topToRing (Grassmannian k N) m y := by
    rw [P.1.as_sum, map_sum]
    choose yf hyf using fun (d : Fin k →₀ ℕ) (hd : d ∈ P.1.support) => hhom d (MvPolynomial.coeff d P.1) (P.2 d hd)
    exact ⟨∑ d ∈ P.1.support.attach, yf d.1 d.2, by rw [map_sum, ← Finset.sum_attach P.1.support]; exact Finset.sum_congr rfl fun d _ => hyf d.1 d.2⟩
  rcases hP with ⟨y, hy⟩; rw [hy]; apply congrArg (topToRing _ m)
  change (topCohomologyEquivSingular _ m).symm ((swRingMap k N P.1) m) = y
  rw [hy, topToRing_apply, DirectSum.of_eq_same, LinearEquiv.symm_apply_apply]

lemma swPolyMapDeg_injective (k N m : ℕ) (hm : m < N - k) : Function.Injective (swPolyMapDeg k N m) := by
  have hcomp : ∀ P : MvPolynomial (Fin k) (ZMod 2),
      pullbackAlgHom (TopCat.ofHom (orthoFlagsSumProj k N)) (swRingMap k N P) =
        evalOrthoFlagsRing k N (MvPolynomial.esymmAlgHom (Fin k) (ZMod 2) k P).val := fun P => by
    induction P using MvPolynomial.induction_on with
    | C r => simp [swRingMap, evalOrthoFlagsRing]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a j ha =>
      rw [map_mul, map_mul, map_mul, Subalgebra.coe_mul, map_mul, ha]; congr 1
      simp only [swRingMap, MvPolynomial.aeval_X, MvPolynomial.esymmAlgHom_apply]
      exact orthoFlagsSumProj_pullback_swClass_eq_esymm k N (j.1 + 1)
  have hhom_esymm : ∀ (P : swPolyDeg k m), (MvPolynomial.esymmAlgHom (Fin k) (ZMod 2) k P.1).val ∈ homogPoly k m := by
    have hdeg_e : ∀ n d, d ∈ (MvPolynomial.esymm (Fin k) (ZMod 2) n).support → ∑ a : Fin k, d a = n := fun n d hd => by
      rw [MvPolynomial.support_esymm] at hd; rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
      rw [Finset.mem_powersetCard] at hs
      calc ∑ a : Fin k, (∑ i ∈ s, Finsupp.single i 1) a = ∑ i ∈ s, ∑ a : Fin k, (Finsupp.single i (1 : ℕ)) a := by simp only [Finsupp.finsetSum_apply]; rw [Finset.sum_comm]
        _ = n := by simp [hs.2]
    have hmul : ∀ {p q : MvPolynomial (Fin k) (ZMod 2)} {a b : ℕ},
        (∀ d ∈ p.support, ∑ i, d i = a) → (∀ d ∈ q.support, ∑ i, d i = b) → ∀ d ∈ (p * q).support, ∑ i, d i = a + b := fun hp hq d hd => by
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, hp d₁ hd₁, hq d₂ hd₂]
    have hpow : ∀ {p : MvPolynomial (Fin k) (ZMod 2)} {a r : ℕ},
        (∀ d ∈ p.support, ∑ i, d i = a) → ∀ d ∈ (p ^ r).support, ∑ i, d i = a * r := by
      intro p a r hp; induction r with
      | zero => intro d hd; rw [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hd; subst hd; simp
      | succ r ih => intro d hd; rw [pow_succ] at hd; rw [Nat.mul_succ]; exact hmul ih hp d hd
    intro P d hd; rw [P.1.as_sum, map_sum, AddSubmonoidClass.coe_finsetSum] at hd
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd) with ⟨e, he, hde⟩
    rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)] at hde
    have hC : ∀ d ∈ (MvPolynomial.C (MvPolynomial.coeff e P.1) : MvPolynomial (Fin k) (ZMod 2)).support, ∑ i, d i = 0 := fun d hd => by
      by_cases h0 : d = 0; · subst h0; simp
      · exact absurd (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm h0)]) (MvPolynomial.mem_support_iff.mp hd)
    have hpr : ∀ (s : Finset (Fin k)), ∀ d ∈ (∏ j ∈ s, MvPolynomial.esymm (Fin k) (ZMod 2) (j.1 + 1) ^ e j).support, ∑ i, d i = ∑ j ∈ s, (j.1 + 1) * e j := by
      intro s; induction s using Finset.induction_on with
      | empty => intro d hd; rw [Finset.prod_empty, MvPolynomial.support_one, Finset.mem_singleton] at hd; subst hd; simp
      | @insert j s hj ih => intro d hd; rw [Finset.prod_insert hj] at hd; rw [Finset.sum_insert hj]; exact hmul (hpow (hdeg_e (j.1 + 1))) ih d hd
    exact (hmul hC (hpr Finset.univ) d hde).trans (by rw [zero_add]; exact P.2 e he)
  intro P Q hPQ
  have h0 := congrArg (pullbackAlgHom (TopCat.ofHom (orthoFlagsSumProj k N))) (congrArg (topToRing _ m) hPQ)
  rw [topToRing_swPolyMapDeg, topToRing_swPolyMapDeg, hcomp, hcomp] at h0
  have h1 : evalOrthoFlagsDeg k N m ⟨_, hhom_esymm P⟩ = evalOrthoFlagsDeg k N m ⟨_, hhom_esymm Q⟩ :=
    topToRing_injective _ m (by rw [topToRing_evalOrthoFlagsDeg, topToRing_evalOrthoFlagsDeg]; exact h0)
  have h2 := congrArg Subtype.val ((evalOrthoFlagsDeg_bijective k N m hm).1 h1)
  exact Subtype.ext (MvPolynomial.esymmAlgHom_fin_injective (ZMod 2) le_rfl (Subtype.ext h2))

/-- Monomial index set matching `H^m(PartialFlags r k N; 𝔽₂)` via Euclidean division. -/
private abbrev SpecMonomials (r k m : ℕ) : Type :=
  {ef : (Fin (k - r) → Fin (m + 1)) × (Fin r → Fin (m + 1)) //
    (∑ j : Fin (k - r), (j.1 + 1) * (ef.1 j).1) + (∑ i : Fin r, (ef.2 i).1) = m}

private def specMonomialsStepFwd {r k m : ℕ} (hr : r < k) :
    SpecMonomials (r + 1) k m → Σ j : {j : Fin (k - r) // j.1 ≤ m}, SpecMonomials r k (m - j.1) :=
  let d := k - r
  have hd : 0 < d := by omega
  have hsub : k - (r + 1) + 1 = d := by omega
  let hcast : Fin (k - r) ≃ Fin (k - (r + 1) + 1) := finCongr hsub.symm
  fun ⟨⟨e, f⟩, hef⟩ =>
    have hef0 : (∑ j : Fin (k - (r + 1)), (j.1 + 1) * (e j).1) + (∑ i : Fin (r + 1), (f i).1) = m := hef
    let x := (f (Fin.last r)).1
    have hxle : x ≤ m := by
      have h1 : x ≤ ∑ i : Fin (r + 1), (f i).1 :=
        Finset.single_le_sum (f := fun i : Fin (r + 1) => (f i).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last r))
      omega
    let rem := x % d; let q := x / d
    have hrem_lt : rem < d := Nat.mod_lt x hd
    have hrem_le : rem ≤ m := (Nat.mod_le x d).trans hxle
    have hq_le : q ≤ m - rem := by have hdiv : d * q + rem = x := Nat.div_add_mod x d; have := Nat.le_mul_of_pos_left q hd; omega
    let e' : Fin (k - r) → Fin (m - rem + 1) := fun a =>
      Fin.lastCases (motive := fun _ => Fin (m - rem + 1)) ⟨q, Nat.lt_succ_of_le hq_le⟩ (fun b => ⟨(e b).1, by
        have hb : (b.1 + 1) * (e b).1 ≤ ∑ j : Fin (k - (r + 1)), (j.1 + 1) * (e j).1 :=
          Finset.single_le_sum (f := fun j : Fin (k - (r + 1)) => (j.1 + 1) * (e j).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        have h1 : (e b).1 ≤ (b.1 + 1) * (e b).1 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have h2 : x ≤ ∑ i : Fin (r + 1), (f i).1 :=
          Finset.single_le_sum (f := fun i : Fin (r + 1) => (f i).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last r))
        have h3 : rem ≤ x := Nat.mod_le x d; omega⟩) (hcast a)
    let f' : Fin r → Fin (m - rem + 1) := fun i => ⟨(f i.castSucc).1, by
      have hsum : ∑ i : Fin (r + 1), (f i).1 = (∑ i : Fin r, (f i.castSucc).1) + x := Fin.sum_univ_castSucc (fun i : Fin (r + 1) => (f i).1)
      have hi : (f i.castSucc).1 ≤ ∑ j : Fin r, (f j.castSucc).1 :=
        Finset.single_le_sum (f := fun j : Fin r => (f j.castSucc).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h3 : rem ≤ x := Nat.mod_le x d; omega⟩
    ⟨⟨⟨rem, hrem_lt⟩, hrem_le⟩, ⟨(e', f'), by
      have hsum_e : ∑ a : Fin (k - r), (a.1 + 1) * (e' a).1 = (∑ b : Fin (k - (r + 1)), (b.1 + 1) * (e b).1) + d * q := by
        rw [← Equiv.sum_comp hcast.symm, Fin.sum_univ_castSucc]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ => by simp only [e', Equiv.apply_symm_apply, Fin.lastCases_castSucc]; rfl)
          (by simp only [e', Equiv.apply_symm_apply, Fin.lastCases_last]; exact congrArg (· * q) hsub)
      have hsum_f : ∑ i : Fin (r + 1), (f i).1 = (∑ i : Fin r, (f' i).1) + x := Fin.sum_univ_castSucc (fun i : Fin (r + 1) => (f i).1)
      have hdiv : d * q + rem = x := Nat.div_add_mod x d
      change (∑ a : Fin (k - r), (a.1 + 1) * (e' a).1) + (∑ i : Fin r, (f' i).1) = m - rem; omega⟩⟩

private def specMonomialsStepBwd {r k m : ℕ} (hr : r < k) :
    (Σ j : {j : Fin (k - r) // j.1 ≤ m}, SpecMonomials r k (m - j.1)) → SpecMonomials (r + 1) k m :=
  let d := k - r
  have hsub : k - (r + 1) + 1 = d := by omega
  let hcast : Fin (k - r) ≃ Fin (k - (r + 1) + 1) := finCongr hsub.symm
  fun ⟨⟨⟨rem, hrem_lt⟩, hrem_le⟩, ⟨⟨e', f'⟩, hef'⟩⟩ =>
    let q := (e' (hcast.symm (Fin.last (k - (r + 1))))).1
    have hrem_le' : rem ≤ m := hrem_le
    have hef'' : (∑ a : Fin (k - r), (a.1 + 1) * (e' a).1) + (∑ i : Fin r, (f' i).1) = m - rem := hef'
    have hsum_e : ∑ a : Fin (k - r), (a.1 + 1) * (e' a).1 =
        (∑ b : Fin (k - (r + 1)), (b.1 + 1) * (e' (hcast.symm b.castSucc)).1) + d * q := by
      rw [← Equiv.sum_comp hcast.symm, Fin.sum_univ_castSucc]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => rfl) (congrArg (· * q) hsub)
    let e : Fin (k - (r + 1)) → Fin (m + 1) := fun b => ⟨(e' (hcast.symm b.castSucc)).1, by have := (e' (hcast.symm b.castSucc)).2; omega⟩
    let f : Fin (r + 1) → Fin (m + 1) := Fin.snoc (α := fun _ => Fin (m + 1))
      (fun i => ⟨(f' i).1, by have := (f' i).2; omega⟩) ⟨d * q + rem, by omega⟩
    ⟨(e, f), by
      have hfsum : ∑ i : Fin (r + 1), (f i).1 = (∑ i : Fin r, (f' i).1) + (d * q + rem) := by
        rw [Fin.sum_univ_castSucc]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by simp [f, Fin.snoc_castSucc]) (by simp [f, Fin.snoc_last])
      change (∑ b : Fin (k - (r + 1)), (b.1 + 1) * (e b).1) + (∑ i : Fin (r + 1), (f i).1) = m
      have hesum : ∑ b : Fin (k - (r + 1)), (b.1 + 1) * (e b).1 = ∑ b : Fin (k - (r + 1)), (b.1 + 1) * (e' (hcast.symm b.castSucc)).1 := rfl
      omega⟩

private def specMonomialsStepEquiv {r k m : ℕ} (hr : r < k) :
    SpecMonomials (r + 1) k m ≃ Σ j : {j : Fin (k - r) // j.1 ≤ m}, SpecMonomials r k (m - j.1) := by
  let d := k - r
  have hd : 0 < d := by omega
  have hsub : k - (r + 1) + 1 = d := by omega
  let hcast : Fin (k - r) ≃ Fin (k - (r + 1) + 1) := finCongr hsub.symm
  refine ⟨specMonomialsStepFwd hr, specMonomialsStepBwd hr, fun ⟨⟨e, f⟩, hef⟩ => ?_, fun ⟨⟨⟨rem, hrem_lt⟩, hrem_le⟩, ⟨⟨e', f'⟩, hef'⟩⟩ => ?_⟩
  · exact Subtype.ext (Prod.ext
      (funext fun b => Fin.ext (by simp [specMonomialsStepFwd, specMonomialsStepBwd, Fin.lastCases_castSucc]))
      (funext fun i => Fin.lastCases (Fin.ext (by simp [specMonomialsStepFwd, specMonomialsStepBwd, Fin.lastCases_last, Fin.snoc_last, Nat.div_add_mod]))
        (fun a => Fin.ext (by simp [specMonomialsStepFwd, specMonomialsStepBwd, Fin.snoc_castSucc])) i))
  · have hdiv : (d * (e' (hcast.symm (Fin.last (k - (r + 1))))).1 + rem) / d = (e' (hcast.symm (Fin.last (k - (r + 1))))).1 := by
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hrem_lt, add_zero]
    have hj : (specMonomialsStepFwd hr (specMonomialsStepBwd hr ⟨⟨⟨rem, hrem_lt⟩, hrem_le⟩, ⟨⟨e', f'⟩, hef'⟩⟩)).1 = ⟨⟨rem, hrem_lt⟩, hrem_le⟩ :=
      Subtype.ext (Fin.ext (by simp [specMonomialsStepFwd, specMonomialsStepBwd, Fin.snoc_last, Nat.mod_eq_of_lt hrem_lt]))
    refine Sigma.ext hj ?_
    have hfun : ∀ (j₁ j₂ : {j : Fin (k - r) // j.1 ≤ m}) (hjeq : j₁ = j₂) (u : SpecMonomials r k (m - j₁.1)) (v : SpecMonomials r k (m - j₂.1)),
        (∀ a, (u.1.1 a).1 = (v.1.1 a).1) → (∀ i, (u.1.2 i).1 = (v.1.2 i).1) → HEq u v := by
      rintro _ _ rfl u v h1 h2; exact heq_of_eq (Subtype.ext (Prod.ext (funext fun a => Fin.ext (h1 a)) (funext fun i => Fin.ext (h2 i))))
    refine hfun _ _ hj _ _ (fun a => ?_) (fun i => by simp [specMonomialsStepFwd, specMonomialsStepBwd, Fin.snoc_castSucc])
    have ha : hcast.symm (hcast a) = a := hcast.symm_apply_apply a
    cases h : hcast a using Fin.lastCases with
    | last =>
      simp only [specMonomialsStepFwd, specMonomialsStepBwd, Fin.snoc_last]
      rw [show finCongr (by omega : k - (r + 1) + 1 = k - r).symm a = Fin.last (k - (r + 1)) from h, Fin.lastCases_last]
      exact hdiv.trans (congrArg (fun c => (e' c).1) (h ▸ ha))
    | cast b =>
      simp only [specMonomialsStepFwd, specMonomialsStepBwd]
      rw [show finCongr (by omega : k - (r + 1) + 1 = k - r).symm a = b.castSucc from h, Fin.lastCases_castSucc]
      exact congrArg (fun c => (e' c).1) (h ▸ ha)

private lemma finrank_homogPoly (k m : ℕ) :
    FiniteDimensional (ZMod 2) (homogPoly k m) ∧ Module.finrank (ZMod 2) (homogPoly k m) = Fintype.card (SpecMonomials k k m) := by
  let toExp (ef : SpecMonomials k k m) : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (ef.1.2 i).1
  have htoExp_sum : ∀ ef : SpecMonomials k k m, ∑ i : Fin k, toExp ef i = m := fun ef => by
    have h := ef.2; rw [Finset.sum_eq_zero (fun j _ => Fin.elim0 (Nat.sub_self k ▸ j)), zero_add] at h; exact h
  have htoExp_inj : Function.Injective toExp := fun ⟨⟨e₁, f₁⟩, _⟩ ⟨⟨e₂, f₂⟩, _⟩ h => Subtype.ext (Prod.ext
    (funext fun j => Fin.elim0 (Nat.sub_self k ▸ j)) (funext fun i => Fin.ext (congrFun (congrArg DFunLike.coe h) i)))
  let e : homogPoly k m ≃ₗ[ZMod 2] (SpecMonomials k k m → ZMod 2) :=
    { toFun := fun P ef => MvPolynomial.coeff (toExp ef) P.1
      invFun := fun c => ⟨∑ ef : SpecMonomials k k m, MvPolynomial.monomial (toExp ef) (c ef), by
        intro d hd
        rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd) with ⟨ef, _, hef⟩
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hef)]; exact htoExp_sum ef⟩
      map_add' := fun P Q => funext fun ef => MvPolynomial.coeff_add _ _ _
      map_smul' := fun r P => funext fun ef => MvPolynomial.coeff_smul _ _ _
      left_inv := fun P => Subtype.ext (by
        ext d; dsimp only; rw [MvPolynomial.coeff_sum]
        by_cases hmem : d ∈ P.1.support
        · have hsum := P.2 d hmem
          let ef0 : SpecMonomials k k m := ⟨(fun j => Fin.elim0 (Nat.sub_self k ▸ j),
            fun i => ⟨d i, Nat.lt_succ_of_le ((Finset.single_le_sum (f := fun a : Fin k => d a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum)⟩),
            by rw [Finset.sum_eq_zero (fun j _ => Fin.elim0 (Nat.sub_self k ▸ j)), zero_add]; exact hsum⟩
          have hef0 : toExp ef0 = d := Finsupp.ext fun _ => rfl
          rw [Finset.sum_eq_single ef0 (fun ef _ hne => by rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne (htoExp_inj (h.trans hef0.symm)))])
            (fun h => absurd (Finset.mem_univ _) h), MvPolynomial.coeff_monomial, if_pos hef0, hef0]
        · rw [MvPolynomial.notMem_support_iff.mp hmem]; refine Finset.sum_eq_zero fun ef _ => ?_
          rw [MvPolynomial.coeff_monomial]; split_ifs with h; · rw [h]; exact MvPolynomial.notMem_support_iff.mp hmem
          · rfl)
      right_inv := fun c => funext fun ef => by
        dsimp only
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single ef (fun ef' _ hne => by rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne (htoExp_inj h))])
          (fun h => absurd (Finset.mem_univ _) h), MvPolynomial.coeff_monomial, if_pos rfl] }
  exact ⟨e.symm.finiteDimensional, e.finrank_eq.trans (Module.finrank_fintype_fun_eq_card (ZMod 2))⟩

private lemma finrank_swPolyDeg (k m : ℕ) :
    FiniteDimensional (ZMod 2) (swPolyDeg k m) ∧ Module.finrank (ZMod 2) (swPolyDeg k m) = Fintype.card (SpecMonomials 0 k m) := by
  let toExp (ef : SpecMonomials 0 k m) : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (ef.1.1 j).1
  have htoExp_sum : ∀ ef : SpecMonomials 0 k m, ∑ j : Fin k, (j.1 + 1) * toExp ef j = m := fun ef => by
    have h := ef.2; simp only [Fin.sum_univ_zero, add_zero] at h; exact h
  have htoExp_inj : Function.Injective toExp := fun ⟨⟨e₁, f₁⟩, _⟩ ⟨⟨e₂, f₂⟩, _⟩ h => Subtype.ext (Prod.ext
    (funext fun j => Fin.ext (congrFun (congrArg DFunLike.coe h) j)) (funext fun i => Fin.elim0 i))
  let e : swPolyDeg k m ≃ₗ[ZMod 2] (SpecMonomials 0 k m → ZMod 2) :=
    { toFun := fun P ef => MvPolynomial.coeff (toExp ef) P.1
      invFun := fun c => ⟨∑ ef : SpecMonomials 0 k m, MvPolynomial.monomial (toExp ef) (c ef), by
        intro d hd
        rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd) with ⟨ef, _, hef⟩
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hef)]; exact htoExp_sum ef⟩
      map_add' := fun P Q => funext fun ef => MvPolynomial.coeff_add _ _ _
      map_smul' := fun r P => funext fun ef => MvPolynomial.coeff_smul _ _ _
      left_inv := fun P => Subtype.ext (by
        ext d; dsimp only; rw [MvPolynomial.coeff_sum]
        by_cases hmem : d ∈ P.1.support
        · have hsum := P.2 d hmem
          let ef0 : SpecMonomials 0 k m := ⟨(fun j => ⟨d j, Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
            ((Finset.single_le_sum (f := fun a : Fin k => (a.1 + 1) * d a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq hsum))⟩, Fin.elim0),
            by rw [Fin.sum_univ_zero, add_zero]; exact hsum⟩
          have hef0 : toExp ef0 = d := Finsupp.ext fun _ => rfl
          rw [Finset.sum_eq_single ef0 (fun ef _ hne => by rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne (htoExp_inj (h.trans hef0.symm)))])
            (fun h => absurd (Finset.mem_univ _) h), MvPolynomial.coeff_monomial, if_pos hef0, hef0]
        · rw [MvPolynomial.notMem_support_iff.mp hmem]; refine Finset.sum_eq_zero fun ef _ => ?_
          rw [MvPolynomial.coeff_monomial]; split_ifs with h; · rw [h]; exact MvPolynomial.notMem_support_iff.mp hmem
          · rfl)
      right_inv := fun c => funext fun ef => by
        dsimp only
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single ef (fun ef' _ hne => by rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne (htoExp_inj h))])
          (fun h => absurd (Finset.mem_univ _) h), MvPolynomial.coeff_monomial, if_pos rfl] }
  exact ⟨e.symm.finiteDimensional, e.finrank_eq.trans (Module.finrank_fintype_fun_eq_card (ZMod 2))⟩

private lemma partialFlags_finrank_eq (k N : ℕ) :
    ∀ t ≤ k, ∀ m < N - k,
      FiniteDimensional (ZMod 2) (topCohomology (PartialFlags (k - t) k N) m) ∧
      Module.finrank (ZMod 2) (topCohomology (PartialFlags (k - t) k N) m) = Fintype.card (SpecMonomials (k - t) k m) := by
  intro t; induction t with
  | zero =>
    intro _ m hm
    have he1 := topCohomologyHomeoEquiv (partialFlagsFullHomeo k N) m
    have he2 := LinearEquiv.ofBijective (evalOrthoFlagsDeg k N m) (evalOrthoFlagsDeg_bijective k N m hm)
    obtain ⟨hfin, hdim⟩ := finrank_homogPoly k m
    exact ⟨(he2.trans he1).finiteDimensional, (he2.trans he1).finrank_eq.symm.trans hdim⟩
  | succ t ih =>
    intro htk m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro hm
      have hrt : k - (t + 1) + 1 = k - t := by omega
      have hlt : k - (t + 1) < k := by omega
      let r := k - (t + 1)
      have hIH_r1 : ∀ n < N - k, FiniteDimensional (ZMod 2) (topCohomology (PartialFlags (r + 1) k N) n) ∧
          Module.finrank (ZMod 2) (topCohomology (PartialFlags (r + 1) k N) n) = Fintype.card (SpecMonomials (r + 1) k n) :=
        fun n hn => hrt.symm ▸ ih (by omega) n hn
      have hstep := partialFlagsStep_lerayHirsch_bijective (r := r) (k := k) (N := N) hlt m
      have hinj := realLerayHirsch_pullback_injective (partialFlagsDrop r k N) (partialFlagsLastXi r k N) (k - r) m (by omega) hstep
      have hfin_r1 : FiniteDimensional (ZMod 2) (topCohomology (PartialFlags (r + 1) k N) m) := (hIH_r1 m hm).1
      have hfin_r : FiniteDimensional (ZMod 2) (topCohomology (PartialFlags r k N) m) := Module.Finite.of_injective _ hinj
      refine ⟨hfin_r, ?_⟩
      have hfin_dom : ∀ i : {i : Fin (k - r) // i.1 ≤ m}, FiniteDimensional (ZMod 2) (topCohomology (PartialFlags r k N) (m - i.1)) := fun i => by
        by_cases h0 : i.1.1 = 0
        · have hsub0 : m - i.1.1 = m := by omega
          exact hsub0.symm ▸ hfin_r
        · exact (ihm (m - i.1) (by omega) (by omega)).1
      have : ∀ i : {i : Fin (k - r) // i.1 ≤ m}, Module.Free (ZMod 2) (topCohomology (PartialFlags r k N) (m - i.1)) :=
        fun _ => Module.Free.of_divisionRing _ _
      let eStep := LinearEquiv.ofBijective _ hstep
      have hdim_sum : Module.finrank (ZMod 2) (topCohomology (PartialFlags (r + 1) k N) m) =
          ∑ i : {i : Fin (k - r) // i.1 ≤ m}, Module.finrank (ZMod 2) (topCohomology (PartialFlags r k N) (m - i.1)) :=
        eStep.finrank_eq.symm.trans (Module.finrank_pi_fintype (ZMod 2))
      have hcard_sum : Fintype.card (SpecMonomials (r + 1) k m) =
          ∑ i : {i : Fin (k - r) // i.1 ≤ m}, Fintype.card (SpecMonomials r k (m - i.1)) :=
        (Fintype.card_congr (specMonomialsStepEquiv hlt)).trans (Fintype.card_sigma)
      let i0 : {i : Fin (k - r) // i.1 ≤ m} := ⟨⟨0, by omega⟩, Nat.zero_le m⟩
      have hsplit_dim := Finset.add_sum_erase Finset.univ (fun i : {i : Fin (k - r) // i.1 ≤ m} => Module.finrank (ZMod 2) (topCohomology (PartialFlags r k N) (m - i.1))) (Finset.mem_univ i0)
      have hsplit_card := Finset.add_sum_erase Finset.univ (fun i : {i : Fin (k - r) // i.1 ≤ m} => Fintype.card (SpecMonomials r k (m - i.1))) (Finset.mem_univ i0)
      have htail : ∑ i ∈ Finset.univ.erase i0, Module.finrank (ZMod 2) (topCohomology (PartialFlags r k N) (m - i.1)) =
          ∑ i ∈ Finset.univ.erase i0, Fintype.card (SpecMonomials r k (m - i.1)) :=
        Finset.sum_congr rfl fun i hi => (ihm (m - i.1) (by
          have hne : i.1.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hi).1 (Subtype.ext (Fin.ext h0))
          omega) (by omega)).2
      have heq := (hIH_r1 m hm).2
      rw [hdim_sum, hcard_sum, ← hsplit_dim, ← hsplit_card, htail] at heq
      exact Nat.add_right_cancel heq

/-- **Full Mod-2 Cohomology of Real Grassmannians below `N - k`:**
`swPolyMapDeg k N m : swPolyDeg k m →ₗ[ZMod 2] H^m(Gr_k(ℝ^N); 𝔽₂)` is bijective for all `m < N - k`. -/
theorem grassmannian_swPoly_bijective (k N m : ℕ) (hm : m < N - k) :
    Function.Bijective (swPolyMapDeg k N m) := by
  obtain ⟨hfinP, hdimP⟩ := partialFlags_finrank_eq k N k le_rfl m hm
  rw [Nat.sub_self] at hfinP hdimP
  let e0 := topCohomologyHomeoEquiv (partialFlagsZeroHomeo k N) m
  have hfinG : FiniteDimensional (ZMod 2) (topCohomology (Grassmannian k N) m) := e0.symm.finiteDimensional
  obtain ⟨hfinS, hdimS⟩ := finrank_swPolyDeg k m
  have hdim_eq : Module.finrank (ZMod 2) (swPolyDeg k m) = Module.finrank (ZMod 2) (topCohomology (Grassmannian k N) m) :=
    hdimS.trans (hdimP.symm.trans e0.finrank_eq.symm)
  have hinj := swPolyMapDeg_injective k N m hm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩

/-- Concrete non-vacuous sanity check: `H²(Gr_2(ℝ^5); 𝔽₂) ≃ 𝔽₂[w₁, w₂]_2`. -/
theorem grassmannianFull_gr25_sanity : Function.Bijective (swPolyMapDeg 2 5 2) :=
  grassmannian_swPoly_bijective 2 5 2 (by omega)

end SymmetryPhysics.Topology.GeometricBordism.GrassmannianFull
