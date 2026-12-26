/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Block
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralOrientedManifolds
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.SimplexStokes
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.FormIntegration

/-!
# Kuhn Triangulation Fundamental Cycle of the Unit Cube `[-1, 1]^d`

Constructs the explicit signed Kuhn triangulation `kuhnChain d` of `[-1, 1]^d ⊆ ℝ^d` as a
smooth relative `d`-cycle and proves:

1. **Orientation normalization (`intRelKronecker_intStdThomClass_kuhnFinRelClass`,
   `kuhnCubeRelClass_to_punctured_eq_intEuclidStdGen`):** pairing `intStdThomClass d` against
   `[kuhnFinChain d]` equals `+1`, so `[kuhnChain d]` maps to `+intEuclidStdGen d`.
2. **Differential-form integration (`kuhnCycle_integrate_eq_integral`):** for every smooth
   `d`-form `ω` on `ℝ^d` supported inside `(-1, 1)^d`, integrating `ω` over the signed Kuhn
   simplices equals `∫ y, ω y (stdBasis d)`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold MeasureTheory
open CategoryTheory Opposite Simplicial
open scoped BigOperators Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

open Mod2CapProduct PoincareDuality LocalEuclideanHomology ThomCohomology IntegralCohomology SingularSubdivision

/-! ### 1. Unit Cubes and Kuhn Simplices -/

/-- Open unit cube `(-1, 1)^d ⊆ ℝ^d`. -/
def openUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Ioo (-1 : ℝ) 1}

/-- Closed unit cube `[-1, 1]^d ⊆ ℝ^d`. -/
def closedUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}

lemma isOpen_openUnitCube (d : ℕ) : IsOpen (openUnitCube d) := by
  rw [show openUnitCube d = ⋂ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioo (-1 : ℝ) 1 by ext x; simp [openUnitCube]]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

lemma zero_mem_openUnitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ openUnitCube d :=
  fun _ => by simp only [PiLp.zero_apply, Set.mem_Ioo]; norm_num

lemma openUnitCube_subset_closedUnitCube (d : ℕ) : openUnitCube d ⊆ closedUnitCube d :=
  fun _ hx i => Set.Ioo_subset_Icc_self (hx i)

lemma isCompact_closedUnitCube (d : ℕ) : IsCompact (closedUnitCube d) := by
  rw [show closedUnitCube d = (EuclideanSpace.equiv (Fin d) ℝ).symm '' ((Set.univ : Set (Fin d)).pi fun _ => Set.Icc (-1 : ℝ) 1) by
    ext x; exact ⟨fun hx => ⟨x.ofLp, fun i _ => hx i, rfl⟩, fun ⟨_, hv, h⟩ i => h ▸ hv i (Set.mem_univ i)⟩]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

lemma convex_closedUnitCube (d : ℕ) : Convex ℝ (closedUnitCube d) := fun x hx y hy a b ha hb hab i =>
  ⟨by change -1 ≤ a * x i + b * y i; nlinarith [(hx i).1, (hy i).1],
   by change a * x i + b * y i ≤ 1; nlinarith [(hx i).2, (hy i).2]⟩

/-- The `k`-th vertex of the Kuhn simplex `σ_π` in `[-1, 1]^d`. -/
def kuhnVertex (d : ℕ) (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) : Fin d → ℝ :=
  fun j => if (π.symm j).val < k.val then 1 else -1

/-- Linear part of the Kuhn affine simplex `σ_π`. -/
def kuhnLinear (d : ℕ) (π : Equiv.Perm (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun j : Fin d =>
        2 * ∑ l ∈ Finset.univ.filter (fun l : Fin d => (π.symm j).val ≤ l.val), x l
      map_add' := fun _ _ => by apply PiLp.ext; intro j; simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c x => by
        apply PiLp.ext; intro j; change 2 * ∑ l ∈ _, c * x.ofLp l = c * (2 * ∑ l ∈ _, x.ofLp l)
        rw [← Finset.mul_sum]; ring }

/-- Global affine map `x ↦ (-1, …, -1) + kuhnLinear d π x` extending `σ_π`. -/
def kuhnMap (d : ℕ) (π : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ => (-1 : ℝ)) + kuhnLinear d π x

lemma kuhnMap_apply (d : ℕ) (π : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    kuhnMap d π x j = -1 + 2 * ∑ l ∈ Finset.univ.filter (fun l : Fin d => (π.symm j).val ≤ l.val), x l := rfl

lemma kuhnMap_eq_barySum (d : ℕ) (π : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    kuhnMap d π x j = ∑ k : Fin (d + 1), baryWeight x k * kuhnVertex d π k j := by
  rw [kuhnMap_apply]
  simp_rw [show ∀ k : Fin (d + 1), baryWeight x k * kuhnVertex d π k j =
      -baryWeight x k + if (π.symm j).val < k.val then 2 * baryWeight x k else 0 from
    fun k => by unfold kuhnVertex; split_ifs <;> ring]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, baryWeight_sum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, zero_add, Fin.val_succ, Nat.lt_succ_iff]
  congr 1; rw [Finset.mul_sum, ← Finset.sum_filter]; rfl

lemma hasFDerivAt_kuhnMap (d : ℕ) (π : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (kuhnMap d π) (kuhnLinear d π) x := by
  have h := (hasFDerivAt_const (WithLp.toLp 2 fun _ : Fin d => (-1 : ℝ)) x).add (kuhnLinear d π).hasFDerivAt
  rw [zero_add] at h; exact h

lemma det_kuhnLinear (d : ℕ) (π : Equiv.Perm (Fin d)) :
    (kuhnLinear d π).det = ((Equiv.Perm.sign π : ℤ) : ℝ) * (2 : ℝ) ^ d := by
  change LinearMap.det (kuhnLinear d π).toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (kuhnLinear d π).toLinearMap]
  let U : Matrix (Fin d) (Fin d) ℝ := fun m l => if m.val ≤ l.val then (2 : ℝ) else 0
  have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (kuhnLinear d π).toLinearMap = U.submatrix π.symm id := by
    ext j l; change 2 * ∑ a ∈ Finset.univ.filter (fun a : Fin d => (π.symm j).val ≤ a.val),
        (PiLp.single 2 l (1 : ℝ) : EuclideanSpace ℝ (Fin d)).ofLp a = if (π.symm j).val ≤ l.val then (2 : ℝ) else 0
    rw [Finset.sum_filter, Finset.sum_eq_single l (fun _ _ hal => by simp [hal]) (fun h => absurd (Finset.mem_univ l) h)]; simp
  have hU_det : U.det = (2 : ℝ) ^ d := by
    rw [Matrix.BlockTriangular.det (show U.BlockTriangular id from fun _ _ hij => if_neg (not_le.mpr hij))]
    simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.toBlock, Matrix.submatrix, U]
  rw [hM, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute', Matrix.det_transpose, Equiv.Perm.sign_symm, hU_det]

lemma kuhnLinear_bijective (d : ℕ) (π : Equiv.Perm (Fin d)) : Function.Bijective (kuhnLinear d π) := by
  have hdet : (kuhnLinear d π).det ≠ 0 := by
    rw [det_kuhnLinear]; refine mul_ne_zero ?_ (pow_ne_zero d two_ne_zero)
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det (kuhnLinear d π).toLinearMap).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hL : u.inv.comp (kuhnLinear d π).toLinearMap = LinearMap.id := by rw [← hu]; exact u.inv_val
  have hR : (kuhnLinear d π).toLinearMap.comp u.inv = LinearMap.id := by rw [← hu]; exact u.val_inv
  exact ⟨fun x y hxy => by
    have hx := LinearMap.congr_fun hL x; have hy := LinearMap.congr_fun hL y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy; rw [← hx, ← hy]; exact congrArg u.inv hxy,
    fun y => ⟨u.inv y, by simpa using LinearMap.congr_fun hR y⟩⟩

/-- Singular `d`-simplex `σ_π` in `Fin d → ℝ`, in `EuclideanSpace ℝ (Fin d)`, and as a smooth simplex. -/
def kuhnFinSimplex (d : ℕ) (π : Equiv.Perm (Fin d)) : (topSSet (Fin d → ℝ)) _⦋d⦌ :=
  ((TopCat.of (Fin d → ℝ)).toSSetObjEquiv (op ⦋d⦌)).symm
    ⟨fun t j => ∑ k : Fin (d + 1), t.1 k * kuhnVertex d π k j,
      continuous_pi fun _ => continuous_finsetSum _ fun k _ => ((continuous_apply k).comp continuous_subtype_val).mul continuous_const⟩

def kuhnSimplex (d : ℕ) (π : Equiv.Perm (Fin d)) : (topSSet (EuclideanSpace ℝ (Fin d))) _⦋d⦌ :=
  (topSSetMap ⟨finEuclidPairHomeo d, (finEuclidPairHomeo d).continuous⟩).app (op ⦋d⦌) (kuhnFinSimplex d π)

lemma kuhnSimplex_isSmooth (d : ℕ) (π : Equiv.Perm (Fin d)) : IsSmoothSimplex d (kuhnSimplex d π) :=
  ⟨Set.univ, kuhnMap d π, isOpen_univ, Set.subset_univ _,
    (contDiff_const.add (kuhnLinear d π).contDiff).contMDiff.contMDiffOn, fun x _ => PiLp.ext (kuhnMap_eq_barySum d π x)⟩

def kuhnSmoothSimplex (d : ℕ) (π : Equiv.Perm (Fin d)) : (smoothSSet d (EuclideanSpace ℝ (Fin d)) : SSet.{0}) _⦋d⦌ :=
  ⟨kuhnSimplex d π, kuhnSimplex_isSmooth d π⟩

/-- Signed Kuhn `d`-chain in `Fin d → ℝ` and in `EuclideanSpace ℝ (Fin d)`. -/
def kuhnFinChain (d : ℕ) : IntChain (topSSet (Fin d → ℝ)) d :=
  ∑ π : Equiv.Perm (Fin d), (Equiv.Perm.sign π : ℤ) • intSimplexChain (topSSet (Fin d → ℝ)) (kuhnFinSimplex d π)

def kuhnChain (d : ℕ) : IntChain (topSSet (EuclideanSpace ℝ (Fin d))) d :=
  ∑ π : Equiv.Perm (Fin d), (Equiv.Perm.sign π : ℤ) • intSimplexChain (topSSet (EuclideanSpace ℝ (Fin d))) (kuhnSimplex d π)

lemma kuhnChain_eq_map (d : ℕ) :
    kuhnChain d = intChainMap (topSSetMap ⟨finEuclidPairHomeo d, (finEuclidPairHomeo d).continuous⟩) d (kuhnFinChain d) := by
  simp only [kuhnChain, kuhnFinChain, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun π _ => by change _ = (Equiv.Perm.sign π : ℤ) • intChainMap _ d (Finsupp.single (kuhnFinSimplex d π) 1); rw [intChainMap_single]; rfl

/-! ### 2. Boundary of the Kuhn Chain and `⟨intStdThomClass d, [kuhnFinChain d]⟩ = +1` -/

private lemma toTop_map_apply {a b : ℕ} (φ : ⦋a⦌ ⟶ ⦋b⦌) (t : StdSimp a) (k : Fin (b + 1)) :
    (SimplexCategory.toTop.{0}.map φ (ULift.up t)).down.1 k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (a + 1) => φ.toOrderHom i = k), t.1 i := by
  change FunOnFinite.linearMap ℝ ℝ φ.toOrderHom t.1 k = _; rw [FunOnFinite.linearMap_apply_apply]

private lemma kuhnFinSimplex_face_zero {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (t : StdSimp m) :
    ((TopCat.of (Fin (m + 1) → ℝ)).toSSetObjEquiv (op ⦋m⦌)
      ((topSSet (Fin (m + 1) → ℝ)).δ (0 : Fin (m + 2)) (kuhnFinSimplex (m + 1) π))) t (π 0) = 1 := by
  change ∑ k : Fin (m + 2), (SimplexCategory.toTop.{0}.map (SimplexCategory.δ (0 : Fin (m + 2))) (ULift.up t)).down.1 k *
      kuhnVertex (m + 1) π k (π 0) = 1
  rw [Fin.sum_univ_succ]
  have h0 : (SimplexCategory.toTop.{0}.map (SimplexCategory.δ (0 : Fin (m + 2))) (ULift.up t)).down.1 0 = 0 := by
    rw [toTop_map_apply]; exact Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.mp ha).2 (Fin.succ_ne_zero a)
  simp_rw [h0, zero_mul, zero_add, show ∀ a : Fin (m + 1), kuhnVertex (m + 1) π a.succ (π 0) = 1 from
    fun a => by simp [kuhnVertex, Equiv.symm_apply_apply], mul_one]
  have hsum := (SimplexCategory.toTop.{0}.map (SimplexCategory.δ (0 : Fin (m + 2))) (ULift.up t)).down.2.2
  rw [Fin.sum_univ_succ, h0, zero_add] at hsum; exact hsum

private lemma kuhnFinSimplex_face_last {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (t : StdSimp m) :
    ((TopCat.of (Fin (m + 1) → ℝ)).toSSetObjEquiv (op ⦋m⦌)
      ((topSSet (Fin (m + 1) → ℝ)).δ (Fin.last (m + 1)) (kuhnFinSimplex (m + 1) π))) t (π (Fin.last m)) = -1 := by
  change ∑ k : Fin (m + 2), (SimplexCategory.toTop.{0}.map (SimplexCategory.δ (Fin.last (m + 1))) (ULift.up t)).down.1 k *
      kuhnVertex (m + 1) π k (π (Fin.last m)) = -1
  rw [Fin.sum_univ_castSucc]
  have hlast : (SimplexCategory.toTop.{0}.map (SimplexCategory.δ (Fin.last (m + 1))) (ULift.up t)).down.1 (Fin.last (m + 1)) = 0 := by
    rw [toTop_map_apply]; exact Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.mp ha).2 (Fin.succAbove_ne (Fin.last (m + 1)) a)
  simp_rw [hlast, zero_mul, add_zero, show ∀ a : Fin (m + 1), kuhnVertex (m + 1) π a.castSucc (π (Fin.last m)) = -1 from
    fun a => by unfold kuhnVertex; rw [Equiv.symm_apply_apply, if_neg]; simp; omega, mul_neg_one, Finset.sum_neg_distrib]
  have hsum := (SimplexCategory.toTop.{0}.map (SimplexCategory.δ (Fin.last (m + 1))) (ULift.up t)).down.2.2
  rw [Fin.sum_univ_castSucc, hlast, add_zero] at hsum; rw [hsum]

private lemma kuhnFinSimplex_face_interior {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (r : Fin m) :
    (topSSet (Fin (m + 1) → ℝ)).δ ⟨r.1 + 1, by omega⟩ (kuhnFinSimplex (m + 1) (π * Equiv.swap ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩)) =
      (topSSet (Fin (m + 1) → ℝ)).δ ⟨r.1 + 1, by omega⟩ (kuhnFinSimplex (m + 1) π) := by
  let i : Fin (m + 2) := ⟨r.1 + 1, by omega⟩; let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩
  apply ((TopCat.of (Fin (m + 1) → ℝ)).toSSetObjEquiv (op ⦋m⦌)).injective; ext t j
  change ∑ k : Fin (m + 2), (SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) (ULift.up t)).down.1 k * kuhnVertex (m + 1) (π * τ) k j =
    ∑ k : Fin (m + 2), (SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) (ULift.up t)).down.1 k * kuhnVertex (m + 1) π k j
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hki : k = i
  · subst hki; have h0 : (SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) (ULift.up t)).down.1 i = 0 := by
      rw [toTop_map_apply]; exact Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.mp ha).2 (Fin.succAbove_ne i a)
    rw [h0, zero_mul, zero_mul]
  · congr 1; unfold kuhnVertex
    have hiff : ((π * τ).symm j).val < k.val ↔ (π.symm j).val < k.val := by
      rw [show (π * τ).symm j = τ (π.symm j) by rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]]
      have hne : k.val ≠ r.1 + 1 := fun h => hki (Fin.ext h); set a : Fin (m + 1) := π.symm j
      by_cases ha1 : a = ⟨r.1, by omega⟩
      · rw [ha1, Equiv.swap_apply_left]; simp; omega
      · by_cases ha2 : a = ⟨r.1 + 1, by omega⟩
        · rw [ha2, Equiv.swap_apply_right]; simp; omega
        · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
    simp only [hiff]

private lemma kuhnFinChain_boundary_formula (m : ℕ) :
    intBoundary (topSSet (Fin (m + 1) → ℝ)) m (kuhnFinChain (m + 1)) =
      ∑ π : Equiv.Perm (Fin (m + 1)), (Equiv.Perm.sign π : ℤ) •
        (intSimplexChain _ ((topSSet (Fin (m + 1) → ℝ)).δ (0 : Fin (m + 2)) (kuhnFinSimplex (m + 1) π)) +
         ((-1 : ℤ) ^ (m + 1)) • intSimplexChain _ ((topSSet (Fin (m + 1) → ℝ)).δ (Fin.last (m + 1)) (kuhnFinSimplex (m + 1) π))) := by
  unfold kuhnFinChain; rw [map_sum]
  simp_rw [show ∀ π : Equiv.Perm (Fin (m + 1)),
      intBoundary (topSSet (Fin (m + 1) → ℝ)) m ((Equiv.Perm.sign π : ℤ) • intSimplexChain _ (kuhnFinSimplex (m + 1) π)) =
        ∑ i : Fin (m + 2), (((-1 : ℤ) ^ i.val * (Equiv.Perm.sign π : ℤ)) •
          intSimplexChain _ ((topSSet (Fin (m + 1) → ℝ)).δ i (kuhnFinSimplex (m + 1) π))) from fun π => by
    rw [map_zsmul]; change (Equiv.Perm.sign π : ℤ) • intBoundary _ m (Finsupp.single _ 1) = _
    rw [intBoundary_single, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [intSimplexChain, Finsupp.smul_single, Finsupp.smul_single]; congr 1; ring]
  rw [Finset.sum_comm, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hmid : ∑ r : Fin m, ∑ π : Equiv.Perm (Fin (m + 1)),
      (((-1 : ℤ) ^ (r.castSucc.succ : Fin (m + 2)).val * (Equiv.Perm.sign π : ℤ)) •
        intSimplexChain _ ((topSSet (Fin (m + 1) → ℝ)).δ r.castSucc.succ (kuhnFinSimplex (m + 1) π))) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩
    have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap fun h => by have := congrArg Fin.val h; dsimp at this; omega
    set S := ∑ π : Equiv.Perm (Fin (m + 1)), (((-1 : ℤ) ^ (r.castSucc.succ : Fin (m + 2)).val * (Equiv.Perm.sign π : ℤ)) •
      intSimplexChain _ ((topSSet (Fin (m + 1) → ℝ)).δ r.castSucc.succ (kuhnFinSimplex (m + 1) π)))
    have hneg : S = -S := by
      dsimp only [S]; conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight τ)]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun π _ => ?_
      change (((-1 : ℤ) ^ (r.castSucc.succ : Fin (m + 2)).val * (Equiv.Perm.sign (π * τ) : ℤ)) •
          intSimplexChain _ ((topSSet (Fin (m + 1) → ℝ)).δ r.castSucc.succ (kuhnFinSimplex (m + 1) (π * τ)))) = _
      rw [show (topSSet (Fin (m + 1) → ℝ)).δ r.castSucc.succ (kuhnFinSimplex (m + 1) (π * τ)) =
            (topSSet (Fin (m + 1) → ℝ)).δ r.castSucc.succ (kuhnFinSimplex (m + 1) π) from kuhnFinSimplex_face_interior π r,
        map_mul, hτ_sign, Units.val_mul, Units.val_neg, Units.val_one, ← neg_smul]; congr 1; ring
    have h2 : (2 : ℤ) • S = 0 := by rw [two_zsmul]; (conv_lhs => rhs; rw [hneg]); exact add_neg_cancel S
    ext σ; have h2σ := congrArg (fun f : IntChain _ m => f σ) h2
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at h2σ; exact (mul_eq_zero.mp h2σ).resolve_left (by decide)
  rw [hmid, zero_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun π _ => by simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Fin.val_last, smul_add, smul_smul]; congr 2; ring

private lemma intSimplexChain_mem_subcomplexChains {S : SSet.{0}} (A : S.Subcomplex) {n : ℕ}
    (σ : S _⦋n⦌) (hσ : σ ∈ A.obj (op ⦋n⦌)) : intSimplexChain S σ ∈ intSubcomplexChains S A n := by
  let τ : A.toSSet _⦋n⦌ := ⟨σ, hσ⟩
  exact ⟨Finsupp.single τ 1, by rw [intChainMap_single]; rfl⟩

lemma kuhnFinChain_mem_relCycles (d : ℕ) :
    kuhnFinChain d ∈ intRelCycles (topSSet (Fin d → ℝ)) (subspaceSubcomplex (Fin d → ℝ) (finNonzero d)) d := by
  cases d with
  | zero => trivial
  | succ m =>
    show intBoundary (topSSet (Fin (m + 1) → ℝ)) m (kuhnFinChain (m + 1)) ∈ intSubcomplexChains _ _ m
    rw [kuhnFinChain_boundary_formula]
    refine Submodule.sum_mem _ fun π _ => Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_))
    · exact intSimplexChain_mem_subcomplexChains _ _ fun _ ⟨t, ht⟩ h0 => by
        have := congrFun (ht.trans h0) (π 0); rw [kuhnFinSimplex_face_zero π t] at this; norm_num at this
    · exact intSimplexChain_mem_subcomplexChains _ _ fun _ ⟨t, ht⟩ h0 => by
        have := congrFun (ht.trans h0) (π (Fin.last m)); rw [kuhnFinSimplex_face_last π t] at this; norm_num at this

lemma kuhnChain_mem_relCycles_cube (d : ℕ) :
    kuhnChain d ∈ intRelCycles (topSSet (EuclideanSpace ℝ (Fin d)))
      (subspaceSubcomplex (EuclideanSpace ℝ (Fin d)) (openUnitCube d)ᶜ) d := by
  cases d with
  | zero => trivial
  | succ m =>
    rw [kuhnChain_eq_map]; show intBoundary _ m (intChainMap _ (m + 1) (kuhnFinChain (m + 1))) ∈ intSubcomplexChains _ _ m
    rw [← intChainMap_boundary, kuhnFinChain_boundary_formula, map_sum]
    refine Submodule.sum_mem _ fun π _ => by
      rw [map_zsmul, map_add, map_zsmul]; refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_))
      · rw [intSimplexChain, intChainMap_single]
        exact intSimplexChain_mem_subcomplexChains _ _ fun _ ⟨t, ht⟩ hcube => by
          rw [← ht] at hcube; have h2 := (hcube (π 0)).2; have hv := kuhnFinSimplex_face_zero π t
          change (((TopCat.of (Fin (m + 1) → ℝ)).toSSetObjEquiv (op ⦋m⦌) ((topSSet _).δ 0 (kuhnFinSimplex (m + 1) π))) t) (π 0) < 1 at h2; linarith
      · rw [intSimplexChain, intChainMap_single]
        exact intSimplexChain_mem_subcomplexChains _ _ fun _ ⟨t, ht⟩ hcube => by
          rw [← ht] at hcube; have h2 := (hcube (π (Fin.last m))).1; have hv := kuhnFinSimplex_face_last π t
          change -1 < (((TopCat.of (Fin (m + 1) → ℝ)).toSSetObjEquiv (op ⦋m⦌) ((topSSet _).δ (Fin.last (m + 1)) (kuhnFinSimplex (m + 1) π))) t) (π (Fin.last m)) at h2; linarith

/-- Relative homology classes `[kuhnFinChain d]` and `[kuhnChain d]`. -/
def kuhnFinRelClass (d : ℕ) : IntTopRelHomology (Fin d → ℝ) (finNonzero d) d :=
  intRelHomologyMk _ _ d ⟨kuhnFinChain d, kuhnFinChain_mem_relCycles d⟩

def kuhnCubeRelClass (d : ℕ) : IntTopRelHomology (EuclideanSpace ℝ (Fin d)) (openUnitCube d)ᶜ d :=
  intRelHomologyMk _ _ d ⟨kuhnChain d, kuhnChain_mem_relCycles_cube d⟩

private def finCastSuccEquiv (r : ℕ) : Fin r ≃ {i : Fin (r + 1) // i ≠ Fin.last r} where
  toFun j := ⟨j.castSucc, (Fin.castSucc_lt_last j).ne⟩
  invFun i := ⟨i.1.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp i.1.2) (fun h => i.2 (Fin.ext h))⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

/-- **Exact Orientation Normalization of the Kuhn Cycle:** `⟨intStdThomClass d, [kuhnFinChain d]⟩ = +1`. -/
theorem intRelKronecker_intStdThomClass_kuhnFinRelClass (d : ℕ) :
    intRelKronecker (topSSet (Fin d → ℝ)) (subspaceSubcomplex (Fin d → ℝ) (finNonzero d)) d
      (intStdThomClass d) (kuhnFinRelClass d) = 1 := by
  induction d with
  | zero =>
    change intKronecker (topSSet (Fin 0 → ℝ)) 0 (intCochainOne _) (kuhnFinChain 0) = 1
    rw [kuhnFinChain, Fintype.sum_unique, Subsingleton.elim (default : Equiv.Perm (Fin 0)) 1,
      Equiv.Perm.sign_one, Units.val_one, one_zsmul, intKronecker_simplexChain]; rfl
  | succ r ih =>
    let X := (Fin r → ℝ) × ℝ; let P : Set X := finNonzero r ×ˢ Set.univ; let Q : Set X := Set.univ ×ˢ realNonzero
    have hP : IsOpen P := (isOpen_finNonzero r).prod isOpen_univ; have hQ : IsOpen Q := isOpen_univ.prod isOpen_realNonzero
    let f : C(Fin (r + 1) → ℝ, X) := ⟨finSuccHomeo r, (finSuccHomeo r).continuous⟩
    have hf : Set.MapsTo f (finNonzero (r + 1)) (P ∪ Q) := fun v hv => (finSuccHomeo_nz r v).mp hv
    have hpush_mem : intChainMap (topSSetMap f) (r + 1) (kuhnFinChain (r + 1)) ∈
        intRelCycles (topSSet X) (subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q) (r + 1) := by
      show intBoundary (topSSet X) r (intChainMap (topSSetMap f) (r + 1) (kuhnFinChain (r + 1))) ∈ intSubcomplexChains _ _ r
      rw [← intChainMap_boundary, kuhnFinChain_boundary_formula, map_sum]
      refine Submodule.sum_mem _ fun π _ => by
        rw [map_zsmul, map_add, map_zsmul]; refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_))
        · rw [intSimplexChain, intChainMap_single]; refine intSimplexChain_mem_subcomplexChains _ _ ?_
          by_cases hlast : π 0 = Fin.last r
          · exact Or.inr fun _ ⟨t, ht⟩ => ⟨trivial, fun h0 => by
              rw [← ht] at h0; have hv := kuhnFinSimplex_face_zero π t; rw [hlast] at hv
              change (((TopCat.of (Fin (r + 1) → ℝ)).toSSetObjEquiv (op ⦋r⦌) ((topSSet _).δ 0 (kuhnFinSimplex (r + 1) π))) t) (Fin.last r) = 0 at h0; linarith⟩
          · exact Or.inl fun _ ⟨t, ht⟩ => ⟨fun h0 => by
              rw [← ht] at h0; let j0 : Fin r := ⟨(π 0).1, lt_of_le_of_ne (Nat.lt_succ_iff.mp (π 0).2) (fun h => hlast (Fin.ext h))⟩
              have h1 := congrFun h0 j0; change (((TopCat.of (Fin (r + 1) → ℝ)).toSSetObjEquiv (op ⦋r⦌) ((topSSet _).δ 0 (kuhnFinSimplex (r + 1) π))) t) j0.castSucc = 0 at h1
              rw [show j0.castSucc = π 0 from Fin.ext rfl, kuhnFinSimplex_face_zero π t] at h1; norm_num at h1, trivial⟩
        · rw [intSimplexChain, intChainMap_single]; refine intSimplexChain_mem_subcomplexChains _ _ ?_
          by_cases hlast : π (Fin.last r) = Fin.last r
          · exact Or.inr fun _ ⟨t, ht⟩ => ⟨trivial, fun h0 => by
              rw [← ht] at h0; have hv := kuhnFinSimplex_face_last π t; rw [hlast] at hv
              change (((TopCat.of (Fin (r + 1) → ℝ)).toSSetObjEquiv (op ⦋r⦌) ((topSSet _).δ (Fin.last (r + 1)) (kuhnFinSimplex (r + 1) π))) t) (Fin.last r) = 0 at h0; linarith⟩
          · exact Or.inl fun _ ⟨t, ht⟩ => ⟨fun h0 => by
              rw [← ht] at h0; let j0 : Fin r := ⟨(π (Fin.last r)).1, lt_of_le_of_ne (Nat.lt_succ_iff.mp (π (Fin.last r)).2) (fun h => hlast (Fin.ext h))⟩
              have h1 := congrFun h0 j0; change (((TopCat.of (Fin (r + 1) → ℝ)).toSSetObjEquiv (op ⦋r⦌) ((topSSet _).δ (Fin.last (r + 1)) (kuhnFinSimplex (r + 1) π))) t) j0.castSucc = 0 at h1
              rw [show j0.castSucc = π (Fin.last r) from Fin.ext rfl, kuhnFinSimplex_face_last π t] at h1; norm_num at h1, trivial⟩
    let zSup : IntRelHomology (topSSet X) (subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q) (r + 1) :=
      intRelHomologyMk _ _ (r + 1) ⟨intChainMap (topSSetMap f) (r + 1) (kuhnFinChain (r + 1)), hpush_mem⟩
    have hstep : intRelKronecker (topSSet (Fin (r + 1) → ℝ)) (subspaceSubcomplex _ (finNonzero (r + 1))) (r + 1) (intStdThomClass (r + 1)) (kuhnFinRelClass (r + 1)) =
        intRelKronecker (topSSet X) (subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q) (r + 1) (intCupRelSup (topSSet X) (subspaceSubcomplex X P) (subspaceSubcomplex X Q)
          (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) r (intStdThomClass r))
          (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 1 intRealThomClass)) zSup := by
      change intRelKronecker _ _ (r + 1) (intTopRelCohomologyMap f hf (r + 1) (intProdRealThomIso (Fin r → ℝ) (finNonzero r) (isOpen_finNonzero r) r (intStdThomClass r))) _ = _
      rw [intProdRealThomIso_apply, ← intOpenUnionRelEquiv_openRelCup hP hQ]; generalize intOpenRelCup hP hQ _ _ = u
      exact Quotient.inductionOn' u fun α => (intKronecker_chainMap (topSSetMap f) (r + 1) α.1 (kuhnFinChain (r + 1))).symm
    rw [hstep]; obtain ⟨α, hα⟩ := Quotient.exists_rep (intStdThomClass r); rw [← hα]
    change intKronecker (topSSet X) (r + 1) (intCochainCup (topSSet X)
        (intCochainMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) r α.1)
        (intCochainMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 1 (intCoboundary (topSSet ℝ) 0 intChiPos)))
      (intChainMap (topSSetMap f) (r + 1) (kuhnFinChain (r + 1))) = 1
    rw [kuhnFinChain, map_sum, map_sum]
    have hback : ∀ π : Equiv.Perm (Fin (r + 1)),
        intCochainMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 1 (intCoboundary (topSSet ℝ) 0 intChiPos)
          ((topSSet X).map (backFace r 1).op ((topSSetMap f).app (op ⦋r + 1⦌) (kuhnFinSimplex (r + 1) π))) =
        if π (Fin.last r) = Fin.last r then 1 else 0 := fun π => by
      change ∑ i : Fin 2, (-1 : ℤ) ^ i.val * intChiPos ((topSSet ℝ).δ i _) = _
      rw [Fin.sum_univ_two]; simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul]
      have heval : ∀ (j : Fin 2),
          ((TopCat.of ℝ).toSSetObjEquiv (op ⦋0⦌) ((topSSet ℝ).δ j
            ((topSSetMap ⟨Prod.snd, continuous_snd⟩).app (op ⦋1⦌)
              ((topSSet X).map (backFace r 1).op ((topSSetMap f).app (op ⦋r + 1⦌) (kuhnFinSimplex (r + 1) π)))))) (stdSimplexVertex 0) =
          kuhnVertex (r + 1) π (if j = 0 then Fin.last (r + 1) else (Fin.last r).castSucc) (Fin.last r) := fun j => by
        have hpt : (SimplexCategory.toTop.{0}.map (SimplexCategory.δ j ≫ backFace r 1) (ULift.up (stdSimplexVertex 0))).down =
            stdVertex (if j = 0 then Fin.last (r + 1) else (Fin.last r).castSucc) := by
          apply Subtype.ext; funext k; rw [toTop_map_apply, Finset.sum_filter, Fin.sum_univ_one]
          rw [show (SimplexCategory.δ j ≫ backFace r 1).toOrderHom (0 : Fin 1) =
              if j = 0 then Fin.last (r + 1) else (Fin.last r).castSucc by fin_cases j <;> (apply Fin.ext; dsimp [backFace, SimplexCategory.δ, Fin.succAbove]; rfl)]
          simp [stdSimplexVertex, stdVertex, Pi.single_apply, eq_comm]
        have hcomp : ((TopCat.of ℝ).toSSetObjEquiv (op ⦋0⦌) ((topSSet ℝ).δ j ((topSSetMap ⟨Prod.snd, continuous_snd⟩).app (op ⦋1⦌)
            ((topSSet X).map (backFace r 1).op ((topSSetMap f).app (op ⦋r + 1⦌) (kuhnFinSimplex (r + 1) π)))))) (stdSimplexVertex 0) =
          ∑ k : Fin (r + 2), (SimplexCategory.toTop.{0}.map (SimplexCategory.δ j ≫ backFace r 1) (ULift.up (stdSimplexVertex 0))).down.1 k *
            kuhnVertex (r + 1) π k (Fin.last r) := by
          rw [show SimplexCategory.toTop.{0}.map (SimplexCategory.δ j ≫ backFace r 1) (ULift.up (stdSimplexVertex 0)) =
              SimplexCategory.toTop.{0}.map (backFace r 1) (SimplexCategory.toTop.{0}.map (SimplexCategory.δ j) (ULift.up (stdSimplexVertex 0))) by rw [Functor.map_comp]; rfl]; rfl
        rw [hcomp, hpt]; simp [stdVertex, Pi.single_apply]
      change (if 0 < _ then (1 : ℤ) else 0) + -(if 0 < _ then 1 else 0) = _; rw [heval 0, heval 1]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, kuhnVertex, Fin.val_last, Fin.val_castSucc]
      rw [if_pos (π.symm (Fin.last r)).2, if_pos zero_lt_one]
      by_cases hfix : π (Fin.last r) = Fin.last r
      · rw [if_pos hfix, π.symm_apply_eq.mpr hfix.symm]; simp
      · have hsym : π.symm (Fin.last r) ≠ Fin.last r := fun h => hfix (π.symm_apply_eq.mp h).symm
        rw [if_neg hfix, if_pos (lt_of_le_of_ne (Nat.lt_succ_iff.mp (π.symm (Fin.last r)).2) (fun h => hsym (Fin.ext h)))]; norm_num
    have hfront : ∀ (π : Equiv.Perm (Fin (r + 1))) (π₀ : Equiv.Perm (Fin r)), (∀ j : Fin r, π j.castSucc = (π₀ j).castSucc) →
        (topSSetMap ⟨Prod.fst, continuous_fst⟩).app (op ⦋r⦌)
          ((topSSet X).map (frontFace r 1).op ((topSSetMap f).app (op ⦋r + 1⦌) (kuhnFinSimplex (r + 1) π))) = kuhnFinSimplex r π₀ := fun π π₀ hπ => by
      apply ((TopCat.of (Fin r → ℝ)).toSSetObjEquiv (op ⦋r⦌)).injective; ext t j
      change ∑ k : Fin (r + 2), (SimplexCategory.toTop.{0}.map (frontFace r 1) (ULift.up t)).down.1 k * kuhnVertex (r + 1) π k j.castSucc =
        ∑ k : Fin (r + 1), t.1 k * kuhnVertex r π₀ k j
      rw [Fin.sum_univ_castSucc, show (SimplexCategory.toTop.{0}.map (frontFace r 1) (ULift.up t)).down.1 (Fin.last (r + 1)) = 0 by
        rw [toTop_map_apply]; exact Finset.sum_eq_zero fun a ha => by have h := congrArg Fin.val (Finset.mem_filter.mp ha).2; dsimp [frontFace] at h; exact absurd h a.2.ne,
        zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (SimplexCategory.toTop.{0}.map (frontFace r 1) (ULift.up t)).down.1 k.castSucc = t.1 k := by
        rw [toTop_map_apply, Finset.sum_filter]; simp_rw [show ∀ a : Fin (r + 1), (frontFace r 1).toOrderHom a = k.castSucc ↔ a = k from fun _ => by simp [Fin.ext_iff]; rfl]; simp
      rw [hk]; congr 1; unfold kuhnVertex; rw [show π.symm j.castSucc = (π₀.symm j).castSucc from π.injective (by rw [Equiv.apply_symm_apply, hπ, Equiv.apply_symm_apply])]; rfl
    have hsum_eq : ∑ π : Equiv.Perm (Fin (r + 1)), intKronecker (topSSet X) (r + 1) (intCochainCup (topSSet X)
          (intCochainMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) r α.1) (intCochainMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 1 (intCoboundary (topSSet ℝ) 0 intChiPos)))
          (intChainMap (topSSetMap f) (r + 1) ((Equiv.Perm.sign π : ℤ) • intSimplexChain _ (kuhnFinSimplex (r + 1) π))) =
        intKronecker (topSSet (Fin r → ℝ)) r α.1 (kuhnFinChain r) := by
      simp_rw [show ∀ π : Equiv.Perm (Fin (r + 1)), intKronecker (topSSet X) (r + 1) (intCochainCup (topSSet X)
          (intCochainMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) r α.1) (intCochainMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 1 (intCoboundary (topSSet ℝ) 0 intChiPos)))
          (intChainMap (topSSetMap f) (r + 1) ((Equiv.Perm.sign π : ℤ) • intSimplexChain _ (kuhnFinSimplex (r + 1) π))) =
          if π (Fin.last r) = Fin.last r then (Equiv.Perm.sign π : ℤ) * α.1 ((topSSetMap ⟨Prod.fst, continuous_fst⟩).app (op ⦋r⦌)
            ((topSSet X).map (frontFace r 1).op ((topSSetMap f).app (op ⦋r + 1⦌) (kuhnFinSimplex (r + 1) π)))) else 0 from fun π => by
        rw [map_zsmul, map_zsmul, intSimplexChain, intChainMap_single, intKronecker_single, mul_one]
        change (Equiv.Perm.sign π : ℤ) * (intCochainMap _ r α.1 _ * intCochainMap _ 1 (intCoboundary (topSSet ℝ) 0 intChiPos) _) = _
        rw [hback π]; split_ifs <;> simp [intCochainMap], ← Finset.sum_filter]
      rw [kuhnFinChain, map_sum]
      refine (Finset.sum_nbij (fun π₀ : Equiv.Perm (Fin r) => π₀.extendDomain (finCastSuccEquiv r)) ?_ ?_ ?_ ?_).symm
      · intro π₀ _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Equiv.Perm.extendDomain_apply_not_subtype π₀ (finCastSuccEquiv r) (not_not.mpr rfl)
      · intro π₁ _ π₂ _ h; ext j; have h1 := Equiv.Perm.congr_fun h j.castSucc; dsimp only at h1
        have ha : ∀ σ : Equiv.Perm (Fin r), (σ.extendDomain (finCastSuccEquiv r)) j.castSucc = (σ j).castSucc :=
          fun σ => Equiv.Perm.extendDomain_apply_image σ (finCastSuccEquiv r) j
        rw [ha, ha] at h1; exact congrArg Fin.val (Fin.castSucc_injective r h1)
      · intro π hπ; have hfix : π (Fin.last r) = Fin.last r := (Finset.mem_filter.mp hπ).2
        have hfixs : π.symm (Fin.last r) = Fin.last r := π.symm_apply_eq.mpr hfix.symm
        have hlt1 : ∀ j : Fin r, (π j.castSucc).1 < r := fun j => lt_of_le_of_ne (Nat.lt_succ_iff.mp (π j.castSucc).2) fun h => (Fin.castSucc_lt_last j).ne (π.injective ((Fin.ext h).trans hfix.symm))
        have hlt2 : ∀ j : Fin r, (π.symm j.castSucc).1 < r := fun j => lt_of_le_of_ne (Nat.lt_succ_iff.mp (π.symm j.castSucc).2) fun h => (Fin.castSucc_lt_last j).ne (π.symm.injective ((Fin.ext h).trans hfixs.symm))
        let π₀ : Equiv.Perm (Fin r) :=
          { toFun := fun j => ⟨(π j.castSucc).1, hlt1 j⟩, invFun := fun j => ⟨(π.symm j.castSucc).1, hlt2 j⟩,
            left_inv := fun j => Fin.ext (by change (π.symm (⟨(π j.castSucc).1, hlt1 j⟩ : Fin r).castSucc).1 = j.1; rw [show (⟨(π j.castSucc).1, hlt1 j⟩ : Fin r).castSucc = π j.castSucc from Fin.ext rfl, Equiv.symm_apply_apply]; rfl),
            right_inv := fun j => Fin.ext (by change (π (⟨(π.symm j.castSucc).1, hlt2 j⟩ : Fin r).castSucc).1 = j.1; rw [show (⟨(π.symm j.castSucc).1, hlt2 j⟩ : Fin r).castSucc = π.symm j.castSucc from Fin.ext rfl, Equiv.apply_symm_apply]; rfl) }
        refine ⟨π₀, Finset.mem_univ _, Equiv.ext fun k => Fin.lastCases
          ((Equiv.Perm.extendDomain_apply_not_subtype π₀ (finCastSuccEquiv r) (not_not.mpr rfl)).trans hfix.symm)
          (fun j => (Equiv.Perm.extendDomain_apply_image π₀ (finCastSuccEquiv r) j).trans (Fin.ext rfl)) k⟩
      · intro π₀ _; rw [map_zsmul, intKronecker_simplexChain, smul_eq_mul,
          hfront _ π₀ (fun j => Equiv.Perm.extendDomain_apply_image π₀ (finCastSuccEquiv r) j), Equiv.Perm.sign_extendDomain]
    rw [hsum_eq]; change intRelKronecker _ _ r (intRelCohomologyMk _ _ r α) (kuhnFinRelClass r) = 1; rwa [show intRelCohomologyMk _ _ r α = intStdThomClass r from hα]

/-! ### 3. Integral of Top-Degree Differential Forms over the Kuhn Cycle -/

private lemma kuhnMap_image_open (d : ℕ) (π : Equiv.Perm (Fin d)) :
    kuhnMap d π '' euclidSimplexOpen d = openUnitCube d ∩ {y | ∀ i j : Fin d, i < j → y (π j) < y (π i)} := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    have hcoord : ∀ m : Fin d, kuhnMap d π x (π m) = -1 + 2 * ∑ l ∈ Finset.univ.filter (fun l : Fin d => m.val ≤ l.val), x l :=
      fun m => by rw [kuhnMap_apply, Equiv.symm_apply_apply]
    refine ⟨fun j => ?_, fun i j hij => ?_⟩
    · rw [← π.apply_symm_apply j, hcoord]; set m := π.symm j
      have hpos : 0 < ∑ l ∈ Finset.univ.filter (fun l : Fin d => m.val ≤ l.val), x l :=
        Finset.sum_pos (fun l _ => hx.1 l) ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, le_rfl⟩⟩
      have hlt : ∑ l ∈ Finset.univ.filter (fun l : Fin d => m.val ≤ l.val), x l < 1 :=
        lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun l _ _ => (hx.1 l).le)) hx.2
      exact ⟨by linarith, by linarith⟩
    · rw [hcoord i, hcoord j]
      have hsub : Finset.univ.filter (fun l : Fin d => j.val ≤ l.val) ⊆ Finset.univ.filter (fun l : Fin d => i.val ≤ l.val) :=
        fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ l, le_trans hij.le (Finset.mem_filter.mp hl).2⟩
      have hdiff_pos : 0 < ∑ l ∈ Finset.univ.filter (fun l : Fin d => i.val ≤ l.val) \ Finset.univ.filter (fun l : Fin d => j.val ≤ l.val), x l :=
        Finset.sum_pos (fun l _ => hx.1 l) ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩, fun h => not_le.mpr hij (Finset.mem_filter.mp h).2⟩⟩
      linarith [Finset.sum_sdiff hsub (f := fun l : Fin d => x l)]
  · rintro ⟨hy, hanti⟩
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun l : Fin d =>
      if h : l.val + 1 < d then (y (π l) - y (π ⟨l.val + 1, h⟩)) / 2 else (y (π l) + 1) / 2
    have htail : ∀ m : Fin d, ∑ l ∈ Finset.univ.filter (fun l : Fin d => m.val ≤ l.val), x l = (y (π m) + 1) / 2 := by
      intro m; induction h : d - 1 - m.val generalizing m with
      | zero =>
        rw [show Finset.univ.filter (fun l : Fin d => m.val ≤ l.val) = {m} by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega, Finset.sum_singleton]
        change (if h' : m.val + 1 < d then _ else (y (π m) + 1) / 2) = _; rw [dif_neg (by omega)]
      | succ k ih =>
        have hm : m.val + 1 < d := by omega
        let m' : Fin d := ⟨m.val + 1, hm⟩
        rw [show Finset.univ.filter (fun l : Fin d => m.val ≤ l.val) = insert m (Finset.univ.filter (fun l : Fin d => m'.val ≤ l.val)) by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, m']; omega,
          Finset.sum_insert (by simp [m']), ih m' (by dsimp [m']; omega)]
        change (if h' : m.val + 1 < d then (y (π m) - y (π ⟨m.val + 1, h'⟩)) / 2 else _) + _ = _
        rw [dif_pos hm]; change (y (π m) - y (π m')) / 2 + (y (π m') + 1) / 2 = _; ring
    refine ⟨x, ⟨fun l => ?_, ?_⟩, PiLp.ext fun j => by rw [kuhnMap_apply, htail (π.symm j), Equiv.apply_symm_apply]; ring⟩
    · change 0 < if h : l.val + 1 < d then (y (π l) - y (π ⟨l.val + 1, h⟩)) / 2 else (y (π l) + 1) / 2
      split_ifs with hl
      · linarith [hanti l ⟨l.val + 1, hl⟩ (by simp [Fin.lt_def])]
      · linarith [(hy (π l)).1]
    · cases d with
      | zero => simp
      | succ n => rw [← show Finset.univ.filter (fun l : Fin (n + 1) => (0 : Fin (n + 1)).val ≤ l.val) = Finset.univ by ext; simp, htail 0]; linarith [(hy (π 0)).2]

/-- **Kuhn Fundamental Cycle Integration Theorem:** for any smooth `d`-form `η` on `ℝ^d`
supported inside `(-1, 1)^d`, integrating `η` over the signed Kuhn simplices equals
`∫ y, η y (stdBasis d)`. -/
theorem kuhnCycle_integrate_eq_integral {d : ℕ}
    (η : DiffForm (𝓡 d) (EuclideanSpace ℝ (Fin d)) d)
    (hsupp : formTsupport (𝓡 d) η ⊆ openUnitCube d) :
    ∑ π : Equiv.Perm (Fin d), ((Equiv.Perm.sign π : ℤ) : ℝ) * integrateOverSimplex η (kuhnSmoothSimplex d π) =
      ∫ y : EuclideanSpace ℝ (Fin d), η y (stdBasis d) := by
  have hterm : ∀ π : Equiv.Perm (Fin d), ((Equiv.Perm.sign π : ℤ) : ℝ) * integrateOverSimplex η (kuhnSmoothSimplex d π) =
      ∫ y in kuhnMap d π '' euclidSimplexOpen d, η y (stdBasis d) := fun π => by
    rw [integrateOverSimplex_eq_of_ext η (kuhnSmoothSimplex d π) (g := kuhnMap d π) (fun x _ => PiLp.ext (kuhnMap_eq_barySum d π x)),
      ← setIntegral_congr_set (euclidSimplexOpen_ae_eq d), ← integral_const_mul,
      integral_image_eq_integral_abs_det_fderiv_smul volume (isOpen_euclidSimplexOpen d).measurableSet
        (fun x _ => (hasFDerivAt_kuhnMap d π x).hasFDerivWithinAt) (fun _ _ _ _ hxy => (kuhnLinear_bijective d π).1 (add_left_cancel hxy)) (fun y => η y (stdBasis d))]
    refine setIntegral_congr_fun (isOpen_euclidSimplexOpen d).measurableSet fun x _ => ?_
    have hint : simplexIntegrand η (kuhnMap d π) x = (kuhnLinear d π).det * η (kuhnMap d π x) (stdBasis d) := by
      unfold simplexIntegrand; rw [show mfderiv (𝓡 d) (𝓡 d) (kuhnMap d π) x = kuhnLinear d π by rw [mfderiv_eq_fderiv]; exact (hasFDerivAt_kuhnMap d π x).fderiv]
      exact continuousAlternatingMap_comp_basis (stdBasis d) (η (kuhnMap d π x)) (kuhnLinear d π)
    have hsign_sq : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    have habs : |(kuhnLinear d π).det| = ((Equiv.Perm.sign π : ℤ) : ℝ) * (kuhnLinear d π).det := by
      rw [det_kuhnLinear, ← mul_assoc, hsign_sq, one_mul, abs_mul,
        show |((Equiv.Perm.sign π : ℤ) : ℝ)| = 1 by rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h], one_mul, abs_of_pos (pow_pos two_pos d)]
    rw [hint, smul_eq_mul, habs, mul_assoc]
  simp_rw [hterm]
  have hK_meas : ∀ π : Equiv.Perm (Fin d), MeasurableSet (kuhnMap d π '' euclidSimplexOpen d) := fun π => by
    rw [kuhnMap_image_open]; refine (isOpen_openUnitCube d).measurableSet.inter ?_
    rw [show ({y | ∀ i j : Fin d, i < j → y (π j) < y (π i)} : Set (EuclideanSpace ℝ (Fin d))) =
        ⋂ i : Fin d, ⋂ j : Fin d, ⋂ (_ : i < j), {y | y (π j) < y (π i)} by ext y; simp]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (π j)).continuous (EuclideanSpace.proj (𝕜 := ℝ) (π i)).continuous).measurableSet
  have hmono : ∀ (y : EuclideanSpace ℝ (Fin d)) (a b : Fin d), y a < y b →
      (Finset.univ.filter (fun l : Fin d => y b < y l)).card < (Finset.univ.filter (fun l : Fin d => y a < y l)).card :=
    fun y a b hab => Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ l, lt_trans hab (Finset.mem_filter.mp hl).2⟩,
       fun h => by have hb : b ∈ Finset.univ.filter (fun l : Fin d => y b < y l) := h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩
                   exact lt_irrefl _ (Finset.mem_filter.mp hb).2⟩)
  have hK_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Equiv.Perm (Fin d))) : Set (Equiv.Perm (Fin d)))
      (fun π => kuhnMap d π '' euclidSimplexOpen d) := by
    intro π₁ _ π₂ _ hne; change Disjoint _ _; rw [Set.disjoint_left]; intro y hy₁ hy₂; dsimp only at hy₁ hy₂; rw [kuhnMap_image_open] at hy₁ hy₂; apply hne; ext k
    have hcard : ∀ π : Equiv.Perm (Fin d), (∀ i j : Fin d, i < j → y (π j) < y (π i)) →
        ∀ m : Fin d, (Finset.univ.filter (fun l : Fin d => y (π m) < y l)).card = m.val := fun π hanti m => by
      have hfilt : Finset.univ.filter (fun l : Fin d => y (π m) < y l) = (Finset.univ.filter (fun i : Fin d => i < m)).image π := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hlt => ⟨π.symm l, (by
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
          · rw [heq, Equiv.apply_symm_apply] at hlt; exact lt_irrefl _ hlt
          · have := hanti m (π.symm l) hgt; rw [Equiv.apply_symm_apply] at this; linarith), Equiv.apply_symm_apply π l⟩,
          fun ⟨i, him, h⟩ => h ▸ hanti i m him⟩
      rw [hfilt, Finset.card_image_of_injective _ π.injective, show Finset.univ.filter (fun i : Fin d => i < m) = Finset.Iio m by ext; simp, Fin.card_Iio]
    have h1 := hcard π₁ hy₁.2 k; have h2 := hcard π₂ hy₂.2 k; by_contra hne_k
    have hneq : y (π₁ k) ≠ y (π₂ k) := fun heq => by
      let m := π₁.symm (π₂ k)
      have hm_ne : m ≠ k := fun h => hne_k (by have h' := congrArg π₁ h; simp only [m, Equiv.apply_symm_apply] at h'; exact congrArg Fin.val h'.symm)
      rcases lt_or_gt_of_ne hm_ne with hlt | hgt
      · have := hy₁.2 m k hlt; rw [Equiv.apply_symm_apply] at this; linarith
      · have := hy₁.2 k m hgt; rw [Equiv.apply_symm_apply] at this; linarith
    rcases lt_or_gt_of_ne hneq with hlt | hlt
    · have := hmono y (π₁ k) (π₂ k) hlt; omega
    · have := hmono y (π₂ k) (π₁ k) hlt; omega
  have hint_cube : IntegrableOn (fun y => η y (stdBasis d)) (openUnitCube d) volume := by
    have hcont : ContinuousOn (fun y => η y (stdBasis d)) (closedUnitCube d) :=
      (((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ (stdBasis d)).continuous.comp_continuousOn
        (η.smooth_in_chart (OpenPartialHomeomorph.refl _) (chart_mem_atlas _ 0)).continuousOn).mono (by simp)).congr fun y _ => by
          have hctd : chartTangentDeriv (𝓡 d) (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin d))) y = ContinuousLinearMap.id ℝ _ := by
            unfold chartTangentDeriv
            have hfun : ((𝓡 d).extendCoordChange (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin d)))
                (chartAt (EuclideanSpace ℝ (Fin d)) (((OpenPartialHomeomorph.refl _).extend (𝓡 d)).symm y)) :
                EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = id := rfl
            rw [hfun, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ, fderiv_id]; rfl
          symm; change (η y) (fun j => chartTangentDeriv (𝓡 d) (OpenPartialHomeomorph.refl _) y (stdBasis d j)) = _; rw [hctd]; rfl
    exact (hcont.integrableOn_compact (isCompact_closedUnitCube d)).mono_set (openUnitCube_subset_closedUnitCube d)
  rw [← integral_biUnion_finset Finset.univ (fun π _ => hK_meas π) hK_disj (fun π _ => hint_cube.mono_set (by rw [kuhnMap_image_open]; exact fun _ h => h.1))]
  have hae : (⋃ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))), kuhnMap d π '' euclidSimplexOpen d) =ᵐ[volume] openUnitCube d := by
    rw [ae_eq_set]; refine ⟨measure_mono_null (Set.sdiff_eq_empty.mpr fun y hy => by
      simp only [Set.mem_iUnion, Finset.mem_univ] at hy; rcases hy with ⟨π, _, hπ⟩; rw [kuhnMap_image_open] at hπ; exact hπ.1).subset measure_empty, ?_⟩
    have hsub : openUnitCube d \ (⋃ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))), kuhnMap d π '' euclidSimplexOpen d) ⊆
        ⋃ i : Fin d, ⋃ j : Fin d, ⋃ (_ : i ≠ j), Set.ofPred fun y : EuclideanSpace ℝ (Fin d) => y i = y j := by
      rintro y ⟨hy, hnot⟩; by_contra hdistinct; simp only [Set.mem_iUnion, not_exists] at hdistinct
      have hinj : Function.Injective (fun i : Fin d => y i) := fun i j hij => by by_contra hne; exact hdistinct i j hne hij
      let rk : Fin d → Fin d := fun i => ⟨(Finset.univ.filter (fun l : Fin d => y i < y l)).card,
        lt_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun h => by have hi : i ∈ Finset.univ.filter (fun l : Fin d => y i < y l) := h.symm ▸ Finset.mem_univ i; exact lt_irrefl _ (Finset.mem_filter.mp hi).2⟩)) (by simp)⟩
      have hrk_anti : ∀ a b : Fin d, y a < y b → rk b < rk a := fun a b hab => Fin.lt_def.mpr (hmono y a b hab)
      have hrk_inj : Function.Injective rk := fun a b hab => by
        by_contra hne; rcases lt_or_gt_of_ne (fun h => hne (hinj h)) with hlt | hgt
        · exact (hrk_anti a b hlt).ne hab.symm
        · exact (hrk_anti b a hgt).ne hab
      let e : Equiv.Perm (Fin d) := (Equiv.ofBijective rk (Finite.injective_iff_bijective.mp hrk_inj)).symm
      have hanti : ∀ i j : Fin d, i < j → y (e j) < y (e i) := fun i j hij => by
        by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · exact hij.ne (e.injective (hinj heq))
        · have h1 := hrk_anti (e i) (e j) hgt; have he : ∀ k : Fin d, rk (e k) = k := fun k => (Equiv.ofBijective rk _).apply_symm_apply k
          rw [he, he] at h1; exact not_lt.mpr hij.le h1
      apply hnot; simp only [Set.mem_iUnion, Finset.mem_univ]; exact ⟨e, trivial, by rw [kuhnMap_image_open]; exact ⟨hy, hanti⟩⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_)
    let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap - (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap
    rw [show (Set.ofPred fun y : EuclideanSpace ℝ (Fin d) => y i = y j) = (LinearMap.ker L : Set _) by ext y; exact (sub_eq_zero (a := y i) (b := y j)).symm]
    exact Measure.addHaar_submodule volume _ fun htop => by
      have hmem : stdBasis d i ∈ LinearMap.ker L := htop ▸ Submodule.mem_top; simp [LinearMap.mem_ker, L, stdBasis_apply, hij.symm] at hmem
  rw [setIntegral_congr_set hae]; conv_rhs => rw [← setIntegral_univ]
  exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet (Set.subset_univ _)
    (Filter.Eventually.of_forall fun y hy => by show η y (stdBasis d) = 0; rw [eq_zero_of_notMem_formTsupport (𝓡 d) fun h => hy.2 (hsupp h)]; rfl)).symm

/-- Pushing `[kuhnChain d]` from `((-1, 1)^d)ᶜ` to `ℝ^d \ {0}` yields `+intEuclidStdGen d`. -/
theorem kuhnCubeRelClass_to_punctured_eq_intEuclidStdGen (d : ℕ) :
    intTopRelHomologyMap (A := (openUnitCube d)ᶜ) (B := puncturedEuclid d) (ContinuousMap.id _)
      (fun x hz h0 => hz (by rw [show x = 0 from Set.mem_singleton_iff.mp h0]; exact zero_mem_openUnitCube d)) d (kuhnCubeRelClass d) =
      intEuclidStdGen d := by
  have h1 : intTopRelHomologyMap (A := (openUnitCube d)ᶜ) (B := puncturedEuclid d) (ContinuousMap.id _)
      (fun x hz h0 => hz (by rw [show x = 0 from Set.mem_singleton_iff.mp h0]; exact zero_mem_openUnitCube d)) d (kuhnCubeRelClass d) =
      intTopRelHomologyEquivOfPairHomeomorph (finEuclidPairHomeo d) (finEuclidPairHomeo_nz d) d (kuhnFinRelClass d) := by
    change intRelHomologyMk _ _ d ⟨intChainMap (topSSetMap (ContinuousMap.id _)) d (kuhnChain d), _⟩ =
      intRelHomologyMk _ _ d ⟨intChainMap (topSSetMap ⟨finEuclidPairHomeo d, (finEuclidPairHomeo d).continuous⟩) d (kuhnFinChain d), _⟩
    congr 1; apply Subtype.ext; dsimp only; rw [kuhnChain_eq_map]
    generalize intChainMap (topSSetMap ⟨finEuclidPairHomeo d, (finEuclidPairHomeo d).continuous⟩) d (kuhnFinChain d) = z
    exact Finsupp.induction_linear z (by simp) (fun _ _ h1 h2 => by rw [map_add, h1, h2]) fun _ _ => by rw [intChainMap_single]; rfl
  rw [h1, intEuclidStdGen]; congr 1; apply (intFinLocalHomologyEquivInt d).injective
  rw [intEuclidLocalGen, LinearEquiv.apply_symm_apply]; exact intRelKronecker_intStdThomClass_kuhnFinRelClass d

/-- Concrete witness for `d = 0, 1`: `⟨intStdThomClass d, [kuhnFinChain d]⟩ = 1`. -/
theorem kuhnCycle_low_dim_sanity :
    intRelKronecker (topSSet (Fin 0 → ℝ)) (subspaceSubcomplex (Fin 0 → ℝ) (finNonzero 0)) 0 (intStdThomClass 0) (kuhnFinRelClass 0) = 1 ∧
    intRelKronecker (topSSet (Fin 1 → ℝ)) (subspaceSubcomplex (Fin 1 → ℝ) (finNonzero 1)) 1 (intStdThomClass 1) (kuhnFinRelClass 1) = 1 :=
  ⟨intRelKronecker_intStdThomClass_kuhnFinRelClass 0, intRelKronecker_intStdThomClass_kuhnFinRelClass 1⟩

end SymmetryPhysics.Topology.GeometricBordism
