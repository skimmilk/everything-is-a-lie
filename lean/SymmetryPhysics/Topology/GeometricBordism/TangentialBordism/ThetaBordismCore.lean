/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.CollaredBordismExtension
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.SOEquivariantStructure

/-!
# `θ`-Singular Manifolds, Collared `θ`-Bordisms, and Cylinder Constructions

Defines the core geometric objects for general `θ`-bordism groups `Ω_n^θ(X)` over any tangential
structure `θ : TangentialStructure k N`:

1. `bordismNormalGaussMap`: rank-`k` normal Gauss map `U → Gr_k(ℝ^N)` of a smooth `(n + 1)`-manifold
   immersed in `ℝ^{n+k+1}` (`n + k + 1 ≤ N`), its continuity, agreement with `normalGaussMap` on
   straight collars, and `SO(N)`-equivariance under ambient orthogonal isometries.
2. `ThetaSingularManifold n k N hN θ X`: closed compact Hausdorff smooth `n`-manifold smoothly
   embedded in `ℝ^{n+k}` with `f : C(M, X)` and a `NormalThetaStructure θ` lifting its normal Gauss map.
3. `ThetaBordism hN1 s t`: collared `(n + 1)`-dimensional `θ`-bordism of arbitrary positive height
   `L > 0` with smooth open boundaryless collars, compact `[0, L]`-slab, map `F : C(U, X)`, and
   normal `θ`-lift matching `s.lift` and `t.lift` on the collars.
4. `ProdOpen M I`: smooth boundaryless `𝓡 (n + 1)`-manifold structure on `M × I` (`I : Opens ℝ`),
   functoriality on bordisms (`map`, `changeStructure`), and cylinder bordisms
   (`ofDiffeomorphWithHeight`, `cylOfLength`, `refl`, `ofDiffeomorph`).
-/

noncomputable section

open Set Function Filter Topology Matrix
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Bordism Normal Gauss Map and Orthogonal Equivariance -/

section BordismGaussMap

private lemma starProjection_eq_zero_of_mem_orth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : Submodule ℝ E) {v : E} (hv : v ∈ Kᗮ) :
    K.starProjection v = 0 := by
  have h0 : ⟪K.starProjection v, K.starProjection v⟫ = 0 := by
    rw [K.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K v)]
    exact Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem K v) hv
  exact inner_self_eq_zero.mp h0

private lemma trace_starProjection_eq_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : Submodule ℝ E) :
    LinearMap.trace ℝ E K.starProjection.toLinearMap = (Module.finrank ℝ K : ℝ) := by
  let bK := Module.finBasis ℝ K; let bO := Module.finBasis ℝ Kᗮ
  have hcompl : IsCompl K Kᗮ := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.mpr fun v ⟨hvK, hvO⟩ =>
        inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hvK hvO),
      eq_top_iff.mpr fun v _ => Submodule.mem_sup.mpr
        ⟨K.starProjection v, Submodule.starProjection_apply_mem K v,
          Kᗮ.starProjection v, Submodule.starProjection_apply_mem Kᗮ v,
          K.starProjection_add_starProjection_orthogonal v⟩⟩
  let b := (bK.prod bO).map (Submodule.prodEquivOfIsCompl K Kᗮ hcompl)
  rw [LinearMap.trace_eq_matrix_trace ℝ b K.starProjection.toLinearMap, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sum_type]
  have h1 : ∀ i, LinearMap.toMatrix b b K.starProjection.toLinearMap (Sum.inl i) (Sum.inl i) = 1 := fun i => by
    have hbi : b (Sum.inl i) = (bK i).1 := by
      simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply]
      change (K.subtype.coprod Kᗮ.subtype) (bK i, 0) = _; simp
    rw [LinearMap.toMatrix_apply]
    change (b.repr (K.starProjection (b (Sum.inl i)))) (Sum.inl i) = 1
    rw [show K.starProjection (b (Sum.inl i)) = b (Sum.inl i) from by
      rw [hbi]; exact Submodule.starProjection_eq_self_iff.mpr (bK i).2,
      b.repr_self, Finsupp.single_eq_same]
  have h2 : ∀ j, LinearMap.toMatrix b b K.starProjection.toLinearMap (Sum.inr j) (Sum.inr j) = 0 := fun j => by
    have hbj : b (Sum.inr j) = (bO j).1 := by
      simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply]
      change (K.subtype.coprod Kᗮ.subtype) (0, bO j) = _; simp
    rw [LinearMap.toMatrix_apply]
    change (b.repr (K.starProjection (b (Sum.inr j)))) (Sum.inr j) = 0
    rw [hbj, starProjection_eq_zero_of_mem_orth K (bO j).2, map_zero, Finsupp.zero_apply]
  simp [h1, h2]

/-- Padded normal projection operator on `ℝ^N` for an `(n + 1)`-manifold immersed into `ℝ^{n+k+1}`. -/
def bordismNormalProjOp (n : ℕ) {k N : ℕ} {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U]
    (E : U → EuclideanSpace ℝ (Fin (n + k + 1))) (hN1 : n + k + 1 ≤ N) (z : U) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (padVec hN1).comp ((normalProj (n + 1) E z).comp (projVec hN1))

/-- Matrix of `bordismNormalProjOp` in the standard basis of `ℝ^N`. -/
def bordismNormalProjMatrix (n : ℕ) {k N : ℕ} {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U]
    (E : U → EuclideanSpace ℝ (Fin (n + k + 1))) (hN1 : n + k + 1 ≤ N) (z : U) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => (bordismNormalProjOp n E hN1 z (EuclideanSpace.single j (1 : ℝ))) i

lemma bordismNormalProjMatrix_mulVec (n : ℕ) {k N : ℕ} {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U]
    (E : U → EuclideanSpace ℝ (Fin (n + k + 1))) (hN1 : n + k + 1 ≤ N) (z : U)
    (w : EuclideanSpace ℝ (Fin N)) :
    bordismNormalProjMatrix n E hN1 z *ᵥ w = (bordismNormalProjOp n E hN1 z w : Fin N → ℝ) := by
  have hw : w = ∑ j : Fin N, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  funext i; conv_rhs => rw [hw]; rw [map_sum]
  change ∑ j : Fin N, (bordismNormalProjOp n E hN1 z (EuclideanSpace.single j (1 : ℝ))) i * w j =
    (∑ j : Fin N, bordismNormalProjOp n E hN1 z (w j • EuclideanSpace.single j (1 : ℝ))) i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => by rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- Rank-`k` normal Gauss map `U → Gr_k(ℝ^N)` of a smooth immersion `E : U → ℝ^{n+k+1}`. -/
def bordismNormalGaussMap (n : ℕ) {k N : ℕ} {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U]
    (E : U → EuclideanSpace ℝ (Fin (n + k + 1)))
    (himm : ∀ z : U, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E z))
    (hN1 : n + k + 1 ≤ N) (z : U) : Grassmannian k N :=
  ⟨bordismNormalProjMatrix n E hN1 z, ⟨by
    have hsymm : ∀ u v : EuclideanSpace ℝ (Fin N),
        ⟪bordismNormalProjOp n E hN1 z u, v⟫ = ⟪u, bordismNormalProjOp n E hN1 z v⟫ := fun u v => by
      simp only [bordismNormalProjOp, ContinuousLinearMap.comp_apply]
      rw [inner_padVec_left, ← ContinuousLinearMap.adjoint_inner_right, normalProj_adjoint,
        real_inner_comm, ← inner_padVec_left, real_inner_comm]
    ext a b
    have h1 : ∀ r s : Fin N, bordismNormalProjMatrix n E hN1 z r s =
        ⟪EuclideanSpace.single r (1 : ℝ), bordismNormalProjOp n E hN1 z (EuclideanSpace.single s (1 : ℝ))⟫ :=
      fun r s => by rw [EuclideanSpace.inner_single_left]; simp [bordismNormalProjMatrix]
    change bordismNormalProjMatrix n E hN1 z b a = bordismNormalProjMatrix n E hN1 z a b
    rw [h1 b a, h1 a b, ← hsymm, real_inner_comm],
   by
    have hop : ∀ w, bordismNormalProjOp n E hN1 z (bordismNormalProjOp n E hN1 z w) =
        bordismNormalProjOp n E hN1 z w := fun w => by
      simp only [bordismNormalProjOp, ContinuousLinearMap.comp_apply, projVec_padVec]
      congr 1; exact DFunLike.congr_fun (normalProj_idem E z) (projVec hN1 w)
    ext a b
    have h2 : ((bordismNormalProjMatrix n E hN1 z * bordismNormalProjMatrix n E hN1 z) *ᵥ
        (EuclideanSpace.single b (1 : ℝ))) a =
        (bordismNormalProjMatrix n E hN1 z * bordismNormalProjMatrix n E hN1 z) a b := by
      simp [Matrix.mulVec, dotProduct]
    rw [← h2, ← Matrix.mulVec_mulVec, bordismNormalProjMatrix_mulVec,
      bordismNormalProjMatrix_mulVec, hop]; rfl,
   by
    let eqN : Fin ((n + k + 1) + (N - (n + k + 1))) ≃ Fin N := finCongr (Nat.add_sub_of_le hN1)
    rw [Matrix.trace, ← eqN.sum_comp, Fin.sum_univ_add]
    have h1 : (∑ j : Fin (n + k + 1), Matrix.diag (bordismNormalProjMatrix n E hN1 z)
        (eqN (Fin.castAdd (N - (n + k + 1)) j))) =
        ∑ j : Fin (n + k + 1), (normalProj (n + 1) E z (EuclideanSpace.single j (1 : ℝ))) j :=
      Finset.sum_congr rfl fun j _ => by
        have hj : (eqN (Fin.castAdd (N - (n + k + 1)) j)).1 < n + k + 1 := by
          simp only [eqN, finCongr_apply, Fin.val_cast, Fin.val_castAdd]; exact j.2
        change (padVec hN1 (normalProj (n + 1) E z (projVec hN1 (EuclideanSpace.single _ 1)))) _ = _
        rw [projVec_single_lt hN1 hj, padVec_apply_lt hN1 _ hj]; rfl
    have h2 : (∑ j : Fin (N - (n + k + 1)), Matrix.diag (bordismNormalProjMatrix n E hN1 z)
        (eqN (Fin.natAdd (n + k + 1) j))) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hj : n + k + 1 ≤ (eqN (Fin.natAdd (n + k + 1) j)).1 := by
          simp only [eqN, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
        change (padVec hN1 (normalProj (n + 1) E z (projVec hN1 (EuclideanSpace.single _ 1)))) _ = 0
        rw [projVec_single_ge hN1 hj, map_zero, map_zero]; rfl
    rw [h1, h2, add_zero]
    let b := (EuclideanSpace.basisFun (Fin (n + k + 1)) ℝ).toBasis
    have htr_b : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + k + 1)))
        (normalProj (n + 1) E z).toLinearMap =
        ∑ j : Fin (n + k + 1), (normalProj (n + 1) E z (EuclideanSpace.single j (1 : ℝ))) j := by
      rw [LinearMap.trace_eq_matrix_trace ℝ b (normalProj (n + 1) E z).toLinearMap, Matrix.trace]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, b]
      have hbj : (EuclideanSpace.basisFun (Fin (n + k + 1)) ℝ).toBasis j =
          EuclideanSpace.single j (1 : ℝ) := by ext i; simp [EuclideanSpace.basisFun_apply]
      rw [hbj]; rfl
    rw [← htr_b, normalProj, trace_starProjection_eq_finrank, finrank_normalSubspace (himm z)]
    have hk : (n + k + 1) - (n + 1) = k := by omega
    rw [hk]⟩⟩

theorem continuous_bordismNormalGaussMap {n k N : ℕ} {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U] [IsManifold (𝓡 (n + 1)) ∞ U]
    {E : U → EuclideanSpace ℝ (Fin (n + k + 1))}
    (hE : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E)
    (himm : ∀ z : U, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E z))
    (hN1 : n + k + 1 ≤ N) : Continuous (bordismNormalGaussMap n E himm hN1) :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun _ =>
    (EuclideanSpace.proj i).continuous.comp ((padVec hN1).continuous.comp
      ((contMDiff_normalProj hE himm).continuous.clm_apply continuous_const))) _

lemma bordismNormalGaussMap_eq_of_normalSubspace_eq {n k N : ℕ} {U₁ U₂ : Type*}
    [TopologicalSpace U₁] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U₁]
    [TopologicalSpace U₂] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U₂]
    {E₁ : U₁ → EuclideanSpace ℝ (Fin (n + k + 1))}
    {E₂ : U₂ → EuclideanSpace ℝ (Fin (n + k + 1))}
    (himm₁ : ∀ z, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E₁ z))
    (himm₂ : ∀ z, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E₂ z))
    (hN1 : n + k + 1 ≤ N) {z₁ : U₁} {z₂ : U₂}
    (hsub : normalSubspace (n + 1) E₁ z₁ = normalSubspace (n + 1) E₂ z₂) :
    bordismNormalGaussMap n E₁ himm₁ hN1 z₁ = bordismNormalGaussMap n E₂ himm₂ hN1 z₂ := by
  apply Subtype.ext; ext a b
  change (padVec hN1 ((normalSubspace (n + 1) E₁ z₁).starProjection
      (projVec hN1 (EuclideanSpace.single b (1 : ℝ))))) a =
    (padVec hN1 ((normalSubspace (n + 1) E₂ z₂).starProjection
      (projVec hN1 (EuclideanSpace.single b (1 : ℝ))))) a
  rw [hsub]

/-- On a straight collar where `normalSubspace` sits orthogonally inside `ℝ^{n+k} × {0}`,
`bordismNormalGaussMap` agrees pointwise with `normalGaussMap`. -/
lemma bordismNormalGaussMap_eq_normalGaussMap_of_straight {n k N : ℕ} {M U : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U]
    {e : M → EuclideanSpace ℝ (Fin (n + k))}
    (he_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    {E : U → EuclideanSpace ℝ (Fin (n + k + 1))}
    (hE_imm : ∀ z, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E z))
    (hN1 : n + k + 1 ≤ N) {x : M} {z : U}
    (hnorm : ∀ v : EuclideanSpace ℝ (Fin (n + k + 1)),
      v ∈ normalSubspace (n + 1) E z ↔
        v (Fin.last (n + k)) = 0 ∧ projVec (Nat.le_succ (n + k)) v ∈ normalSubspace n e x) :
    bordismNormalGaussMap n E hE_imm hN1 z = normalGaussMap n e he_imm (by omega) x := by
  have hN : n + k ≤ N := by omega
  have hproj : ∀ w : EuclideanSpace ℝ (Fin (n + k + 1)),
      normalProj (n + 1) E z w =
        snocVec (n + k) (normalProj n e x (projVec (Nat.le_succ (n + k)) w), 0) := by
    intro w
    set p := snocVec (n + k) (normalProj n e x (projVec (Nat.le_succ (n + k)) w), 0)
    have hp_mem : p ∈ normalSubspace (n + 1) E z :=
      (hnorm p).mpr ⟨by simp [p], by simp [p, normalProj_mem]⟩
    have hwp_orth : w - p ∈ (normalSubspace (n + 1) E z)ᗮ := by
      intro u hu
      obtain ⟨hu_last, hu_proj⟩ := (hnorm u).mp hu
      have hu_eq : u = snocVec (n + k) (projVec (Nat.le_succ (n + k)) u, 0) := by
        ext i; refine Fin.lastCases (by simp [hu_last]) (fun j => by simp; rfl) i
      have hw_eq : w = snocVec (n + k) (projVec (Nat.le_succ (n + k)) w, w (Fin.last (n + k))) :=
        ((snocVec (n + k)).apply_symm_apply w).symm
      have hdiff_eq : w - p =
          snocVec (n + k) (projVec (Nat.le_succ (n + k)) w - normalProj n e x (projVec (Nat.le_succ (n + k)) w),
            w (Fin.last (n + k))) := by
        conv_lhs => rw [hw_eq]
        ext i; refine Fin.lastCases (by simp [p]) (fun j => by simp [p]) i
      rw [hdiff_eq, hu_eq, inner_snocVec, zero_mul, add_zero]
      have hsp := (normalSubspace n e x).starProjection_add_starProjection_orthogonal
        (projVec (Nat.le_succ (n + k)) w)
      have hdiff : projVec (Nat.le_succ (n + k)) w - normalProj n e x (projVec (Nat.le_succ (n + k)) w) =
          (normalSubspace n e x)ᗮ.starProjection (projVec (Nat.le_succ (n + k)) w) :=
        sub_eq_of_eq_add' hsp.symm
      rw [hdiff]
      exact Submodule.inner_right_of_mem_orthogonal hu_proj (Submodule.starProjection_apply_mem _ _)
    have hdecomp : w = p + (w - p) := (add_sub_cancel p w).symm
    conv_lhs => rw [hdecomp]
    rw [map_add, normalProj_eq_self hp_mem]
    change p + (normalSubspace (n + 1) E z).starProjection (w - p) = p
    rw [starProjection_eq_zero_of_mem_orth (normalSubspace (n + 1) E z) hwp_orth, add_zero]
  apply Subtype.ext; ext a b
  change (padVec hN1 (normalProj (n + 1) E z (projVec hN1 (EuclideanSpace.single b (1 : ℝ))))) a =
    (padVec hN (normalProj n e x (projVec hN (EuclideanSpace.single b (1 : ℝ))))) a
  rw [hproj, show projVec (Nat.le_succ (n + k)) (projVec hN1 (EuclideanSpace.single b (1 : ℝ))) =
      projVec hN (EuclideanSpace.single b (1 : ℝ)) from by ext j; rfl]
  by_cases ha : a.1 < n + k
  · rw [padVec_apply_lt hN1 _ (by omega), padVec_apply_lt hN _ ha]
    have hcast : (⟨a.1, by omega⟩ : Fin (n + k + 1)) = (⟨a.1, ha⟩ : Fin (n + k)).castSucc := rfl
    rw [hcast, snocVec_castSucc]
  · rw [padVec_apply_ge hN _ (not_lt.mp ha)]
    by_cases ha1 : a.1 < n + k + 1
    · rw [padVec_apply_lt hN1 _ ha1]
      have hlast : (⟨a.1, ha1⟩ : Fin (n + k + 1)) = Fin.last (n + k) :=
        Fin.ext (by change a.1 = n + k; omega)
      rw [hlast, snocVec_last]
    · rw [padVec_apply_ge hN1 _ (not_lt.mp ha1)]

/-- `normalGaussMap` is supported strictly on the first `n + k` coordinates. -/
lemma normalGaussMap_entry_eq_zero_of_ge {n k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))}
    (he_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    (hN : n + k ≤ N) (x : M) {a : Fin N} (ha : n + k ≤ a.1) (b : Fin N) :
    (normalGaussMap n e he_imm hN x).1 a b = 0 :=
  padVec_apply_ge hN _ ha

/-- Orthogonal equivariance of `bordismNormalGaussMap` under any `A ∈ SO(N)` acting on `ℝ^{n+k+1}`
via a linear isometry `Q : ℝ^{n+k+1} ≃ₗᵢ[ℝ] ℝ^{n+k+1}` plus translation `c`. -/
lemma bordismNormalGaussMap_comp_isometry {n k N : ℕ} {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U] [IsManifold (𝓡 (n + 1)) ∞ U]
    {E : U → EuclideanSpace ℝ (Fin (n + k + 1))}
    (hE : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E)
    (himm : ∀ z, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E z))
    (hN1 : n + k + 1 ≤ N)
    (Q : EuclideanSpace ℝ (Fin (n + k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + k + 1)))
    (c : EuclideanSpace ℝ (Fin (n + k + 1)))
    (A : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (hAQ : ∀ v : EuclideanSpace ℝ (Fin (n + k + 1)),
      A.1 *ᵥ padVec hN1 v = (padVec hN1 (Q v) : Fin N → ℝ))
    (himm' : ∀ z, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) (fun u => Q (E u) + c) z)) (z : U) :
    bordismNormalGaussMap n (fun u => Q (E u) + c) himm' hN1 z =
      A • bordismNormalGaussMap n E himm hN1 z := by
  let E' : U → EuclideanSpace ℝ (Fin (n + k + 1)) := fun u => Q (E u) + c
  have hQ_deriv : ∀ t : TangentSpace (𝓡 (n + 1)) z,
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E' z t : EuclideanSpace ℝ (Fin (n + k + 1))) =
        Q (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E z t) := fun t => by
    have haff : HasFDerivAt (fun v => Q v + c) Q.toContinuousLinearEquiv.toContinuousLinearMap (E z) := by
      simpa using (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).add_const c
    have hc := (haff.hasMFDerivAt.comp z ((hE z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    exact DFunLike.congr_fun hc t
  have hconj : ∀ v, normalProj (n + 1) E' z (Q v) = Q (normalProj (n + 1) E z v) := fun v => by
    have hmem : Q (normalProj (n + 1) E z v) ∈ normalSubspace (n + 1) E' z := by
      rintro u ⟨t, hu⟩
      let tv : EuclideanSpace ℝ (Fin (n + k + 1)) := mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E z t
      have hu' : u = Q tv := hu.symm.trans (hQ_deriv t)
      rw [hu', Q.inner_map_map]
      exact Submodule.inner_right_of_mem_orthogonal
        (show tv ∈ tangentSubspace (n + 1) E z from ⟨t, rfl⟩) (normalProj_mem E z v)
    have horth : Q (v - normalProj (n + 1) E z v) ∈ (normalSubspace (n + 1) E' z)ᗮ := by
      have htan : v - normalProj (n + 1) E z v ∈ tangentSubspace (n + 1) E z := by
        have hsp := (tangentSubspace (n + 1) E z).starProjection_add_starProjection_orthogonal v
        change v - (tangentSubspace (n + 1) E z)ᗮ.starProjection v ∈ _
        rw [sub_eq_of_eq_add hsp.symm]; exact Submodule.starProjection_apply_mem _ v
      rcases htan with ⟨t, ht⟩
      intro w hw
      have hwt : Q (v - normalProj (n + 1) E z v) ∈ tangentSubspace (n + 1) E' z := by
        refine ⟨t, ?_⟩
        change (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E' z t : EuclideanSpace ℝ (Fin (n + k + 1))) = _
        rw [hQ_deriv t]; exact congrArg Q ht
      exact Submodule.inner_left_of_mem_orthogonal hwt hw
    have hd : Q v = Q (normalProj (n + 1) E z v) + Q (v - normalProj (n + 1) E z v) := by
      rw [← map_add, add_sub_cancel]
    conv_lhs => rw [hd]
    rw [map_add, normalProj_eq_self hmem]
    change Q (normalProj (n + 1) E z v) +
        (normalSubspace (n + 1) E' z).starProjection (Q (v - normalProj (n + 1) E z v)) = _
    rw [starProjection_eq_zero_of_mem_orth (normalSubspace (n + 1) E' z) horth, add_zero]
  have hAt : ∀ w : EuclideanSpace ℝ (Fin N),
      projVec hN1 ((WithLp.equiv 2 (Fin N → ℝ)).symm (A.1ᵀ *ᵥ w)) = Q.symm (projVec hN1 w) := fun w => by
    apply ext_inner_left ℝ; intro v
    rw [← inner_padVec_left]
    have h1 : ⟪padVec hN1 v, (WithLp.equiv 2 (Fin N → ℝ)).symm (A.1ᵀ *ᵥ w)⟫ =
        ⟪(WithLp.equiv 2 (Fin N → ℝ)).symm (A.1 *ᵥ padVec hN1 v), w⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.equiv_symm_apply,
        Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
        simp [Matrix.transpose_apply]; ring
    rw [h1, show (WithLp.equiv 2 (Fin N → ℝ)).symm (A.1 *ᵥ padVec hN1 v) = padVec hN1 (Q v) from
      PiLp.ext fun i => congrFun (hAQ v) i, inner_padVec_left,
      ← Q.inner_map_map v (Q.symm (projVec hN1 w)), Q.apply_symm_apply]
  apply Subtype.ext; ext a b
  change bordismNormalProjMatrix n E' hN1 z a b =
    (A.1 * bordismNormalProjMatrix n E hN1 z * A.1ᵀ) a b
  have hR : (A.1 * bordismNormalProjMatrix n E hN1 z * A.1ᵀ) a b =
      ((A.1 * bordismNormalProjMatrix n E hN1 z * A.1ᵀ) *ᵥ EuclideanSpace.single b (1 : ℝ)) a := by
    simp [Matrix.mulVec, dotProduct]
  rw [hR, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  let w0 : EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm
    (A.1ᵀ *ᵥ EuclideanSpace.single b (1 : ℝ))
  have hw0 : (A.1ᵀ *ᵥ (EuclideanSpace.single b (1 : ℝ) : EuclideanSpace ℝ (Fin N))) = (w0 : Fin N → ℝ) := rfl
  rw [hw0, bordismNormalProjMatrix_mulVec]
  change (padVec hN1 (normalProj (n + 1) E' z (projVec hN1 (EuclideanSpace.single b (1 : ℝ))))) a =
    (A.1 *ᵥ padVec hN1 (normalProj (n + 1) E z (projVec hN1 w0))) a
  rw [hAQ, hAt, ← hconj, Q.apply_symm_apply]

end BordismGaussMap

/-! ### 2. `ThetaSingularManifold`, `ThetaBordism`, and `ProdOpen` -/

section CoreDefinitions

/-- A closed compact Hausdorff smooth `n`-manifold smoothly embedded in `ℝ^{n+k}`, equipped with a
continuous map `f : C(M, X)` and a tangential `θ`-structure lifting its rank-`k` normal Gauss map
into `Gr_k(ℝ^N)` (`n + k ≤ N`). -/
structure ThetaSingularManifold (n k N : ℕ) (hN : n + k ≤ N)
    (θ : TangentialStructure k N) (X : Type*) [TopologicalSpace X] where
  M : Type
  [topM : TopologicalSpace M]
  [t2M : T2Space M]
  [compactM : CompactSpace M]
  [chartedM : ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [manifoldM : IsManifold (𝓡 n) ∞ M]
  [boundarylessM : BoundarylessManifold (𝓡 n) M]
  e : M → EuclideanSpace ℝ (Fin (n + k))
  e_smooth : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e
  e_inj : Injective e
  e_imm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)
  f : C(M, X)
  lift : NormalThetaStructure θ
    ⟨normalGaussMap n e e_imm hN, continuous_normalGaussMap e_smooth e_imm hN⟩

attribute [instance] ThetaSingularManifold.topM ThetaSingularManifold.t2M
  ThetaSingularManifold.compactM ThetaSingularManifold.chartedM
  ThetaSingularManifold.manifoldM ThetaSingularManifold.boundarylessM

/-- Forget the Euclidean embedding and `θ`-structure to obtain a `HausdorffSingularManifold`. -/
def ThetaSingularManifold.toHausdorff {n k N : ℕ} {hN : n + k ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X) : HausdorffSingularManifold.{0} X ∞ (𝓡 n) where
  M := s.M; f := s.f; hf := s.f.continuous

/-- Empty `θ`-singular `n`-manifold over `X`. -/
def ThetaSingularManifold.empty (n k N : ℕ) (hN : n + k ≤ N)
    (θ : TangentialStructure k N) (X : Type*) [TopologicalSpace X] :
    ThetaSingularManifold n k N hN θ X where
  M := PEmpty
  e x := x.elim; e_smooth x := x.elim; e_inj x := x.elim; e_imm x := x.elim
  f := ⟨fun x => x.elim, continuous_iff_continuousAt.mpr fun x => x.elim⟩
  lift := ⟨⟨fun x => x.elim, continuous_iff_continuousAt.mpr fun x => x.elim⟩, fun x => x.elim⟩

/-- Push forward a `θ`-singular manifold along a continuous map `φ : C(X, Y)`. -/
def ThetaSingularManifold.map {n k N : ℕ} {hN : n + k ≤ N}
    {θ : TangentialStructure k N} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (s : ThetaSingularManifold n k N hN θ X) (φ : C(X, Y)) :
    ThetaSingularManifold n k N hN θ Y where
  M := s.M; e := s.e; e_smooth := s.e_smooth; e_inj := s.e_inj; e_imm := s.e_imm
  f := φ.comp s.f; lift := s.lift

/-- Change tangential structure along any morphism `g : TangentialHom θ₁ θ₂`. -/
def ThetaSingularManifold.changeStructure {n k N : ℕ} {hN : n + k ≤ N}
    {θ₁ θ₂ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (g : TangentialHom θ₁ θ₂) (s : ThetaSingularManifold n k N hN θ₁ X) :
    ThetaSingularManifold n k N hN θ₂ X where
  M := s.M; e := s.e; e_smooth := s.e_smooth; e_inj := s.e_inj; e_imm := s.e_imm
  f := s.f; lift := s.lift.map g

/-- A collared `θ`-bordism of height `L > 0` between `s` and `t`: a boundaryless smooth
`(n + 1)`-manifold `U` smoothly embedded in `ℝ^{n+k} × (-δ, L + δ)` with compact `[0, L]`-slab,
straight smooth collars along `s` at `τ = 0` and along `t` at `τ = L`, a continuous map `F : C(U, X)`,
and a `NormalThetaStructure θ` matching `s.lift` and `t.lift` on the collars. -/
structure ThetaBordism {n k N : ℕ} {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s t : ThetaSingularManifold n k N hN θ X) where
  L : ℝ
  L_pos : 0 < L
  δ : ℝ
  δ_pos : 0 < δ
  δ_lt : 2 * δ < L
  U : Type
  [topU : TopologicalSpace U]
  [t2U : T2Space U]
  [chartedU : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U]
  [manifoldU : IsManifold (𝓡 (n + 1)) ∞ U]
  E : U → EuclideanSpace ℝ (Fin (n + k + 1))
  E_smooth : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E
  E_inj : Injective E
  E_imm : ∀ z : U, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E z)
  tau_bounds : ∀ z : U, -δ < (E z) (Fin.last (n + k)) ∧ (E z) (Fin.last (n + k)) < L + δ
  slab_compact : IsCompact {z : U | 0 ≤ (E z) (Fin.last (n + k)) ∧ (E z) (Fin.last (n + k)) ≤ L}
  leftCollar : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
    (s.M × (⟨Set.Ioo (-δ) δ, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
    (⟨{z : U | (E z) (Fin.last (n + k)) < δ},
      isOpen_lt ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp E_smooth.continuous)
        continuous_const⟩ : TopologicalSpace.Opens U) ∞
  rightCollar : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
    (t.M × (⟨Set.Ioo (L - δ) (L + δ), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
    (⟨{z : U | L - δ < (E z) (Fin.last (n + k))},
      isOpen_lt continuous_const
        ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp E_smooth.continuous)⟩ :
      TopologicalSpace.Opens U) ∞
  leftCollar_E : ∀ (x : s.M) (r : Set.Ioo (-δ) δ),
    E (leftCollar (x, r)).1 = snocVec (n + k) (s.e x, r.1)
  rightCollar_E : ∀ (y : t.M) (r : Set.Ioo (L - δ) (L + δ)),
    E (rightCollar (y, r)).1 = snocVec (n + k) (t.e y, r.1)
  F : C(U, X)
  leftCollar_F : ∀ (x : s.M) (r : Set.Ioo (-δ) δ), F (leftCollar (x, r)).1 = s.f x
  rightCollar_F : ∀ (y : t.M) (r : Set.Ioo (L - δ) (L + δ)), F (rightCollar (y, r)).1 = t.f y
  lift : NormalThetaStructure θ
    ⟨bordismNormalGaussMap n E E_imm hN1, continuous_bordismNormalGaussMap E_smooth E_imm hN1⟩
  leftCollar_lift : ∀ (x : s.M) (r : Set.Ioo (-δ) δ),
    lift.lift (leftCollar (x, r)).1 = s.lift.lift x
  rightCollar_lift : ∀ (y : t.M) (r : Set.Ioo (L - δ) (L + δ)),
    lift.lift (rightCollar (y, r)).1 = t.lift.lift y

attribute [instance] ThetaBordism.topU ThetaBordism.t2U
  ThetaBordism.chartedU ThetaBordism.manifoldU

/-- Wrapper for `M × I` (`I : Opens ℝ`) carrying its own canonical boundaryless `𝓡 (n + 1)` smooth
manifold structure via `snocVec n`. -/
structure ProdOpen (M : Type*) (I : TopologicalSpace.Opens ℝ) where
  val : M × I

namespace ProdOpen

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {I : TopologicalSpace.Opens ℝ}

instance : TopologicalSpace (ProdOpen M I) := TopologicalSpace.induced ProdOpen.val inferInstance
instance [T2Space M] : T2Space (ProdOpen M I) :=
  T2Space.of_injective_continuous (fun a b h => by cases a; cases b; cases h; rfl) continuous_induced_dom

/-- Homeomorphism identifying `ProdOpen M I` with `M × I`. -/
def toProdHomeo : ProdOpen M I ≃ₜ M × I where
  toFun := ProdOpen.val; invFun := ProdOpen.mk
  left_inv := fun ⟨_⟩ => rfl; right_inv := fun _ => rfl
  continuous_toFun := continuous_induced_dom; continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Transfer a product chart on `M × I` to an `ℝ^{n+1}`-valued chart on `ProdOpen M I`. -/
def prodChart (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (c : OpenPartialHomeomorph (M × I) (ModelProd (EuclideanSpace ℝ (Fin n)) ℝ)) :
    OpenPartialHomeomorph (ProdOpen M I) (EuclideanSpace ℝ (Fin (n + 1))) :=
  toProdHomeo.toOpenPartialHomeomorph.trans
    (c.trans (snocVec n).toHomeomorph.toOpenPartialHomeomorph)

instance [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (ProdOpen M I) where
  atlas := prodChart n '' atlas (ModelProd (EuclideanSpace ℝ (Fin n)) ℝ) (M × I)
  chartAt p := prodChart n (chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) ℝ) p.val)
  mem_chart_source p := by
    simp only [prodChart, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, mem_inter_iff, mem_preimage, mem_univ,
      true_and, and_true]
    exact mem_chart_source _ p.val
  chart_mem_atlas p :=
    ⟨chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) ℝ) p.val, chart_mem_atlas _ p.val, rfl⟩

instance [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    IsManifold (𝓡 (n + 1)) ∞ (ProdOpen M I) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
  let J := (𝓡 n).prod 𝓘(ℝ, ℝ)
  have htr' : ContDiffOn ℝ ∞ (J ∘ (c₁.symm.trans c₂) ∘ J.symm)
      (J.symm ⁻¹' (c₁.symm.trans c₂).source) := by
    have hcomp := (HasGroupoid.compatible (G := contDiffGroupoid ∞ J) hc₁ hc₂).1
    have hrange : Set.range J = Set.univ := by
      rw [ModelWithCorners.range_prod, ModelWithCorners.range_eq_univ,
        ModelWithCorners.range_eq_univ, Set.univ_prod_univ]
    simpa [contDiffPregroupoid, hrange] using hcomp
  have hcd : ContDiffOn ℝ ∞ (fun y => snocVec n ((J ∘ (c₁.symm.trans c₂) ∘ J.symm) ((snocVec n).symm y)))
      ((snocVec n).symm ⁻¹' (J.symm ⁻¹' (c₁.symm.trans c₂).source)) :=
    ((snocVec n).contDiff.contDiffOn.comp htr' (mapsTo_univ _ _)).comp
      (snocVec n).symm.contDiff.contDiffOn (mapsTo_preimage _ _)
  refine (hcd.mono fun y hy => ?_).congr fun _ _ => rfl
  have hy1 := hy.1
  simp only [prodChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_source,
    Homeomorph.toOpenPartialHomeomorph_target, Homeomorph.toOpenPartialHomeomorph_apply,
    Homeomorph.toOpenPartialHomeomorph_symm_apply, mem_inter_iff, mem_preimage, mem_univ,
    true_and, and_true] at hy1 ⊢
  exact ⟨hy1.1, hy1.2⟩

/-- Canonical `C^∞` diffeomorphism `M × I ≃ₘ^∞ ProdOpen M I`. -/
def diffeo [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) (M × I) (ProdOpen M I) ∞ where
  toEquiv := toProdHomeo.symm.toEquiv
  contMDiff_toFun p := by
    rw [contMDiffAt_iff]; refine ⟨toProdHomeo.symm.continuous.continuousAt, ?_⟩
    let c := chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) ℝ) p
    refine (snocVec n).contDiff.contDiffWithinAt.congr_of_eventuallyEq
      (Filter.Eventually.mono (nhdsWithin_le_nhds (c.open_target.mem_nhds
        (c.map_source (mem_chart_source _ p)))) fun v hv => ?_) ?_
    · change snocVec n (c (c.symm v)) = snocVec n v
      rw [c.right_inv hv]
    · change snocVec n (c (c.symm (c p))) = snocVec n (c p)
      rw [c.left_inv (mem_chart_source _ p)]
  contMDiff_invFun p := by
    rw [contMDiffAt_iff]; refine ⟨toProdHomeo.continuous.continuousAt, ?_⟩
    let c := chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) ℝ) p.val
    refine (snocVec n).symm.contDiff.contDiffWithinAt.congr_of_eventuallyEq
      (Filter.Eventually.mono (nhdsWithin_le_nhds ((c.open_target.preimage
        (snocVec n).symm.continuous).mem_nhds (by
          change (snocVec n).symm (snocVec n (c p.val)) ∈ c.target
          rw [(snocVec n).symm_apply_apply]
          exact c.map_source (mem_chart_source _ p.val)))) fun v hv => ?_) ?_
    · change c (c.symm ((snocVec n).symm v)) = (snocVec n).symm v
      rw [c.right_inv hv]
    · change c (c.symm ((snocVec n).symm (snocVec n (c p.val)))) =
        (snocVec n).symm (snocVec n (c p.val))
      rw [(snocVec n).symm_apply_apply, c.left_inv (mem_chart_source _ p.val)]

end ProdOpen

/-- A map into an open subset `U : Opens M'` is `C^∞` at `x` whenever its underlying `M'`-valued
map is `C^∞` at `x`. -/
lemma contMDiffAt_opens_mk {E H M E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M']
    {U : TopologicalSpace.Opens M'} {f : M → U} {x : M}
    (hf : ContMDiffAt I I' ∞ (fun y => (f y).1) x) :
    ContMDiffAt I I' ∞ f x := by
  rw [contMDiffAt_iff] at hf ⊢
  exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hf.1, hf.2⟩

lemma contMDiff_opens_mk {E H M E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M']
    {U : TopologicalSpace.Opens M'} {f : M → U}
    (hf : ContMDiff I I' ∞ (fun y => (f y).1)) :
    ContMDiff I I' ∞ f := fun x => contMDiffAt_opens_mk (hf x)

end CoreDefinitions

end SymmetryPhysics.Topology.GeometricBordism.Theta
