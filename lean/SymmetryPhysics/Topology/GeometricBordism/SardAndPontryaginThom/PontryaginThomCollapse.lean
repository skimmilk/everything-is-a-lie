/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PointedHomotopyGroups
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.TautologicalThom
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.TubularNeighborhood

/-!
# Normal Gauss Map and Pontryagin–Thom Collapse Map

Given a smooth embedding `e : M → EuclideanSpace ℝ (Fin (n + k))` of a compact Hausdorff smooth
`n`-manifold `M` with tubular neighbourhood `T` and `n + k ≤ N`, this file constructs:
1. Isometric padding `padVec` and projection `projVec` between `ℝ^m` and `ℝ^N` (`m ≤ N`).
2. The continuous normal Gauss map `normalGaussMap : M → Grassmannian k N`.
3. Compactness of `DiskBundle` of `TautFiber k N` and `exists_radius_lt_one_of_nhds_thomBasepoint`.
4. The continuous ball-supported collapse map `ptCollapseMapAt` / `ptCollapseMap : C(ℝ^{n+k}, MO k N)`,
   `ptHomotopyClass`, radius invariance (`ptHomotopyClassAt_eq_ptHomotopyClass`), and the empty
   manifold sanity check (`ptHomotopyClass_of_isEmpty`).
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Isometric Euclidean padding and projection -/

section Padding

/-- Isometric linear embedding `ℝ^m ↪ ℝ^N` (`m ≤ N`) padding trailing coordinates with zeros. -/
def padVec {m N : ℕ} (_hmN : m ≤ N) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (WithLp.equiv 2 (Fin N → ℝ)).symm fun i =>
        if h : i.1 < m then v ⟨i.1, h⟩ else 0
      map_add' := fun u v => by
        ext i; simp only [WithLp.equiv_symm_apply, PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c u => by
        ext i; simp only [WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

/-- Orthogonal coordinate projection `ℝ^N → ℝ^m` (`m ≤ N`) onto the first `m` coordinates. -/
def projVec {m N : ℕ} (hmN : m ≤ N) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (WithLp.equiv 2 (Fin m → ℝ)).symm fun j =>
        w ⟨j.1, lt_of_lt_of_le j.2 hmN⟩
      map_add' := fun _ _ => by ext j; rfl
      map_smul' := fun _ _ => by ext j; rfl }

@[simp] lemma padVec_apply_lt {m N : ℕ} (hmN : m ≤ N) (v : EuclideanSpace ℝ (Fin m))
    {i : Fin N} (hi : i.1 < m) : padVec hmN v i = v ⟨i.1, hi⟩ := dif_pos hi
@[simp] lemma padVec_apply_ge {m N : ℕ} (hmN : m ≤ N) (v : EuclideanSpace ℝ (Fin m))
    {i : Fin N} (hi : m ≤ i.1) : padVec hmN v i = 0 := dif_neg (not_lt.mpr hi)
@[simp] lemma projVec_apply {m N : ℕ} (hmN : m ≤ N) (w : EuclideanSpace ℝ (Fin N)) (j : Fin m) :
    projVec hmN w j = w ⟨j.1, lt_of_lt_of_le j.2 hmN⟩ := rfl
@[simp] lemma projVec_padVec {m N : ℕ} (hmN : m ≤ N) (v : EuclideanSpace ℝ (Fin m)) :
    projVec hmN (padVec hmN v) = v := by ext j; simp
lemma padVec_injective {m N : ℕ} (hmN : m ≤ N) : Injective (padVec hmN) := fun _ _ h => by
  have := congrArg (projVec hmN) h; simpa using this
lemma projVec_single_lt {m N : ℕ} (hmN : m ≤ N) {i : Fin N} (hi : i.1 < m) :
    projVec hmN (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single ⟨i.1, hi⟩ (1 : ℝ) := by
  ext j; simp [projVec_apply, PiLp.single_apply, Fin.ext_iff]
lemma projVec_single_ge {m N : ℕ} (hmN : m ≤ N) {i : Fin N} (hi : m ≤ i.1) :
    projVec hmN (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  ext j
  have hne : (⟨j.1, lt_of_lt_of_le j.2 hmN⟩ : Fin N) ≠ i := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [projVec_apply, hne]

lemma inner_padVec_left {m N : ℕ} (hmN : m ≤ N) (v : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin N)) : ⟪padVec hmN v, w⟫ = ⟪v, projVec hmN w⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  let e : Fin (m + (N - m)) ≃ Fin N := finCongr (Nat.add_sub_of_le hmN)
  rw [← e.sum_comp, Fin.sum_univ_add]
  have h1 : (∑ j : Fin m, w (e (Fin.castAdd (N - m) j)) * padVec hmN v (e (Fin.castAdd (N - m) j))) =
      ∑ j : Fin m, projVec hmN w j * v j :=
    Finset.sum_congr rfl fun j _ => by rw [padVec_apply_lt hmN v (by simp [e])]; rfl
  have h2 : (∑ j : Fin (N - m), w (e (Fin.natAdd m j)) * padVec hmN v (e (Fin.natAdd m j))) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [padVec_apply_ge hmN v (by simp [e]), mul_zero]
  rw [h1, h2, add_zero]

lemma norm_padVec {m N : ℕ} (hmN : m ≤ N) (v : EuclideanSpace ℝ (Fin m)) :
    ‖padVec hmN v‖ = ‖v‖ := by
  have hsq : ‖padVec hmN v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_padVec_left, projVec_padVec]
  nlinarith [norm_nonneg (padVec hmN v), norm_nonneg v]

end Padding

/-! ### 2. Normal Gauss map into `Grassmannian k N` -/

section NormalGaussMap

private lemma trace_starProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Submodule ℝ E) :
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
  have h1 : ∀ i, LinearMap.toMatrix b b K.starProjection.toLinearMap (Sum.inl i) (Sum.inl i) = 1 :=
    fun i => by
      have hbi : b (Sum.inl i) = (bK i).1 := by
        simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply]
        change (K.subtype.coprod Kᗮ.subtype) (bK i, 0) = _; simp
      have hf : K.starProjection (b (Sum.inl i)) = b (Sum.inl i) := by
        rw [hbi]; exact Submodule.starProjection_eq_self_iff.mpr (bK i).2
      rw [LinearMap.toMatrix_apply]
      change (b.repr (K.starProjection (b (Sum.inl i)))) (Sum.inl i) = 1
      rw [hf, b.repr_self, Finsupp.single_eq_same]
  have h2 : ∀ j, LinearMap.toMatrix b b K.starProjection.toLinearMap (Sum.inr j) (Sum.inr j) = 0 :=
    fun j => by
      have hbj : b (Sum.inr j) = (bO j).1 := by
        simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply]
        change (K.subtype.coprod Kᗮ.subtype) (0, bO j) = _; simp
      have hf : K.starProjection (b (Sum.inr j)) = 0 := by
        have hsum := K.starProjection_add_starProjection_orthogonal (bO j).1
        rw [Submodule.starProjection_eq_self_iff.mpr (bO j).2] at hsum
        rw [hbj]; simpa using congrArg (· - (bO j).1) hsum
      rw [LinearMap.toMatrix_apply]
      change (b.repr (K.starProjection (b (Sum.inr j)))) (Sum.inr j) = 0
      rw [hf, map_zero, Finsupp.zero_apply]
  simp [h1, h2]

/-- Padded normal projection operator on `ℝ^N` for an immersion `e : M → ℝ^{n+k}` (`n + k ≤ N`). -/
def normalProjOp (n : ℕ) {k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M → EuclideanSpace ℝ (Fin (n + k))) (hN : n + k ≤ N) (x : M) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (padVec hN).comp ((normalProj n e x).comp (projVec hN))

/-- Matrix of `normalProjOp n e hN x` in the standard basis of `ℝ^N`. -/
def normalProjMatrix (n : ℕ) {k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M → EuclideanSpace ℝ (Fin (n + k))) (hN : n + k ≤ N) (x : M) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => (normalProjOp n e hN x (EuclideanSpace.single j (1 : ℝ))) i

lemma normalProjMatrix_mulVec (n : ℕ) {k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M → EuclideanSpace ℝ (Fin (n + k))) (hN : n + k ≤ N) (x : M)
    (w : EuclideanSpace ℝ (Fin N)) :
    normalProjMatrix n e hN x *ᵥ w = (normalProjOp n e hN x w : Fin N → ℝ) := by
  have hw : w = ∑ j : Fin N, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  funext i; conv_rhs => rw [hw]
  rw [map_sum]
  change ∑ j : Fin N, (normalProjOp n e hN x (EuclideanSpace.single j (1 : ℝ))) i * w j =
    (∑ j : Fin N, normalProjOp n e hN x (w j • EuclideanSpace.single j (1 : ℝ))) i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

lemma normalProjOp_inner_symm (n : ℕ) {k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M → EuclideanSpace ℝ (Fin (n + k))) (hN : n + k ≤ N) (x : M)
    (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪normalProjOp n e hN x u, v⟫ = ⟪u, normalProjOp n e hN x v⟫ := by
  simp only [normalProjOp, ContinuousLinearMap.comp_apply]
  rw [inner_padVec_left, ← ContinuousLinearMap.adjoint_inner_right, normalProj_adjoint]
  rw [real_inner_comm, ← inner_padVec_left, real_inner_comm]

lemma normalProjMatrix_transpose (n : ℕ) {k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M → EuclideanSpace ℝ (Fin (n + k))) (hN : n + k ≤ N) (x : M) :
    (normalProjMatrix n e hN x)ᵀ = normalProjMatrix n e hN x := by
  ext i j
  have h1 : ∀ a b : Fin N, normalProjMatrix n e hN x a b =
      ⟪EuclideanSpace.single a (1 : ℝ), normalProjOp n e hN x (EuclideanSpace.single b (1 : ℝ))⟫ :=
    fun a b => by rw [EuclideanSpace.inner_single_left]; simp [normalProjMatrix]
  change normalProjMatrix n e hN x j i = normalProjMatrix n e hN x i j
  rw [h1 j i, h1 i j, ← normalProjOp_inner_symm, real_inner_comm]

lemma normalProjMatrix_idem (n : ℕ) {k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M → EuclideanSpace ℝ (Fin (n + k))) (hN : n + k ≤ N) (x : M) :
    normalProjMatrix n e hN x * normalProjMatrix n e hN x = normalProjMatrix n e hN x := by
  have hop : ∀ w, normalProjOp n e hN x (normalProjOp n e hN x w) = normalProjOp n e hN x w :=
    fun w => by
      simp only [normalProjOp, ContinuousLinearMap.comp_apply, projVec_padVec]
      congr 1; exact DFunLike.congr_fun (normalProj_idem e x) (projVec hN w)
  ext i j
  have hmul : ((normalProjMatrix n e hN x * normalProjMatrix n e hN x) *ᵥ
      (EuclideanSpace.single j (1 : ℝ))) i =
      (normalProjMatrix n e hN x * normalProjMatrix n e hN x) i j := by
    simp [Matrix.mulVec, dotProduct]
  rw [← hmul, ← Matrix.mulVec_mulVec, normalProjMatrix_mulVec, normalProjMatrix_mulVec, hop]; rfl

lemma normalProjMatrix_trace (n : ℕ) {k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))}
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    (hN : n + k ≤ N) (x : M) :
    (normalProjMatrix n e hN x).trace = (k : ℝ) := by
  let eqN : Fin ((n + k) + (N - (n + k))) ≃ Fin N := finCongr (Nat.add_sub_of_le hN)
  rw [Matrix.trace, ← eqN.sum_comp, Fin.sum_univ_add]
  have h1 : (∑ j : Fin (n + k),
      Matrix.diag (normalProjMatrix n e hN x) (eqN (Fin.castAdd (N - (n + k)) j))) =
      ∑ j : Fin (n + k), (normalProj n e x (EuclideanSpace.single j (1 : ℝ))) j :=
    Finset.sum_congr rfl fun j _ => by
      have hj : (eqN (Fin.castAdd (N - (n + k)) j)).1 < n + k := by simp [eqN]
      change (padVec hN (normalProj n e x (projVec hN (EuclideanSpace.single _ 1)))) _ = _
      rw [projVec_single_lt hN hj, padVec_apply_lt hN _ hj]; rfl
  have h2 : (∑ j : Fin (N - (n + k)),
      Matrix.diag (normalProjMatrix n e hN x) (eqN (Fin.natAdd (n + k) j))) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have hj : n + k ≤ (eqN (Fin.natAdd (n + k) j)).1 := by simp [eqN]
      change (padVec hN (normalProj n e x (projVec hN (EuclideanSpace.single _ 1)))) _ = 0
      rw [projVec_single_ge hN hj, map_zero, map_zero]; rfl
  rw [h1, h2, add_zero]
  let b := (EuclideanSpace.basisFun (Fin (n + k)) ℝ).toBasis
  have htr_b : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + k))) (normalProj n e x).toLinearMap =
      ∑ j : Fin (n + k), (normalProj n e x (EuclideanSpace.single j (1 : ℝ))) j := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b (normalProj n e x).toLinearMap, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, b]
    have hbj : (EuclideanSpace.basisFun (Fin (n + k)) ℝ).toBasis j = EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [EuclideanSpace.basisFun_apply]
    rw [hbj]; rfl
  rw [← htr_b, normalProj, trace_starProjection, finrank_normalSubspace (himm x),
    Nat.add_sub_cancel_left]

/-- The normal Gauss map `M → Gr_k(ℝ^N)` of a smooth immersion `e : M → ℝ^{n+k}` (`n + k ≤ N`). -/
def normalGaussMap (n : ℕ) {k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M → EuclideanSpace ℝ (Fin (n + k)))
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    (hN : n + k ≤ N) (x : M) : Grassmannian k N :=
  ⟨normalProjMatrix n e hN x,
    ⟨normalProjMatrix_transpose n e hN x,
      normalProjMatrix_idem n e hN x,
      normalProjMatrix_trace n himm hN x⟩⟩

/-- Any normal vector `v ∈ (T_x M)ᗮ` padded into `ℝ^N` lies in the tautological fiber over
`normalGaussMap n e himm hN x`. -/
lemma normalGaussMap_mulVec_padVec {n k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))}
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    (hN : n + k ≤ N) {x : M} {v : EuclideanSpace ℝ (Fin (n + k))}
    (hv : v ∈ normalSubspace n e x) :
    (normalGaussMap n e himm hN x).1 *ᵥ (padVec hN v) = (padVec hN v : Fin N → ℝ) := by
  change normalProjMatrix n e hN x *ᵥ (padVec hN v) = (padVec hN v : Fin N → ℝ)
  rw [normalProjMatrix_mulVec]
  simp only [normalProjOp, ContinuousLinearMap.comp_apply, projVec_padVec, normalProj_eq_self hv]

/-- Continuity of the normal Gauss map `M → Gr_k(ℝ^N)` for a `C^∞` immersion `e : M → ℝ^{n+k}`. -/
theorem continuous_normalGaussMap {n k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    (hN : n + k ≤ N) : Continuous (normalGaussMap n e himm hN) :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun _ =>
    (EuclideanSpace.proj i).continuous.comp ((padVec hN).continuous.comp
      ((contMDiff_normalProj he himm).continuous.clm_apply continuous_const))) _

end NormalGaussMap

/-! ### 3. Compactness of `DiskBundle` and uniform Thom basepoint neighbourhoods -/

section ThomDiskCompactness

instance instCompactSpaceTautDiskBundle (k N : ℕ) :
    CompactSpace (DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N)) := by
  let emb : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) →
      Grassmannian k N × EuclideanSpace ℝ (Fin N) := fun p => tautEmbed k N p.1
  let S : Set (Grassmannian k N × EuclideanSpace ℝ (Fin N)) :=
    {q | q.1.1 *ᵥ q.2 = (q.2 : Fin N → ℝ) ∧ q.2 ∈ Metric.closedBall 0 1}
  have hrange : Set.range emb = S := by
    ext ⟨P, v⟩; constructor
    · rintro ⟨⟨⟨P', v'⟩, hv'⟩, h⟩
      cases congrArg Prod.fst h; cases congrArg Prod.snd h
      exact ⟨v'.2, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hv')⟩
    · rintro ⟨hPv, hv_ball⟩
      refine ⟨⟨Bundle.TotalSpace.mk P ⟨v, hPv⟩, ?_⟩, rfl⟩
      change ‖v‖ ≤ 1; exact (dist_zero_right v) ▸ Metric.mem_closedBall.mp hv_ball
  have hS_closed : IsClosed S := by
    have hmul : Continuous (fun q : Grassmannian k N × EuclideanSpace ℝ (Fin N) => q.1.1 *ᵥ q.2) :=
      continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
        ((continuous_apply j).comp ((continuous_apply i).comp
          (continuous_grassmannian_val.comp continuous_fst))).mul
          ((EuclideanSpace.proj j).continuous.comp continuous_snd)
    have hval : Continuous (fun q : Grassmannian k N × EuclideanSpace ℝ (Fin N) => (q.2 : Fin N → ℝ)) :=
      continuous_pi fun i => (EuclideanSpace.proj i).continuous.comp continuous_snd
    exact (isClosed_eq hmul hval).inter (Metric.isClosed_closedBall.preimage continuous_snd)
  have hS_compact : IsCompact S :=
    (isCompact_univ.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)).of_isClosed_subset
      hS_closed fun _ hq => ⟨mem_univ _, hq.2⟩
  have hind : IsInducing emb := (isInducing_tautEmbed k N).comp IsInducing.subtypeVal
  rw [← isCompact_univ_iff]
  exact hind.isCompact_iff.mpr (by rw [Set.image_univ, hrange]; exact hS_compact)

/-- Every open neighbourhood of `thomBasepoint` in `MO k N` contains all points `thomMk p` whose
fiber norm exceeds some uniform threshold `r ∈ (0, 1)`. -/
theorem exists_radius_lt_one_of_nhds_thomBasepoint {k N : ℕ} {U : Set (MO k N)}
    (hU_open : IsOpen U)
    (hU_mem : thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ p : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N), r < ‖p.1.2‖ → thomMk p ∈ U := by
  let S : Set (DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N)) := {p | thomMk p ∉ U}
  have hS_compact : IsCompact S := (hU_open.preimage continuous_thomMk).isClosed_compl.isCompact
  rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
  · exact ⟨1 / 2, by norm_num, by norm_num, fun p _ => by
      by_contra hp; exact (hS_emp ▸ hp : p ∈ (∅ : Set _))⟩
  · obtain ⟨p₀, hp₀S, hp₀_max⟩ := hS_compact.exists_isMaxOn hS_ne
      ((continuous_tautFiber_norm k N).comp continuous_subtype_val).continuousOn
    have hp₀_lt : ‖p₀.1.2‖ < 1 := lt_of_le_of_ne p₀.2 fun h1 =>
      hp₀S (by rwa [thomMk_eq_basepoint_of_norm_eq_one p₀ h1])
    refine ⟨max (1 / 2) ((‖p₀.1.2‖ + 1) / 2), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (by linarith), fun p hp => ?_⟩
    by_contra hpS
    have hle : ‖p.1.2‖ ≤ ‖p₀.1.2‖ := hp₀_max hpS
    linarith [le_max_right (1 / 2 : ℝ) ((‖p₀.1.2‖ + 1) / 2)]

end ThomDiskCompactness

/-! ### 4. Pontryagin–Thom collapse map and radial radius invariance -/

section CollapseMap

variable {n k N : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {e : M → EuclideanSpace ℝ (Fin (n + k))} {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
  {himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}

/-- Build a point in `DiskBundle` of `TautFiber k N` from a normal vector of norm `< ε`. -/
def mkTautDiskPoint (hN : n + k ≤ N) {ε : ℝ} (hε0 : 0 < ε) {x : M}
    {v : EuclideanSpace ℝ (Fin (n + k))} (hv : v ∈ normalSubspace n e x) (hlt : ‖v‖ < ε) :
    DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) :=
  ⟨Bundle.TotalSpace.mk (normalGaussMap n e himm hN x)
    ⟨ε⁻¹ • padVec hN v, by
      change (normalGaussMap n e himm hN x).1 *ᵥ (ε⁻¹ • (padVec hN v : Fin N → ℝ)) =
        ε⁻¹ • (padVec hN v : Fin N → ℝ)
      rw [Matrix.mulVec_smul, normalGaussMap_mulVec_padVec himm hN hv]⟩,
    by
      change ‖ε⁻¹ • padVec hN v‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε0), norm_padVec]
      exact le_of_lt ((inv_mul_lt_iff₀ hε0).mpr (by simpa using hlt))⟩

/-- Pointwise Pontryagin–Thom collapse value at radius `ε ∈ (0, T.radius]`. -/
def ptCollapseFunAt (T : TubularNeighborhood (Nat.le_add_right n k) he himm)
    (hN : n + k ≤ N) (ε : ℝ) (hε0 : 0 < ε) (y : EuclideanSpace ℝ (Fin (n + k))) : MO k N :=
  if hy : y ∈ T.nbhd then
    if hlt : ‖T.fiberVec ⟨y, hy⟩‖ < ε then
      thomMk (mkTautDiskPoint (himm := himm) hN hε0 (T.fiberVec_mem_normal ⟨y, hy⟩) hlt)
    else thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N)
  else thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N)

lemma ptCollapseFunAt_of_mem (T : TubularNeighborhood (Nat.le_add_right n k) he himm)
    (hN : n + k ≤ N) {ε : ℝ} (hε0 : 0 < ε) {y : EuclideanSpace ℝ (Fin (n + k))}
    (hy : y ∈ T.nbhd) (hlt : ‖T.fiberVec ⟨y, hy⟩‖ < ε) :
    ptCollapseFunAt T hN ε hε0 y =
      thomMk (mkTautDiskPoint (himm := himm) hN hε0 (T.fiberVec_mem_normal ⟨y, hy⟩) hlt) := by
  simp [ptCollapseFunAt, hy, hlt]
lemma ptCollapseFunAt_of_not_mem (T : TubularNeighborhood (Nat.le_add_right n k) he himm)
    (hN : n + k ≤ N) {ε : ℝ} (hε0 : 0 < ε) {y : EuclideanSpace ℝ (Fin (n + k))}
    (hy : y ∉ T.nbhd) :
    ptCollapseFunAt T hN ε hε0 y = thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N) := by
  simp [ptCollapseFunAt, hy]
lemma ptCollapseFunAt_of_ge (T : TubularNeighborhood (Nat.le_add_right n k) he himm)
    (hN : n + k ≤ N) {ε : ℝ} (hε0 : 0 < ε) {y : EuclideanSpace ℝ (Fin (n + k))}
    (hy : y ∈ T.nbhd) (hge : ε ≤ ‖T.fiberVec ⟨y, hy⟩‖) :
    ptCollapseFunAt T hN ε hε0 y = thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N) := by
  simp [ptCollapseFunAt, hy, not_lt.mpr hge]

/-- Continuity of a 1-parameter family of Pontryagin–Thom collapse maps with continuously varying
tubular radius `ε : I → (0, T.radius]`. -/
theorem continuous_ptCollapseFamily [CompactSpace M] [T2Space M]
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (ε : I → ℝ) (hε_cont : Continuous ε) (hε_pos : ∀ s, 0 < ε s) (hε_le : ∀ s, ε s ≤ T.radius) :
    Continuous (fun p : I × EuclideanSpace ℝ (Fin (n + k)) =>
      ptCollapseFunAt T hN (ε p.1) (hε_pos p.1) p.2) := by
  let H : I × EuclideanSpace ℝ (Fin (n + k)) → MO k N :=
    fun p => ptCollapseFunAt T hN (ε p.1) (hε_pos p.1) p.2
  let tubeSet : Set (I × EuclideanSpace ℝ (Fin (n + k))) :=
    {p | ∃ hy : p.2 ∈ T.nbhd, ‖T.fiberVec ⟨p.2, hy⟩‖ < ε p.1}
  rw [continuous_iff_continuousAt]; rintro ⟨s₀, y₀⟩
  by_cases hmem : (s₀, y₀) ∈ tubeSet
  · let subSet : Set (I × T.nbhd) := {q | ‖T.fiberVec q.2‖ < ε q.1}
    have hsub_open : IsOpen subSet :=
      isOpen_lt (continuous_norm.comp (T.contMDiff_fiberVec.continuous.comp continuous_snd))
        (hε_cont.comp continuous_fst)
    let rawDisk : subSet → DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) := fun q =>
      mkTautDiskPoint (himm := himm) hN (hε_pos q.1.1) (T.fiberVec_mem_normal q.1.2) q.2
    have hraw_cont : Continuous (thomMk ∘ rawDisk) := by
      refine continuous_thomMk.comp (Continuous.subtype_mk ?_ _)
      rw [(isInducing_tautEmbed k N).continuous_iff]
      exact ((continuous_normalGaussMap he himm hN).comp
        (T.contMDiff_retract.continuous.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        (((hε_cont.comp (continuous_fst.comp continuous_subtype_val)).inv₀
          (fun q => (hε_pos q.1.1).ne')).smul
          ((padVec hN).continuous.comp
            (T.contMDiff_fiberVec.continuous.comp (continuous_snd.comp continuous_subtype_val))))
    have hemb : Topology.IsOpenEmbedding (fun q : subSet => (q.1.1, (q.1.2 : EuclideanSpace ℝ (Fin (n + k))))) :=
      (Topology.IsOpenEmbedding.id.prodMap T.nbhd.isOpen.isOpenEmbedding_subtypeVal).comp
        hsub_open.isOpenEmbedding_subtypeVal
    rcases hmem with ⟨hy₀, hlt₀⟩
    have hcomp_eq : (H ∘ fun q : subSet => (q.1.1, (q.1.2 : EuclideanSpace ℝ (Fin (n + k))))) =
        thomMk ∘ rawDisk := by
      funext ⟨⟨s, ⟨y, hy⟩⟩, hlt⟩; exact ptCollapseFunAt_of_mem T hN (hε_pos s) hy hlt
    exact (hemb.continuousAt_iff (x := (⟨(s₀, ⟨y₀, hy₀⟩), hlt₀⟩ : subSet))).mp
      (hcomp_eq ▸ hraw_cont.continuousAt)
  · have hH0 : H (s₀, y₀) = thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N) := by
      by_cases hy₀ : y₀ ∈ T.nbhd
      · exact ptCollapseFunAt_of_ge T hN (hε_pos s₀) hy₀ (not_lt.mp fun hlt => hmem ⟨hy₀, hlt⟩)
      · exact ptCollapseFunAt_of_not_mem T hN (hε_pos s₀) hy₀
    change Tendsto H (𝓝 (s₀, y₀)) (𝓝 (H (s₀, y₀)))
    rw [hH0, Filter.tendsto_def]; intro U hU
    obtain ⟨U₀, hU₀_sub, hU₀_open, hU₀_mem⟩ := mem_nhds_iff.mp hU
    obtain ⟨r, hr0, hr1, hrU⟩ := exists_radius_lt_one_of_nhds_thomBasepoint hU₀_open hU₀_mem
    let Bbox : Set (M × EuclideanSpace ℝ (Fin (n + k))) :=
      {q | q.2 ∈ normalSubspace n e q.1 ∧ ‖q.2‖ ≤ r * T.radius}
    have hBbox_closed : IsClosed Bbox := by
      have h1 : IsClosed {q : M × EuclideanSpace ℝ (Fin (n + k)) | q.2 ∈ normalSubspace n e q.1} := by
        simp_rw [(Submodule.starProjection_eq_self_iff (K := normalSubspace n e _)).symm]
        exact isClosed_eq (((contMDiff_normalProj he himm).continuous.comp continuous_fst).clm_apply
          continuous_snd) continuous_snd
      exact h1.inter (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)
    have hBbox_compact : IsCompact Bbox :=
      (isCompact_univ.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + k))) (r * T.radius))).of_isClosed_subset
        hBbox_closed fun q hq => ⟨mem_univ _, by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2⟩
    let Cr : Set (I × (M × EuclideanSpace ℝ (Fin (n + k)))) :=
      {z | z.2 ∈ Bbox ∧ ‖z.2.2‖ ≤ r * ε z.1}
    have hCr_compact : IsCompact Cr :=
      (isCompact_univ.prod hBbox_compact).of_isClosed_subset
        ((hBbox_closed.preimage continuous_snd).inter
          (isClosed_le (continuous_norm.comp (continuous_snd.comp continuous_snd))
            (continuous_const.mul (hε_cont.comp continuous_fst))))
        fun _ hz => ⟨mem_univ _, hz.1⟩
    let φ : I × (M × EuclideanSpace ℝ (Fin (n + k))) → I × EuclideanSpace ℝ (Fin (n + k)) :=
      fun z => (z.1, e z.2.1 + z.2.2)
    have hKr_closed : IsClosed (φ '' Cr) :=
      (hCr_compact.image (continuous_fst.prodMk ((he.continuous.comp (continuous_fst.comp continuous_snd)).add
        (continuous_snd.comp continuous_snd)))).isClosed
    have hnot_mem : (s₀, y₀) ∉ φ '' Cr := by
      rintro ⟨⟨s, ⟨x, v⟩⟩, ⟨⟨hv_norm, hv_box⟩, hv_rε⟩, hEq⟩
      cases congrArg Prod.fst hEq; have hy : e x + v = y₀ := congrArg Prod.snd hEq
      let p : NormalOpenDiskBundle n e T.radius :=
        ⟨⟨(x, v), hv_norm⟩, lt_of_le_of_lt hv_box (by nlinarith [T.radius_pos])⟩
      have hdp : (T.diffeo p : EuclideanSpace ℝ (Fin (n + k))) = y₀ := by
        simpa [p, normalExp] using (T.diffeo_val p).trans hy
      have hy₀_nbhd : y₀ ∈ T.nbhd := hdp ▸ (T.diffeo p).2
      have hfv : T.fiberVec ⟨y₀, hy₀_nbhd⟩ = v := by
        let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) he himm
        rw [show (⟨y₀, hy₀_nbhd⟩ : T.nbhd) = T.diffeo p from Subtype.ext hdp.symm,
          TubularNeighborhood.fiberVec, T.diffeo.symm_apply_apply]
      exact hmem ⟨hy₀_nbhd, by rw [hfv]; exact lt_of_le_of_lt hv_rε (by nlinarith [hε_pos s₀])⟩
    refine mem_of_superset (hKr_closed.isOpen_compl.mem_nhds hnot_mem) ?_
    rintro ⟨s, y⟩ hyKr; apply hU₀_sub
    by_cases hyT : (s, y) ∈ tubeSet
    · rcases hyT with ⟨hy_nbhd, hlt_ε⟩
      rw [show H (s, y) = _ from ptCollapseFunAt_of_mem T hN (hε_pos s) hy_nbhd hlt_ε]
      apply hrU; change r < ‖(ε s)⁻¹ • padVec hN (T.fiberVec ⟨y, hy_nbhd⟩)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hε_pos s)), norm_padVec]
      have hgt : r * ε s < ‖T.fiberVec ⟨y, hy_nbhd⟩‖ := by
        by_contra hle; push Not at hle
        exact hyKr ⟨(s, (T.retract ⟨y, hy_nbhd⟩, T.fiberVec ⟨y, hy_nbhd⟩)),
          ⟨⟨T.fiberVec_mem_normal _, hle.trans (mul_le_mul_of_nonneg_left (hε_le s) hr0.le)⟩, hle⟩,
          Prod.ext rfl (T.val_eq_emb_add_fiberVec ⟨y, hy_nbhd⟩).symm⟩
      exact (lt_inv_mul_iff₀ (hε_pos s)).mpr (by linarith)
    · have hbase : H (s, y) = thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N) := by
        by_cases hy_nbhd : y ∈ T.nbhd
        · exact ptCollapseFunAt_of_ge T hN (hε_pos s) hy_nbhd (not_lt.mp fun hlt => hyT ⟨hy_nbhd, hlt⟩)
        · exact ptCollapseFunAt_of_not_mem T hN (hε_pos s) hy_nbhd
      rw [hbase]; exact hU₀_mem

/-- The continuous Pontryagin–Thom collapse map `ℝ^{n+k} → MO k N` at radius `ε ∈ (0, T.radius]`. -/
def ptCollapseMapAt [CompactSpace M] [T2Space M]
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (ε : ℝ) (hε0 : 0 < ε) (hεle : ε ≤ T.radius) :
    C(EuclideanSpace ℝ (Fin (n + k)), MO k N) where
  toFun := ptCollapseFunAt T hN ε hε0
  continuous_toFun :=
    (continuous_ptCollapseFamily T hN (fun _ => ε) continuous_const
      (fun _ => hε0) (fun _ => hεle)).comp ((continuous_const (y := (0 : I))).prodMk continuous_id)

/-- The canonical Pontryagin–Thom collapse map `ℝ^{n+k} → MO k N` using `T.radius`. -/
abbrev ptCollapseMap [CompactSpace M] [T2Space M]
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N) :
    C(EuclideanSpace ℝ (Fin (n + k)), MO k N) :=
  ptCollapseMapAt T hN T.radius T.radius_pos le_rfl

/-- Every tubular neighbourhood of a compact manifold lies inside some open ball `Metric.ball 0 R`. -/
theorem exists_ball_bound_nbhd [CompactSpace M]
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ T.nbhd, y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) R := by
  obtain ⟨R₀, hR₀⟩ := (isCompact_range he.continuous).isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (n + k)))
  refine ⟨max R₀ 0 + T.radius + 1, by linarith [le_max_right R₀ 0, T.radius_pos], fun y hy => ?_⟩
  have hx : ‖e (T.retract ⟨y, hy⟩)‖ < R₀ := by
    simpa [Metric.mem_ball, dist_zero_right] using hR₀ ⟨T.retract ⟨y, hy⟩, rfl⟩
  have hnorm : ‖y‖ ≤ ‖e (T.retract ⟨y, hy⟩)‖ + ‖T.fiberVec ⟨y, hy⟩‖ := by
    conv_lhs => rw [show y = e (T.retract ⟨y, hy⟩) + T.fiberVec ⟨y, hy⟩ from T.val_eq_emb_add_fiberVec ⟨y, hy⟩]
    exact norm_add_le _ _
  simp only [Metric.mem_ball, dist_zero_right]
  linarith [le_max_left R₀ 0, T.fiberVec_norm_lt ⟨y, hy⟩]

/-- Ball radius enclosing `T.nbhd`. -/
def ptSupportRadius [CompactSpace M]
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) : ℝ :=
  Classical.choose (exists_ball_bound_nbhd T)

lemma ptSupportRadius_pos [CompactSpace M]
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) : 0 < ptSupportRadius T :=
  (Classical.choose_spec (exists_ball_bound_nbhd T)).1

lemma ptCollapseMapAt_eq_basepoint_outside_ball [CompactSpace M] [T2Space M]
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (ε : ℝ) (hε0 : 0 < ε) (hεle : ε ≤ T.radius) {y : EuclideanSpace ℝ (Fin (n + k))}
    (hy : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (ptSupportRadius T)) :
    ptCollapseMapAt T hN ε hε0 hεle y =
      thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N) :=
  ptCollapseFunAt_of_not_mem T hN hε0 fun hmem =>
    hy ((Classical.choose_spec (exists_ball_bound_nbhd T)).2 y hmem)

/-- Pointed homotopy group class in `PointedHomotopyGroup (n + k) (MO k N)` at radius `ε`. -/
def ptHomotopyClassAt [CompactSpace M] [T2Space M]
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (ε : ℝ) (hε0 : 0 < ε) (hεle : ε ≤ T.radius) :
    PointedHomotopyGroup (n + k) (MO k N)
      (thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N)) :=
  homotopyGroupClassOfBallSupport (ptCollapseMapAt T hN ε hε0 hεle)
    (thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N)) (ptSupportRadius T)
    (fun _ hy => ptCollapseMapAt_eq_basepoint_outside_ball T hN ε hε0 hεle hy)

/-- Pointed homotopy group class of the canonical Pontryagin–Thom collapse map. -/
def ptHomotopyClass [CompactSpace M] [T2Space M]
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N) :
    PointedHomotopyGroup (n + k) (MO k N)
      (thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N)) :=
  ptHomotopyClassAt T hN T.radius T.radius_pos le_rfl

/-- Independence of tubular radius: shrinking `T.radius` to any `ε ∈ (0, T.radius]` yields the
same element of `PointedHomotopyGroup (n + k) (MO k N)`. -/
theorem ptHomotopyClassAt_eq_ptHomotopyClass [CompactSpace M] [T2Space M]
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (ε : ℝ) (hε0 : 0 < ε) (hεle : ε ≤ T.radius) :
    ptHomotopyClassAt T hN ε hε0 hεle = ptHomotopyClass T hN := by
  let rFun : I → ℝ := fun s => (1 - (s : ℝ)) * ε + (s : ℝ) * T.radius
  have hr_cont : Continuous rFun :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hr_pos : ∀ s : I, 0 < rFun s := fun s => by
    have h1 : 0 ≤ (1 - (s : ℝ)) * ε := mul_nonneg (sub_nonneg.mpr s.2.2) hε0.le
    by_cases hs : (s : ℝ) = 0
    · simp [rFun, hs, hε0]
    · linarith [mul_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs)) T.radius_pos]
  have hr_le : ∀ s : I, rFun s ≤ T.radius := fun s => by dsimp [rFun]; nlinarith [s.2.1, s.2.2]
  exact homotopyGroupClassOfBallSupport_eq_of_homotopy
    (fun _ hy => ptCollapseMapAt_eq_basepoint_outside_ball T hN ε hε0 hεle hy)
    (fun _ hy => ptCollapseMapAt_eq_basepoint_outside_ball T hN T.radius T.radius_pos le_rfl hy)
    ⟨fun p => ptCollapseFunAt T hN (rFun p.1) (hr_pos p.1) p.2,
      continuous_ptCollapseFamily T hN rFun hr_cont hr_pos hr_le⟩
    (fun y => by change ptCollapseFunAt T hN (rFun 0) _ y = ptCollapseFunAt T hN ε hε0 y
                 have h0 : rFun 0 = ε := by simp [rFun]
                 simp_rw [h0])
    (fun y => by change ptCollapseFunAt T hN (rFun 1) _ y = ptCollapseFunAt T hN T.radius T.radius_pos y
                 have h1 : rFun 1 = T.radius := by simp [rFun]
                 simp_rw [h1])
    (fun s y hy => ptCollapseFunAt_of_not_mem T hN (hr_pos s) fun hmem =>
      hy ((Classical.choose_spec (exists_ball_bound_nbhd T)).2 y hmem))

/-- For any empty smooth `n`-manifold `M` embedded into `ℝ^{n+k}` (`1 ≤ n + k`), the collapse map
is constantly `thomBasepoint` and represents `0` in `PointedHomotopyGroup (n + k) (MO k N)`. -/
theorem ptHomotopyClass_of_isEmpty [CompactSpace M] [T2Space M] [IsEmpty M]
    (hpos : 1 ≤ n + k) (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N) :
    letI : Nonempty (Fin (n + k)) := fin_nonempty_of_one_le hpos
    ptHomotopyClass T hN = 0 := by
  have : Nonempty (Fin (n + k)) := fin_nonempty_of_one_le hpos
  have hconst : ptCollapseMapAt T hN T.radius T.radius_pos le_rfl =
      ContinuousMap.const (EuclideanSpace ℝ (Fin (n + k)))
        (thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N)) := by
    ext y; exact ptCollapseFunAt_of_not_mem T hN T.radius_pos fun hy => IsEmpty.false (T.retract ⟨y, hy⟩)
  exact (homotopyGroupClassOfBallSupport_eq_of_homotopy
    (fun _ hy => ptCollapseMapAt_eq_basepoint_outside_ball T hN T.radius T.radius_pos le_rfl hy)
    (fun _ _ => rfl)
    (ContinuousMap.const _ (thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N)))
    (fun y => by rw [hconst]; rfl) (fun _ => rfl) (R := ptSupportRadius T) (fun _ _ _ => rfl)).trans
    (homotopyGroupClassOfBallSupport_const_eq_zero (n + k) _ (ptSupportRadius T))

end CollapseMap

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
