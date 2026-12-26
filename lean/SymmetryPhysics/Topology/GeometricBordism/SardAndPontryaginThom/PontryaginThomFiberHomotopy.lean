/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomTubeScale

/-!
# Grassmannian Projection and Normal-Family Homotopy in `MO(k, N)`

Given an embedded compact smooth `n`-manifold `e : M ↪ ℝ^{n+k}` (`n + k ≤ N`) with tubular
neighbourhood `T_M`:

1. **Grassmannian projection (`grassmannianOfSubmodule`, `continuous_grassmannianOfNormalFamily`):**
   maps a `k`-dimensional subspace `K ⊆ ℝ^N` to its orthogonal projection in `Grassmannian k N`,
   and proves continuity of `(s, x) ↦ P_{L(s, x)(N_x M)}` for any continuous family
   `L : X × M → (ℝ^{n+k} →L[ℝ] ℝ^N)` injective on `normalSubspace n e x` via
   `starProjection_range_eq_gram`.
2. **Normal-family homotopy (`homotopyClass_eq_ptHomotopyClass_of_normal_homotopy`):**
   converts any continuous fiberwise-injective family `L : I × M → (ℝ^{n+k} →L[ℝ] ℝ^N)` from `A`
   to `padVec hN0` into a ball-supported homotopy from `linearTubeFun T_M ε P₀ A` to
   `ptHomotopyClass T_M hN0`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Orthogonal Projection into `Grassmannian k N` for Fiberwise-Injective Families -/

section GrassmannianProjection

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

/-- Matrix of the orthogonal projection onto a submodule `K ⊆ ℝ^N` in the standard basis. -/
def submoduleProjMatrix {N : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => (K.starProjection (EuclideanSpace.single j (1 : ℝ))) i

lemma submoduleProjMatrix_mulVec {N : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (w : EuclideanSpace ℝ (Fin N)) :
    submoduleProjMatrix K *ᵥ w = (K.starProjection w : Fin N → ℝ) := by
  have hw : w = ∑ j : Fin N, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  funext i; conv_rhs => rw [hw]
  rw [map_sum]
  change ∑ j : Fin N, (K.starProjection (EuclideanSpace.single j (1 : ℝ))) i * w j =
    (∑ j : Fin N, K.starProjection (w j • EuclideanSpace.single j (1 : ℝ))) i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- Point in `Grassmannian k N` corresponding to a `k`-dimensional subspace `K ⊆ ℝ^N`. -/
def grassmannianOfSubmodule {k N : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hdim : Module.finrank ℝ K = k) : Grassmannian k N :=
  ⟨submoduleProjMatrix K,
    ⟨by
      ext i j
      have h1 : ∀ a b : Fin N, submoduleProjMatrix K a b =
          ⟪EuclideanSpace.single a (1 : ℝ), K.starProjection (EuclideanSpace.single b (1 : ℝ))⟫ :=
        fun a b => by rw [EuclideanSpace.inner_single_left]; simp [submoduleProjMatrix]
      change submoduleProjMatrix K j i = submoduleProjMatrix K i j
      rw [h1 j i, h1 i j, ← K.inner_starProjection_left_eq_right, real_inner_comm],
    by
      ext i j
      have hmul : ((submoduleProjMatrix K * submoduleProjMatrix K) *ᵥ
          (EuclideanSpace.single j (1 : ℝ))) i =
          (submoduleProjMatrix K * submoduleProjMatrix K) i j := by
        simp [Matrix.mulVec, dotProduct]
      rw [← hmul, ← Matrix.mulVec_mulVec, submoduleProjMatrix_mulVec, submoduleProjMatrix_mulVec,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K _)]; rfl,
    by
      let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
      have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) K.starProjection.toLinearMap =
          (submoduleProjMatrix K).trace := by
        rw [LinearMap.trace_eq_matrix_trace ℝ b K.starProjection.toLinearMap, Matrix.trace]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, b]
        have hbj : (EuclideanSpace.basisFun (Fin N) ℝ).toBasis j = EuclideanSpace.single j (1 : ℝ) := by
          ext i; simp [EuclideanSpace.basisFun_apply]
        rw [hbj]; rfl
      rw [← htr, trace_starProjection_eq_finrank, hdim]⟩⟩

lemma grassmannianOfSubmodule_mulVec_of_mem {k N : ℕ} {K : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (hdim : Module.finrank ℝ K = k) {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ K) :
    (grassmannianOfSubmodule K hdim).1 *ᵥ w = (w : Fin N → ℝ) := by
  change submoduleProjMatrix K *ᵥ w = (w : Fin N → ℝ)
  rw [submoduleProjMatrix_mulVec, Submodule.starProjection_eq_self_iff.mpr hw]

/-- Two orthogonal projections in `Grassmannian k N` with the same fixed-point subspace are equal. -/
lemma grassmannianOfSubmodule_eq_of_mem_iff {k N : ℕ} {K : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (hdim : Module.finrank ℝ K = k) (P : Grassmannian k N)
    (hiff : ∀ w : EuclideanSpace ℝ (Fin N), w ∈ K ↔ P.1 *ᵥ w = (w : Fin N → ℝ)) :
    grassmannianOfSubmodule K hdim = P := by
  apply Subtype.ext; ext i j
  have hvec : ∀ u : EuclideanSpace ℝ (Fin N), submoduleProjMatrix K *ᵥ u = P.1 *ᵥ u := fun u => by
    rw [submoduleProjMatrix_mulVec]
    have hsplit := K.starProjection_add_starProjection_orthogonal u
    have hK : P.1 *ᵥ (K.starProjection u) = (K.starProjection u : Fin N → ℝ) :=
      (hiff _).mp (Submodule.starProjection_apply_mem K u)
    have hO : P.1 *ᵥ (Kᗮ.starProjection u) = 0 := by
      let z : EuclideanSpace ℝ (Fin N) := grProjVec P (Kᗮ.starProjection u)
      have hzP : P.1 *ᵥ z = (z : Fin N → ℝ) := (grProjFiber P (Kᗮ.starProjection u)).2
      have hzK : z ∈ K := (hiff z).mpr hzP
      have h0 : ⟪z, z⟫ = 0 := by
        have hdot : ⟪z, z⟫ = dotProduct (P.1 *ᵥ (Kᗮ.starProjection u)) (P.1 *ᵥ (Kᗮ.starProjection u)) := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, z, grProjVec]
          exact Finset.sum_congr rfl fun a _ => rfl
        rw [hdot, dotProduct_mulVec_left, P.2.1, Matrix.mulVec_mulVec, P.2.2.1]
        have hinner : dotProduct ((Kᗮ.starProjection u : EuclideanSpace ℝ (Fin N)) : Fin N → ℝ)
            (P.1 *ᵥ (Kᗮ.starProjection u)) = ⟪Kᗮ.starProjection u, z⟫ := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, z, grProjVec]
          exact Finset.sum_congr rfl fun a _ => mul_comm _ _
        rw [hinner]
        exact Submodule.inner_left_of_mem_orthogonal hzK (Submodule.starProjection_apply_mem Kᗮ u)
      have hz0 : z = 0 := inner_self_eq_zero.mp h0
      funext a; exact congrArg (fun v : EuclideanSpace ℝ (Fin N) => v a) hz0
    conv_rhs => rw [← hsplit]
    change (K.starProjection u : Fin N → ℝ) =
      P.1 *ᵥ ((K.starProjection u : Fin N → ℝ) + (Kᗮ.starProjection u : Fin N → ℝ))
    rw [Matrix.mulVec_add, hK, hO, add_zero]
  change submoduleProjMatrix K i j = P.1 i j
  have h1 := congrFun (hvec (EuclideanSpace.single j (1 : ℝ))) i
  simpa [Matrix.mulVec, dotProduct] using h1

/-- Finrank of `L(normalSubspace n e x)` is `k` whenever `L` is injective on `normalSubspace n e x`. -/
lemma finrank_map_normalSubspace {n k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))}
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    {x : M} (L : EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hinj : ∀ v ∈ normalSubspace n e x, L v = 0 → v = 0) :
    Module.finrank ℝ (Submodule.map L.toLinearMap (normalSubspace n e x)) = k := by
  let f : normalSubspace n e x →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    L.toLinearMap.comp (normalSubspace n e x).subtype
  have hfinj : Injective f := fun ⟨u, hu⟩ ⟨v, hv⟩ huv => Subtype.ext (sub_eq_zero.mp
    (hinj (u - v) (Submodule.sub_mem _ hu hv) (by rw [map_sub]; exact sub_eq_zero.mpr huv)))
  have hrange : LinearMap.range f = Submodule.map L.toLinearMap (normalSubspace n e x) := by
    ext w; simp [f]
  rw [← hrange, LinearMap.finrank_range_of_inj hfinj, finrank_normalSubspace (himm x),
    Nat.add_sub_cancel_left]

/-- Continuity of the Grassmannian projection `(s, x) ↦ P_{L(s, x)(N_x M)}` for a continuous
family `L : X × M → (ℝ^{n+k} →L[ℝ] ℝ^N)` injective on `normalSubspace n e x`. -/
theorem continuous_grassmannianOfNormalFamily {n k N : ℕ} {X M : Type*}
    [TopologicalSpace X] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    {L : X × M → (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N))}
    (hL_cont : Continuous L)
    (hL_inj : ∀ (p : X × M), ∀ v ∈ normalSubspace n e p.2, L p v = 0 → v = 0) :
    Continuous (fun p : X × M =>
      grassmannianOfSubmodule (Submodule.map (L p).toLinearMap (normalSubspace n e p.2))
        (finrank_map_normalSubspace himm (L p) (hL_inj p))) := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  rw [continuous_iff_continuousAt]; rintro ⟨s₀, x₀⟩
  let D := Classical.choice (exists_normalTrivData (Nat.le_add_right n k) he himm x₀)
  let J : X × M → (EuclideanSpace ℝ (Fin ((n + k) - n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    fun p => (L p).comp ((normalProj n e p.2).comp D.B)
  have hJ_cont : Continuous J :=
    hL_cont.clm_comp (((contMDiff_normalProj he himm).continuous.comp continuous_snd).clm_comp continuous_const)
  have hJ_inj : ∀ p : X × M, p.2 ∈ D.W → Injective (J p) := fun p hp w₁ w₂ hw => by
    have h0 : J p (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
    have hnorm0 : normalProj n e p.2 (D.B (w₁ - w₂)) = 0 :=
      hL_inj p _ (normalProj_mem e p.2 _) h0
    exact sub_eq_zero.mp ((D.hA_bij p.2 hp).1 (by
      change D.σ (normalProj n e p.2 (D.B (w₁ - w₂))) = D.σ (normalProj n e p.2 (D.B 0))
      rw [hnorm0]; simp))
  have hJ_range : ∀ p : X × M, p.2 ∈ D.W →
      LinearMap.range (J p).toLinearMap = Submodule.map (L p).toLinearMap (normalSubspace n e p.2) :=
    fun p hp => by
      have hF_range : LinearMap.range ((normalProj n e p.2).comp D.B).toLinearMap =
          normalSubspace n e p.2 := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rintro _ ⟨w, rfl⟩; exact normalProj_mem e p.2 _
        · have hF_inj : Injective ((normalProj n e p.2).comp D.B) := fun w₁ w₂ hw =>
            (D.hA_bij p.2 hp).1 (congrArg D.σ hw)
          rw [LinearMap.finrank_range_of_inj hF_inj, finrank_normalSubspace (himm p.2),
            finrank_euclideanSpace_fin]
      ext y; constructor
      · rintro ⟨w, rfl⟩; exact ⟨normalProj n e p.2 (D.B w), normalProj_mem e p.2 _, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        rw [← hF_range] at hv; rcases hv with ⟨w, rfl⟩; exact ⟨w, rfl⟩
  let adjCLM : (EuclideanSpace ℝ (Fin ((n + k) - n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ]
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin ((n + k) - n))) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hG_cont : Continuous (fun p : X × M => (J p).adjoint.comp (J p)) :=
    (adjCLM.continuous.comp hJ_cont).clm_comp hJ_cont
  have hGinv_at : ContinuousAt (fun p : X × M => Ring.inverse ((J p).adjoint.comp (J p))) (s₀, x₀) := by
    have hu : (unitOfBijective ((J (s₀, x₀)).adjoint.comp (J (s₀, x₀)))
        (gram_bijective (J (s₀, x₀)) (hJ_inj (s₀, x₀) D.hx₀W)) :
        EuclideanSpace ℝ (Fin ((n + k) - n)) →L[ℝ] EuclideanSpace ℝ (Fin ((n + k) - n))) =
        (J (s₀, x₀)).adjoint.comp (J (s₀, x₀)) := rfl
    have hinv_at : ContinuousAt (Ring.inverse : _ → _) ((J (s₀, x₀)).adjoint.comp (J (s₀, x₀))) :=
      hu ▸ (contDiffAt_ringInverse ℝ (n := (0 : WithTop ℕ∞)) (unitOfBijective _
        (gram_bijective (J (s₀, x₀)) (hJ_inj (s₀, x₀) D.hx₀W)))).continuousAt
    exact hinv_at.comp (f := fun p : X × M => (J p).adjoint.comp (J p)) hG_cont.continuousAt
  let P_loc : X × M → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    fun p => (J p).comp ((Ring.inverse ((J p).adjoint.comp (J p))).comp (J p).adjoint)
  have hPloc_at : ContinuousAt (fun p : X × M => (P_loc p (EuclideanSpace.single j (1 : ℝ))) i) (s₀, x₀) :=
    ((EuclideanSpace.proj i).continuous.continuousAt.comp
      ((hJ_cont.continuousAt.clm_comp (hGinv_at.clm_comp (adjCLM.continuous.comp hJ_cont).continuousAt)).clm_apply
        continuousAt_const))
  refine hPloc_at.congr ?_
  filter_upwards [(isOpen_univ.prod D.hW_open).mem_nhds ⟨mem_univ _, D.hx₀W⟩] with p hp
  have hproj := starProjection_range_eq_gram (J p) (hJ_inj p hp.2)
  have hsub_eq : (LinearMap.range (J p).toLinearMap).starProjection =
      (Submodule.map (L p).toLinearMap (normalSubspace n e p.2)).starProjection := by
    congr 1; exact hJ_range p hp.2
  change (P_loc p (EuclideanSpace.single j (1 : ℝ))) i =
    ((Submodule.map (L p).toLinearMap (normalSubspace n e p.2)).starProjection
      (EuclideanSpace.single j (1 : ℝ))) i
  rw [← hsub_eq, hproj]

end GrassmannianProjection

/-! ### 2. Ball-Supported Homotopy from a Fiberwise-Injective Normal Family -/

section NormalFamilyHomotopy

/-- Given a continuous fiberwise-injective family `L : I × M → (ℝ^{n+k} →L[ℝ] ℝ^N)` joining `A` to
`padVec hN0`, the linear tube map for `(P₀, A)` represents `ptHomotopyClass T_M hN0`. -/
theorem homotopyClass_eq_ptHomotopyClass_of_normal_homotopy {n k N : ℕ} (hN0 : n + k ≤ N)
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
    {himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}
    (T_M : TubularNeighborhood (Nat.le_add_right n k) he himm)
    {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < T_M.radius)
    {P₀ : M → Grassmannian k N}
    {A : M → (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N))}
    {f_lin : C(EuclideanSpace ℝ (Fin (n + k)), MO k N)}
    (hf_supp : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (ptSupportRadius T_M),
      f_lin y = moBase k N)
    (hflin_eq : ∀ y, f_lin y = linearTubeFun T_M ε P₀ A y)
    (hP₀_iff : ∀ (x : M) (w : EuclideanSpace ℝ (Fin N)),
      w ∈ Submodule.map (A x).toLinearMap (normalSubspace n e x) ↔ (P₀ x).1 *ᵥ w = (w : Fin N → ℝ))
    (hA_bdy : ∀ (x : M), ∀ v ∈ normalSubspace n e x, ε / 2 ≤ ‖v‖ → 1 ≤ ‖A x v‖)
    {L : unitInterval × M → (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N))}
    (hL_cont : Continuous L)
    (hL_inj : ∀ p : unitInterval × M, ∀ v ∈ normalSubspace n e p.2, L p v = 0 → v = 0)
    (hL0 : ∀ x : M, L (0, x) = A x)
    (hL1 : ∀ x : M, L (1, x) = padVec hN0) :
    homotopyGroupClassOfBallSupport f_lin (moBase k N) (ptSupportRadius T_M) hf_supp =
      ptHomotopyClass T_M hN0 := by
  let SN : Set ((unitInterval × M) × EuclideanSpace ℝ (Fin (n + k))) :=
    {q | q.2 ∈ normalSubspace n e q.1.2 ∧ ‖q.2‖ = 1}
  have hSN_compact : IsCompact SN := by
    have h1 : IsClosed {q : (unitInterval × M) × EuclideanSpace ℝ (Fin (n + k)) |
        q.2 ∈ normalSubspace n e q.1.2} := by
      simp_rw [(Submodule.starProjection_eq_self_iff (K := normalSubspace n e _)).symm]
      exact isClosed_eq (((contMDiff_normalProj he himm).continuous.comp
        (continuous_snd.comp continuous_fst)).clm_apply continuous_snd) continuous_snd
    exact ((isCompact_univ.prod isCompact_univ).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + k))) 1)).of_isClosed_subset
      (h1.inter (isClosed_eq (continuous_norm.comp continuous_snd) continuous_const))
      fun q hq => ⟨⟨mem_univ _, mem_univ _⟩, by simp [Metric.mem_closedBall, dist_zero_right, hq.2]⟩
  obtain ⟨m₀, hm₀_pos, hm₀⟩ : ∃ m₀ > 0, ∀ (p : unitInterval × M),
      ∀ v ∈ normalSubspace n e p.2, m₀ * ‖v‖ ≤ ‖L p v‖ := by
    rcases SN.eq_empty_or_nonempty with hSN_emp | hSN_ne
    · refine ⟨1, zero_lt_one, fun p v hv => ?_⟩
      by_cases hv0 : v = 0; · simp [hv0]
      · exfalso; have hmem : (p, ‖v‖⁻¹ • v) ∈ SN := ⟨Submodule.smul_mem _ _ hv, by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv0)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]⟩
        exact (hSN_emp ▸ hmem : _ ∈ (∅ : Set _))
    · obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hSN_compact.exists_isMinOn hSN_ne
        (continuous_norm.comp ((hL_cont.comp continuous_fst).clm_apply continuous_snd)).continuousOn
      have hm₀_pos : 0 < ‖L q₀.1 q₀.2‖ := norm_pos_iff.mpr fun h0 => by
        have hq0 := hL_inj q₀.1 q₀.2 hq₀_mem.1 h0
        have : (0 : ℝ) = 1 := by simpa [hq0] using hq₀_mem.2
        norm_num at this
      refine ⟨‖L q₀.1 q₀.2‖, hm₀_pos, fun p v hv => ?_⟩
      by_cases hv0 : v = 0; · simp [hv0]
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have hmin := hq₀_min (show (p, ‖v‖⁻¹ • v) ∈ SN from ⟨Submodule.smul_mem _ _ hv, by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']⟩)
        change ‖L q₀.1 q₀.2‖ ≤ ‖L p (‖v‖⁻¹ • v)‖ at hmin
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv)] at hmin
        have := mul_le_mul_of_nonneg_right hmin hnv.le
        rwa [inv_mul_eq_div, div_mul_cancel₀ _ hnv.ne'] at this
  let R_sc : ℝ := max 1 (max (2 / (m₀ * (ε / 2))) (2 / (ε / 2)))
  have hR1 : 1 ≤ R_sc := le_max_left _ _
  have hRpos : 0 < R_sc := lt_of_lt_of_le zero_lt_one hR1
  have hRm : 1 ≤ R_sc * (m₀ * (ε / 2)) := by
    have hpos : 0 < m₀ * (ε / 2) := by positivity
    have hle : 2 / (m₀ * (ε / 2)) ≤ R_sc := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : (2 / (m₀ * (ε / 2))) * (m₀ * (ε / 2)) = 2 := div_mul_cancel₀ 2 hpos.ne'
    nlinarith
  have hRε : 2 ≤ R_sc * (ε / 2) := by
    have hpos : 0 < ε / 2 := by positivity
    have hle : 2 / (ε / 2) ≤ R_sc := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : (2 / (ε / 2)) * (ε / 2) = 2 := div_mul_cancel₀ 2 hpos.ne'
    nlinarith
  let P_fam : unitInterval × M → Grassmannian k N := fun p =>
    grassmannianOfSubmodule (Submodule.map (L p).toLinearMap (normalSubspace n e p.2))
      (finrank_map_normalSubspace himm (L p) (hL_inj p))
  have hPfam_cont : Continuous P_fam := continuous_grassmannianOfNormalFamily he himm hL_cont hL_inj
  have hP0_eq : ∀ x : M, P_fam (0, x) = P₀ x := fun x => by
    apply grassmannianOfSubmodule_eq_of_mem_iff
    intro w; rw [hL0 x]; exact hP₀_iff x w
  have hP1_eq : ∀ x : M, P_fam (1, x) = normalGaussMap n e himm hN0 x := fun x => by
    apply grassmannianOfSubmodule_eq_of_mem_iff
    intro w; rw [hL1 x]; constructor
    · rintro ⟨v, hv, rfl⟩; exact normalGaussMap_mulVec_padVec himm hN0 hv
    · intro hw
      refine ⟨normalProj n e x (projVec hN0 w), normalProj_mem e x _, ?_⟩
      ext i
      have h1 := congrFun (hw.symm.trans (normalProjMatrix_mulVec n e hN0 x w)) i
      simpa [normalProjOp] using h1.symm
  have hA_cont : Continuous A := (hL_cont.comp ((continuous_const (y := (0 : unitInterval))).prodMk continuous_id)).congr
    fun x => hL0 x
  have hP₀_cont : Continuous P₀ := (hPfam_cont.comp ((continuous_const (y := (0 : unitInterval))).prodMk continuous_id)).congr
    fun x => hP0_eq x
  let A_sc : unitInterval × M → (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    fun p => ((1 : ℝ) + (p.1 : ℝ) * (R_sc - 1)) • A p.2
  have hAsc_cont : Continuous A_sc :=
    (continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
      (hA_cont.comp continuous_snd)
  obtain ⟨H_sc, hHsc_eq⟩ : ∃ H : C(unitInterval × EuclideanSpace ℝ (Fin (n + k)), MO k N),
      ∀ p, H p = linearTubeFun T_M ε P₀ (fun x => A_sc (p.1, x)) p.2 :=
    ⟨⟨_, continuous_linearTubeFamily T_M hε0 hε_lt (hP₀_cont.comp continuous_snd) hAsc_cont
      (fun s x v hv => by
        change (P₀ x).1 *ᵥ (((1 : ℝ) + (s : ℝ) * (R_sc - 1)) • (A x v : Fin N → ℝ)) = _
        rw [Matrix.mulVec_smul, (hP₀_iff x (A x v)).mp ⟨v, hv, rfl⟩]; rfl)
      (fun s x v hv hge => by
        have hfac : 1 ≤ (1 : ℝ) + (s : ℝ) * (R_sc - 1) := by nlinarith [s.2.1, hR1]
        rw [show A_sc (s, x) v = ((1 : ℝ) + (s : ℝ) * (R_sc - 1)) • A x v from rfl,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        have h1 := hA_bdy x v hv hge
        nlinarith [hfac, h1])⟩, fun _ => rfl⟩
  let L_sc : unitInterval × M → (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    fun p => R_sc • L p
  have hLsc_cont : Continuous L_sc := hL_cont.const_smul R_sc
  obtain ⟨H_L, hHL_eq⟩ : ∃ H : C(unitInterval × EuclideanSpace ℝ (Fin (n + k)), MO k N),
      ∀ p, H p = linearTubeFun T_M ε (fun x => P_fam (p.1, x)) (fun x => L_sc (p.1, x)) p.2 :=
    ⟨⟨_, continuous_linearTubeFamily T_M hε0 hε_lt hPfam_cont hLsc_cont
      (fun s x v hv => by
        have hmem : L (s, x) v ∈ Submodule.map (L (s, x)).toLinearMap (normalSubspace n e x) :=
          ⟨v, hv, rfl⟩
        change (P_fam (s, x)).1 *ᵥ (R_sc • (L (s, x) v : Fin N → ℝ)) = _
        rw [Matrix.mulVec_smul, grassmannianOfSubmodule_mulVec_of_mem _ hmem]; rfl)
      (fun s x v hv hge => by
        rw [show L_sc (s, x) v = R_sc • L (s, x) v from rfl, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hRpos.le]
        have h1 : m₀ * (ε / 2) ≤ ‖L (s, x) v‖ :=
          (mul_le_mul_of_nonneg_left hge hm₀_pos.le).trans (hm₀ (s, x) v hv)
        nlinarith)⟩, fun _ => rfl⟩
  obtain ⟨f_mid, hfmid_eq⟩ : ∃ g : C(EuclideanSpace ℝ (Fin (n + k)), MO k N),
      ∀ y, g y = H_sc (1, y) :=
    ⟨⟨fun y => H_sc (1, y), H_sc.continuous.comp (continuous_const.prodMk continuous_id)⟩, fun _ => rfl⟩
  have hfmid_supp : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (ptSupportRadius T_M),
      f_mid y = moBase k N := fun y hy => by
    rw [hfmid_eq, hHsc_eq]; exact linearTubeFun_eq_base_outside_ball T_M ε _ _ hy
  have h_eq1 : homotopyGroupClassOfBallSupport f_lin (moBase k N) (ptSupportRadius T_M) hf_supp =
      homotopyGroupClassOfBallSupport f_mid (moBase k N) (ptSupportRadius T_M) hfmid_supp :=
    homotopyGroupClassOfBallSupport_eq_of_homotopy hf_supp hfmid_supp H_sc
      (fun y => by rw [hHsc_eq, hflin_eq]; simp [A_sc])
      (fun y => (hfmid_eq y).symm)
      (fun s y hy => by rw [hHsc_eq]; exact linearTubeFun_eq_base_outside_ball T_M ε _ _ hy)
  have hε₁_pos : 0 < R_sc⁻¹ := inv_pos.mpr hRpos
  have hε₁_lt_ε : R_sc⁻¹ < ε := by rw [inv_lt_iff_one_lt_mul₀ hRpos]; nlinarith [hRε, hε0]
  have hε₁_le : R_sc⁻¹ ≤ T_M.radius := (hε₁_lt_ε.trans hε_lt).le
  have h_eq2 : homotopyGroupClassOfBallSupport f_mid (moBase k N) (ptSupportRadius T_M) hfmid_supp =
      ptHomotopyClassAt T_M hN0 R_sc⁻¹ hε₁_pos hε₁_le :=
    homotopyGroupClassOfBallSupport_eq_of_homotopy hfmid_supp
      (fun _ hy => ptCollapseMapAt_eq_basepoint_outside_ball T_M hN0 R_sc⁻¹ hε₁_pos hε₁_le hy) H_L
      (fun y => by
        rw [hHL_eq, hfmid_eq, hHsc_eq]; unfold linearTubeFun; split_ifs with hy hlt
        · dsimp only; rw [hP0_eq]; congr 1
          change R_sc • L (0, T_M.retract ⟨y, hy⟩) (T_M.fiberVec ⟨y, hy⟩) =
            ((1 : ℝ) + (1 : ℝ) * (R_sc - 1)) • A (T_M.retract ⟨y, hy⟩) (T_M.fiberVec ⟨y, hy⟩)
          rw [hL0]; congr 1; ring
        · rfl
        · rfl)
      (fun y => by
        rw [hHL_eq]; unfold linearTubeFun
        by_cases hy : y ∈ T_M.nbhd
        · rw [dif_pos hy]
          by_cases hlt_ε : ‖T_M.fiberVec ⟨y, hy⟩‖ < ε
          · rw [if_pos hlt_ε]; dsimp only; rw [hP1_eq]
            have hL1v : L_sc (1, T_M.retract ⟨y, hy⟩) (T_M.fiberVec ⟨y, hy⟩) =
                (R_sc⁻¹)⁻¹ • padVec hN0 (T_M.fiberVec ⟨y, hy⟩) := by
              change R_sc • L (1, T_M.retract ⟨y, hy⟩) (T_M.fiberVec ⟨y, hy⟩) = _
              rw [hL1, inv_inv]
            rw [hL1v]
            by_cases hlt₁ : ‖T_M.fiberVec ⟨y, hy⟩‖ < R_sc⁻¹
            · rw [show ptCollapseMapAt T_M hN0 R_sc⁻¹ hε₁_pos hε₁_le y = _ from
                ptCollapseFunAt_of_mem T_M hN0 hε₁_pos hy hlt₁]
              have hmem_v := normalGaussMap_mulVec_padVec himm hN0 (T_M.fiberVec_mem_normal ⟨y, hy⟩)
              have hgv : grProjVec (normalGaussMap n e himm hN0 (T_M.retract ⟨y, hy⟩))
                  ((R_sc⁻¹)⁻¹ • padVec hN0 (T_M.fiberVec ⟨y, hy⟩)) =
                  (R_sc⁻¹)⁻¹ • padVec hN0 (T_M.fiberVec ⟨y, hy⟩) := by
                rw [grProjVec_smul, grProjVec_eq_self hmem_v]
              have hnorm_le : ‖grProjVec (normalGaussMap n e himm hN0 (T_M.retract ⟨y, hy⟩))
                  ((R_sc⁻¹)⁻¹ • padVec hN0 (T_M.fiberVec ⟨y, hy⟩))‖ ≤ 1 := by
                rw [hgv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε₁_pos), norm_padVec]
                exact le_of_lt ((inv_mul_lt_iff₀ hε₁_pos).mpr (by simpa using hlt₁))
              rw [mkMO_of_norm_le_one hnorm_le]
              congr 1; apply Subtype.ext; dsimp [mkTautDiskPoint]
              exact Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext hgv))
            · rw [show ptCollapseMapAt T_M hN0 R_sc⁻¹ hε₁_pos hε₁_le y = _ from
                ptCollapseFunAt_of_ge T_M hN0 hε₁_pos hy (not_lt.mp hlt₁)]
              apply mkMO_of_one_le_norm
              have hmem_v := normalGaussMap_mulVec_padVec himm hN0 (T_M.fiberVec_mem_normal ⟨y, hy⟩)
              rw [grProjVec_smul, grProjVec_eq_self hmem_v, norm_smul, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hε₁_pos), norm_padVec, inv_inv]
              have hge := not_lt.mp hlt₁
              have h1 := mul_le_mul_of_nonneg_left hge hRpos.le
              rwa [mul_inv_cancel₀ hRpos.ne'] at h1
          · rw [if_neg hlt_ε]
            exact (ptCollapseFunAt_of_ge T_M hN0 hε₁_pos hy (hε₁_lt_ε.le.trans (not_lt.mp hlt_ε))).symm
        · rw [dif_neg hy]; exact (ptCollapseFunAt_of_not_mem T_M hN0 hε₁_pos hy).symm)
      (fun s y hy => by rw [hHL_eq]; exact linearTubeFun_eq_base_outside_ball T_M ε _ _ hy)
  exact h_eq1.trans (h_eq2.trans (ptHomotopyClassAt_eq_ptHomotopyClass T_M hN0 R_sc⁻¹ hε₁_pos hε₁_le))

end NormalFamilyHomotopy

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
