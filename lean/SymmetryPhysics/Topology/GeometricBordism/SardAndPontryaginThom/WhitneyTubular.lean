/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothRealProj
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.TubularNeighborhood

/-!
# Compact Whitney Embedding and Tubular Neighbourhoods

This file connects the tubular neighbourhood theorem (`TubularNeighborhood.lean`) to Mathlib's
Whitney embedding theorem for compact smooth manifolds and instantiates explicit witnesses on real
manifolds:
1. `exists_whitney_embedding_ge`: every compact Hausdorff `C^∞` `n`-manifold embeds smoothly as a
   closed submanifold of `EuclideanSpace ℝ (Fin N)` with `n ≤ N`.
2. `EmbeddedTubularData`, `exists_whitney_tubularNeighborhood`, and
   `singularManifold_tubularNeighborhood`: every compact Hausdorff smooth closed `n`-manifold
   (including any Hausdorff `SingularManifold PUnit ∞ (𝓡 n)`) admits a closed Euclidean embedding
   together with a smooth tubular neighbourhood.
3. Concrete witnesses on real manifolds:
   - Explicit tubular neighbourhood of `SmoothSphere n ⊂ ℝ^{n+1}` for every `ε ∈ (0, 1)`
     (`explicitSphereTubularNeighborhood`), with open annulus `{y | 1 - ε < ‖y‖ < 1 + ε}` and
     radial retraction `y ↦ ‖y‖⁻¹ • y`.
   - Whitney embedding and tubular neighbourhood for `RealProjManifold n` (`ℝℙ^n`), instantiated
     concretely for `smoothRP2` (`ℝℙ²`) and `smoothS2` (`S²`).
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism.Tubular

/-! ### 1. Isometric Euclidean padding and Whitney embedding with `n ≤ N` -/

section WhitneyEmbeddingBridge

/-- Isometric linear embedding `ℝ^K ↪ ℝ^{K + n}` padding by `n` trailing zeros. -/
def padEuclideanCLM (K n : ℕ) :
    EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin (K + n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (WithLp.equiv 2 (Fin (K + n) → ℝ)).symm fun i =>
        if h : i.1 < K then v ⟨i.1, h⟩ else 0
      map_add' := fun u v => by
        ext i; simp only [WithLp.equiv_symm_apply, PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c u => by
        ext i; simp only [WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

lemma padEuclideanCLM_isometry (K n : ℕ) : Isometry (padEuclideanCLM K n) := by
  refine AddMonoidHomClass.isometry_of_norm (padEuclideanCLM K n) fun v => ?_
  have hsq : ‖padEuclideanCLM K n v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    change ∑ i : Fin (K + n), (if h : i.1 < K then v ⟨i.1, h⟩ else 0) ^ 2 = ∑ j : Fin K, (v j) ^ 2
    rw [Fin.sum_univ_add]
    have h1 : (∑ i : Fin K, (if h : (Fin.castAdd n i).1 < K then v ⟨(Fin.castAdd n i).1, h⟩ else 0) ^ 2) =
        ∑ j : Fin K, (v j) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by simp
    have h2 : (∑ i : Fin n, (if h : (Fin.natAdd K i).1 < K then v ⟨(Fin.natAdd K i).1, h⟩ else 0) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [Fin.natAdd]
    rw [h1, h2, add_zero]
  nlinarith [norm_nonneg (padEuclideanCLM K n v), norm_nonneg v]

lemma padEuclideanCLM_isClosedEmbedding (K n : ℕ) :
    Topology.IsClosedEmbedding (padEuclideanCLM K n) :=
  (padEuclideanCLM_isometry K n).isClosedEmbedding

lemma padEuclideanCLM_injective (K n : ℕ) : Injective (padEuclideanCLM K n) :=
  (padEuclideanCLM_isometry K n).injective

/-- Every compact Hausdorff `C^∞` `n`-manifold admits a smooth closed immersion/embedding into
`EuclideanSpace ℝ (Fin N)` with `n ≤ N`. -/
theorem exists_whitney_embedding_ge {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [CompactSpace M] :
    ∃ (N : ℕ) (_ : n ≤ N) (e : M → EuclideanSpace ℝ (Fin N)),
      ContMDiff (𝓡 n) (𝓡 N) ∞ e ∧
      Topology.IsClosedEmbedding e ∧
      ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x) := by
  obtain ⟨K, e₀, he₀_smooth, he₀_emb, he₀_imm⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  let ι := padEuclideanCLM K n
  refine ⟨K + n, Nat.le_add_left n K, ι ∘ e₀, ι.contDiff.contMDiff.comp he₀_smooth,
    (padEuclideanCLM_isClosedEmbedding K n).comp he₀_emb, fun x => ?_⟩
  have hcomp := mfderiv_comp x (((ι.contDiff (n := ∞)).contMDiff (e₀ x)).mdifferentiableAt (by simp))
    ((he₀_smooth x).mdifferentiableAt (by simp))
  rw [hcomp, mfderiv_eq_fderiv, ι.fderiv]
  exact (padEuclideanCLM_injective K n).comp (he₀_imm x)

/-- Packaged Euclidean embedding and smooth tubular neighbourhood for a compact `n`-manifold `M`. -/
structure EmbeddedTubularData (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] where
  ambientDim : ℕ
  dim_le : n ≤ ambientDim
  emb : M → EuclideanSpace ℝ (Fin ambientDim)
  contMDiff_emb : ContMDiff (𝓡 n) (𝓡 ambientDim) ∞ emb
  isClosedEmbedding_emb : Topology.IsClosedEmbedding emb
  immersion_emb : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 ambientDim) emb x)
  tubular : TubularNeighborhood dim_le contMDiff_emb immersion_emb

/-- Every compact Hausdorff `C^∞` `n`-manifold embeds smoothly into some `ℝ^N` (`n ≤ N`) with a
smooth tubular neighbourhood. -/
theorem exists_whitney_tubularNeighborhood {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [CompactSpace M] :
    Nonempty (EmbeddedTubularData n M) := by
  obtain ⟨N, hnN, e, he, he_emb, himm⟩ := exists_whitney_embedding_ge (n := n) (M := M)
  obtain ⟨T⟩ := compactSubmanifold_tubularNeighborhood hnN he himm he_emb.injective
  exact ⟨⟨N, hnN, e, he, he_emb, himm, T⟩⟩

/-- Every Hausdorff closed `C^∞` singular `n`-manifold over a point admits a Whitney embedding
with a smooth tubular neighbourhood. -/
theorem singularManifold_tubularNeighborhood {n : ℕ} (s : SingularManifold PUnit ∞ (𝓡 n))
    [T2Space s.M] : Nonempty (EmbeddedTubularData n s.M) :=
  exists_whitney_tubularNeighborhood

end WhitneyEmbeddingBridge

/-! ### 2. Explicit tubular neighbourhood of the unit sphere `S^n ⊂ ℝ^{n+1}` -/

section ExplicitSphereTubular

/-- Smoothness criterion for a map `f : X → NormalBundle n e` from smoothness of its base and
ambient fiber components. -/
theorem contMDiff_mk_normalBundle {n N : ℕ} (hnN : n ≤ N) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin N)} (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 N) e x))
    {E' H' X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X]
    [IsManifold I' ∞ X]
    {f₁ : X → M} {f₂ : X → EuclideanSpace ℝ (Fin N)}
    (hf₁ : ContMDiff I' (𝓡 n) ∞ f₁) (hf₂ : ContMDiff I' (𝓡 N) ∞ f₂)
    (hf_mem : ∀ x : X, f₂ x ∈ normalSubspace n e (f₁ x)) :
    letI := chartedSpaceNormalBundle hnN he himm
    ContMDiff I' (𝓡 N) ∞ (fun x : X => (⟨(f₁ x, f₂ x), hf_mem x⟩ : NormalBundle n e)) := by
  let _ := chartedSpaceNormalBundle hnN he himm
  have _ := isManifold_normalBundle hnN he himm
  intro x₀
  let D := Classical.choice (exists_normalTrivData hnN he himm (f₁ x₀))
  let c := normalBundleChart he himm D
  have hc_mem : c ∈ atlas (EuclideanSpace ℝ (Fin N)) (NormalBundle n e) := ⟨f₁ x₀, D, rfl⟩
  have hcsymm : ContMDiffOn (𝓡 N) (𝓡 N) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓡 N) (n := ∞) hc_mem)
  have hW_nhds : f₁ ⁻¹' D.W ∈ 𝓝 x₀ := (D.hW_open.preimage hf₁.continuous).mem_nhds D.hx₀W
  have hcM_at : ContMDiffAt I' (𝓡 n) ∞ (D.cM ∘ f₁) x₀ :=
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) D.hcM)).contMDiffAt
      (D.cM.open_source.mem_nhds D.hx₀)).comp x₀ (hf₁ x₀)
  let A : M → (EuclideanSpace ℝ (Fin (N - n)) →L[ℝ] EuclideanSpace ℝ (Fin (N - n))) :=
    fun x => D.σ.comp ((normalProj n e x).comp D.B)
  have hA_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N - n)) →L[ℝ] EuclideanSpace ℝ (Fin (N - n))) ∞ A := by
    let postL := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (N - n)))
      (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin (N - n))) D.σ
    let preL := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (N - n)))
      (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))).flip D.B
    exact (postL.comp preL).contDiff.contMDiff.comp (contMDiff_normalProj he himm)
  have hAinv_at : ContMDiffAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin (N - n)) →L[ℝ] EuclideanSpace ℝ (Fin (N - n)))
      ∞ (fun x => Ring.inverse (A (f₁ x))) x₀ := by
    have hu : (unitOfBijective (A (f₁ x₀)) (D.hA_bij (f₁ x₀) D.hx₀W) : _ →L[ℝ] _) = A (f₁ x₀) := rfl
    have hinv : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (N - n)) →L[ℝ] EuclideanSpace ℝ (Fin (N - n)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (N - n)) →L[ℝ] EuclideanSpace ℝ (Fin (N - n))) ∞
        (Ring.inverse : (_ →L[ℝ] _) → _) (A (f₁ x₀)) := by
      rw [← hu]
      exact (contDiffAt_ringInverse ℝ (n := ∞) (unitOfBijective (A (f₁ x₀)) (D.hA_bij (f₁ x₀) D.hx₀W))).contMDiffAt
    exact hinv.comp x₀ ((hA_smooth (f₁ x₀)).comp x₀ (hf₁ x₀))
  have h2_at : ContMDiffAt I' (𝓡 (N - n)) ∞
      (fun x => Ring.inverse (A (f₁ x)) (D.σ (f₂ x))) x₀ :=
    isBoundedBilinearMap_apply.contDiff.contMDiff.contMDiffAt.comp x₀
      (hAinv_at.prodMk_space (D.σ.contDiff.contMDiff.contMDiffAt.comp x₀ (hf₂ x₀)))
  have hcoord : ContMDiffAt I' (𝓡 N) ∞
      (fun x => splitEquiv n N hnN (D.cM (f₁ x), Ring.inverse (A (f₁ x)) (D.σ (f₂ x)))) x₀ :=
    (splitEquiv n N hnN).contDiff.contMDiff.contMDiffAt.comp x₀ (hcM_at.prodMk_space h2_at)
  have htgt : splitEquiv n N hnN (D.cM (f₁ x₀), Ring.inverse (A (f₁ x₀)) (D.σ (f₂ x₀))) ∈ c.target :=
    c.map_source (show (⟨(f₁ x₀, f₂ x₀), hf_mem x₀⟩ : NormalBundle n e) ∈ c.source from D.hx₀W)
  refine ((hcsymm.contMDiffAt (c.open_target.mem_nhds htgt)).comp x₀ hcoord).congr_of_eventuallyEq ?_
  filter_upwards [hW_nhds] with x hx
  exact (c.left_inv (show (⟨(f₁ x, f₂ x), hf_mem x⟩ : NormalBundle n e) ∈ c.source from hx)).symm

/-- Canonical inclusion `SmoothSphere n ↪ ℝ^{n+1}` is `C^∞` smooth. -/
theorem contMDiff_smoothSphere_val (n : ℕ) :
    ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞
      (Subtype.val : SmoothSphere n → EuclideanSpace ℝ (Fin (n + 1))) :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  contMDiff_coe_sphere

private theorem contDiffAt_norm_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y : E} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (fun z : E => ‖z‖) y := by
  have hinner : ContDiffAt ℝ ∞ (fun z : E => inner ℝ z z) y :=
    ((innerSL ℝ).isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)).contDiffAt
  have hpos : inner ℝ y y ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  have hsqrt : ContDiffAt ℝ ∞ Real.sqrt (inner ℝ y y) := Real.contDiffAt_sqrt hpos
  refine (hsqrt.comp (f := fun z : E => inner ℝ z z) y hinner).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]

/-- Total radial projection `ℝ^{n+1} → S^n` sending `y ≠ 0` to `‖y‖⁻¹ • y` (and `0` to the
basepoint), smooth on `ℝ^{n+1} \ {0}`. -/
def sphereTotalRetract (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) : SmoothSphere n :=
  if hy : y = 0 then smoothSphereBasepoint n
  else ⟨‖y‖⁻¹ • y, by
    simp only [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)⟩

theorem contMDiffAt_sphereTotalRetract (n : ℕ) {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ≠ 0) :
    ContMDiffAt (𝓡 (n + 1)) (𝓡 n) ∞ (sphereTotalRetract n) y := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨{z | z ≠ 0}, isOpen_ne⟩
  have hnorm_smul : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞
      (fun z : U => ‖(z : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ • (z : EuclideanSpace ℝ (Fin (n + 1)))) :=
    fun z => (((contDiffAt_norm_ne_zero z.2).inv (norm_ne_zero_iff.mpr z.2)).smul
      contDiffAt_id).contMDiffAt.comp z (contMDiff_subtype_val z)
  have hmem : ∀ z : U,
      ‖(z : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ • (z : EuclideanSpace ℝ (Fin (n + 1))) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun z => by
    simp only [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.2)
  have hcod : ContMDiff (𝓡 (n + 1)) (𝓡 n) ∞
      (Set.codRestrict (fun z : U =>
        ‖(z : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ • (z : EuclideanSpace ℝ (Fin (n + 1))))
        (Metric.sphere 0 1) hmem) :=
    hnorm_smul.codRestrict_sphere (n := n) hmem
  exact (contMDiffAt_subtype_iff (U := U) (f := sphereTotalRetract n) (x := ⟨y, hy⟩)).mp
    ((hcod ⟨y, hy⟩).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
      have hz : (z : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := z.2
      apply Subtype.ext; simp [sphereTotalRetract, hz]))

/-- The canonical inclusion `SmoothSphere n ↪ ℝ^{n+1}` is an immersion at every point. -/
theorem smoothSphere_val_immersion (n : ℕ) (x : SmoothSphere n) :
    Injective (mfderiv (𝓡 n) (𝓡 (n + 1))
      (Subtype.val : SmoothSphere n → EuclideanSpace ℝ (Fin (n + 1))) x) := by
  have hleft : sphereTotalRetract n ∘ (Subtype.val : SmoothSphere n → EuclideanSpace ℝ (Fin (n + 1))) = id := by
    ext z i
    have hne : (z : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := ne_zero_of_mem_unit_sphere z
    have hnorm : ‖(z : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    simp [sphereTotalRetract, hne, hnorm]
  have hcomp := mfderiv_comp x
    ((contMDiffAt_sphereTotalRetract n (ne_zero_of_mem_unit_sphere x)).mdifferentiableAt (by simp))
    ((contMDiff_smoothSphere_val n x).mdifferentiableAt (by simp))
  rw [hleft, mfderiv_id] at hcomp
  intro v₁ v₂ hv
  have h1 := DFunLike.congr_fun hcomp v₁
  have h2 := DFunLike.congr_fun hcomp v₂
  simp only [ContinuousLinearMap.id_apply] at h1 h2
  rw [h1, h2]
  change (mfderiv (𝓡 (n + 1)) (𝓡 n) (sphereTotalRetract n) x.1)
    ((mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val x) v₁) =
    (mfderiv (𝓡 (n + 1)) (𝓡 n) (sphereTotalRetract n) x.1)
    ((mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val x) v₂)
  rw [hv]

/-- The radial vector `x` lies in the normal space `(T_x S^n)ᗮ` at every `x ∈ S^n`. -/
theorem mem_normalSubspace_smoothSphere (n : ℕ) (x : SmoothSphere n) :
    (x : EuclideanSpace ℝ (Fin (n + 1))) ∈
      normalSubspace n (Subtype.val : SmoothSphere n → EuclideanSpace ℝ (Fin (n + 1))) x := by
  rw [normalSubspace, Submodule.mem_orthogonal]
  rintro _ ⟨v, rfl⟩
  let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z => inner ℝ z z
  have hg : HasFDerivAt g ((2 : ℝ) • innerSL ℝ (x : EuclideanSpace ℝ (Fin (n + 1)))) x.1 := by
    have h1 := (innerSL ℝ).isBoundedBilinearMap.hasFDerivAt (x.1, x.1)
    have h2 := h1.comp (f := fun z : EuclideanSpace ℝ (Fin (n + 1)) => (z, z)) x.1
      ((hasFDerivAt_id x.1).prodMk (hasFDerivAt_id x.1))
    have hEq : ((innerSL ℝ).isBoundedBilinearMap.deriv (x.1, x.1)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))))) =
        (2 : ℝ) • innerSL ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) := by
      refine ContinuousLinearMap.ext fun w => ?_
      change inner ℝ x.1 w + inner ℝ w x.1 = (2 : ℝ) * inner ℝ x.1 w
      rw [real_inner_comm w x.1, two_mul]
    rwa [hEq] at h2
  have hconst : g ∘ (Subtype.val : SmoothSphere n → EuclideanSpace ℝ (Fin (n + 1))) = fun _ => (1 : ℝ) := by
    funext z
    simp [g, mem_sphere_zero_iff_norm.mp z.2]
  have hcomp := mfderiv_comp x
    (hg.differentiableAt.mdifferentiableAt)
    ((contMDiff_smoothSphere_val n x).mdifferentiableAt (by simp))
  rw [hconst, mfderiv_const, mfderiv_eq_fderiv, hg.fderiv] at hcomp
  have h0 : (0 : ℝ) = (2 : ℝ) * inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1)))
      ((mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val x) v) := DFunLike.congr_fun hcomp v
  have : inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1)))
      ((mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val x) v) = 0 := by linarith
  rwa [real_inner_comm]

/-- Every normal vector to `S^n` at `x` is a scalar multiple `t • x`. -/
theorem mem_normalSubspace_smoothSphere_iff (n : ℕ) (x : SmoothSphere n)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    v ∈ normalSubspace n (Subtype.val : SmoothSphere n → EuclideanSpace ℝ (Fin (n + 1))) x ↔
      ∃ t : ℝ, v = t • (x : EuclideanSpace ℝ (Fin (n + 1))) := by
  constructor
  · intro hv
    have hle : Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin (n + 1)))} ≤
        normalSubspace n (Subtype.val : SmoothSphere n → EuclideanSpace ℝ (Fin (n + 1))) x :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_normalSubspace_smoothSphere n x))
    have hdim1 : Module.finrank ℝ (Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin (n + 1)))}) = 1 :=
      finrank_span_singleton (ne_zero_of_mem_unit_sphere x)
    have hdim2 : Module.finrank ℝ
        (normalSubspace n (Subtype.val : SmoothSphere n → EuclideanSpace ℝ (Fin (n + 1))) x) = 1 := by
      rw [finrank_normalSubspace (smoothSphere_val_immersion n x)]; omega
    have heq := Submodule.eq_of_le_of_finrank_eq hle (hdim1.trans hdim2.symm)
    rw [← heq, Submodule.mem_span_singleton] at hv
    obtain ⟨t, rfl⟩ := hv
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact Submodule.smul_mem _ t (mem_normalSubspace_smoothSphere n x)

/-- Open radial annulus `{y ∈ ℝ^{n+1} | 1 - ε < ‖y‖ < 1 + ε}` around `S^n`. -/
def sphereAnnulus (n : ℕ) (ε : ℝ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨{y | 1 - ε < ‖y‖ ∧ ‖y‖ < 1 + ε},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩

/-- Explicit smooth tubular neighbourhood of `SmoothSphere n ⊂ ℝ^{n+1}` for every `0 < ε < 1`,
whose open neighbourhood is the radial annulus `{y | 1 - ε < ‖y‖ < 1 + ε}` and whose smooth
retraction is radial normalization `y ↦ ‖y‖⁻¹ • y`. -/
def explicitSphereTubularNeighborhood (n : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    TubularNeighborhood (Nat.le_succ n) (contMDiff_smoothSphere_val n)
      (smoothSphere_val_immersion n) :=
  letI := chartedSpaceNormalBundle (Nat.le_succ n) (contMDiff_smoothSphere_val n)
    (smoothSphere_val_immersion n)
  let hto_mem : ∀ p : NormalOpenDiskBundle n (Subtype.val : SmoothSphere n → _) ε,
      normalExp n Subtype.val p.1 ∈ sphereAnnulus n ε := fun p => by
    obtain ⟨t, ht⟩ := (mem_normalSubspace_smoothSphere_iff n p.1.1.1 p.1.1.2).mp p.1.2
    have hx1 : ‖(p.1.1.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp p.1.1.1.2
    have htabs : |t| < ε := by
      have hp2 : ‖p.1.1.2‖ < ε := p.2
      rw [ht, norm_smul, Real.norm_eq_abs, hx1, mul_one] at hp2; exact hp2
    have hpos : 0 < 1 + t := by linarith [(abs_lt.mp htabs).1]
    have hnorm : ‖normalExp n Subtype.val p.1‖ = 1 + t := by
      change ‖(p.1.1.1 : EuclideanSpace ℝ (Fin (n + 1))) + p.1.1.2‖ = 1 + t
      rw [ht, show (p.1.1.1 : EuclideanSpace ℝ (Fin (n + 1))) + t • p.1.1.1.1 = (1 + t) • p.1.1.1.1 by
        rw [add_smul, one_smul], norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hx1, mul_one]
    exact ⟨by rw [hnorm]; linarith [(abs_lt.mp htabs).1], by rw [hnorm]; linarith [(abs_lt.mp htabs).2]⟩
  let hinv_base : sphereAnnulus n ε → SmoothSphere n := fun y =>
    sphereTotalRetract n y.1
  let hinv_vec : sphereAnnulus n ε → EuclideanSpace ℝ (Fin (n + 1)) := fun y =>
    (‖y.1‖ - 1) • (sphereTotalRetract n y.1 : EuclideanSpace ℝ (Fin (n + 1)))
  let hinv_norm : ∀ y : sphereAnnulus n ε,
      hinv_vec y ∈ normalSubspace n Subtype.val (hinv_base y) := fun y =>
    Submodule.smul_mem _ _ (mem_normalSubspace_smoothSphere n (hinv_base y))
  let hinv_disk : ∀ y : sphereAnnulus n ε,
      (⟨(hinv_base y, hinv_vec y), hinv_norm y⟩ : NormalBundle n Subtype.val) ∈
        normalOpenDiskSet n Subtype.val ε := fun y => by
    change ‖(‖y.1‖ - 1) • (sphereTotalRetract n y.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ < ε
    rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp (sphereTotalRetract n y.1).2, mul_one]
    exact abs_lt.mpr ⟨by linarith [y.2.1], by linarith [y.2.2]⟩
  let eEquiv : NormalOpenDiskBundle n Subtype.val ε ≃ sphereAnnulus n ε :=
    { toFun := fun p => ⟨normalExp n Subtype.val p.1, hto_mem p⟩
      invFun := fun y => ⟨⟨(hinv_base y, hinv_vec y), hinv_norm y⟩, hinv_disk y⟩
      left_inv := fun p => by
        obtain ⟨t, ht⟩ := (mem_normalSubspace_smoothSphere_iff n p.1.1.1 p.1.1.2).mp p.1.2
        have hx1 : ‖(p.1.1.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
          mem_sphere_zero_iff_norm.mp p.1.1.1.2
        have htabs : |t| < ε := by
          have hp2 : ‖p.1.1.2‖ < ε := p.2
          rw [ht, norm_smul, Real.norm_eq_abs, hx1, mul_one] at hp2; exact hp2
        have hpos : 0 < 1 + t := by linarith [(abs_lt.mp htabs).1]
        have hsum : normalExp n Subtype.val p.1 = (1 + t) • (p.1.1.1 : EuclideanSpace ℝ (Fin (n + 1))) := by
          change (p.1.1.1 : EuclideanSpace ℝ (Fin (n + 1))) + p.1.1.2 = _
          rw [ht, add_smul, one_smul]
        have hnorm : ‖normalExp n Subtype.val p.1‖ = 1 + t := by
          rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hx1, mul_one]
        have hne : normalExp n Subtype.val p.1 ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hnorm; linarith
        have hret : sphereTotalRetract n (normalExp n Subtype.val p.1) = p.1.1.1 := by
          apply Subtype.ext
          rw [sphereTotalRetract, dif_neg hne]
          change ‖normalExp n Subtype.val p.1‖⁻¹ • normalExp n Subtype.val p.1 = p.1.1.1.1
          rw [hnorm, hsum, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · exact hret
        · simp [hinv_vec, hret, hnorm, ht]
      right_inv := fun y => by
        have hy_pos : 0 < ‖y.1‖ := by linarith [y.2.1]
        have hne : y.1 ≠ 0 := norm_ne_zero_iff.mp hy_pos.ne'
        apply Subtype.ext
        change (sphereTotalRetract n y.1 : EuclideanSpace ℝ (Fin (n + 1))) +
          (‖y.1‖ - 1) • (sphereTotalRetract n y.1 : EuclideanSpace ℝ (Fin (n + 1))) = y.1
        rw [show (sphereTotalRetract n y.1 : EuclideanSpace ℝ (Fin (n + 1))) +
            (‖y.1‖ - 1) • (sphereTotalRetract n y.1 : EuclideanSpace ℝ (Fin (n + 1))) =
            ‖y.1‖ • (sphereTotalRetract n y.1 : EuclideanSpace ℝ (Fin (n + 1))) by
          rw [sub_smul, one_smul]; abel]
        simp [sphereTotalRetract, hne, smul_smul] }
  have h_to : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ eEquiv :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp
      ((contMDiff_normalExp (Nat.le_succ n) (contMDiff_smoothSphere_val n)
        (smoothSphere_val_immersion n)).comp contMDiff_subtype_val)
  have h_inv_base : ContMDiff (𝓡 (n + 1)) (𝓡 n) ∞ hinv_base := fun y =>
    (contMDiffAt_sphereTotalRetract n (norm_ne_zero_iff.mp (by linarith [y.2.1]))).comp y
      (contMDiff_subtype_val y)
  have h_inv_vec : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ hinv_vec := fun y => by
    have hy_ne : y.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [y.2.1])
    have hscal : ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun z : sphereAnnulus n ε => ‖z.1‖ - 1) y :=
      ((contDiffAt_norm_ne_zero hy_ne).sub contDiffAt_const).contMDiffAt.comp y
        (contMDiff_subtype_val y)
    have hdir : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞
        (fun z : sphereAnnulus n ε => (hinv_base z : EuclideanSpace ℝ (Fin (n + 1)))) y :=
      (contMDiff_smoothSphere_val n _).comp y (h_inv_base y)
    exact (contDiff_fst.smul contDiff_snd).contMDiff.contMDiffAt.comp y (hscal.prodMk_space hdir)
  have h_inv : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ eEquiv.symm :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp
      (contMDiff_mk_normalBundle (Nat.le_succ n) (contMDiff_smoothSphere_val n)
        (smoothSphere_val_immersion n) h_inv_base h_inv_vec hinv_norm)
  ⟨ε, hε0, sphereAnnulus n ε, ⟨eEquiv, h_to, h_inv⟩, fun _ => rfl⟩

/-- Concrete radius-`1/2` tubular neighbourhood of `S^n ⊂ ℝ^{n+1}` (`1/2 < ‖y‖ < 3/2`). -/
def sphereHalfTubularNeighborhood (n : ℕ) :=
  explicitSphereTubularNeighborhood n (1 / 2) (by norm_num) (by norm_num)

theorem sphereHalfTubularNeighborhood_retract (n : ℕ)
    (y : (sphereHalfTubularNeighborhood n).nbhd) :
    (sphereHalfTubularNeighborhood n).retract y = sphereTotalRetract n y.1 := rfl

end ExplicitSphereTubular

/-! ### 3. Concrete Whitney tubular-neighbourhood witnesses on `S^n` and `ℝℙ^n` -/

section ConcreteManifoldWitnesses

/-- Direct application of `compactSubmanifold_tubularNeighborhood` to `SmoothSphere n ⊂ ℝ^{n+1}`. -/
theorem smoothSphere_tubularNeighborhood (n : ℕ) :
    Nonempty (TubularNeighborhood (Nat.le_succ n) (contMDiff_smoothSphere_val n)
      (smoothSphere_val_immersion n)) :=
  compactSubmanifold_tubularNeighborhood (Nat.le_succ n) (contMDiff_smoothSphere_val n)
    (smoothSphere_val_immersion n) Subtype.val_injective

/-- Every real projective space `ℝℙ^n` admits a Whitney embedding into Euclidean space with a
smooth tubular neighbourhood. -/
theorem rpManifold_whitney_tubularNeighborhood (n : ℕ) :
    Nonempty (EmbeddedTubularData n (RealProjManifold n)) :=
  exists_whitney_tubularNeighborhood

/-- The real projective plane `ℝℙ²` (`smoothRP2`) admits a Whitney embedding with a smooth
tubular neighbourhood. -/
theorem smoothRP2_whitney_tubularNeighborhood :
    Nonempty (EmbeddedTubularData 2 (smoothRP2.M)) :=
  @singularManifold_tubularNeighborhood 2 smoothRP2 (inferInstanceAs (T2Space (RealProjManifold 2)))

/-- The `2`-sphere `S²` (`smoothS2`) admits a Whitney embedding with a smooth tubular
neighbourhood. -/
theorem smoothS2_whitney_tubularNeighborhood :
    Nonempty (EmbeddedTubularData 2 (smoothS2.M)) :=
  @singularManifold_tubularNeighborhood 2 smoothS2 (inferInstanceAs (T2Space (SmoothSphere 2)))

end ConcreteManifoldWitnesses

end SymmetryPhysics.Topology.GeometricBordism.Tubular
