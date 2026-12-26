/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntOrientationHelpers
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.OrientedAtlasNormalSOBridge
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismGroup

/-!
# Integral Orientations from Normal `SO`-Structures

Lifts any smooth immersion `e : M → ℝ^{d+k}` (`d + k ≤ N`) equipped with a normal `SO`-structure
`S : NormalThetaStructure (orientedStructure k N)` to a canonical integral manifold orientation
`normalSOToIntManifoldOrientation hN e he himm S : IntManifoldOrientation d M`:

1. `chartNormalDet`, `chartNormalDet_so_invariant`, `chartNormalDet_ne_zero`,
   `chartNormalDet_chart_change`: frame-determinant sign invariant on `OrientedGrassmannian k N`.
2. `normalSODetSign`, `normalSOToIntManifoldOrientation`,
   `normalSOToIntManifoldOrientation_localGen_eq_chart`: orientation construction and chart formula.
3. `normalSOToIntManifoldOrientation_of_orientedAtlas`: exact round-trip recovery of
   `orientedAtlasToIntManifoldOrientation O` from `orientedAtlasToNormalSO` (`0 < k`).
4. `thetaManifoldIntOrientation`, `thetaManifoldIntOrientation_sum`: canonical integral orientation
   on `SO`-structured `ThetaSingularManifold` and additivity under disjoint sums.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix CategoryTheory Opposite
open scoped Classical ContDiff RealInnerProductSpace BigOperators
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta

namespace SymmetryPhysics.Topology.GeometricBordism

section NormalSOToOrientation

/-- Block-diagonal `(d + k) × (d + k)` matrix from `d × d` and `k × k` blocks. -/
def blockDiagFin {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (d + k)) (Fin (d + k)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

lemma det_blockDiagFin {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin k) (Fin k) ℝ) :
    (blockDiagFin A B).det = A.det * B.det := by
  rw [blockDiagFin, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

lemma frameMatrix_mul_blockDiagFin {d k : ℕ}
    (T : Fin d → EuclideanSpace ℝ (Fin (d + k))) (N : Fin k → EuclideanSpace ℝ (Fin (d + k)))
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin k) (Fin k) ℝ) :
    frameMatrix T N * blockDiagFin A B =
      frameMatrix (fun i => ∑ l : Fin d, A l i • T l) (fun j => ∑ m : Fin k, B m j • N m) := by
  ext r c; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective c
  rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [blockDiagFin, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases s with
  | inl i =>
    simp only [frameMatrix, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.addCases_left,
      Fin.addCases_right, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  | inr j =>
    simp only [frameMatrix, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.addCases_left,
      Fin.addCases_right, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _

/-- Determinant of the `(d + k) × (d + k)` matrix formed by the chart tangent frame of `e` in `c`
and the projected normal Stiefel frame `F`. -/
def chartNormalDet {d k N : ℕ} (hN : d + k ≤ N) {M : Type} [TopologicalSpace M]
    (e : M → EuclideanSpace ℝ (Fin (d + k)))
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) (x : M) (F : Stiefel k N) : ℝ :=
  (frameMatrix (chartTangentFrame e c x) (fun a => projVec hN (stiefelCol F a))).det

lemma chartNormalDet_so_invariant {d k N : ℕ} (hN : d + k ≤ N) {M : Type} [TopologicalSpace M]
    (e : M → EuclideanSpace ℝ (Fin (d + k)))
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) (x : M) {F₁ F₂ : Stiefel k N}
    (hEq : (Quotient.mk _ F₁ : OrientedGrassmannian k N) = Quotient.mk _ F₂) :
    chartNormalDet hN e c x F₁ = chartNormalDet hN e c x F₂ := by
  rcases Quotient.exact hEq with ⟨A, hA⟩
  have hmat : F₂.1 * A.1ᵀ = F₁.1 := congrArg Subtype.val hA
  have hAdet : A.1.det = 1 := A.2.2
  have hmul : frameMatrix (chartTangentFrame e c x) (fun a => projVec hN (stiefelCol F₁ a)) =
      frameMatrix (chartTangentFrame e c x) (fun a => projVec hN (stiefelCol F₂ a)) * blockDiagFin 1 A.1ᵀ := by
    rw [frameMatrix_mul_blockDiagFin]; congr 1
    · funext a; simp [Matrix.one_apply]
    · funext b; ext r
      have hcol := congrFun (congrFun hmat ⟨r.1, lt_of_lt_of_le r.2 hN⟩) b; rw [Matrix.mul_apply] at hcol
      simpa [projVec, stiefelCol, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, mul_comm] using hcol.symm
  unfold chartNormalDet; rw [hmul, Matrix.det_mul, det_blockDiagFin, Matrix.det_one, one_mul, Matrix.det_transpose, hAdet, mul_one]

lemma chartNormalDet_ne_zero {d k N : ℕ} (hN : d + k ≤ N) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (d + k))} (he : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ e)
    (himm : ∀ x, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e x))
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ maximalAtlas (𝓡 d) ∞ M) {x : M} (hx : x ∈ c.source) {F : Stiefel k N}
    (hGr : stiefelToGr F = normalGaussMap d e himm hN x) :
    chartNormalDet hN e c x F ≠ 0 := by
  have hcol_norm : ∀ a, projVec hN (stiefelCol F a) ∈ normalSubspace d e x := fun a => by
    have h1 : (normalGaussMap d e himm hN x).1 *ᵥ stiefelCol F a = (stiefelCol F a : Fin N → ℝ) := by
      rw [← hGr]; change (F.1 * F.1ᵀ) *ᵥ stiefelCol F a = _; ext r; rw [← Matrix.mulVec_mulVec]
      have h2 : F.1ᵀ *ᵥ (stiefelCol F a : Fin N → ℝ) = Pi.single a 1 := by
        ext b; have h := congrFun (congrFun F.2 b) a; rw [Matrix.mul_apply, Matrix.one_apply] at h
        simpa [stiefelCol, Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using h
      rw [h2]; simp [stiefelCol, Matrix.mulVec, dotProduct, Pi.single_apply]
    have h2 : padVec hN (normalProj d e x (projVec hN (stiefelCol F a))) = stiefelCol F a := by
      ext r; have := congrFun h1 r; change (normalProjMatrix d e hN x *ᵥ stiefelCol F a) r = _ at this; rwa [normalProjMatrix_mulVec] at this
    have h3 := congrArg (projVec hN) h2; rw [projVec_padVec] at h3; rw [← h3]; exact normalProj_mem e x _
  have hcol_ortho : Orthonormal ℝ (fun a => projVec hN (stiefelCol F a)) := orthonormal_iff_ite.mpr fun a b => by
    have hpad : ∀ c, padVec hN (projVec hN (stiefelCol F c)) = stiefelCol F c := fun c => by
      have h1 : (normalGaussMap d e himm hN x).1 *ᵥ stiefelCol F c = (stiefelCol F c : Fin N → ℝ) := by
        rw [← hGr]; change (F.1 * F.1ᵀ) *ᵥ stiefelCol F c = _; ext r; rw [← Matrix.mulVec_mulVec]
        have h2 : F.1ᵀ *ᵥ (stiefelCol F c : Fin N → ℝ) = Pi.single c 1 := by
          ext i; have h := congrFun (congrFun F.2 i) c; rw [Matrix.mul_apply, Matrix.one_apply] at h
          simpa [stiefelCol, Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using h
        rw [h2]; simp [stiefelCol, Matrix.mulVec, dotProduct, Pi.single_apply]
      ext r; have := congrFun h1 r; change (normalProjMatrix d e hN x *ᵥ stiefelCol F c) r = _ at this
      rw [normalProjMatrix_mulVec] at this
      change (padVec hN (normalProj d e x (projVec hN (stiefelCol F c)))) r = _ at this
      rwa [normalProj_eq_self (hcol_norm c)] at this
    rw [← inner_padVec_left, hpad a]
    have h := congrFun (congrFun F.2 a) b; rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa [PiLp.inner_apply, stiefelCol, mul_comm] using h
  intro h0; obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let vT : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm fun a => v (Fin.castAdd k a)
  let vN : Fin k → ℝ := fun b => v (Fin.natAdd d b)
  have hsum0 : ∑ a : Fin d, vT a • chartTangentFrame e c x a + ∑ b : Fin k, vN b • projVec hN (stiefelCol F b) = 0 := by
    ext r; have hr := congrFun hv0 r; rw [Matrix.mulVec, dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type] at hr
    simpa [frameMatrix, vT, vN, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, mul_comm] using hr
  have hmd_s : MDifferentiableAt (𝓡 d) (𝓡 d) c.symm (c x) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 d) (n := ∞) hc).contMDiffAt (c.open_target.mem_nhds (c.map_source hx))).mdifferentiableAt (by simp)
  have hT_mem : ∑ a : Fin d, vT a • chartTangentFrame e c x a ∈ tangentSubspace d e x :=
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ <| by
      have hcomp := mfderiv_comp (c x) ((he (c.symm (c x))).mdifferentiableAt (by simp)) hmd_s; rw [mfderiv_eq_fderiv] at hcomp
      have hsub : ∀ {y : M}, y = x → ∀ w : TangentSpace (𝓡 d) y, mfderiv (𝓡 d) (𝓡 (d + k)) e y w ∈ tangentSubspace d e x := by rintro _ rfl w; exact ⟨w, rfl⟩
      change fderiv ℝ (e ∘ c.symm) (c x) (EuclideanSpace.single a 1) ∈ tangentSubspace d e x; rw [hcomp]; exact hsub (c.left_inv hx) _
  have hT0 : ∑ a : Fin d, vT a • chartTangentFrame e c x a = 0 := by
    have hsq := congrArg (⟪∑ a : Fin d, vT a • chartTangentFrame e c x a, ·⟫) hsum0
    rw [inner_add_right, Submodule.inner_right_of_mem_orthogonal hT_mem (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hcol_norm b)),
      add_zero, inner_zero_right] at hsq; exact inner_self_eq_zero.mp hsq
  have hN0 : ∑ b : Fin k, vN b • projVec hN (stiefelCol F b) = 0 := by rwa [hT0, zero_add] at hsum0
  have hvN0 : ∀ b, vN b = 0 := fun b => by
    have h := congrArg (⟪projVec hN (stiefelCol F b), ·⟫) hN0; rw [inner_sum, inner_zero_right, Finset.sum_eq_single b] at h
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, hcol_ortho.1 b] at h; simpa using h
    · intro a _ hab; rw [inner_smul_right, hcol_ortho.2 hab.symm, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hmd_c : MDifferentiableAt (𝓡 d) (𝓡 d) c (c.symm (c x)) := by
    rw [c.left_inv hx]; exact ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 d) (n := ∞) hc).contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcs_inj : Injective (mfderiv (𝓡 d) (𝓡 d) c.symm (c x)) := by
    have hcomp := mfderiv_comp (c x) hmd_c hmd_s
    have hev : (c ∘ c.symm) =ᶠ[𝓝 (c x)] id := Filter.eventuallyEq_of_mem (c.open_target.mem_nhds (c.map_source hx)) fun y hy => c.right_inv hy
    rw [hev.mfderiv_eq, mfderiv_id] at hcomp
    exact fun p q hpq => (DFunLike.congr_fun hcomp p).trans ((congrArg (mfderiv (𝓡 d) (𝓡 d) c _) hpq).trans (DFunLike.congr_fun hcomp q).symm)
  have hvT_zero : vT = 0 := by
    have hf0 : fderiv ℝ (e ∘ c.symm) (c x) vT = 0 := by
      have hvT_sum : vT = ∑ a : Fin d, vT a • EuclideanSpace.single a (1 : ℝ) := by ext r; simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
      calc fderiv ℝ (e ∘ c.symm) (c x) vT
          = ∑ a : Fin d, vT a • chartTangentFrame e c x a := by
            conv_lhs => rw [hvT_sum]
            rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
        _ = 0 := hT0
    have hcomp := mfderiv_comp (c x) ((he (c.symm (c x))).mdifferentiableAt (by simp)) hmd_s; rw [mfderiv_eq_fderiv] at hcomp
    have himm' : Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e (c.symm (c x))) := by rw [c.left_inv hx]; exact himm x
    have hf1 : mfderiv (𝓡 d) (𝓡 (d + k)) e (c.symm (c x)) (mfderiv (𝓡 d) (𝓡 d) c.symm (c x) vT) = 0 :=
      (DFunLike.congr_fun hcomp vT).symm.trans hf0
    exact hcs_inj ((himm' (hf1.trans (map_zero _).symm)).trans (map_zero _).symm)
  exact hv_ne (funext fun r => Fin.addCases (motive := fun r => v r = 0) (fun a => congrArg (fun w : EuclideanSpace ℝ (Fin d) => w a) hvT_zero) hvN0 r)

lemma chartNormalDet_chart_change {d k N : ℕ} (hN : d + k ≤ N) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (d + k))} (he : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ e)
    {c₁ c₂ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))}
    (hc₁ : c₁ ∈ maximalAtlas (𝓡 d) ∞ M) (hc₂ : c₂ ∈ maximalAtlas (𝓡 d) ∞ M)
    {x : M} (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source) (F : Stiefel k N) :
    chartNormalDet hN e c₁ x F = chartNormalDet hN e c₂ x F * (fderiv ℝ (c₁.symm.trans c₂) (c₁ x)).det := by
  let L := fderiv ℝ (c₁.symm.trans c₂) (c₁ x)
  let A := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L.toLinearMap
  have hx_τ : c₁ x ∈ (c₁.symm.trans c₂).source := ⟨c₁.map_source hx₁, by simp [c₁.left_inv hx₁, hx₂]⟩
  have hτ_diff : HasFDerivAt (c₁.symm.trans c₂) L (c₁ x) :=
    (((by simpa [ModelWithCorners.extendCoordChange] using (𝓡 d).contDiffOn_extendCoordChange hc₁ hc₂ :
      ContDiffOn ℝ ∞ (c₁.symm.trans c₂) (c₁.symm.trans c₂).source).contDiffAt
      ((c₁.symm.trans c₂).open_source.mem_nhds hx_τ)).differentiableAt (by simp)).hasFDerivAt
  have he₂_diff : HasFDerivAt (e ∘ c₂.symm) (fderiv ℝ (e ∘ c₂.symm) (c₂ x)) (c₂ x) :=
    (((contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc₂))).contDiffAt
      (c₂.open_target.mem_nhds (c₂.map_source hx₂))).differentiableAt (by simp)).hasFDerivAt
  have hτ_x : (c₁.symm.trans c₂) (c₁ x) = c₂ x := by simp [c₁.left_inv hx₁]
  have hfd : fderiv ℝ (e ∘ c₁.symm) (c₁ x) = (fderiv ℝ (e ∘ c₂.symm) (c₂ x)).comp L := by
    have h1 := (((hτ_x.symm ▸ he₂_diff).comp (c₁ x) hτ_diff).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((c₁.symm.trans c₂).open_source.mem_nhds hx_τ) fun y hy => by
        have hy2 : c₁.symm y ∈ c₂.source := hy.2
        change e (c₁.symm y) = e (c₂.symm (c₂ (c₁.symm y))); rw [c₂.left_inv hy2])).fderiv
    rwa [hτ_x] at h1
  have hmat : frameMatrix (chartTangentFrame e c₁ x) (fun a => projVec hN (stiefelCol F a)) =
      frameMatrix (chartTangentFrame e c₂ x) (fun a => projVec hN (stiefelCol F a)) * blockDiagFin A 1 := by
    rw [frameMatrix_mul_blockDiagFin]; congr 1
    · funext a; unfold chartTangentFrame; rw [hfd, ContinuousLinearMap.comp_apply]
      have hdecomp : L (EuclideanSpace.single a 1) = ∑ l : Fin d, A l a • EuclideanSpace.single l 1 := by
        ext l; simp [A, LinearMap.toMatrix_apply, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum]; exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
    · funext b; simp [Matrix.one_apply]
  unfold chartNormalDet; rw [hmat, Matrix.det_mul, det_blockDiagFin, Matrix.det_one, mul_one, LinearMap.det_toMatrix]

/-- Sign `±1 : ℤˣ` of a chart `c` at `x` relative to a normal `SO`-structure `S` on immersion `e`. -/
def normalSODetSign {d k N : ℕ} (hN : d + k ≤ N) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {e : M → EuclideanSpace ℝ (Fin (d + k))}
    {himm : ∀ x, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e x)}
    {hcont : Continuous (normalGaussMap d e himm hN)}
    (S : NormalThetaStructure (orientedStructure k N) ⟨normalGaussMap d e himm hN, hcont⟩)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) (x : M) : ℤˣ :=
  if 0 < chartNormalDet hN e c x (Quotient.out (S.lift x)) then 1 else -1

lemma normalSODetSign_eq_of_rep {d k N : ℕ} (hN : d + k ≤ N) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {e : M → EuclideanSpace ℝ (Fin (d + k))}
    {himm : ∀ x, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e x)}
    {hcont : Continuous (normalGaussMap d e himm hN)}
    (S : NormalThetaStructure (orientedStructure k N) ⟨normalGaussMap d e himm hN, hcont⟩)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) (x : M) {F : Stiefel k N}
    (hF : (Quotient.mk _ F : OrientedGrassmannian k N) = S.lift x) :
    normalSODetSign hN S c x = if 0 < chartNormalDet hN e c x F then 1 else -1 := by
  unfold normalSODetSign; rw [chartNormalDet_so_invariant hN e c x ((Quotient.out_eq (S.lift x)).trans hF.symm)]

lemma normalSODetSign_mul_pos {d k N : ℕ} (hN : d + k ≤ N) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (d + k))} (he : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ e)
    {himm : ∀ x, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e x)}
    {hcont : Continuous (normalGaussMap d e himm hN)}
    (S : NormalThetaStructure (orientedStructure k N) ⟨normalGaussMap d e himm hN, hcont⟩)
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))} (hc : c ∈ maximalAtlas (𝓡 d) ∞ M)
    {x : M} (hx : x ∈ c.source) {F : Stiefel k N}
    (hF : (Quotient.mk _ F : OrientedGrassmannian k N) = S.lift x) :
    0 < ((normalSODetSign hN S c x : ℤ) : ℝ) * chartNormalDet hN e c x F := by
  have hne : chartNormalDet hN e c x F ≠ 0 := chartNormalDet_ne_zero hN he himm hc hx (by have h1 := S.map_lift x; rwa [← hF] at h1)
  rw [normalSODetSign_eq_of_rep hN S c x hF]; split_ifs with hpos
  · simpa using hpos
  · simpa using neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hne)

private lemma normalSODetSign_chart_compat {d k N : ℕ} (hN : d + k ≤ N) {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (d + k))} (he : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ e)
    {himm : ∀ x, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e x)}
    {hcont : Continuous (normalGaussMap d e himm hN)}
    (S : NormalThetaStructure (orientedStructure k N) ⟨normalGaussMap d e himm hN, hcont⟩)
    {c₁ c₂ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))}
    (hc₁ : c₁ ∈ maximalAtlas (𝓡 d) ∞ M) (hc₂ : c₂ ∈ maximalAtlas (𝓡 d) ∞ M)
    {x : M} (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source) :
    (normalSODetSign hN S c₁ x : ℤ) • intLocalChartGen c₁ hx₁ =
      (normalSODetSign hN S c₂ x : ℤ) • intLocalChartGen c₂ hx₂ := by
  let F := Quotient.out (S.lift x); have hF : (Quotient.mk _ F : OrientedGrassmannian k N) = S.lift x := Quotient.out_eq _
  let ε : ℤˣ := normalSODetSign hN S c₁ x * normalSODetSign hN S c₂ x
  have hε_det : 0 < (ε : ℝ) * (fderiv ℝ (c₁.symm.trans c₂) (c₁ x)).det := by
    have hsq : ((normalSODetSign hN S c₂ x : ℤ) : ℝ) * ((normalSODetSign hN S c₂ x : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (normalSODetSign hN S c₂ x) with h | h <;> simp [h]
    have hprod : ((normalSODetSign hN S c₂ x : ℤ) : ℝ) * chartNormalDet hN e c₂ x F *
        ((ε : ℝ) * (fderiv ℝ (c₁.symm.trans c₂) (c₁ x)).det) =
        ((normalSODetSign hN S c₁ x : ℤ) : ℝ) * chartNormalDet hN e c₁ x F := by
      rw [chartNormalDet_chart_change hN he hc₁ hc₂ hx₁ hx₂ F]; simp only [ε, Units.val_mul, Int.cast_mul]
      calc _ = (((normalSODetSign hN S c₂ x : ℤ) : ℝ) * ((normalSODetSign hN S c₂ x : ℤ) : ℝ)) *
            (((normalSODetSign hN S c₁ x : ℤ) : ℝ) * (chartNormalDet hN e c₂ x F * (fderiv ℝ (c₁.symm.trans c₂) (c₁ x)).det)) := by ring
        _ = _ := by rw [hsq, one_mul]
    exact pos_of_mul_pos_right (hprod.symm ▸ normalSODetSign_mul_pos hN he S hc₁ hx₁ hF)
      (normalSODetSign_mul_pos hN he S hc₂ hx₂ hF).le
  rw [intLocalChartGen_change_of_pos
      (by simpa [ModelWithCorners.extendCoordChange] using (𝓡 d).contDiffOn_extendCoordChange hc₁ hc₂)
      (by simpa [ModelWithCorners.extendCoordChange] using (𝓡 d).contDiffOn_extendCoordChange hc₂ hc₁)
      hx₁ hx₂ ε hε_det, smul_smul]
  congr 1; simp only [ε, Units.val_mul]
  calc (normalSODetSign hN S c₁ x : ℤ) * ((normalSODetSign hN S c₁ x : ℤ) * (normalSODetSign hN S c₂ x : ℤ))
      = ((normalSODetSign hN S c₁ x : ℤ) * (normalSODetSign hN S c₁ x : ℤ)) * (normalSODetSign hN S c₂ x : ℤ) := by ring
    _ = (normalSODetSign hN S c₂ x : ℤ) := by rcases Int.units_eq_one_or (normalSODetSign hN S c₁ x) with h | h <;> simp [h]

/-- Every smooth immersion `e : M → ℝ^{d+k}` with a normal `SO`-structure induces a canonical
`IntManifoldOrientation d M`. -/
def normalSOToIntManifoldOrientation {d k N : ℕ} (hN : d + k ≤ N) {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (e : M → EuclideanSpace ℝ (Fin (d + k))) (he : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ e)
    (himm : ∀ x, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e x))
    (S : NormalThetaStructure (orientedStructure k N) ⟨normalGaussMap d e himm hN, continuous_normalGaussMap he himm hN⟩) :
    IntManifoldOrientation d M := by
  refine ⟨fun x => (normalSODetSign hN S (chartAt (EuclideanSpace ℝ (Fin d)) x) x : ℤ) •
      intLocalChartGen (chartAt (EuclideanSpace ℝ (Fin d)) x) (mem_chart_source _ x), fun x => ?_, fun x₀ => ?_⟩
  · let g := intLocalChartGen (chartAt (EuclideanSpace ℝ (Fin d)) x) (mem_chart_source _ x)
    have hfac : (LinearMap.toSpanSingleton ℤ _ ((normalSODetSign hN S (chartAt (EuclideanSpace ℝ (Fin d)) x) x : ℤ) • g) : ℤ → _) =
        (LinearMap.toSpanSingleton ℤ _ g) ∘ (fun c : ℤ => c * (normalSODetSign hN S (chartAt (EuclideanSpace ℝ (Fin d)) x) x : ℤ)) :=
      funext fun c => by change c • (_ • g) = (c * _) • g; rw [mul_smul]
    rw [hfac]
    have hunit : Function.Bijective (fun c : ℤ => c * (normalSODetSign hN S (chartAt (EuclideanSpace ℝ (Fin d)) x) x : ℤ)) := by
      rcases Int.units_eq_one_or (normalSODetSign hN S (chartAt (EuclideanSpace ℝ (Fin d)) x) x) with h | h <;> rw [h]
      · simpa [Function.id_def] using Function.bijective_id (α := ℤ)
      · simpa using neg_involutive.bijective
    exact (intLocalChartGen_generates _ _).comp hunit
  · let c₀ := chartAt (EuclideanSpace ℝ (Fin d)) x₀; have hx₀ : x₀ ∈ c₀.source := mem_chart_source _ x₀
    let F₀ := Quotient.out (S.lift x₀); have hF₀ : (Quotient.mk _ F₀ : OrientedGrassmannian k N) = S.lift x₀ := Quotient.out_eq _
    let ψ : OrientedGrassmannian k N → ℝ :=
      Quotient.lift (fun F : Stiefel k N => (F₀.1ᵀ * F.1).det) fun F₁ F₂ ⟨A, hA⟩ => by
        have hmat : F₂.1 * A.1ᵀ = F₁.1 := congrArg Subtype.val hA
        have hAdet : A.1.det = 1 := A.2.2
        change (F₀.1ᵀ * F₁.1).det = (F₀.1ᵀ * F₂.1).det
        rw [← hmat, ← Matrix.mul_assoc, Matrix.det_mul, Matrix.det_transpose, hAdet, mul_one]
    have hψ_cont : Continuous ψ :=
      ((continuous_id.matrix_det).comp (continuous_const.matrix_mul continuous_subtype_val)).quotient_lift _
    let w : M → Fin k → EuclideanSpace ℝ (Fin (d + k)) := fun y a => normalProj d e y (projVec hN (stiefelCol F₀ a))
    have hw_cont : ∀ a, Continuous (fun y => w y a) := fun a => (contMDiff_normalProj he himm).continuous.clm_apply continuous_const
    have hT_cont : ∀ a, ContinuousOn (fun y => chartTangentFrame e c₀ y a) c₀.source := fun a =>
      (((contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x₀))))).fderiv_of_isOpen (m := ∞) c₀.open_target
        (by simp)).continuousOn.clm_apply continuousOn_const).comp c₀.continuousOn_toFun c₀.mapsTo
    let ε₀ : ℤˣ := normalSODetSign hN S c₀ x₀
    let D : M → ℝ := fun y => ((ε₀ : ℤ) : ℝ) * (frameMatrix (chartTangentFrame e c₀ y) (w y)).det
    have hD_cont : ContinuousOn D c₀.source :=
      continuousOn_const.mul ((continuous_id.matrix_det).comp_continuousOn
        (continuousOn_pi.mpr fun r => continuousOn_pi.mpr fun j => Fin.addCases
          (motive := fun j => ContinuousOn (fun y => frameMatrix (chartTangentFrame e c₀ y) (w y) r j) c₀.source)
          (fun a => by simp only [frameMatrix, Fin.addCases_left]; exact (EuclideanSpace.proj r).continuous.comp_continuousOn (hT_cont a))
          (fun b => by simp only [frameMatrix, Fin.addCases_right]; exact (EuclideanSpace.proj r).continuous.comp_continuousOn (hw_cont b).continuousOn) j))
    have hfactor : ∀ y ∈ c₀.source, ∀ F : Stiefel k N, (Quotient.mk _ F : OrientedGrassmannian k N) = S.lift y →
        (frameMatrix (chartTangentFrame e c₀ y) (w y)).det = chartNormalDet hN e c₀ y F * ψ (S.lift y) := fun y _ F hF => by
      have hGr : F.1 * F.1ᵀ = normalProjMatrix d e hN y := by have h1 := S.map_lift y; rw [← hF] at h1; exact congrArg Subtype.val h1
      have hmul : frameMatrix (chartTangentFrame e c₀ y) (w y) =
          frameMatrix (chartTangentFrame e c₀ y) (fun a => projVec hN (stiefelCol F a)) * blockDiagFin 1 (F.1ᵀ * F₀.1) := by
        rw [frameMatrix_mul_blockDiagFin]; congr 1
        · funext a; simp [Matrix.one_apply]
        · funext b; ext r
          have h1 : (normalProjMatrix d e hN y *ᵥ stiefelCol F₀ b) ⟨r.1, lt_of_lt_of_le r.2 hN⟩ = w y b r := by
            rw [normalProjMatrix_mulVec]; exact padVec_apply_lt hN _ r.2
          let M : Matrix (Fin N) (Fin k) ℝ := F.1
          let M₀ : Matrix (Fin N) (Fin k) ℝ := F₀.1
          have hL : ((F.1 * F.1ᵀ) *ᵥ (stiefelCol F₀ b : Fin N → ℝ)) ⟨r.1, lt_of_lt_of_le r.2 hN⟩ =
              ∑ j : Fin N, (∑ m : Fin k, M ⟨r.1, lt_of_lt_of_le r.2 hN⟩ m * M j m) * M₀ j b := by
            simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]; rfl
          have hR : (∑ m : Fin k, (F.1ᵀ * F₀.1) m b • projVec hN (stiefelCol F m)) r =
              ∑ m : Fin k, (∑ j : Fin N, M j m * M₀ j b) * M ⟨r.1, lt_of_lt_of_le r.2 hN⟩ m := by
            rw [WithLp.ofLp_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun m _ => ?_
            change (Mᵀ * M₀) m b * M ⟨r.1, lt_of_lt_of_le r.2 hN⟩ m = _
            rw [Matrix.mul_apply]; rfl
          rw [← h1, ← hGr, hL, hR]
          calc ∑ j : Fin N, (∑ m : Fin k, M ⟨r.1, lt_of_lt_of_le r.2 hN⟩ m * M j m) * M₀ j b
              = ∑ j : Fin N, ∑ m : Fin k, M ⟨r.1, lt_of_lt_of_le r.2 hN⟩ m * M j m * M₀ j b :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
            _ = ∑ m : Fin k, ∑ j : Fin N, M ⟨r.1, lt_of_lt_of_le r.2 hN⟩ m * M j m * M₀ j b := Finset.sum_comm
            _ = ∑ m : Fin k, ∑ j : Fin N, M j m * M₀ j b * M ⟨r.1, lt_of_lt_of_le r.2 hN⟩ m :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
            _ = ∑ m : Fin k, (∑ j : Fin N, M j m * M₀ j b) * M ⟨r.1, lt_of_lt_of_le r.2 hN⟩ m :=
                Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
      rw [hmul, Matrix.det_mul, det_blockDiagFin, Matrix.det_one, one_mul, ← hF]
      change chartNormalDet hN e c₀ y F * (F.1ᵀ * F₀.1).det = chartNormalDet hN e c₀ y F * (F₀.1ᵀ * F.1).det
      rw [← Matrix.det_transpose (F₀.1ᵀ * F.1), Matrix.transpose_mul, Matrix.transpose_transpose]
    have hψ₀ : ψ (S.lift x₀) = 1 := by rw [← hF₀]; change (F₀.1ᵀ * F₀.1).det = 1; rw [F₀.2, Matrix.det_one]
    have hD₀ : 0 < D x₀ := by
      dsimp only [D]; rw [hfactor x₀ hx₀ F₀ hF₀, hψ₀, mul_one]
      exact normalSODetSign_mul_pos hN he S (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x₀)) hx₀ hF₀
    obtain ⟨V, hV, hx₀V, _, αV, hαV⟩ := intLocalChartGen_local_compat c₀ hx₀
    let U : Set M := V ∩ (ψ ∘ S.lift) ⁻¹' Ioi 0 ∩ (c₀.source ∩ D ⁻¹' Ioi 0)
    have hUV : U ⊆ V := Set.inter_subset_left.trans Set.inter_subset_left
    refine ⟨U, (hV.inter (isOpen_Ioi.preimage (hψ_cont.comp S.lift.continuous))).inter (hD_cont.isOpen_inter_preimage c₀.open_source isOpen_Ioi),
      ⟨⟨hx₀V, by change 0 < ψ (S.lift x₀); rw [hψ₀]; norm_num⟩, ⟨hx₀, hD₀⟩⟩,
      (ε₀ : ℤ) • intTopRelHomologyMap (ContinuousMap.id M) (Set.compl_subset_compl.mpr hUV) d αV, fun y hy => ?_⟩
    rw [map_zsmul]
    have hres : intLocalRestrictMap y hy d (intTopRelHomologyMap (ContinuousMap.id M) (Set.compl_subset_compl.mpr hUV) d αV) =
        intLocalRestrictMap y (hUV hy) d αV :=
      intTopRelHomologyMap_comp_apply (A := Vᶜ) (B := Uᶜ) (C := ({y}ᶜ : Set M))
        (f := ContinuousMap.id M) (g := ContinuousMap.id M) (h := ContinuousMap.id M)
        (hf := Set.compl_subset_compl.mpr hUV) (hg := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hy))
        (hh := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr (hUV hy))) (fun _ => rfl) d αV
    rw [hres, hαV y (hUV hy)]
    have hsign_y : normalSODetSign hN S c₀ y = ε₀ := by
      let Fy := Quotient.out (S.lift y); have hFy : (Quotient.mk _ Fy : OrientedGrassmannian k N) = S.lift y := Quotient.out_eq _
      have hDy : 0 < ((ε₀ : ℤ) : ℝ) * (frameMatrix (chartTangentFrame e c₀ y) (w y)).det := hy.2.2
      rw [hfactor y hy.2.1 Fy hFy] at hDy
      have hpos_det : 0 < ((ε₀ : ℤ) : ℝ) * chartNormalDet hN e c₀ y Fy :=
        pos_of_mul_pos_left (by linarith : 0 < (((ε₀ : ℤ) : ℝ) * chartNormalDet hN e c₀ y Fy) * ψ (S.lift y)) (le_of_lt hy.1.2)
      rw [normalSODetSign_eq_of_rep hN S c₀ y hFy]
      rcases Int.units_eq_one_or ε₀ with h1 | h1 <;> rw [h1] at hpos_det ⊢
      · simp only [Units.val_one, Int.cast_one, one_mul] at hpos_det; simp [hpos_det]
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_pos] at hpos_det
        simp [not_lt.mpr hpos_det.le]
    rw [← hsign_y]
    exact normalSODetSign_chart_compat hN he S (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x₀))
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ y)) hy.2.1 (mem_chart_source _ y)

lemma normalSOToIntManifoldOrientation_localGen_eq_chart {d k N : ℕ} (hN : d + k ≤ N) {M : Type}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (e : M → EuclideanSpace ℝ (Fin (d + k))) (he : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ e)
    (himm : ∀ x, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e x))
    (S : NormalThetaStructure (orientedStructure k N) ⟨normalGaussMap d e himm hN, continuous_normalGaussMap he himm hN⟩)
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))} (hc : c ∈ maximalAtlas (𝓡 d) ∞ M)
    {x : M} (hx : x ∈ c.source) :
    (normalSOToIntManifoldOrientation hN e he himm S).localGen x =
      (normalSODetSign hN S c x : ℤ) • intLocalChartGen c hx :=
  normalSODetSign_chart_compat hN he S (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x)) hc (mem_chart_source _ x) hx

/-- Round-trip compatibility: `normalSOToIntManifoldOrientation` applied to `orientedAtlasToNormalSO`
recovers `orientedAtlasToIntManifoldOrientation O` on the nose (`0 < k`). -/
theorem normalSOToIntManifoldOrientation_of_orientedAtlas {d k N : ℕ} (hN : d + k ≤ N) (hk : 0 < k)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] (O : OrientedAtlas (𝓡 d) M) (e : M → EuclideanSpace ℝ (Fin (d + k)))
    (he : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ e) (himm : ∀ x, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e x)) :
    normalSOToIntManifoldOrientation hN e he himm (orientedAtlasToNormalSO hN O e he himm) =
      orientedAtlasToIntManifoldOrientation O := by
  have hgen : (normalSOToIntManifoldOrientation hN e he himm (orientedAtlasToNormalSO hN O e he himm)).localGen =
      (orientedAtlasToIntManifoldOrientation O).localGen := by
    funext x; obtain ⟨i, hxi⟩ := O.covers x
    rw [normalSOToIntManifoldOrientation_localGen_eq_chart hN e he himm _ (IsManifold.subset_maximalAtlas (O.mem_atlas i)) hxi,
      orientedAtlasToIntManifoldOrientation_localGen_eq_chart O i hxi]
    congr 1
    let F := Quotient.out ((orientedAtlasToNormalSO hN O e he himm).lift x)
    have hF : (Quotient.mk _ F : OrientedGrassmannian k N) = (orientedAtlasToNormalSO hN O e he himm).lift x := Quotient.out_eq _
    have hGr : stiefelToGr F = normalGaussMap d e himm hN x := by
      have h1 := (orientedAtlasToNormalSO hN O e he himm).map_lift x; rwa [← hF] at h1
    have hne := chartNormalDet_ne_zero hN he himm (IsManifold.subset_maximalAtlas (O.mem_atlas i)) hxi hGr
    have hpos : 0 < ((O.sign i : ℤ) : ℝ) * chartNormalDet hN e (O.chart i) x F := by
      by_contra hle; push Not at hle
      have hneg : ((O.sign i : ℤ) : ℝ) * chartNormalDet hN e (O.chart i) x F < 0 :=
        lt_of_le_of_ne hle (mul_ne_zero (by rcases Int.units_eq_one_or (O.sign i) with h | h <;> simp [h]) hne)
      have hflip_det : chartNormalDet hN e (O.chart i) x (flipOrthoMat k hk • F) = -chartNormalDet hN e (O.chart i) x F := by
        have hmul : frameMatrix (chartTangentFrame e (O.chart i) x) (fun a => projVec hN (stiefelCol (flipOrthoMat k hk • F) a)) =
            frameMatrix (chartTangentFrame e (O.chart i) x) (fun a => projVec hN (stiefelCol F a)) * blockDiagFin 1 (flipOrthoMat k hk).1ᵀ := by
          rw [frameMatrix_mul_blockDiagFin]; congr 1
          · funext a; simp [Matrix.one_apply]
          · funext b; ext r
            change (∑ m : Fin k, F.1 ⟨r.1, lt_of_lt_of_le r.2 hN⟩ m * (flipOrthoMat k hk).1 b m) = _
            simp [projVec, stiefelCol, WithLp.ofLp_sum, Finset.sum_apply, Matrix.transpose_apply, mul_comm]
        unfold chartNormalDet; rw [hmul, Matrix.det_mul, det_blockDiagFin, Matrix.det_one, one_mul, Matrix.det_transpose, flipOrthoMat_det]; ring
      have hposF' : IsPosNormalFrame hN O e himm x (flipOrthoMat k hk • F) :=
        isPosNormalFrame_of_one_chart hN O he himm (by rw [stiefelToGr_smul, hGr]) hxi
          (by change 0 < _ * chartNormalDet hN e (O.chart i) x (flipOrthoMat k hk • F); rw [hflip_det]; linarith)
      exact orientedGrReverse_ne_self hk (Quotient.mk _ F)
        ((orientedAtlasToNormalSO_lift_eq hN hk O e he himm hposF').symm.trans hF.symm)
    rw [normalSODetSign_eq_of_rep hN _ (O.chart i) x hF]
    rcases Int.units_eq_one_or (O.sign i) with h1 | h1 <;> rw [h1] at hpos ⊢
    · simp only [Units.val_one, Int.cast_one, one_mul] at hpos; simp [hpos]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_pos] at hpos
      simp [not_lt.mpr hpos.le]
  cases h1 : normalSOToIntManifoldOrientation hN e he himm (orientedAtlasToNormalSO hN O e he himm)
  cases h2 : orientedAtlasToIntManifoldOrientation O
  rw [h1, h2] at hgen; simp only at hgen; subst hgen; rfl

/-- Canonical integral manifold orientation of an `SO`-structured `ThetaSingularManifold`. -/
def thetaManifoldIntOrientation {d k N : ℕ} {hN : d + k ≤ N} {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold d k N hN (orientedStructure k N) X) : IntManifoldOrientation d s.M :=
  normalSOToIntManifoldOrientation hN s.e s.e_smooth s.e_imm s.lift

private lemma normalSO_side_localGen {d k N : ℕ} (hN : d + k ≤ N)
    {M M' : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [TopologicalSpace M'] [T2Space M'] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M'] [IsManifold (𝓡 d) ∞ M']
    {e : M → EuclideanSpace ℝ (Fin (d + k))} {he : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ e}
    {himm : ∀ x, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e x)}
    (S : NormalThetaStructure (orientedStructure k N) ⟨normalGaussMap d e himm hN, continuous_normalGaussMap he himm hN⟩)
    {e' : M' → EuclideanSpace ℝ (Fin (d + k))} {he' : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ e'}
    {himm' : ∀ z, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e' z)}
    (S' : NormalThetaStructure (orientedStructure k N) ⟨normalGaussMap d e' himm' hN, continuous_normalGaussMap he' himm' hN⟩)
    (ι : C(M, M')) (hι_inj : Injective ι) (v₀ : EuclideanSpace ℝ (Fin (d + k)))
    (he_eq : ∀ y, e' (ι y) = e y + v₀) (x : M) (hS_eq : S'.lift (ι x) = S.lift x)
    (hc_eq : ∀ y, chartAt (EuclideanSpace ℝ (Fin d)) (ι x) (ι y) = chartAt (EuclideanSpace ℝ (Fin d)) x y) :
    (normalSOToIntManifoldOrientation hN e' he' himm' S').localGen (ι x) =
      intTopRelHomologyMap (A := ({x}ᶜ : Set M)) (B := ({ι x}ᶜ : Set M')) ι
        (fun _ h hEq => h (hι_inj (Set.mem_singleton_iff.mp hEq))) d
        ((normalSOToIntManifoldOrientation hN e he himm S).localGen x) := by
  let cx := chartAt (EuclideanSpace ℝ (Fin d)) x; have hx : x ∈ cx.source := mem_chart_source _ x
  let c' := chartAt (EuclideanSpace ℝ (Fin d)) (ι x); have hx' : ι x ∈ c'.source := mem_chart_source _ (ι x)
  let U : Set M := cx.source ∩ ι ⁻¹' c'.source
  have hU_open : IsOpen U := cx.open_source.inter (c'.open_source.preimage ι.continuous)
  have hxU : x ∈ U := ⟨hx, hx'⟩
  have hV_open : IsOpen (cx.target ∩ cx.symm ⁻¹' U) := cx.continuousOn_symm.isOpen_inter_preimage cx.open_target hU_open
  have hcx_mem : cx x ∈ cx.target ∩ cx.symm ⁻¹' U := ⟨cx.map_source hx, by change cx.symm (cx x) ∈ U; rw [cx.left_inv hx]; exact hxU⟩
  have hdet : ∀ F, chartNormalDet hN e' c' (ι x) F = chartNormalDet hN e cx x F := fun F => by
    unfold chartNormalDet chartTangentFrame; congr 2; funext a
    have hev : (e' ∘ c'.symm) =ᶠ[𝓝 (cx x)] (fun v => e (cx.symm v) + v₀) :=
      Filter.eventuallyEq_of_mem (hV_open.mem_nhds hcx_mem) fun v hv => by
        have h1 : c' (ι (cx.symm v)) = v := (hc_eq _).trans (cx.right_inv hv.1)
        have h2 : c'.symm v = ι (cx.symm v) := by
          have h3 := congrArg c'.symm h1; rw [c'.left_inv hv.2.2] at h3; exact h3.symm
        change e' (c'.symm v) = e (cx.symm v) + v₀; rw [h2, he_eq]
    rw [hc_eq x, hev.fderiv_eq, fderiv_add_const]; rfl
  change (normalSODetSign hN S' c' (ι x) : ℤ) • intLocalChartGen c' hx' =
    intTopRelHomologyMap ι _ d ((normalSODetSign hN S cx x : ℤ) • intLocalChartGen cx hx)
  have hsign : normalSODetSign hN S' c' (ι x) = normalSODetSign hN S cx x := by unfold normalSODetSign; rw [hS_eq, hdet]
  rw [hsign, map_zsmul]; congr 1
  apply (intChartLocalHomologyEquiv c' hx' d).injective
  change (intChartLocalHomologyEquiv c' hx' d) ((intChartLocalHomologyEquiv c' hx' d).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  have hExcU : Uᶜ ⊆ interior ({x}ᶜ : Set M) := by
    rw [isOpen_compl_singleton.interior_eq]; intro w hw hEq; exact hw (Set.mem_singleton_iff.mp hEq ▸ hxU)
  obtain ⟨w, hw⟩ := (intTopRelHomology_excision_open hU_open hExcU d).surjective (intLocalChartGen cx hx)
  rw [← hw]
  let liftU : C(↥U, ↥c'.source) := ⟨fun u => ⟨ι u.1, u.2.2⟩, (ι.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let liftS : C(↥U, ↥cx.source) := ⟨fun u => ⟨u.1, u.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let ιU : C(↥U, M') := ι.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hMι : Set.MapsTo ι ({x}ᶜ : Set M) ({ι x}ᶜ : Set M') := fun _ h hEq => h (hι_inj (Set.mem_singleton_iff.mp hEq))
  have hM_lift : Set.MapsTo liftU (Subtype.val ⁻¹' ({x}ᶜ : Set M)) (Subtype.val ⁻¹' ({ι x}ᶜ : Set M')) :=
    fun _ h hEq => h (hι_inj (Set.mem_singleton_iff.mp hEq))
  have hM_ιU : Set.MapsTo ιU (Subtype.val ⁻¹' ({x}ᶜ : Set M)) ({ι x}ᶜ : Set M') :=
    fun _ h hEq => h (hι_inj (Set.mem_singleton_iff.mp hEq))
  have hcomm : intTopRelHomologyMap ι hMι d (intTopRelHomology_excision_open hU_open hExcU d w) =
      intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥c'.source, M'))
        (A := Subtype.val ⁻¹' ({ι x}ᶜ : Set M')) (B := ({ι x}ᶜ : Set M')) (fun _ h => h) d
        (intTopRelHomologyMap liftU hM_lift d w) :=
    (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' ({x}ᶜ : Set M)) (B := ({x}ᶜ : Set M)) (C := ({ι x}ᶜ : Set M'))
      (f := ⟨Subtype.val, continuous_subtype_val⟩) (g := ι) (h := ιU)
      (hf := fun _ h => h) (hg := hMι) (hh := hM_ιU) (fun _ => rfl) d w).trans
    (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' ({x}ᶜ : Set M)) (B := Subtype.val ⁻¹' ({ι x}ᶜ : Set M')) (C := ({ι x}ᶜ : Set M'))
      (f := liftU) (g := ⟨Subtype.val, continuous_subtype_val⟩) (h := ιU)
      (hf := hM_lift) (hg := fun _ h => h) (hh := hM_ιU) (fun _ => rfl) d w).symm
  rw [hcomm, intChartLocalHomologyEquiv_excision]
  let gU : C(↥U, EuclideanSpace ℝ (Fin d)) :=
    ⟨fun u => cx u.1 - cx x, (cx.continuousOn.comp_continuous continuous_subtype_val fun u => u.2.1).sub continuous_const⟩
  have hgU : Set.MapsTo gU (Subtype.val ⁻¹' ({x}ᶜ : Set M)) (puncturedEuclid d) :=
    fun u hu h0 => hu (cx.injOn u.2.1 hx (sub_eq_zero.mp h0))
  have h1 : (intEuclidLocalHomologyEquivInt d).symm 1 = intTopRelHomologyMap gU hgU d w := by
    have hstep : intTopRelHomology_excision_open hU_open hExcU d w =
        intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥cx.source, M))
          (A := Subtype.val ⁻¹' ({x}ᶜ : Set M)) (B := ({x}ᶜ : Set M)) (fun _ h => h) d
          (intTopRelHomologyMap liftS (fun _ h => h) d w) :=
      (intTopRelHomologyMap_comp_apply (f := liftS) (g := ⟨Subtype.val, continuous_subtype_val⟩)
        (h := ⟨Subtype.val, continuous_subtype_val⟩) (hf := fun _ h => h) (hg := fun _ h => h) (hh := fun _ h => h) (fun _ => rfl) d w).symm
    have h2 := congrArg (intChartLocalHomologyEquiv cx hx d) (hw.symm.trans hstep)
    rw [intLocalChartGen, LinearEquiv.apply_symm_apply, intChartLocalHomologyEquiv_excision] at h2
    exact h2.trans (intTopRelHomologyMap_comp_apply (h := gU) (hh := hgU) (fun _ => rfl) d w)
  rw [h1]
  exact (intTopRelHomologyMap_comp_apply (h := gU) (hh := hgU)
    (fun u => by change c' (ι u.1) - c' (ι x) = cx u.1 - cx x; rw [hc_eq u.1, hc_eq x]) d w).symm

/-- `thetaManifoldIntOrientation` is additive on disjoint sums `s.sum hpos t`. -/
theorem thetaManifoldIntOrientation_sum {d k N : ℕ} (hpos : 0 < d + k) {hN : d + k ≤ N}
    {X : Type*} [TopologicalSpace X] (s t : ThetaSingularManifold d k N hN (orientedStructure k N) X) :
    thetaManifoldIntOrientation (s.sum hpos t) =
      (thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t) := by
  have : T2Space (s.M ⊕ t.M) := (s.sum hpos t).t2M
  have hgen : (thetaManifoldIntOrientation (s.sum hpos t)).localGen =
      ((thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t)).localGen := by
    let eS : s.M ⊕ t.M → EuclideanSpace ℝ (Fin (d + k)) := (s.sum hpos t).e
    have heS : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ eS := (s.sum hpos t).e_smooth
    have himmS : ∀ z : s.M ⊕ t.M, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) eS z) := (s.sum hpos t).e_imm
    let SS : NormalThetaStructure (orientedStructure k N)
        ⟨normalGaussMap d eS himmS hN, continuous_normalGaussMap heS himmS hN⟩ := (s.sum hpos t).lift
    funext z; cases z with
    | inl x =>
      exact normalSO_side_localGen (M := s.M) (M' := s.M ⊕ t.M) hN s.lift SS ⟨Sum.inl, continuous_inl⟩ Sum.inl_injective 0
        (fun y => by change s.e y = s.e y + 0; rw [add_zero]) x rfl (fun y => by simp)
    | inr y =>
      let y' : t.M := y
      exact normalSO_side_localGen (M := t.M) (M' := s.M ⊕ t.M) hN t.lift SS ⟨Sum.inr, continuous_inr⟩ Sum.inr_injective
        (ThetaSingularManifold.sepShift hpos s t • EuclideanSpace.single ⟨0, hpos⟩ 1)
        (fun _ => rfl) y' rfl (fun z => by simp)
  cases h1 : thetaManifoldIntOrientation (s.sum hpos t)
  cases h2 : (thetaManifoldIntOrientation s).sum (thetaManifoldIntOrientation t)
  rw [h1, h2] at hgen; simp only at hgen; subst hgen; rfl

end NormalSOToOrientation

end SymmetryPhysics.Topology.GeometricBordism
