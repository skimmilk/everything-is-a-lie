/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.OrientedAtlasCohomologyBridges
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismCore

/-!
# Oriented Atlas Bridge to Normal `SO`-Structures

Constructs a canonical, continuous, sign-preserving bridge from `O : OrientedAtlas (𝓡 d) M`
together with any smooth immersion `e : M → EuclideanSpace ℝ (Fin (d + k))` (`d + k ≤ N`) to
`NormalThetaStructure (orientedStructure k N)` lifting `normalGaussMap d e himm hN`:

1. `flipOrthoMat`, `orientedGrReverse`, `orientedGrReverse_ne_self`: continuous fixed-point-free
   orientation-reversal involution on `OrientedGrassmannian k N` (`0 < k`).
2. `frameMatrix`, `chartTangentFrame`, `gsStep`: recursive Gram–Schmidt orthonormalization with
   continuity and positive upper-triangular transition determinant.
3. `IsPosNormalFrame`, `orientedAtlasToNormalSO`, and `orientedAtlasToNormalSO_neg`: orients each
   normal fiber `N_x M` so that `(oriented tangent frame) ⊕ (oriented normal frame)` has positive
   determinant in `ℝ^{d+k}`, mapping `O.neg` to `orientedGrReverse`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open scoped Classical ContDiff RealInnerProductSpace

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Orientation Reversal on `OrientedGrassmannian k N` -/

/-- Orthogonal reflection matrix `diag(-1, 1, ..., 1) ∈ O(k)` for `0 < k`. -/
def flipOrthoMat (k : ℕ) (hk : 0 < k) : Matrix.orthogonalGroup (Fin k) ℝ :=
  ⟨Matrix.diagonal (Function.update (fun _ : Fin k ↦ (1 : ℝ)) ⟨0, hk⟩ (-1)),
   (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mpr (by
    ext i j; rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; by_cases h0 : i = ⟨0, hk⟩ <;> simp [h0]
    · rfl)⟩

lemma flipOrthoMat_det (k : ℕ) (hk : 0 < k) : (flipOrthoMat k hk).1.det = -1 := by
  change (Matrix.diagonal (Function.update (fun _ : Fin k ↦ (1 : ℝ)) ⟨0, hk⟩ (-1))).det = -1
  rw [Matrix.det_diagonal, Finset.prod_eq_single ⟨0, hk⟩ (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

/-- Continuous fixed-point-free orientation-reversal involution on `OrientedGrassmannian k N` (`0 < k`). -/
def orientedGrReverse (k N : ℕ) (hk : 0 < k) : C(OrientedGrassmannian k N, OrientedGrassmannian k N) where
  toFun := Quotient.lift (fun F : Stiefel k N ↦ Quotient.mk _ (flipOrthoMat k hk • F)) fun F₁ F₂ ⟨A, hA⟩ ↦ by
    let J := (flipOrthoMat k hk).1
    have hJt : Jᵀ = J := Matrix.diagonal_transpose _
    have hJ : J * Jᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp (flipOrthoMat k hk).2
    have hJsq : J * J = 1 := by simpa [hJt] using hJ
    have hAdet : A.1.det = 1 := A.2.2
    have hA' : A.1 * A.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp A.2.1
    apply Quotient.sound
    refine ⟨⟨J * A.1 * J, (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mpr (by
        calc (J * A.1 * J) * (J * A.1 * J)ᵀ
            = J * A.1 * (J * Jᵀ) * A.1ᵀ * Jᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = J * (A.1 * A.1ᵀ) * Jᵀ := by rw [hJ, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = 1 := by rw [hA', Matrix.mul_one, hJ]),
      by show (J * A.1 * J).det = 1; rw [Matrix.det_mul, Matrix.det_mul, flipOrthoMat_det, hAdet]; ring⟩, ?_⟩
    apply Subtype.ext
    have hF : F₂.1 * A.1ᵀ = F₁.1 := congrArg Subtype.val hA
    change (F₂.1 * Jᵀ) * (J * A.1 * J)ᵀ = F₁.1 * Jᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hJt]
    calc F₂.1 * J * (J * (A.1ᵀ * J))
        = F₂.1 * (J * J) * A.1ᵀ * J := by simp [Matrix.mul_assoc]
      _ = (F₂.1 * A.1ᵀ) * J := by rw [hJsq, Matrix.mul_one]
      _ = F₁.1 * J := by rw [hF]
  continuous_toFun := (continuous_quotient_mk'.comp (continuous_const_smul (flipOrthoMat k hk))).quotient_lift _

lemma orientedGrReverse_ne_self {k N : ℕ} (hk : 0 < k) (q : OrientedGrassmannian k N) :
    orientedGrReverse k N hk q ≠ q := by
  induction q using Quotient.inductionOn with
  | h F =>
    intro hEq; rcases Quotient.exact hEq with ⟨A, hA⟩
    have hmat : F.1 * A.1ᵀ = F.1 * (flipOrthoMat k hk).1ᵀ := congrArg Subtype.val hA
    have h1 := congrArg (F.1ᵀ * ·) hmat
    simp only [← Matrix.mul_assoc, F.2, Matrix.one_mul] at h1
    have hdet := congrArg Matrix.det h1; have hAdet : A.1.det = 1 := A.2.2
    rw [Matrix.det_transpose, Matrix.det_transpose, hAdet, flipOrthoMat_det] at hdet; norm_num at hdet

/-! ### 2. Block-Diagonal Frame Matrices, Chart Frames, and Gram–Schmidt -/

private def blockDiagFin {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (d + k)) (Fin (d + k)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

private lemma det_blockDiagFin {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin k) (Fin k) ℝ) :
    (blockDiagFin A B).det = A.det * B.det := by
  rw [blockDiagFin, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

/-- Matrix with first `d` columns `T` and last `k` columns `N` in `ℝ^{d+k}`. -/
def frameMatrix {d k : ℕ} (T : Fin d → EuclideanSpace ℝ (Fin (d + k)))
    (N : Fin k → EuclideanSpace ℝ (Fin (d + k))) : Matrix (Fin (d + k)) (Fin (d + k)) ℝ :=
  fun r c ↦ (Fin.addCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin (d + k))) T N c) r

private lemma frameMatrix_mul_blockDiagFin {d k : ℕ}
    (T : Fin d → EuclideanSpace ℝ (Fin (d + k))) (N : Fin k → EuclideanSpace ℝ (Fin (d + k)))
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin k) (Fin k) ℝ) :
    frameMatrix T N * blockDiagFin A B =
      frameMatrix (fun i ↦ ∑ l : Fin d, A l i • T l) (fun j ↦ ∑ m : Fin k, B m j • N m) := by
  ext r c; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective c
  rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [blockDiagFin, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases s with
  | inl i =>
    simp only [frameMatrix, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.addCases_left,
      Fin.addCases_right, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  | inr j =>
    simp only [frameMatrix, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.addCases_left,
      Fin.addCases_right, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- Column `a` of a Stiefel frame `F : Stiefel k N` as a vector in `ℝ^N`. -/
def stiefelCol {k N : ℕ} (F : Stiefel k N) (a : Fin k) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm fun i ↦ F.1 i a

private lemma det_frameMatrix_flip {d k N : ℕ} (hN : d + k ≤ N) (hk : 0 < k)
    (T : Fin d → EuclideanSpace ℝ (Fin (d + k))) (F : Stiefel k N) :
    (frameMatrix T (fun a ↦ projVec hN (stiefelCol (flipOrthoMat k hk • F) a))).det =
      -(frameMatrix T (fun a ↦ projVec hN (stiefelCol F a))).det := by
  have hmul : frameMatrix T (fun a ↦ projVec hN (stiefelCol (flipOrthoMat k hk • F) a)) =
      frameMatrix T (fun a ↦ projVec hN (stiefelCol F a)) * blockDiagFin 1 (flipOrthoMat k hk).1ᵀ := by
    rw [frameMatrix_mul_blockDiagFin]; congr 1
    · funext a; simp [Matrix.one_apply]
    · funext b; ext r
      change (∑ m : Fin k, F.1 ⟨r.1, lt_of_lt_of_le r.2 hN⟩ m * (flipOrthoMat k hk).1 b m) = _
      simp [projVec, stiefelCol, WithLp.ofLp_sum, Finset.sum_apply, Matrix.transpose_apply, mul_comm]
  rw [hmul, Matrix.det_mul, det_blockDiagFin, Matrix.det_one, one_mul, Matrix.det_transpose, flipOrthoMat_det]; ring

/-- Chart tangent frame `T_a(x) = D(e ∘ c⁻¹)(c x)(e_a)` in `ℝ^{d+k}`. -/
def chartTangentFrame {d k : ℕ} {M : Type} [TopologicalSpace M]
    (e : M → EuclideanSpace ℝ (Fin (d + k)))
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) (x : M) (a : Fin d) :
    EuclideanSpace ℝ (Fin (d + k)) :=
  fderiv ℝ (e ∘ c.symm) (c x) (EuclideanSpace.single a 1)

private lemma chartTangentFrame_mem_tangent {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (d + k))} (he : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ e)
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) M) {x : M} (hx : x ∈ c.source) (a : Fin d) :
    chartTangentFrame e c x a ∈ tangentSubspace d e x := by
  have hmd_s : MDifferentiableAt (𝓡 d) (𝓡 d) c.symm (c x) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 d) (n := ∞) (IsManifold.subset_maximalAtlas hc)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hx))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (c x) ((he (c.symm (c x))).mdifferentiableAt (by simp)) hmd_s; rw [mfderiv_eq_fderiv] at hcomp
  have hsub : ∀ {y : M}, y = x → ∀ v : TangentSpace (𝓡 d) y, mfderiv (𝓡 d) (𝓡 (d + k)) e y v ∈ tangentSubspace d e x := by
    rintro _ rfl v; exact ⟨v, rfl⟩
  change fderiv ℝ (e ∘ c.symm) (c x) (EuclideanSpace.single a 1) ∈ tangentSubspace d e x
  rw [hcomp]; exact hsub (c.left_inv hx) _

private lemma chartTangentFrame_change {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (d + k))} (he : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ e)
    {c₁ c₂ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))}
    (hc₁ : c₁ ∈ atlas (EuclideanSpace ℝ (Fin d)) M) (hc₂ : c₂ ∈ atlas (EuclideanSpace ℝ (Fin d)) M)
    {x : M} (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source) :
    let L := fderiv ℝ (c₁.symm.trans c₂) (c₁ x)
    let A := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L.toLinearMap
    ∀ a : Fin d, chartTangentFrame e c₁ x a = ∑ l : Fin d, A l a • chartTangentFrame e c₂ x l := by
  intro L A a
  have hτ_open : IsOpen (c₁.symm.trans c₂).source := (c₁.symm.trans c₂).open_source
  have hx_τ : c₁ x ∈ (c₁.symm.trans c₂).source := ⟨c₁.map_source hx₁, by simp [c₁.left_inv hx₁, hx₂]⟩
  have hτ_cd : ContDiffOn ℝ ∞ (c₁.symm.trans c₂) (c₁.symm.trans c₂).source := by
    simpa [ModelWithCorners.extendCoordChange] using (𝓡 d).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas hc₁) (IsManifold.subset_maximalAtlas hc₂)
  have hτ_diff : HasFDerivAt (c₁.symm.trans c₂) L (c₁ x) := ((hτ_cd.contDiffAt (hτ_open.mem_nhds hx_τ)).differentiableAt (by simp)).hasFDerivAt
  have he₂_diff : HasFDerivAt (e ∘ c₂.symm) (fderiv ℝ (e ∘ c₂.symm) (c₂ x)) (c₂ x) :=
    (((contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hc₂)))).contDiffAt (c₂.open_target.mem_nhds (c₂.map_source hx₂))).differentiableAt (by simp)).hasFDerivAt
  have hcomp_ev : ((e ∘ c₂.symm) ∘ (c₁.symm.trans c₂)) =ᶠ[𝓝 (c₁ x)] (e ∘ c₁.symm) := by
    filter_upwards [hτ_open.mem_nhds hx_τ] with y hy
    have hy2 : c₁.symm y ∈ c₂.source := hy.2; change e (c₂.symm (c₂ (c₁.symm y))) = e (c₁.symm y); rw [c₂.left_inv hy2]
  have hτ_x : (c₁.symm.trans c₂) (c₁ x) = c₂ x := by simp [c₁.left_inv hx₁]
  have hfd : fderiv ℝ (e ∘ c₁.symm) (c₁ x) = (fderiv ℝ (e ∘ c₂.symm) (c₂ x)).comp L := by
    have h1 := (((hτ_x.symm ▸ he₂_diff).comp (c₁ x) hτ_diff).congr_of_eventuallyEq hcomp_ev.symm).fderiv; rwa [hτ_x] at h1
  unfold chartTangentFrame; rw [hfd, ContinuousLinearMap.comp_apply]
  have hdecomp : L (EuclideanSpace.single a 1) = ∑ l : Fin d, A l a • EuclideanSpace.single l 1 := by
    ext l; simp [A, LinearMap.toMatrix_apply, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  rw [hdecomp, map_sum]; exact Finset.sum_congr rfl fun l _ ↦ map_smul _ _ _

/-- Recursive Gram–Schmidt orthonormalization on a `k`-tuple of vectors. -/
private def gsStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) (w : Fin k → E) : ℕ → E
  | j => if hj : j < k then
      let raw := w ⟨j, hj⟩ - ∑ l : Fin j, ⟪gsStep k w l.1, w ⟨j, hj⟩⟫ • gsStep k w l.1; ‖raw‖⁻¹ • raw else 0

private def gsRaw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) (w : Fin k → E) (j : Fin k) : E :=
  w j - ∑ l : Fin j.1, ⟪gsStep k w l.1, w j⟫ • gsStep k w l.1

private lemma gsStep_eq_norm_inv_raw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) (w : Fin k → E) (j : Fin k) : gsStep k w j.1 = ‖gsRaw k w j‖⁻¹ • gsRaw k w j := by rw [gsStep, dif_pos j.2]; rfl

private lemma gsStep_mem_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) (w : Fin k → E) : ∀ j : ℕ, j < k → gsStep k w j ∈ Submodule.span ℝ (w '' {l : Fin k | l.1 ≤ j}) := fun j ↦ by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj; rw [gsStep, dif_pos hj]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨⟨j, hj⟩, Set.mem_ofPred_eq.mpr le_rfl, rfl⟩)
      (Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ ?_))
    have hsub : {m : Fin k | m.1 ≤ l.1} ⊆ {m : Fin k | m.1 ≤ j} := fun m hm ↦ le_trans hm (Nat.le_of_lt l.2)
    exact Submodule.span_mono (Set.image_mono hsub) (ih l.1 l.2 (lt_trans l.2 hj))

private lemma gsRaw_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {w : Fin k → E} (hw : LinearIndependent ℝ w) (j : Fin k) : gsRaw k w j ≠ 0 := fun h0 ↦ by
  have hwj : w j = ∑ l : Fin j.1, ⟪gsStep k w l.1, w j⟫ • gsStep k w l.1 := sub_eq_zero.mp h0
  have hmem : w j ∈ Submodule.span ℝ (w '' {l : Fin k | l ≠ j}) := by
    rw [hwj]; refine Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ ?_
    have hsub : {m : Fin k | m.1 ≤ l.1} ⊆ {m : Fin k | m ≠ j} := fun m hm hEq ↦ Nat.not_lt.mpr hm (hEq ▸ l.2)
    exact Submodule.span_mono (Set.image_mono hsub) (gsStep_mem_span k w l.1 (lt_trans l.2 j.2))
  exact hw.notMem_span_image (show j ∉ {l : Fin k | l ≠ j} from fun h ↦ h rfl) hmem

private lemma gsStep_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {w : Fin k → E} (hw : LinearIndependent ℝ w) : Orthonormal ℝ (fun j : Fin k ↦ gsStep k w j.1) := by
  have hall : ∀ n : ℕ, ∀ (a b : Fin k), a.1 < n → b.1 < n →
      (a = b → ‖gsStep k w a.1‖ = 1) ∧ (a ≠ b → ⟪gsStep k w a.1, gsStep k w b.1⟫ = 0) := fun n ↦ by
    induction n with
    | zero => intro a _ ha; omega
    | succ n ih =>
      intro a b ha hb
      refine ⟨fun _ ↦ by rw [gsStep_eq_norm_inv_raw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (gsRaw_ne_zero hw a))], fun hab ↦ ?_⟩
      suffices hlt : ∀ (i j : Fin k), i.1 < j.1 → j.1 < n + 1 → ⟪gsStep k w i.1, gsStep k w j.1⟫ = 0 by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h; · exact hlt a b h hb
        rw [real_inner_comm]; exact hlt b a h ha
      intro i j hij hj
      rw [gsStep_eq_norm_inv_raw k w j, inner_smul_right, gsRaw, inner_sub_right, inner_sum]
      have hsum : ∑ l : Fin j.1, ⟪gsStep k w i.1, ⟪gsStep k w l.1, w j⟫ • gsStep k w l.1⟫ = ⟪gsStep k w i.1, w j⟫ := by
        rw [Finset.sum_eq_single ⟨i.1, hij⟩]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, (ih i i (by omega) (by omega)).1 rfl]; ring
        · intro l _ hl; have hln : l.1 < n := by have := l.2; omega
          rw [inner_smul_right, (ih i ⟨l.1, lt_trans l.2 j.2⟩ (by omega) hln).2 (fun hEq ↦ hl (Fin.ext (congrArg Fin.val hEq).symm)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, sub_self, mul_zero]
  exact ⟨fun a ↦ (hall k a a a.2 a.2).1 rfl, fun {a b} hab ↦ (hall k a b a.2 b.2).2 hab⟩

private lemma continuousOn_gsStep {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {U : Set X} {w : X → Fin k → E}
    (hw_cont : ∀ a, ContinuousOn (fun x ↦ w x a) U) (hw_li : ∀ x ∈ U, LinearIndependent ℝ (w x)) :
    ∀ j : ℕ, ContinuousOn (fun x ↦ gsStep k (w x) j) U := fun j ↦ by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < k
    · have hraw : ContinuousOn (fun x ↦ gsRaw k (w x) ⟨j, hj⟩) U :=
        (hw_cont ⟨j, hj⟩).sub (continuousOn_finsetSum _ fun l _ ↦ ((ih l.1 l.2).inner (hw_cont ⟨j, hj⟩)).smul (ih l.1 l.2))
      rw [show (fun x ↦ gsStep k (w x) j) = fun x ↦ ‖gsRaw k (w x) ⟨j, hj⟩‖⁻¹ • gsRaw k (w x) ⟨j, hj⟩ from
        funext fun x ↦ gsStep_eq_norm_inv_raw k (w x) ⟨j, hj⟩]
      exact (hraw.norm.inv₀ fun x hx ↦ norm_ne_zero_iff.mpr (gsRaw_ne_zero (hw_li x hx) ⟨j, hj⟩)).smul hraw
    · simpa [gsStep, hj] using continuousOn_const

private lemma det_frameMatrix_gsStep_pos {d k : ℕ}
    {T : Fin d → EuclideanSpace ℝ (Fin (d + k))} {w : Fin k → EuclideanSpace ℝ (Fin (d + k))}
    (hw : LinearIndependent ℝ w) {s : ℝ} (hpos : 0 < s * (frameMatrix T w).det) :
    0 < s * (frameMatrix T (fun j ↦ gsStep k w j.1)).det := by
  let R : Matrix (Fin k) (Fin k) ℝ := fun a b ↦
    if a < b then ⟪gsStep k w a.1, w b⟫ else if a = b then ‖gsRaw k w b‖ else 0
  have hmul : frameMatrix T w = frameMatrix T (fun j ↦ gsStep k w j.1) * blockDiagFin 1 R := by
    rw [frameMatrix_mul_blockDiagFin]; congr 1
    · funext i; simp [Matrix.one_apply]
    · funext b
      have hwb : w b = ‖gsRaw k w b‖ • gsStep k w b.1 + ∑ l : Fin b.1, ⟪gsStep k w l.1, w b⟫ • gsStep k w l.1 := by
        rw [gsStep_eq_norm_inv_raw, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (gsRaw_ne_zero hw b)),
          one_smul, gsRaw, sub_add_cancel]
      rw [hwb, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), show R b b = ‖gsRaw k w b‖ by simp [R]]; congr 1
      have herase : ∑ m ∈ Finset.univ.erase b, R m b • gsStep k w m.1 =
          ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m < b), ⟪gsStep k w m.1, w b⟫ • gsStep k w m.1 := by
        rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.erase b))
          (fun m _ hm ↦ by have hEq : m = b := by by_contra hne; exact hm (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m⟩)
                           simp [hEq])]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hne : m ≠ b := (Finset.mem_erase.mp hm).1; by_cases hlt : m < b <;> simp [R, hlt, hne]
      rw [herase]
      exact Finset.sum_bij (fun (l : Fin b.1) _ ↦ (⟨l.1, lt_trans l.2 b.2⟩ : Fin k))
        (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun m hm ↦ ⟨⟨m.1, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  have hR_tri : R.BlockTriangular id := fun a b hab ↦ by
    have h1 : ¬a < b := not_lt.mpr (le_of_lt hab); have h2 : a ≠ b := ne_of_gt hab; simp [R, h1, h2]
  have hR_pos : 0 < R.det := by
    rw [Matrix.det_of_isUpperTriangular hR_tri]
    exact Finset.prod_pos fun j _ ↦ by simp [R, norm_pos_iff.mpr (gsRaw_ne_zero hw j)]
  rw [hmul, Matrix.det_mul, det_blockDiagFin, Matrix.det_one, one_mul] at hpos
  exact pos_of_mul_pos_left (by linarith : 0 < (s * (frameMatrix T (fun j ↦ gsStep k w j.1)).det) * R.det) hR_pos.le

/-! ### 3. Positive Normal Frames and `orientedAtlasToNormalSO` -/

/-- Pad an orthonormal `k`-frame in `normalSubspace d e x` into `Stiefel k N` (`d + k ≤ N`). -/
def padNormalFrame {d k N : ℕ} (hN : d + k ≤ N)
    (u : Fin k → EuclideanSpace ℝ (Fin (d + k))) (hu : Orthonormal ℝ u) : Stiefel k N :=
  let M : Matrix (Fin N) (Fin k) ℝ := fun i a ↦ padVec hN (u a) i
  ⟨M, by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    have hin : ∑ i : Fin N, padVec hN (u a) i * padVec hN (u b) i = ⟪padVec hN (u a), padVec hN (u b)⟫ := by simp [PiLp.inner_apply, mul_comm]
    change ∑ i : Fin N, padVec hN (u a) i * padVec hN (u b) i = _
    rw [hin, inner_padVec_left, projVec_padVec, orthonormal_iff_ite.mp hu a b]⟩

lemma stiefelToGr_padNormalFrame {d k N : ℕ} (hN : d + k ≤ N) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {e : M → EuclideanSpace ℝ (Fin (d + k))}
    (himm : ∀ x, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e x)) {x : M}
    (u : Fin k → EuclideanSpace ℝ (Fin (d + k))) (hu : Orthonormal ℝ u) (hmem : ∀ a, u a ∈ normalSubspace d e x) :
    stiefelToGr (padNormalFrame hN u hu) = normalGaussMap d e himm hN x := by
  let vN : Fin k → normalSubspace d e x := fun a ↦ ⟨u a, hmem a⟩
  have hv_li : LinearIndependent ℝ vN := hu.linearIndependent.of_comp (normalSubspace d e x).subtype
  have hspan_top : Submodule.span ℝ (Set.range vN) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hv_li, Fintype.card_fin, finrank_normalSubspace (himm x)]; omega)
  apply Subtype.ext; ext i j
  change (∑ a : Fin k, padVec hN (u a) i * padVec hN (u a) j) =
    (padVec hN (normalProj d e x (projVec hN (EuclideanSpace.single j (1 : ℝ))))) i
  have hproj : normalProj d e x (projVec hN (EuclideanSpace.single j 1)) =
      ∑ a : Fin k, ⟪u a, projVec hN (EuclideanSpace.single j 1)⟫ • u a := by
    let y : normalSubspace d e x := ⟨normalProj d e x (projVec hN (EuclideanSpace.single j 1)), normalProj_mem e x _⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan_top ▸ Submodule.mem_top : y ∈ _)
    rw [Finsupp.sum_fintype c (fun a r ↦ r • vN a) (fun _ ↦ zero_smul _ _)] at hc
    have hy_eq : y.1 = ∑ a : Fin k, c a • u a := by simpa [vN, AddSubmonoidClass.coe_finsetSum] using congrArg Subtype.val hc.symm
    have hc_eq : ∀ a, c a = ⟪u a, projVec hN (EuclideanSpace.single j 1)⟫ := fun a ↦ by
      have h1 : ⟪u a, y.1⟫ = c a := by
        rw [hy_eq, inner_sum, Finset.sum_eq_single a]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, hu.1 a]; ring
        · intro b _ hba; rw [inner_smul_right, hu.2 hba.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← h1]; change ⟪u a, normalProj d e x (projVec hN (EuclideanSpace.single j 1))⟫ = _
      rw [real_inner_comm, normalProj, Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr (hmem a), real_inner_comm]
    simpa [hc_eq] using hy_eq
  rw [hproj, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]; congr 1; rw [← inner_padVec_left, EuclideanSpace.inner_single_right]; simp

/-- Predicate that `F : Stiefel k N` is a positively oriented orthonormal normal frame at `x : M`. -/
def IsPosNormalFrame {d k N : ℕ} (hN : d + k ≤ N) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (O : OrientedAtlas (𝓡 d) M) (e : M → EuclideanSpace ℝ (Fin (d + k)))
    (himm : ∀ x, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e x)) (x : M) (F : Stiefel k N) : Prop :=
  stiefelToGr F = normalGaussMap d e himm hN x ∧
  ∀ i, x ∈ (O.chart i).source →
    0 < ((O.sign i : ℤ) : ℝ) * (frameMatrix (chartTangentFrame e (O.chart i) x) (fun a ↦ projVec hN (stiefelCol F a))).det

lemma isPosNormalFrame_of_one_chart {d k N : ℕ} (hN : d + k ≤ N) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (O : OrientedAtlas (𝓡 d) M) {e : M → EuclideanSpace ℝ (Fin (d + k))}
    (he : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ e) (himm : ∀ x, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e x))
    {x : M} {F : Stiefel k N} (hGr : stiefelToGr F = normalGaussMap d e himm hN x) {i₀ : O.ι} (hx₀ : x ∈ (O.chart i₀).source)
    (hpos₀ : 0 < ((O.sign i₀ : ℤ) : ℝ) * (frameMatrix (chartTangentFrame e (O.chart i₀) x) (fun a ↦ projVec hN (stiefelCol F a))).det) :
    IsPosNormalFrame hN O e himm x F := ⟨hGr, fun j hxj ↦ by
  let L := fderiv ℝ ((O.chart j).symm.trans (O.chart i₀)) (O.chart j x)
  let A := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L.toLinearMap
  have hmat : frameMatrix (chartTangentFrame e (O.chart j) x) (fun a ↦ projVec hN (stiefelCol F a)) =
      frameMatrix (chartTangentFrame e (O.chart i₀) x) (fun a ↦ projVec hN (stiefelCol F a)) * blockDiagFin A 1 := by
    rw [frameMatrix_mul_blockDiagFin]; congr 1
    · funext a; exact chartTangentFrame_change he (O.mem_atlas j) (O.mem_atlas i₀) hxj hx₀ a
    · funext b; simp [Matrix.one_apply]
  have hdetA : A.det = (fderivWithin ℝ ((𝓡 d).extendCoordChange (O.chart j) (O.chart i₀)) (Set.range (𝓡 d)) (O.chart j x)).det := by
    rw [LinearMap.det_toMatrix, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]; rfl
  have hori := O.oriented j i₀ (O.chart j x) (by
    simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source,
      OpenPartialHomeomorph.extend_target, OpenPartialHomeomorph.extend_source, mem_inter_iff, mem_preimage]
    exact ⟨⟨(O.chart j).map_source hxj, mem_range_self _⟩, by
      change (O.chart j).symm (O.chart j x) ∈ (O.chart i₀).source; rw [(O.chart j).left_inv hxj]; exact hx₀⟩)
  rw [← hdetA] at hori; rw [hmat, Matrix.det_mul, det_blockDiagFin, Matrix.det_one, mul_one]
  have hsq : ((O.sign i₀ : ℤ) : ℝ) * ((O.sign i₀ : ℤ) : ℝ) = 1 := by rcases Int.units_eq_one_or (O.sign i₀) with h | h <;> simp [h]
  have hmul : (((O.sign j : ℤ) : ℝ) * ((O.sign i₀ : ℤ) : ℝ) * A.det) *
      (((O.sign i₀ : ℤ) : ℝ) * (frameMatrix (chartTangentFrame e (O.chart i₀) x) (fun a ↦ projVec hN (stiefelCol F a))).det) =
      ((O.sign j : ℤ) : ℝ) * ((frameMatrix (chartTangentFrame e (O.chart i₀) x) (fun a ↦ projVec hN (stiefelCol F a))).det * A.det) := by
    calc _ = ((O.sign j : ℤ) : ℝ) * (((O.sign i₀ : ℤ) : ℝ) * ((O.sign i₀ : ℤ) : ℝ)) *
          ((frameMatrix (chartTangentFrame e (O.chart i₀) x) (fun a ↦ projVec hN (stiefelCol F a))).det * A.det) := by ring
      _ = _ := by rw [hsq, mul_one]
  exact hmul ▸ mul_pos hori hpos₀⟩

private lemma exists_isPosNormalFrame {d k N : ℕ} (hN : d + k ≤ N) (hk : 0 < k) {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (O : OrientedAtlas (𝓡 d) M) {e : M → EuclideanSpace ℝ (Fin (d + k))}
    (he : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ e) (himm : ∀ x, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e x)) (x : M) :
    ∃ F : Stiefel k N, IsPosNormalFrame hN O e himm x F := by
  obtain ⟨i, hxi⟩ := O.covers x
  let b0 := stdOrthonormalBasis ℝ (normalSubspace d e x)
  let eqk : Fin k ≃ Fin (Module.finrank ℝ (normalSubspace d e x)) := finCongr (by rw [finrank_normalSubspace (himm x)]; omega)
  let u : Fin k → EuclideanSpace ℝ (Fin (d + k)) := fun a ↦ (b0 (eqk a)).1
  have hu_ortho : Orthonormal ℝ u := orthonormal_iff_ite.mpr fun a b ↦ by
    simpa [u, eqk.injective.eq_iff] using orthonormal_iff_ite.mp b0.orthonormal (eqk a) (eqk b)
  let F0 : Stiefel k N := padNormalFrame hN u hu_ortho
  have hGr0 : stiefelToGr F0 = normalGaussMap d e himm hN x := stiefelToGr_padNormalFrame hN himm u hu_ortho fun a ↦ (b0 (eqk a)).2
  have hcol0 : ∀ a, projVec hN (stiefelCol F0 a) = u a := fun a ↦ by
    ext r; change padVec hN (u a) ⟨r.1, lt_of_lt_of_le r.2 hN⟩ = u a r; rw [padVec_apply_lt hN _ r.2]
  have hdet_ne : (frameMatrix (chartTangentFrame e (O.chart i) x) u).det ≠ 0 := by
    intro h0; obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let vT : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm fun a ↦ v (Fin.castAdd k a)
    let vN : Fin k → ℝ := fun b ↦ v (Fin.natAdd d b)
    have hsum0 : ∑ a : Fin d, vT a • chartTangentFrame e (O.chart i) x a + ∑ b : Fin k, vN b • u b = 0 := by
      ext r; have hr := congrFun hv0 r; rw [Matrix.mulVec, dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type] at hr
      simpa [frameMatrix, vT, vN, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, WithLp.ofLp_sum,
        Finset.sum_apply, PiLp.smul_apply, mul_comm] using hr
    have hT_mem : ∑ a : Fin d, vT a • chartTangentFrame e (O.chart i) x a ∈ tangentSubspace d e x :=
      Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (chartTangentFrame_mem_tangent he (O.mem_atlas i) hxi a)
    have hN_mem : ∑ b : Fin k, vN b • u b ∈ normalSubspace d e x :=
      Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (b0 (eqk b)).2
    have hT0 : ∑ a : Fin d, vT a • chartTangentFrame e (O.chart i) x a = 0 := by
      have hsq := congrArg (⟪∑ a : Fin d, vT a • chartTangentFrame e (O.chart i) x a, ·⟫) hsum0
      rw [inner_add_right, Submodule.inner_right_of_mem_orthogonal hT_mem hN_mem, add_zero, inner_zero_right] at hsq
      exact inner_self_eq_zero.mp hsq
    have hN0 : ∑ b : Fin k, vN b • u b = 0 := by rwa [hT0, zero_add] at hsum0
    have hvN0 : ∀ b, vN b = 0 := fun b ↦ by
      have h := congrArg (⟪u b, ·⟫) hN0; rw [inner_sum, inner_zero_right, Finset.sum_eq_single b] at h
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, hu_ortho.1 b] at h; simpa using h
      · intro c _ hcb; rw [inner_smul_right, hu_ortho.2 hcb.symm, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hmd_s : MDifferentiableAt (𝓡 d) (𝓡 d) (O.chart i).symm (O.chart i x) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 d) (n := ∞) (IsManifold.subset_maximalAtlas (O.mem_atlas i))).contMDiffAt
        ((O.chart i).open_target.mem_nhds ((O.chart i).map_source hxi))).mdifferentiableAt (by simp)
    have hmd_c : MDifferentiableAt (𝓡 d) (𝓡 d) (O.chart i) ((O.chart i).symm (O.chart i x)) := by
      rw [(O.chart i).left_inv hxi]
      exact ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 d) (n := ∞) (IsManifold.subset_maximalAtlas (O.mem_atlas i))).contMDiffAt
        ((O.chart i).open_source.mem_nhds hxi)).mdifferentiableAt (by simp)
    have hcs_inj : Injective (mfderiv (𝓡 d) (𝓡 d) (O.chart i).symm (O.chart i x)) := by
      have hcomp := mfderiv_comp (O.chart i x) hmd_c hmd_s
      have hev : (O.chart i ∘ (O.chart i).symm) =ᶠ[𝓝 (O.chart i x)] id :=
        Filter.eventuallyEq_of_mem ((O.chart i).open_target.mem_nhds ((O.chart i).map_source hxi)) fun y hy ↦ (O.chart i).right_inv hy
      rw [hev.mfderiv_eq, mfderiv_id] at hcomp
      exact fun p q hpq ↦ by
        have hp := DFunLike.congr_fun hcomp p; have hq := DFunLike.congr_fun hcomp q
        change p = mfderiv (𝓡 d) (𝓡 d) (O.chart i) _ (mfderiv (𝓡 d) (𝓡 d) (O.chart i).symm _ p) at hp
        change q = mfderiv (𝓡 d) (𝓡 d) (O.chart i) _ (mfderiv (𝓡 d) (𝓡 d) (O.chart i).symm _ q) at hq
        rw [hp, hq, hpq]
    have hvT_zero : vT = 0 := by
      have hf0 : fderiv ℝ (e ∘ (O.chart i).symm) (O.chart i x) vT = 0 := by
        have hvT_sum : vT = ∑ a : Fin d, vT a • EuclideanSpace.single a (1 : ℝ) := by
          ext r; simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hvT_sum]; rw [map_sum]
        simpa [chartTangentFrame, map_smul] using hT0
      have hcomp := mfderiv_comp (O.chart i x) ((he ((O.chart i).symm (O.chart i x))).mdifferentiableAt (by simp)) hmd_s
      rw [mfderiv_eq_fderiv] at hcomp
      have hf1 := (DFunLike.congr_fun hcomp vT).symm.trans hf0
      have himm' : Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e ((O.chart i).symm (O.chart i x))) := by rw [(O.chart i).left_inv hxi]; exact himm x
      exact hcs_inj (himm' (hf1.trans (map_zero _).symm) |>.trans (map_zero _).symm)
    exact hv_ne (funext fun c ↦ Fin.addCases (motive := fun c ↦ v c = 0)
      (fun a ↦ congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w a) hvT_zero) hvN0 c)
  have hprod_ne : ((O.sign i : ℤ) : ℝ) * (frameMatrix (chartTangentFrame e (O.chart i) x) u).det ≠ 0 :=
    mul_ne_zero (by rcases Int.units_eq_one_or (O.sign i) with h | h <;> simp [h]) hdet_ne
  rcases lt_or_gt_of_ne hprod_ne with hneg | hpos
  · refine ⟨flipOrthoMat k hk • F0, isPosNormalFrame_of_one_chart hN O he himm (by rw [stiefelToGr_smul, hGr0]) hxi ?_⟩
    rw [det_frameMatrix_flip hN hk]; simp only [hcol0]; linarith
  · exact ⟨F0, isPosNormalFrame_of_one_chart hN O he himm hGr0 hxi (by simpa [hcol0] using hpos)⟩

lemma isPosNormalFrame_unique_orbit {d k N : ℕ} (hN : d + k ≤ N) {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (O : OrientedAtlas (𝓡 d) M) {e : M → EuclideanSpace ℝ (Fin (d + k))}
    (himm : ∀ x, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e x)) {x : M} {F₁ F₂ : Stiefel k N}
    (h₁ : IsPosNormalFrame hN O e himm x F₁) (h₂ : IsPosNormalFrame hN O e himm x F₂) :
    (Quotient.mk _ F₁ : OrientedGrassmannian k N) = Quotient.mk _ F₂ := by
  have hP : F₁.1 * F₁.1ᵀ = F₂.1 * F₂.1ᵀ := congrArg Subtype.val (h₁.1.trans h₂.1.symm)
  let Q : Matrix (Fin k) (Fin k) ℝ := F₁.1ᵀ * F₂.1
  have hFQ : F₁.1 * Q = F₂.1 := by
    calc F₁.1 * (F₁.1ᵀ * F₂.1) = (F₁.1 * F₁.1ᵀ) * F₂.1 := (Matrix.mul_assoc _ _ _).symm
      _ = (F₂.1 * F₂.1ᵀ) * F₂.1 := by rw [hP]
      _ = F₂.1 := by rw [Matrix.mul_assoc, F₂.2, Matrix.mul_one]
  have hQ_orth : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = F₂.1ᵀ * (F₁.1 * F₁.1ᵀ) * F₂.1 := by simp [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = F₂.1ᵀ * (F₂.1 * F₂.1ᵀ) * F₂.1 := by rw [hP]
      _ = 1 := by simp [Matrix.mul_assoc, F₂.2]
  obtain ⟨i, hxi⟩ := O.covers x
  have hfm : frameMatrix (chartTangentFrame e (O.chart i) x) (fun a ↦ projVec hN (stiefelCol F₂ a)) =
      frameMatrix (chartTangentFrame e (O.chart i) x) (fun a ↦ projVec hN (stiefelCol F₁ a)) * blockDiagFin 1 Q := by
    rw [frameMatrix_mul_blockDiagFin]; congr 1
    · funext a; simp [Matrix.one_apply]
    · funext b; ext r
      have hcol := congrFun (congrFun hFQ ⟨r.1, lt_of_lt_of_le r.2 hN⟩) b; rw [Matrix.mul_apply] at hcol
      simpa [projVec, stiefelCol, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, mul_comm] using hcol.symm
  have hdetQ_sq : Q.det * Q.det = 1 := by
    have := congrArg Matrix.det hQ_orth; rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have hpos1 := h₁.2 i hxi; have hpos2 := h₂.2 i hxi
  rw [hfm, Matrix.det_mul, det_blockDiagFin, Matrix.det_one, one_mul] at hpos2
  have hdetQ : Q.det = 1 :=
    (mul_self_eq_one_iff.mp hdetQ_sq).resolve_right fun h ↦ by rw [h] at hpos2; linarith
  exact Quotient.sound ⟨⟨Q, (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mpr hQ_orth, hdetQ⟩,
    Subtype.ext (by change F₂.1 * Qᵀ = F₁.1
                    have hQ_r : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp
                      ((Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mpr hQ_orth)
                    rw [← hFQ, Matrix.mul_assoc, hQ_r, Matrix.mul_one])⟩

/-- Bridge 4: Any smooth immersion `e : M → ℝ^{d+k}` (`d + k ≤ N`) of a smooth `d`-manifold with
`O : OrientedAtlas (𝓡 d) M` carries a canonical normal `SO`-structure `M → Gr̃_k(ℝ^N)` orienting
each normal fiber so that `(oriented tangent frame) ⊕ (oriented normal frame)` has positive determinant. -/
def orientedAtlasToNormalSO {d k N : ℕ} (hN : d + k ≤ N) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (O : OrientedAtlas (𝓡 d) M) (e : M → EuclideanSpace ℝ (Fin (d + k)))
    (he : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ e) (himm : ∀ x : M, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e x)) :
    NormalThetaStructure (orientedStructure k N) ⟨normalGaussMap d e himm hN, continuous_normalGaussMap he himm hN⟩ := by
  by_cases hk : 0 < k
  · let liftFun : M → OrientedGrassmannian k N := fun x ↦ Quotient.mk _ (exists_isPosNormalFrame hN hk O he himm x).choose
    have hlift_eq : ∀ x (F : Stiefel k N), IsPosNormalFrame hN O e himm x F → liftFun x = Quotient.mk _ F :=
      fun x F hF ↦ isPosNormalFrame_unique_orbit hN O himm (exists_isPosNormalFrame hN hk O he himm x).choose_spec hF
    have hcont : Continuous liftFun := by
      rw [continuous_iff_continuousAt]; intro x₀
      obtain ⟨i, hxi⟩ := O.covers x₀; obtain ⟨F₀, hF₀⟩ := exists_isPosNormalFrame hN hk O he himm x₀
      let w : M → Fin k → EuclideanSpace ℝ (Fin (d + k)) := fun x a ↦ normalProj d e x (projVec hN (stiefelCol F₀ a))
      have hw_cont : ∀ a, Continuous (fun x ↦ w x a) := fun a ↦ (contMDiff_normalProj he himm).continuous.clm_apply continuous_const
      have hT_cont : ∀ a, ContinuousOn (fun x ↦ chartTangentFrame e (O.chart i) x a) (O.chart i).source := fun a ↦
        (((contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (O.mem_atlas i))))).fderiv_of_isOpen (m := ∞) (O.chart i).open_target
          (by simp)).continuousOn.clm_apply continuousOn_const).comp (O.chart i).continuousOn_toFun (O.chart i).mapsTo
      let D : M → ℝ := fun x ↦ ((O.sign i : ℤ) : ℝ) * (frameMatrix (chartTangentFrame e (O.chart i) x) (w x)).det
      have hD_cont : ContinuousOn D (O.chart i).source :=
        continuousOn_const.mul ((continuous_id.matrix_det).comp_continuousOn
          (continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦ Fin.addCases
            (motive := fun c ↦ ContinuousOn (fun x ↦ frameMatrix (chartTangentFrame e (O.chart i) x) (w x) r c) (O.chart i).source)
            (fun a ↦ by simp only [frameMatrix, Fin.addCases_left]; exact (EuclideanSpace.proj r).continuous.comp_continuousOn (hT_cont a))
            (fun b ↦ by simp only [frameMatrix, Fin.addCases_right]; exact (EuclideanSpace.proj r).continuous.comp_continuousOn (hw_cont b).continuousOn) c))
      have hw₀ : ∀ a, w x₀ a = projVec hN (stiefelCol F₀ a) := fun a ↦ by
        refine normalProj_eq_self ?_
        have h1 : (normalGaussMap d e himm hN x₀).1 *ᵥ stiefelCol F₀ a = (stiefelCol F₀ a : Fin N → ℝ) := by
          rw [← hF₀.1]; change (F₀.1 * F₀.1ᵀ) *ᵥ stiefelCol F₀ a = _; ext r; rw [← Matrix.mulVec_mulVec]
          have h2 : F₀.1ᵀ *ᵥ (stiefelCol F₀ a : Fin N → ℝ) = Pi.single a 1 := by
            ext b; have h := congrFun (congrFun F₀.2 b) a; rw [Matrix.mul_apply, Matrix.one_apply] at h
            simpa [stiefelCol, Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using h
          rw [h2]; simp [stiefelCol, Matrix.mulVec, dotProduct, Pi.single_apply]
        have h2 : padVec hN (normalProj d e x₀ (projVec hN (stiefelCol F₀ a))) = stiefelCol F₀ a := by
          ext r; have := congrFun h1 r; change (normalProjMatrix d e hN x₀ *ᵥ stiefelCol F₀ a) r = _ at this
          rwa [normalProjMatrix_mulVec] at this
        have h3 := congrArg (projVec hN) h2; rw [projVec_padVec] at h3; rw [← h3]; exact normalProj_mem e x₀ _
      have hD₀ : 0 < D x₀ := by simpa [D, show w x₀ = fun a ↦ projVec hN (stiefelCol F₀ a) from funext hw₀] using hF₀.2 i hxi
      let U : Set M := (O.chart i).source ∩ D ⁻¹' Ioi 0
      have hU_open : IsOpen U := hD_cont.isOpen_inter_preimage (O.chart i).open_source isOpen_Ioi
      have hw_li : ∀ x ∈ U, LinearIndependent ℝ (w x) := fun x hx ↦ Fintype.linearIndependent_iff.mpr fun g hg b ↦ by
        have hdet_ne : (frameMatrix (chartTangentFrame e (O.chart i) x) (w x)).det ≠ 0 := fun h0 ↦ by have := hx.2; simp [D, h0] at this
        let v : Fin (d + k) → ℝ := Fin.addCases (motive := fun _ ↦ ℝ) (fun _ ↦ 0) g
        have hv0 : frameMatrix (chartTangentFrame e (O.chart i) x) (w x) *ᵥ v = 0 := by
          ext r; rw [Matrix.mulVec, dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
          simpa [frameMatrix, v, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, WithLp.ofLp_sum,
            Finset.sum_apply, PiLp.smul_apply, mul_comm] using congrArg (fun z : EuclideanSpace ℝ (Fin (d + k)) ↦ z r) hg
        have hv_eq : v = 0 := by by_contra hv_ne; exact hdet_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv0⟩)
        simpa [v] using congrFun hv_eq (Fin.natAdd d b)
      have hStiefel_cont : Continuous (fun x : U ↦ padNormalFrame hN (fun a ↦ gsStep k (w x.1) a.1) (gsStep_orthonormal (hw_li x.1 x.2))) :=
        Continuous.subtype_mk (continuous_pi fun r ↦ continuous_pi fun a : Fin k ↦
          (((EuclideanSpace.proj r).continuous.comp (padVec hN).continuous).comp_continuousOn
            (continuousOn_gsStep (fun b ↦ (hw_cont b).continuousOn) hw_li a.1)).comp_continuous continuous_subtype_val fun x ↦ x.2) _
      have hcont_U : ContinuousOn liftFun U := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine (continuous_quotient_mk'.comp hStiefel_cont).congr fun x ↦ (hlift_eq x.1 _
          (isPosNormalFrame_of_one_chart hN O he himm
            (stiefelToGr_padNormalFrame hN himm _ _ fun a ↦ Submodule.span_le.mpr
              (by rintro _ ⟨l, _, rfl⟩; exact normalProj_mem e x.1 _) (gsStep_mem_span k (w x.1) a.1 a.2)) x.2.1 ?_)).symm
        have hcol : ∀ a, projVec hN (stiefelCol (padNormalFrame hN (fun b ↦ gsStep k (w x.1) b.1)
            (gsStep_orthonormal (hw_li x.1 x.2))) a) = gsStep k (w x.1) a.1 := fun a ↦ by
          ext r; change padVec hN (gsStep k (w x.1) a.1) ⟨r.1, lt_of_lt_of_le r.2 hN⟩ = _; rw [padVec_apply_lt hN _ r.2]
        simp only [hcol]; exact det_frameMatrix_gsStep_pos (hw_li x.1 x.2) x.2.2
      exact hcont_U.continuousAt (hU_open.mem_nhds ⟨hxi, hD₀⟩)
    exact ⟨⟨liftFun, hcont⟩, fun x ↦ (exists_isPosNormalFrame hN hk O he himm x).choose_spec.1⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    let F0 : Stiefel 0 N := ⟨fun _ j ↦ j.elim0, by ext a; exact a.elim0⟩
    refine ⟨ContinuousMap.const M (Quotient.mk _ F0), fun x ↦ Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
    change (0 : ℝ) = (padVec hN (normalProj d e x (projVec hN (EuclideanSpace.single j 1)))) i
    have h0 : normalProj d e x (projVec hN (EuclideanSpace.single j 1)) = 0 := by
      have hmem := normalProj_mem (n := d) e x (projVec hN (EuclideanSpace.single j 1))
      rwa [Submodule.finrank_eq_zero.mp (show Module.finrank ℝ (normalSubspace d e x) = 0 by
        rw [finrank_normalSubspace (himm x)]; omega)] at hmem
    rw [h0, map_zero]; rfl

/-- Characterization of `orientedAtlasToNormalSO` via `IsPosNormalFrame` (`0 < k`). -/
lemma orientedAtlasToNormalSO_lift_eq {d k N : ℕ} (hN : d + k ≤ N) (hk : 0 < k) {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (O : OrientedAtlas (𝓡 d) M) (e : M → EuclideanSpace ℝ (Fin (d + k)))
    (he : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e x)) {x : M} {F : Stiefel k N}
    (hF : IsPosNormalFrame hN O e himm x F) :
    (orientedAtlasToNormalSO hN O e he himm).lift x = Quotient.mk _ F := by
  simp only [orientedAtlasToNormalSO, dif_pos hk]
  exact isPosNormalFrame_unique_orbit hN O himm (exists_isPosNormalFrame hN hk O he himm x).choose_spec hF

/-- Reversing `OrientedAtlas (𝓡 d) M` applies `orientedGrReverse` to the normal `SO`-lift (`0 < k`). -/
theorem orientedAtlasToNormalSO_neg {d k N : ℕ} (hN : d + k ≤ N) (hk : 0 < k) {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (O : OrientedAtlas (𝓡 d) M) (e : M → EuclideanSpace ℝ (Fin (d + k)))
    (he : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) e x)) (x : M) :
    (orientedAtlasToNormalSO hN O.neg e he himm).lift x =
      orientedGrReverse k N hk ((orientedAtlasToNormalSO hN O e he himm).lift x) := by
  let F := (exists_isPosNormalFrame hN hk O he himm x).choose
  have hF : IsPosNormalFrame hN O e himm x F := (exists_isPosNormalFrame hN hk O he himm x).choose_spec
  rw [orientedAtlasToNormalSO_lift_eq hN hk O e he himm hF]
  refine orientedAtlasToNormalSO_lift_eq hN hk O.neg e he himm ⟨by rw [stiefelToGr_smul, hF.1], fun i hxi ↦ ?_⟩
  change 0 < ((-O.sign i : ℤˣ) : ℤ) * (frameMatrix (chartTangentFrame e (O.chart i) x)
    (fun a ↦ projVec hN (stiefelCol (flipOrthoMat k hk • F) a))).det
  rw [det_frameMatrix_flip hN hk]
  have hp := hF.2 i hxi; simp only [Units.val_neg, Int.cast_neg]; linarith

end SymmetryPhysics.Topology.GeometricBordism
