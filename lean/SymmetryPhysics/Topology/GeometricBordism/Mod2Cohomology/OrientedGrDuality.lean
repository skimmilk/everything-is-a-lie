/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.OrientedGrassmannianBundle

/-!
# Orthogonal-Complement Dualities for Oriented Grassmannians and Sphere Bundles

Constructs the `SO(N)`-equivariant homeomorphisms relating complementary oriented Grassmannians
and their tautological unit sphere bundles:

1. **`exists_so_extending_stiefel`:** every orthonormal `m`-frame in `ℝ^N` (`m < N`) extends to
   an element of `SO(N)`.
2. **`orientedGrPerpHomeo`:** canonical homeomorphism
   `OrientedGrassmannian m N ≃ₜ OrientedGrassmannian (N - m) N` (`1 ≤ m < N`).
3. **`orientedSphereBundleDualHomeo`:** canonical homeomorphism
   `S(γ_k over Gr̃_k(ℝ^N)) ≃ₜ S(γ_{N - k + 1} over Gr̃_{N - k + 1}(ℝ^N))` (`2 ≤ k < N`).
-/

noncomputable section

open Matrix FiberBundle Topology Metric Set Function
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.RationalTopology

open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Thom

/-! ### 1. Extending Stiefel Frames to `SO(N)` and Orthogonal Block Splitting -/

section SOHelpers

private def subCols {m N : ℕ} (ι : Fin m ↪ Fin N) (Q : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    Stiefel m N :=
  ⟨fun i j => Q.1 i (ι j), by
    ext a b
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp Q.2.1) (ι a)) (ι b)
    change (∑ j : Fin N, Q.1 j (ι a) * Q.1 j (ι b)) = (1 : Matrix (Fin m) (Fin m) ℝ) a b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ι.injective.eq_iff] using h⟩

private lemma continuous_subCols {m N : ℕ} (ι : Fin m ↪ Fin N) :
    Continuous (subCols ι : Matrix.specialOrthogonalGroup (Fin N) ℝ → Stiefel m N) :=
  Continuous.subtype_mk
    (continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply (ι j)).comp ((continuous_apply i).comp
        (continuous_subtype_val : Continuous (fun Q : Matrix.specialOrthogonalGroup (Fin N) ℝ => Q.1)))) _

private def flipColMat {N : ℕ} (c₀ : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun c => if c = c₀ then (-1 : ℝ) else 1
private lemma flipColMat_orth {N : ℕ} (c₀ : Fin N) : flipColMat c₀ ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j
  simp only [flipColMat, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> norm_num
private lemma flipColMat_det {N : ℕ} (c₀ : Fin N) : (flipColMat c₀).det = -1 := by
  rw [flipColMat, Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀),
    if_pos rfl, Finset.prod_eq_one fun i hi => if_neg (Finset.mem_erase.mp hi).1, mul_one]

/-- Every orthonormal `m`-frame in `ℝ^N` (`m < N`) extends to a matrix in `SO(N)`. -/
theorem exists_so_extending_stiefel {m N : ℕ} (hm : m < N) (F : Stiefel m N) :
    ∃ Q : Matrix.specialOrthogonalGroup (Fin N) ℝ,
      ∀ (i : Fin N) (j : Fin m), Q.1 i ⟨j.1, lt_trans j.2 hm⟩ = F.1 i j := by
  let cols : Fin m → EuclideanSpace ℝ (Fin N) :=
    fun j => (EuclideanSpace.equiv (Fin N) ℝ).symm fun i => F.1 i j
  have horth : Orthonormal ℝ cols := by
    rw [orthonormal_iff_ite]; intro a b
    have h := congrFun (congrFun F.2 a) b
    rw [PiLp.inner_apply]
    simpa [cols, RCLike.inner_apply, conj_trivial, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, mul_comm] using h
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (Set.range cols)
  have hdimW : Module.finrank ℝ W = m := by simpa [W] using finrank_span_eq_card horth.linearIndependent
  have hdimP : Module.finrank ℝ Wᗮ = N - m := by
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    rw [hdimW, finrank_euclideanSpace_fin] at hadd; omega
  let b : OrthonormalBasis (Fin (N - m)) ℝ Wᗮ := (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hdimP)
  let e : Fin m ⊕ Fin (N - m) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm.le))
  let Q₀ : Matrix (Fin N) (Fin N) ℝ := fun i c =>
    match e.symm c with | Sum.inl j => F.1 i j | Sum.inr r => (b r).1.ofLp i
  have hQ₀_orth : Q₀ ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; ext c₁ c₂
    have heq : c₁ = c₂ ↔ e.symm c₁ = e.symm c₂ := e.symm.injective.eq_iff.symm
    change (∑ i : Fin N, Q₀ i c₁ * Q₀ i c₂) = (1 : Matrix (Fin N) (Fin N) ℝ) c₁ c₂
    simp only [Matrix.one_apply, heq, Q₀]
    cases hc₁ : e.symm c₁ with
    | inl j₁ =>
      cases hc₂ : e.symm c₂ with
      | inl j₂ =>
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using congrFun (congrFun F.2 j₁) j₂
      | inr r₂ =>
        have h0 : inner ℝ (cols j₁) (b r₂).1 = 0 := (b r₂).2 (cols j₁) (Submodule.subset_span ⟨j₁, rfl⟩)
        rw [PiLp.inner_apply] at h0
        simpa [cols, RCLike.inner_apply, conj_trivial, mul_comm] using h0
    | inr r₁ =>
      cases hc₂ : e.symm c₂ with
      | inl j₂ =>
        have h0 : inner ℝ (cols j₂) (b r₁).1 = 0 := (b r₁).2 (cols j₂) (Submodule.subset_span ⟨j₂, rfl⟩)
        rw [PiLp.inner_apply] at h0
        simpa [cols, RCLike.inner_apply, conj_trivial] using h0
      | inr r₂ =>
        have hb := (orthonormal_iff_ite.mp b.orthonormal) r₁ r₂
        change inner ℝ (b r₁).1 (b r₂).1 = _ at hb
        rw [PiLp.inner_apply] at hb; simp only [RCLike.inner_apply, conj_trivial] at hb
        dsimp only; simp only [Sum.inr.injEq]; rw [← hb]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hdet_sq : Q₀.det ^ 2 = 1 := by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' _ _).mp hQ₀_orth)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h; exact h
  have hfirst : ∀ (i : Fin N) (j : Fin m), Q₀ i ⟨j.1, lt_trans j.2 hm⟩ = F.1 i j := fun i j => by
    have he : e.symm ⟨j.1, lt_trans j.2 hm⟩ = Sum.inl j := by
      apply e.injective; simp only [Equiv.apply_symm_apply]; ext; simp [e]
    simp [Q₀, he]
  rcases sq_eq_one_iff.mp hdet_sq with hpos | hneg
  · exact ⟨⟨Q₀, hQ₀_orth, hpos⟩, hfirst⟩
  · let cLast : Fin N := ⟨N - 1, by omega⟩
    let Q₁ : Matrix (Fin N) (Fin N) ℝ := Q₀ * flipColMat cLast
    refine ⟨⟨Q₁, Submonoid.mul_mem _ hQ₀_orth (flipColMat_orth cLast), by
      change Q₁.det = 1; rw [Matrix.det_mul, hneg, flipColMat_det]; norm_num⟩, fun i j => ?_⟩
    have hne : (⟨j.1, lt_trans j.2 hm⟩ : Fin N) ≠ cLast := fun h => by
      have := congrArg Fin.val h; dsimp [cLast] at this; omega
    simp [Q₁, flipColMat, Matrix.mul_diagonal, hne, hfirst i j]

private lemma so_block_split {p q N : ℕ} (e : Fin p ⊕ Fin q ≃ Fin N)
    (M : Matrix.specialOrthogonalGroup (Fin N) ℝ) (A : Matrix.specialOrthogonalGroup (Fin p) ℝ)
    (hA : ∀ i j : Fin p, M.1 (e (Sum.inl i)) (e (Sum.inl j)) = A.1 i j) :
    (∀ r c, M.1 (e (Sum.inr r)) (e (Sum.inl c)) = 0) ∧
    (∀ c r, M.1 (e (Sum.inl c)) (e (Sum.inr r)) = 0) ∧
    (fun r s : Fin q => M.1 (e (Sum.inr r)) (e (Sum.inr s))) ∈ Matrix.specialOrthogonalGroup (Fin q) ℝ := by
  have hM1 : M.1ᵀ * M.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp M.2.1
  have hM2 : M.1 * M.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp M.2.1
  have hA1 : A.1ᵀ * A.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp A.2.1
  have hA2 : A.1 * A.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp A.2.1
  have h21 : ∀ r c, M.1 (e (Sum.inr r)) (e (Sum.inl c)) = 0 := fun r c => by
    have hcol := congrFun (congrFun hM1 (e (Sum.inl c))) (e (Sum.inl c))
    have hAcol := congrFun (congrFun hA1 c) c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hcol hAcol
    rw [← e.sum_comp, Fintype.sum_sum_type] at hcol
    have h1 : ∑ i : Fin p, M.1 (e (Sum.inl i)) (e (Sum.inl c)) * M.1 (e (Sum.inl i)) (e (Sum.inl c)) = 1 := by
      simpa [hA] using hAcol
    have h0 : ∑ r' : Fin q, M.1 (e (Sum.inr r')) (e (Sum.inl c)) ^ 2 = 0 := by
      have : ∑ r' : Fin q, M.1 (e (Sum.inr r')) (e (Sum.inl c)) * M.1 (e (Sum.inr r')) (e (Sum.inl c)) = 0 := by
        linarith
      simpa [sq] using this
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0 r (Finset.mem_univ r))
  have h12 : ∀ c r, M.1 (e (Sum.inl c)) (e (Sum.inr r)) = 0 := fun c r => by
    have hrow := congrFun (congrFun hM2 (e (Sum.inl c))) (e (Sum.inl c))
    have hArow := congrFun (congrFun hA2 c) c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hrow hArow
    rw [← e.sum_comp, Fintype.sum_sum_type] at hrow
    have h1 : ∑ j : Fin p, M.1 (e (Sum.inl c)) (e (Sum.inl j)) * M.1 (e (Sum.inl c)) (e (Sum.inl j)) = 1 := by
      simpa [hA] using hArow
    have h0 : ∑ r' : Fin q, M.1 (e (Sum.inl c)) (e (Sum.inr r')) ^ 2 = 0 := by
      have : ∑ r' : Fin q, M.1 (e (Sum.inl c)) (e (Sum.inr r')) * M.1 (e (Sum.inl c)) (e (Sum.inr r')) = 0 := by
        linarith
      simpa [sq] using this
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0 r (Finset.mem_univ r))
  let B : Matrix (Fin q) (Fin q) ℝ := fun r s => M.1 (e (Sum.inr r)) (e (Sum.inr s))
  have hBorth : B ∈ Matrix.orthogonalGroup (Fin q) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; ext r s
    have h := congrFun (congrFun hM1 (e (Sum.inr r))) (e (Sum.inr s))
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, e.injective.eq_iff] at h ⊢
    rw [← e.sum_comp, Fintype.sum_sum_type] at h
    simpa [B, h12] using h
  have hBdet : B.det = 1 := by
    have hsub : M.1.submatrix e e = Matrix.fromBlocks A.1 0 0 B := by
      ext (i | r) (j | s) <;> simp [Matrix.submatrix_apply, Matrix.fromBlocks, hA, h12, h21, B]
    have hdetM : M.1.det = 1 := M.2.2
    have hdetA : A.1.det = 1 := A.2.2
    have h1 : (M.1.submatrix e e).det = M.1.det := Matrix.det_reindex_self e.symm M.1
    rw [hsub, Matrix.det_fromBlocks_zero₁₂, hdetM, hdetA, one_mul] at h1; exact h1
  exact ⟨h21, h12, hBorth, hBdet⟩

private lemma subCols_inl_rel_imp_inr {p q N : ℕ} (e : Fin p ⊕ Fin q ≃ Fin N)
    {Q₁ Q₂ : Matrix.specialOrthogonalGroup (Fin N) ℝ}
    (h : MulAction.orbitRel (Matrix.specialOrthogonalGroup (Fin p) ℝ) (Stiefel p N)
      (subCols (Function.Embedding.inl.trans e.toEmbedding) Q₁)
      (subCols (Function.Embedding.inl.trans e.toEmbedding) Q₂)) :
    MulAction.orbitRel (Matrix.specialOrthogonalGroup (Fin q) ℝ) (Stiefel q N)
      (subCols (Function.Embedding.inr.trans e.toEmbedding) Q₁)
      (subCols (Function.Embedding.inr.trans e.toEmbedding) Q₂) := by
  rcases h with ⟨A, hAeq⟩
  let M : Matrix.specialOrthogonalGroup (Fin N) ℝ := Q₂⁻¹ * Q₁
  have hMA : ∀ i j : Fin p,
      M.1 (e (Sum.inl i)) (e (Sum.inl j)) = (A⁻¹ : Matrix.specialOrthogonalGroup (Fin p) ℝ).1 i j := by
    intro i j
    have hcol : ∀ k : Fin N, Q₁.1 k (e (Sum.inl j)) = ∑ a : Fin p, Q₂.1 k (e (Sum.inl a)) * A.1 j a := fun k => by
      have h1 : ((subCols (Function.Embedding.inl.trans e.toEmbedding) Q₂).1 * A.1ᵀ) k j = Q₁.1 k (e (Sum.inl j)) :=
        congrFun (congrFun (congrArg Subtype.val hAeq) k) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at h1; exact h1.symm
    change (Q₂.1ᵀ * Q₁.1) (e (Sum.inl i)) (e (Sum.inl j)) = A.1ᵀ i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hcol]
    have horth : ∀ a : Fin p, ∑ k : Fin N, Q₂.1 k (e (Sum.inl i)) * Q₂.1 k (e (Sum.inl a)) = if i = a then 1 else 0 := fun a => by
      have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp Q₂.2.1) (e (Sum.inl i))) (e (Sum.inl a))
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, e.injective.eq_iff] using h
    calc ∑ k : Fin N, Q₂.1 k (e (Sum.inl i)) * ∑ a : Fin p, Q₂.1 k (e (Sum.inl a)) * A.1 j a
        = ∑ a : Fin p, (∑ k : Fin N, Q₂.1 k (e (Sum.inl i)) * Q₂.1 k (e (Sum.inl a))) * A.1 j a := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
      _ = ∑ a : Fin p, (if i = a then 1 else 0) * A.1 j a := Finset.sum_congr rfl fun a _ => by rw [horth a]
      _ = A.1 j i := by simp
  obtain ⟨_, h12, hB⟩ := so_block_split e M A⁻¹ hMA
  let B : Matrix.specialOrthogonalGroup (Fin q) ℝ := ⟨fun r s => M.1 (e (Sum.inr r)) (e (Sum.inr s)), hB⟩
  refine ⟨B⁻¹, Subtype.ext ?_⟩
  ext k s
  have hQ1 : Q₁.1 = Q₂.1 * M.1 := (congrArg Subtype.val (mul_inv_cancel_left Q₂ Q₁)).symm
  change (∑ r : Fin q, Q₂.1 k (e (Sum.inr r)) * (B⁻¹ : Matrix.specialOrthogonalGroup (Fin q) ℝ).1 s r) = Q₁.1 k (e (Sum.inr s))
  rw [hQ1, Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [h12, mul_zero, Finset.sum_const_zero, zero_add]; rfl

private lemma subCols_inl_rel_iff_inr {p q N : ℕ} (e : Fin p ⊕ Fin q ≃ Fin N)
    (Q₁ Q₂ : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    MulAction.orbitRel (Matrix.specialOrthogonalGroup (Fin p) ℝ) (Stiefel p N)
      (subCols (Function.Embedding.inl.trans e.toEmbedding) Q₁)
      (subCols (Function.Embedding.inl.trans e.toEmbedding) Q₂) ↔
    MulAction.orbitRel (Matrix.specialOrthogonalGroup (Fin q) ℝ) (Stiefel q N)
      (subCols (Function.Embedding.inr.trans e.toEmbedding) Q₁)
      (subCols (Function.Embedding.inr.trans e.toEmbedding) Q₂) :=
  ⟨subCols_inl_rel_imp_inr e, fun h => subCols_inl_rel_imp_inr ((Equiv.sumComm _ _).trans e) h⟩

private lemma perm_so_exists {N : ℕ} (σ : Equiv.Perm (Fin N)) (c₀ : Fin N)
    (Q : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    ∃ Q' : Matrix.specialOrthogonalGroup (Fin N) ℝ, ∀ (i c : Fin N), c ≠ c₀ → Q'.1 i c = Q.1 i (σ c) := by
  let P : Matrix (Fin N) (Fin N) ℝ := fun i c => Q.1 i (σ c)
  have hPorth : P ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; ext a b
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp Q.2.1) (σ a)) (σ b)
    change (∑ i : Fin N, Q.1 i (σ a) * Q.1 i (σ b)) = (1 : Matrix (Fin N) (Fin N) ℝ) a b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, σ.injective.eq_iff] using h
  have hdet_sq : P.det ^ 2 = 1 := by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' _ _).mp hPorth)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h; exact h
  rcases sq_eq_one_iff.mp hdet_sq with hpos | hneg
  · exact ⟨⟨P, hPorth, hpos⟩, fun _ _ _ => rfl⟩
  · refine ⟨⟨P * flipColMat c₀, Submonoid.mul_mem _ hPorth (flipColMat_orth c₀), by
      change (P * flipColMat c₀).det = 1
      rw [Matrix.det_mul, hneg, flipColMat_det]; norm_num⟩, fun i c hc => by
      change (P * flipColMat c₀) i c = P i c
      rw [flipColMat, Matrix.mul_diagonal]; simp [hc]⟩

private def homeoOfCommonQuotient {X Y Z : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    (πL : X → Y) (πR : X → Z) (hL : Continuous πL) (hR : Continuous πR)
    (hL_surj : Function.Surjective πL) (hR_surj : Function.Surjective πR)
    (hrel : ∀ x₁ x₂, πL x₁ = πL x₂ ↔ πR x₁ = πR x₂) : Y ≃ₜ Z := by
  let fwd : Y → Z := fun y => πR (hL_surj y).choose
  have hfwd_eq : ∀ x, fwd (πL x) = πR x := fun x => (hrel _ x).mp (hL_surj (πL x)).choose_spec
  have hfwd_bij : Function.Bijective fwd := by
    refine ⟨fun y₁ y₂ h => ?_, fun z => by obtain ⟨x, rfl⟩ := hR_surj z; exact ⟨πL x, hfwd_eq x⟩⟩
    obtain ⟨x₁, rfl⟩ := hL_surj y₁; obtain ⟨x₂, rfl⟩ := hL_surj y₂
    rw [hfwd_eq, hfwd_eq] at h; exact (hrel x₁ x₂).mpr h
  have hquot : Topology.IsQuotientMap πL := hL.isClosedMap.isQuotientMap hL hL_surj
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fwd hfwd_bij)
    (hquot.continuous_iff.mpr (by simpa [Function.comp_def, hfwd_eq] using hR))

end SOHelpers

/-! ### 2. Complementary Oriented Grassmannian Homeomorphism `Gr̃_m(ℝ^N) ≃ₜ Gr̃_{N - m}(ℝ^N)` -/

/-- Canonical orthogonal-complement homeomorphism `Gr̃_m(ℝ^N) ≃ₜ Gr̃_{N - m}(ℝ^N)` (`1 ≤ m < N`). -/
def orientedGrPerpHomeo {m N : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) :
    OrientedGrassmannian m N ≃ₜ OrientedGrassmannian (N - m) N := by
  let e : Fin m ⊕ Fin (N - m) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmN.le))
  let ιL : Fin m ↪ Fin N := Function.Embedding.inl.trans e.toEmbedding
  let ιR : Fin (N - m) ↪ Fin N := Function.Embedding.inr.trans e.toEmbedding
  let πL : Matrix.specialOrthogonalGroup (Fin N) ℝ → OrientedGrassmannian m N := fun Q => Quotient.mk _ (subCols ιL Q)
  let πR : Matrix.specialOrthogonalGroup (Fin N) ℝ → OrientedGrassmannian (N - m) N := fun Q => Quotient.mk _ (subCols ιR Q)
  have hπL_cont : Continuous πL := continuous_quotient_mk'.comp (continuous_subCols ιL)
  have hπR_cont : Continuous πR := continuous_quotient_mk'.comp (continuous_subCols ιR)
  have hπL_surj : Function.Surjective πL := fun q => by
    obtain ⟨F, rfl⟩ := Quotient.exists_rep q
    obtain ⟨Q, hQ⟩ := exists_so_extending_stiefel hmN F
    exact ⟨Q, congrArg (Quotient.mk _) (Subtype.ext (by ext i j; exact hQ i j))⟩
  have hrel : ∀ Q₁ Q₂, πL Q₁ = πL Q₂ ↔ πR Q₁ = πR Q₂ := fun Q₁ Q₂ =>
    let h := subCols_inl_rel_iff_inr e Q₁ Q₂
    ⟨fun h1 => Quotient.sound (h.mp (Quotient.exact h1)), fun h2 => Quotient.sound (h.mpr (Quotient.exact h2))⟩
  have hπR_surj : Function.Surjective πR := fun q => by
    obtain ⟨F, rfl⟩ := Quotient.exists_rep q
    obtain ⟨Q, hQ⟩ := exists_so_extending_stiefel (by omega : N - m < N) F
    let e' : Fin (N - m) ⊕ Fin m ≃ Fin N := finSumFinEquiv.trans (finCongr (by omega))
    let σ : Equiv.Perm (Fin N) := e.symm.trans ((Equiv.sumComm _ _).trans e')
    obtain ⟨Q', hQ'⟩ := perm_so_exists σ (e (Sum.inl ⟨0, hm1⟩)) Q
    refine ⟨Q', congrArg (Quotient.mk _) (Subtype.ext ?_)⟩
    ext i r
    have hne : ιR r ≠ e (Sum.inl ⟨0, hm1⟩) := fun h => Sum.inr_ne_inl (e.injective h)
    have hσ : σ (ιR r) = ⟨r.1, by omega⟩ := by ext; simp [σ, ιR, e']
    change Q'.1 i (ιR r) = F.1 i r
    rw [hQ' i (ιR r) hne, hσ]; exact hQ i r
  exact homeoOfCommonQuotient πL πR hπL_cont hπR_cont hπL_surj hπR_surj hrel

/-! ### 3. Dual Unit Sphere Bundle Homeomorphism `S(γ_k) ≃ₜ S(γ_{N - k + 1})` -/

private lemma compact_orientedSphereBundle (k N : ℕ) :
    CompactSpace (SphereBundle (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle) := by
  let Pset : Set ((orientedStructure k N).B × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    fun p => ((orientedStructure k N).map p.1).1 *ᵥ p.2.1.ofLp = p.2.1.ofLp
  have : CompactSpace (orientedStructure k N).B := instCompactSpaceOrientedGrassmannian k N
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcl : IsClosed Pset :=
    isClosed_eq (continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
      (((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_grassmannian_val.comp (orientedStructure k N).map.continuous))).comp continuous_fst).mul
        ((EuclideanSpace.proj j).continuous.comp (continuous_subtype_val.comp continuous_snd)))
      (continuous_pi fun i => (EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp continuous_snd))
  have : CompactSpace ↥Pset := isCompact_iff_compactSpace.mp hcl.isCompact
  let eP : SphereBundle (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle ≃ₜ ↥Pset :=
    { toFun := fun s => ⟨(s.1.1, ⟨s.1.2.1, by rw [Metric.mem_sphere, dist_zero_right]; exact s.2⟩), s.1.2.2⟩
      invFun := fun p => ⟨Bundle.TotalSpace.mk' _ p.1.1 ⟨p.1.2.1, p.2⟩, by rw [← dist_zero_right]; exact Metric.mem_sphere.mp p.1.2.2⟩
      left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl, right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl
      continuous_toFun := by
        refine Continuous.subtype_mk (((FiberBundle.continuous_proj _ _).comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk (continuous_snd.comp ((isInducing_tautEmbed k N).continuous.comp
            ((Pullback.continuous_lift _ _ _).comp continuous_subtype_val))) _)) _
      continuous_invFun := continuous_induced_rng.mpr ((inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.mpr
        ((continuous_fst.comp continuous_subtype_val).prodMk ((isInducing_tautEmbed k N).continuous_iff.mpr
          (((orientedStructure k N).map.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))))) }
  exact eP.symm.compactSpace

private lemma t2_orientedSphereBundle (k N : ℕ) :
    T2Space (SphereBundle (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle) := by
  have hemb : Topology.IsEmbedding (Bundle.pullbackTotalSpaceEmbedding
      (F := EuclideanSpace ℝ (Fin k)) (E := TautFiber k N) (orientedStructure k N).map) :=
    ⟨inducing_pullbackTotalSpaceEmbedding _ _ _, fun ⟨b₁, v₁⟩ ⟨b₂, v₂⟩ h => by
      have hb : b₁ = b₂ := congrArg Prod.fst h; subst hb
      exact Bundle.TotalSpace.ext rfl (Bundle.TotalSpace.mk.inj (congrArg Prod.snd h)).2⟩
  have : T2Space (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle) := hemb.t2Space
  infer_instance

private def soToSphere {k N : ℕ} (hk : 1 ≤ k) (ι : Fin k ↪ Fin N)
    (Q : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    SphereBundle (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle :=
  let F := subCols ι Q
  let v : EuclideanSpace ℝ (Fin N) := (EuclideanSpace.equiv (Fin N) ℝ).symm fun i => Q.1 i (ι ⟨0, hk⟩)
  ⟨Bundle.TotalSpace.mk' _ (Quotient.mk _ F : (orientedStructure k N).B) ⟨v, by
    change (F.1 * F.1ᵀ) *ᵥ v.ofLp = v.ofLp
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, v]
    have hFTv : ∀ a : Fin k, ∑ j : Fin N, F.1 j a * Q.1 j (ι ⟨0, hk⟩) = if a = ⟨0, hk⟩ then 1 else 0 := fun a => by
      have h := congrFun (congrFun F.2 a) ⟨0, hk⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h; exact h
    calc ∑ j : Fin N, (∑ a : Fin k, F.1 i a * F.1 j a) * Q.1 j (ι ⟨0, hk⟩)
        = ∑ a : Fin k, F.1 i a * ∑ j : Fin N, F.1 j a * Q.1 j (ι ⟨0, hk⟩) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
      _ = ∑ a : Fin k, F.1 i a * (if a = ⟨0, hk⟩ then 1 else 0) := Finset.sum_congr rfl fun a _ => by rw [hFTv a]
      _ = Q.1 i (ι ⟨0, hk⟩) := by simp [F, subCols]⟩, by
    change ‖v‖ = 1
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp Q.2.1) (ι ⟨0, hk⟩)) (ι ⟨0, hk⟩)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
      simpa [v, Real.norm_eq_abs, sq_abs, sq] using h
    nlinarith [norm_nonneg v]⟩

private lemma continuous_soToSphere {k N : ℕ} (hk : 1 ≤ k) (ι : Fin k ↪ Fin N) :
    Continuous (soToSphere hk ι) := by
  refine Continuous.subtype_mk ((inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.mpr ?_) _
  refine (continuous_quotient_mk'.comp (continuous_subCols ι)).prodMk ((isInducing_tautEmbed k N).continuous_iff.mpr ?_)
  refine ((orientedStructure k N).map.continuous.comp (continuous_quotient_mk'.comp (continuous_subCols ι))).prodMk ?_
  exact (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp
    (continuous_pi fun i => (continuous_apply (ι ⟨0, hk⟩)).comp ((continuous_apply i).comp
      (continuous_subtype_val : Continuous (fun Q : Matrix.specialOrthogonalGroup (Fin N) ℝ => Q.1))))

private lemma soToSphere_surj {k N : ℕ} (hk : 2 ≤ k) (hkN : k < N) :
    Function.Surjective (soToSphere (by omega : 1 ≤ k)
      ⟨fun j : Fin k => ⟨j.1, lt_trans j.2 hkN⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩) := by
  intro ⟨⟨q, ⟨v, hvP⟩⟩, hv1⟩
  obtain ⟨F, rfl⟩ := Quotient.exists_rep (q : OrientedGrassmannian k N)
  let u : Stiefel 1 k := ⟨fun i _ => (F.1ᵀ *ᵥ v.ofLp) i, by
    ext a b; fin_cases a; fin_cases b
    have hP : (F.1 * F.1ᵀ) *ᵥ v.ofLp = v.ofLp := hvP
    have hsq : ∑ i : Fin N, v.ofLp i * v.ofLp i = 1 := by
      have h1 := congrArg (· ^ 2) hv1; change ‖v‖ ^ 2 = 1 ^ 2 at h1
      rw [EuclideanSpace.norm_sq_eq, one_pow] at h1; simpa [Real.norm_eq_abs, sq_abs, sq] using h1
    change ∑ a : Fin k, (F.1ᵀ *ᵥ v.ofLp) a * (F.1ᵀ *ᵥ v.ofLp) a = 1
    have hdot : dotProduct (F.1ᵀ *ᵥ v.ofLp) (F.1ᵀ *ᵥ v.ofLp) = dotProduct v.ofLp ((F.1 * F.1ᵀ) *ᵥ v.ofLp) := by
      rw [dotProduct_mulVec, vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
    rw [hP] at hdot
    simpa [dotProduct] using hdot.trans hsq⟩
  obtain ⟨R, hR⟩ := exists_so_extending_stiefel (by omega : 1 < k) u
  let F' : Stiefel k N := R⁻¹ • F
  obtain ⟨Q, hQ⟩ := exists_so_extending_stiefel hkN F'
  let ι0 : Fin k ↪ Fin N := ⟨fun j => ⟨j.1, lt_trans j.2 hkN⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hsub : subCols ι0 Q = F' := Subtype.ext (by ext i j; exact hQ i j)
  have hqeq : (Quotient.mk _ (subCols ι0 Q) : (orientedStructure k N).B) = Quotient.mk _ F := by
    rw [hsub]; exact Quotient.sound ⟨R⁻¹, rfl⟩
  have hveq : ((EuclideanSpace.equiv (Fin N) ℝ).symm fun i => Q.1 i (ι0 ⟨0, by omega⟩)) = v := by
    apply PiLp.ext; intro i
    change Q.1 i ⟨0, by omega⟩ = v.ofLp i
    rw [show (⟨0, by omega⟩ : Fin N) = ⟨(⟨0, by omega⟩ : Fin k).1, lt_trans (⟨0, by omega⟩ : Fin k).2 hkN⟩ from rfl, hQ i ⟨0, by omega⟩]
    change (F.1 * (R⁻¹ : Matrix.specialOrthogonalGroup (Fin k) ℝ).1ᵀ) i ⟨0, by omega⟩ = v.ofLp i
    have hR0 : ∀ a : Fin k, (R⁻¹ : Matrix.specialOrthogonalGroup (Fin k) ℝ).1ᵀ a ⟨0, by omega⟩ = (F.1ᵀ *ᵥ v.ofLp) a :=
      fun a => by change R.1 a ⟨0, by omega⟩ = (F.1ᵀ *ᵥ v.ofLp) a; exact hR a 0
    have hP : (F.1 *ᵥ (F.1ᵀ *ᵥ v.ofLp)) i = v.ofLp i := by rw [Matrix.mulVec_mulVec]; exact congrFun hvP i
    rw [Matrix.mul_apply]; simp_rw [hR0]; exact hP
  have htot : ∀ {P₁ P₂ : Grassmannian k N} (hP : P₁ = P₂) (w₁ : TautFiber k N P₁) (w₂ : TautFiber k N P₂),
      w₁.1 = w₂.1 → HEq w₁ w₂ := by rintro _ _ rfl _ _ hw; exact heq_of_eq (Subtype.ext hw)
  exact ⟨Q, Subtype.ext (Bundle.TotalSpace.ext hqeq (htot (congrArg (orientedStructure k N).map hqeq) _ _ hveq))⟩

private lemma soToSphere_eq_iff {m N : ℕ} (hm : 1 ≤ m) (ι : Fin m ↪ Fin N)
    (Q₁ Q₂ : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    soToSphere hm ι Q₁ = soToSphere hm ι Q₂ ↔
    (∀ i : Fin N, Q₁.1 i (ι ⟨0, hm⟩) = Q₂.1 i (ι ⟨0, hm⟩)) ∧
    MulAction.orbitRel (Matrix.specialOrthogonalGroup (Fin m) ℝ) (Stiefel m N) (subCols ι Q₁) (subCols ι Q₂) := by
  constructor
  · intro h
    have hq : (Quotient.mk _ (subCols ι Q₁) : OrientedGrassmannian m N) = Quotient.mk _ (subCols ι Q₂) :=
      congrArg (fun s => s.1.1) h
    have hv : ∀ i : Fin N, Q₁.1 i (ι ⟨0, hm⟩) = Q₂.1 i (ι ⟨0, hm⟩) :=
      fun i => congrArg (fun s => (Bundle.Pullback.lift (orientedStructure m N).map s.1).2.1.ofLp i) h
    exact ⟨hv, Quotient.exact hq⟩
  · rintro ⟨hv, hrel⟩
    have hqeq : (Quotient.mk _ (subCols ι Q₁) : (orientedStructure m N).B) = Quotient.mk _ (subCols ι Q₂) :=
      Quotient.sound hrel
    have htot : ∀ {P₁ P₂ : Grassmannian m N} (hP : P₁ = P₂) (w₁ : TautFiber m N P₁) (w₂ : TautFiber m N P₂),
        w₁.1 = w₂.1 → HEq w₁ w₂ := by rintro _ _ rfl _ _ hw; exact heq_of_eq (Subtype.ext hw)
    exact Subtype.ext (Bundle.TotalSpace.ext hqeq (htot (congrArg (orientedStructure m N).map hqeq) _ _ (PiLp.ext hv)))

/-- Canonical homeomorphism `S(γ_k over Gr̃_k(ℝ^N)) ≃ₜ S(γ_{N - k + 1} over Gr̃_{N - k + 1}(ℝ^N))`
for `2 ≤ k < N`. -/
def orientedSphereBundleDualHomeo {k N : ℕ} (hk : 2 ≤ k) (hkN : k < N) :
    SphereBundle (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle ≃ₜ
    SphereBundle (EuclideanSpace ℝ (Fin (N - k + 1))) (orientedStructure (N - k + 1) N).tautBundle := by
  haveI := compact_orientedSphereBundle k N
  haveI := t2_orientedSphereBundle (N - k + 1) N
  haveI := t2_orientedSphereBundle k N
  let e : Fin k ⊕ Fin (N - k) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkN.le))
  let ιL : Fin k ↪ Fin N := ⟨fun j => ⟨j.1, lt_trans j.2 hkN⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let ιR : Fin (N - k + 1) ↪ Fin N :=
    ⟨fun c => if hc : c.1 = 0 then ⟨0, by omega⟩ else ⟨k + (c.1 - 1), by omega⟩, fun a b h => by
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · exact Fin.ext (ha.trans hb.symm)
      · simp only [ha, hb, ↓reduceDIte] at h; have := congrArg Fin.val h; dsimp only at this; omega
      · simp only [ha, hb, ↓reduceDIte] at h; have := congrArg Fin.val h; dsimp only at this; omega
      · simp only [ha, hb, ↓reduceDIte] at h; have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)⟩
  let πL := soToSphere (by omega : 1 ≤ k) ιL
  let πR := soToSphere (by omega : 1 ≤ N - k + 1) ιR
  have hπL_cont : Continuous πL := continuous_soToSphere _ ιL
  have hπR_cont : Continuous πR := continuous_soToSphere _ ιR
  have hπL_surj : Function.Surjective πL := soToSphere_surj hk hkN
  let e1 : Fin 1 ⊕ Fin (N - k) ≃ Fin (N - k + 1) :=
    { toFun := Sum.elim (fun _ => ⟨0, by omega⟩) (fun r => ⟨r.1 + 1, by omega⟩)
      invFun := fun c => if hc : c.1 = 0 then Sum.inl 0 else Sum.inr ⟨c.1 - 1, by omega⟩
      left_inv := fun x => by cases x with | inl a => fin_cases a; simp | inr r => simp
      right_inv := fun c => by by_cases hc : c.1 = 0 <;> simp [hc, Fin.ext_iff]; omega }
  have hrel : ∀ Q₁ Q₂, πL Q₁ = πL Q₂ ↔ πR Q₁ = πR Q₂ := fun Q₁ Q₂ => by
    rw [soToSphere_eq_iff (by omega) ιL, soToSphere_eq_iff (by omega) ιR]
    have hιL : subCols ιL = subCols (Function.Embedding.inl.trans e.toEmbedding) := by
      funext Q; apply Subtype.ext; ext i j; rfl
    rw [hιL, subCols_inl_rel_iff_inr e Q₁ Q₂]
    have h0L : ιL ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
    have h0R : ιR ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [ιR]
    rw [h0L, h0R]
    have hι : ∀ r : Fin (N - k), ιR (e1 (Sum.inr r)) = e (Sum.inr r) := fun r => by ext; simp [ιR, e1, e]
    constructor
    · rintro ⟨hv, ⟨B, hB⟩⟩; refine ⟨hv, ?_⟩
      let Cmat : Matrix (Fin (N - k + 1)) (Fin (N - k + 1)) ℝ :=
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 B.1).submatrix e1.symm e1.symm
      have hCorth : Cmat ∈ Matrix.orthogonalGroup (Fin (N - k + 1)) ℝ := by
        rw [Matrix.mem_orthogonalGroup_iff']; ext a b
        have hB1 : B.1ᵀ * B.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp B.2.1
        rw [Matrix.mul_apply, ← e1.sum_comp, Fintype.sum_sum_type]
        cases ha : e1.symm a with
        | inl i₁ =>
          cases hb : e1.symm b with
          | inl i₂ =>
            fin_cases i₁; fin_cases i₂
            have hab : a = b := e1.symm.injective (ha.trans hb.symm)
            simp [Cmat, hb, hab, Matrix.one_apply]
          | inr r₂ => simp [Cmat, ha, hb, show a ≠ b from fun h => by rw [h, hb] at ha; cases ha]
        | inr r₁ =>
          cases hb : e1.symm b with
          | inl i₂ => simp [Cmat, ha, hb, show a ≠ b from fun h => by rw [h, hb] at ha; cases ha]
          | inr r₂ =>
            have h1 := congrFun (congrFun hB1 r₁) r₂
            have heq : a = b ↔ r₁ = r₂ := ⟨fun h => by rw [h, hb] at ha; exact Sum.inr.inj ha.symm,
              fun h => e1.symm.injective (by rw [ha, hb, h])⟩
            simpa [Cmat, ha, hb, heq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
      have hCdet : Cmat.det = 1 := by
        have h1 := Matrix.det_reindex_self e1 (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 B.1)
        change Cmat.det = _ at h1
        rw [h1, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]; exact B.2.2
      refine ⟨⟨Cmat, hCorth, hCdet⟩, Subtype.ext ?_⟩
      ext i c
      change (∑ d : Fin (N - k + 1), Q₂.1 i (ιR d) * Cmat c d) = Q₁.1 i (ιR c)
      rw [← e1.sum_comp, Fintype.sum_sum_type]
      by_cases hc : c.1 = 0
      · have hce : e1.symm c = Sum.inl 0 := by change (if hc : c.1 = 0 then _ else _) = _; rw [dif_pos hc]
        have hιc : ιR c = ⟨0, by omega⟩ := by change (if hc : c.1 = 0 then _ else _) = _; rw [dif_pos hc]
        have he10 : ιR (e1 (Sum.inl 0)) = ⟨0, by omega⟩ := h0R
        simp [Cmat, hce, hιc, he10, hv i]
      · have hce : e1.symm c = Sum.inr ⟨c.1 - 1, by omega⟩ := by change (if hc : c.1 = 0 then _ else _) = _; rw [dif_neg hc]
        have hB' : ((subCols (Function.Embedding.inr.trans e.toEmbedding) Q₂).1 * B.1ᵀ) i ⟨c.1 - 1, by omega⟩ =
            Q₁.1 i (e (Sum.inr ⟨c.1 - 1, by omega⟩)) :=
          congrFun (congrFun (congrArg Subtype.val hB) i) ⟨c.1 - 1, by omega⟩
        have hιc : ιR c = e (Sum.inr ⟨c.1 - 1, by omega⟩) := by
          have h1 : ιR c = ⟨k + (c.1 - 1), by omega⟩ := by change (if hc : c.1 = 0 then _ else _) = _; rw [dif_neg hc]
          rw [h1]; ext; simp [e]
        simp only [Cmat, Matrix.submatrix_apply, hce, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
        simp only [Matrix.mul_apply, Matrix.transpose_apply] at hB'
        rw [hιc]; simp only [hι]; exact hB'
    · rintro ⟨hv, ⟨C, hC⟩⟩; refine ⟨hv, ?_⟩
      have hC00 : ∀ i j : Fin 1, C.1 (e1 (Sum.inl i)) (e1 (Sum.inl j)) =
          (1 : Matrix.specialOrthogonalGroup (Fin 1) ℝ).1 i j := by
        intro i j; fin_cases i; fin_cases j
        have hcol0 : ∀ k' : Fin N, ∑ d : Fin (N - k + 1), Q₂.1 k' (ιR d) * C.1 0 d = Q₁.1 k' (ιR 0) :=
          fun k' => congrFun (congrFun (congrArg Subtype.val hC) k') 0
        have hsum : ∑ k' : Fin N, Q₂.1 k' (ιR 0) * Q₁.1 k' (ιR 0) = 1 := by
          have h0 : ιR 0 = ⟨0, by omega⟩ := h0R
          rw [h0]; simp_rw [hv]
          have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp Q₂.2.1) ⟨0, by omega⟩) ⟨0, by omega⟩
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h; exact h
        have hsum2 : ∑ k' : Fin N, Q₂.1 k' (ιR 0) * Q₁.1 k' (ιR 0) = C.1 0 0 := by
          simp_rw [← hcol0, Finset.mul_sum]; rw [Finset.sum_comm]
          have horth : ∀ d : Fin (N - k + 1),
              ∑ k' : Fin N, Q₂.1 k' (ιR 0) * Q₂.1 k' (ιR d) = if (0 : Fin (N - k + 1)) = d then 1 else 0 := fun d => by
            have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp Q₂.2.1) (ιR 0)) (ιR d)
            simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ιR.injective.eq_iff] using h
          calc ∑ d : Fin (N - k + 1), ∑ k' : Fin N, Q₂.1 k' (ιR 0) * (Q₂.1 k' (ιR d) * C.1 0 d)
              = ∑ d : Fin (N - k + 1), (∑ k' : Fin N, Q₂.1 k' (ιR 0) * Q₂.1 k' (ιR d)) * C.1 0 d := by
                refine Finset.sum_congr rfl fun d _ => ?_; rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
            _ = ∑ d : Fin (N - k + 1), (if (0 : Fin (N - k + 1)) = d then 1 else 0) * C.1 0 d :=
                Finset.sum_congr rfl fun d _ => by rw [horth d]
            _ = C.1 0 0 := by simp
        simpa [e1] using hsum2.symm.trans hsum
      obtain ⟨h21, _, hB⟩ := so_block_split e1 C 1 hC00
      refine ⟨⟨fun r s => C.1 (e1 (Sum.inr r)) (e1 (Sum.inr s)), hB⟩, Subtype.ext ?_⟩
      ext i r
      have hC' := congrFun (congrFun (congrArg Subtype.val hC) i) (e1 (Sum.inr r))
      change (∑ d : Fin (N - k + 1), Q₂.1 i (ιR d) * C.1 (e1 (Sum.inr r)) d) = Q₁.1 i (ιR (e1 (Sum.inr r))) at hC'
      rw [← e1.sum_comp, Fintype.sum_sum_type] at hC'
      simp only [h21, mul_zero, Finset.sum_const_zero, zero_add] at hC'
      change (∑ s : Fin (N - k), Q₂.1 i (e (Sum.inr s)) * C.1 (e1 (Sum.inr r)) (e1 (Sum.inr s))) = Q₁.1 i (e (Sum.inr r))
      simpa [hι] using hC'
  have hπR_surj : Function.Surjective πR := fun y => by
    obtain ⟨Q, hQ⟩ := soToSphere_surj (k := N - k + 1) (N := N) (by omega) (by omega) y
    let ιR0 : Fin (N - k + 1) ↪ Fin N :=
      ⟨fun j => ⟨j.1, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let σ : Equiv.Perm (Fin N) :=
      { toFun := fun c => if hc0 : c.1 = 0 then ⟨0, by omega⟩ else if hck : c.1 < k then ⟨N - k + c.1, by omega⟩ else ⟨c.1 - k + 1, by omega⟩
        invFun := fun c => if hc0 : c.1 = 0 then ⟨0, by omega⟩ else if hcn : c.1 ≤ N - k then ⟨k + c.1 - 1, by omega⟩ else ⟨c.1 - (N - k), by omega⟩
        left_inv := fun c => by
          by_cases hc0 : c.1 = 0
          · simp [hc0]; exact Fin.ext hc0.symm
          · by_cases hck : c.1 < k
            · simp [hc0, hck, show ¬(N - k + c.1 ≤ N - k) by omega]
            · simp [hc0, hck, show c.1 - k + 1 ≤ N - k by omega, Fin.ext_iff]; omega
        right_inv := fun c => by
          by_cases hc0 : c.1 = 0
          · simp [hc0]; exact Fin.ext hc0.symm
          · by_cases hcn : c.1 ≤ N - k
            · simp [hc0, hcn, show k + c.1 - 1 ≠ 0 by omega, show ¬(k + c.1 - 1 < k) by omega, Fin.ext_iff]; omega
            · simp [hc0, hcn, show c.1 - (N - k) ≠ 0 by omega, show c.1 - (N - k) < k by omega, Fin.ext_iff]; omega }
    obtain ⟨Q', hQ'⟩ := perm_so_exists σ ⟨1, by omega⟩ Q
    have hsub : subCols ιR Q' = subCols ιR0 Q := by
      apply Subtype.ext; ext i c
      have hne : ιR c ≠ ⟨1, by omega⟩ := fun h => by
        by_cases hc : c.1 = 0
        · have h1 : ιR c = ⟨0, by omega⟩ := by change (if hc : c.1 = 0 then _ else _) = _; rw [dif_pos hc]
          rw [h1] at h; have := congrArg Fin.val h; dsimp only at this; omega
        · have h1 : ιR c = ⟨k + (c.1 - 1), by omega⟩ := by change (if hc : c.1 = 0 then _ else _) = _; rw [dif_neg hc]
          rw [h1] at h; have := congrArg Fin.val h; dsimp only at this; omega
      have hσ : σ (ιR c) = ⟨c.1, by omega⟩ := by
        by_cases hc : c.1 = 0
        · have h1 : ιR c = ⟨0, by omega⟩ := by change (if hc : c.1 = 0 then _ else _) = _; rw [dif_pos hc]
          rw [h1]; ext; dsimp [σ]; omega
        · have h1 : ιR c = ⟨k + (c.1 - 1), by omega⟩ := by change (if hc : c.1 = 0 then _ else _) = _; rw [dif_neg hc]
          rw [h1]
          change (if _ : (⟨k + (c.1 - 1), _⟩ : Fin N).1 = 0 then _ else if _ : (⟨k + (c.1 - 1), _⟩ : Fin N).1 < k then _ else _) = _
          rw [dif_neg (show ¬(k + (c.1 - 1) = 0) by omega), dif_neg (show ¬(k + (c.1 - 1) < k) by omega)]
          ext; dsimp only; omega
      change Q'.1 i (ιR c) = Q.1 i ⟨c.1, by omega⟩; rw [hQ' i (ιR c) hne, hσ]
    have hv0 : ∀ i : Fin N, Q'.1 i (ιR ⟨0, by omega⟩) = Q.1 i ⟨0, by omega⟩ := fun i => by
      have h0 : ιR ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [ιR]
      rw [h0, hQ' i ⟨0, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]; simp [σ]
    have hqeq : (Quotient.mk _ (subCols ιR Q') : (orientedStructure (N - k + 1) N).B) =
        Quotient.mk _ (subCols ιR0 Q) := congrArg (Quotient.mk _) hsub
    have htot : ∀ {P₁ P₂ : Grassmannian (N - k + 1) N} (hP : P₁ = P₂)
        (w₁ : TautFiber (N - k + 1) N P₁) (w₂ : TautFiber (N - k + 1) N P₂),
        w₁.1 = w₂.1 → HEq w₁ w₂ := by rintro _ _ rfl _ _ hw; exact heq_of_eq (Subtype.ext hw)
    exact ⟨Q', hQ ▸ Subtype.ext (Bundle.TotalSpace.ext hqeq (htot (congrArg (orientedStructure (N - k + 1) N).map hqeq) _ _ (PiLp.ext hv0)))⟩
  exact homeoOfCommonQuotient πL πR hπL_cont hπR_cont hπL_surj hπR_surj hrel

/-- Concrete non-vacuous sanity check: `Gr̃_1(ℝ^3) ≃ₜ Gr̃_2(ℝ^3)` and `S(γ_2 over Gr̃_2(ℝ^4)) ≃ₜ S(γ_3 over Gr̃_3(ℝ^4))`. -/
theorem orientedGrDuality_sanity :
    Nonempty (OrientedGrassmannian 1 3 ≃ₜ OrientedGrassmannian 2 3) ∧
    Nonempty (SphereBundle (EuclideanSpace ℝ (Fin 2)) (orientedStructure 2 4).tautBundle ≃ₜ
      SphereBundle (EuclideanSpace ℝ (Fin 3)) (orientedStructure 3 4).tautBundle) :=
  ⟨⟨orientedGrPerpHomeo le_rfl (by omega)⟩, ⟨orientedSphereBundleDualHomeo le_rfl (by omega)⟩⟩

end SymmetryPhysics.Topology.GeometricBordism.RationalTopology
