/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.HigherForm.WittenEffectSL2Z
import EverythingIsALie.Topology.DiracEta.VanDerBlijSpinCIndex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Hodge Period Metrics, Sylvester Inertia, and Gaussian Fourier Transform on 4-Manifolds

This module constructs the Hodge-star linear algebra and Gaussian Fourier transform underlying
four-dimensional Abelian Maxwell S-duality on closed oriented 4-manifolds:

1. **Eigenvalue Signature Counts:** Positive and negative inertia counts `posCount Q` (`b₊`) and
   `negCount Q` (`b₋`) of any symmetric integer intersection form `Q`, with `b₊ + b₋ = n` and
   `b₊ - b₋ = latticeSignature Q` for unimodular `Q`.
2. **Compatible Hodge Period Metrics:** `IsHodgeMetric Q G` (`G.PosDef` and `Q G⁻¹ Q = G`,
   equivalently `⋆² = 1` for `⋆ = G⁻¹ Q`), and construction of `canonicalHodgeMetric Q` for every
   unimodular symmetric `Q`.
3. **Volume-Preserving Hodge Eigenframe & Sylvester Inertia:** Every compatible Hodge metric `G`
   admits a frame `M` with `|det M| = 1`, `Mᵀ G M = 1`, `Mᵀ Q M = diag(ε)` (`ε j ∈ {±1}`), and
   `±1` multiplicities `(posCount Q, negCount Q)`.
4. **Complexified Maxwell Period Matrix & Exact Fourier Transform:** Evaluates the multidimensional
   Gaussian Fourier transform of `exp(−π xᵀ A(τ) x)` for `A(τ) = (Im τ) G − i (Re τ) Q`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.MaxwellSDuality

open Matrix Complex Real MeasureTheory EverythingIsALie.Topology.VanDerBlij
open scoped Matrix BigOperators Real

noncomputable section

/-- Moving a matrix across the left slot of a real dot product. -/
lemma mulVec_dotProduct_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Congruence of real quadratic forms `(A x)ᵀ M (A x) = xᵀ (Aᵀ M A) x`. -/
lemma quad_mulVec_eq {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (M *ᵥ (A *ᵥ x)) = x ⬝ᵥ ((Aᵀ * M * A) *ᵥ x) := by
  rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma transpose_latticeReal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hSymm : Q.IsSymm) :
    (latticeReal Q)ᵀ = latticeReal Q :=
  (show (latticeReal Q).IsSymm by
    simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_latticeReal hSymm).eq

private lemma real_spectral_data {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    let U : Matrix (Fin n) (Fin n) ℝ := hM.eigenvectorUnitary
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ M = U * diagonal hM.eigenvalues * Uᵀ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM.eigenvectorUnitary
  · simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  · simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hM.spectral_theorem

/-- Number `b₊` of positive eigenvalues of `Q.map Int.cast`. -/
def posCount {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) : ℕ := by
  classical
  exact if h : (latticeReal Q).IsHermitian then
    (Finset.univ.filter fun i => 0 < h.eigenvalues i).card
  else 0

/-- Number `b₋` of negative eigenvalues of `Q.map Int.cast`. -/
def negCount {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) : ℕ := by
  classical
  exact if h : (latticeReal Q).IsHermitian then
    (Finset.univ.filter fun i => h.eigenvalues i < 0).card
  else 0

lemma posCount_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hSymm : Q.IsSymm) :
    posCount Q = (Finset.univ.filter fun i =>
      0 < (isHermitian_latticeReal hSymm).eigenvalues i).card := by
  classical
  unfold posCount; rw [dif_pos (isHermitian_latticeReal hSymm)]

lemma negCount_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hSymm : Q.IsSymm) :
    negCount Q = (Finset.univ.filter fun i =>
      (isHermitian_latticeReal hSymm).eigenvalues i < 0).card := by
  classical
  unfold negCount; rw [dif_pos (isHermitian_latticeReal hSymm)]

lemma posCount_sub_negCount {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hSymm : Q.IsSymm) :
    (posCount Q : ℤ) - (negCount Q : ℤ) = latticeSignature Q := by
  rw [posCount_eq hSymm, negCount_eq hSymm, latticeSignature_eq hSymm]

lemma posCount_add_negCount {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det) :
    posCount Q + negCount Q = n := by
  classical
  rw [posCount_eq hSymm, negCount_eq hSymm]
  have hne := eigenvalues_ne_zero_of_isUnit_det hSymm hUnim
  have hdisj : Disjoint
      (Finset.univ.filter fun i => 0 < (isHermitian_latticeReal hSymm).eigenvalues i)
      (Finset.univ.filter fun i => (isHermitian_latticeReal hSymm).eigenvalues i < 0) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  have hunion :
      (Finset.univ.filter fun i => 0 < (isHermitian_latticeReal hSymm).eigenvalues i) ∪
      (Finset.univ.filter fun i => (isHermitian_latticeReal hSymm).eigenvalues i < 0) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (lt_or_gt_of_ne (hne i)).symm
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- A real matrix `G` is a **compatible Hodge period metric** for `Q` if `G` is positive definite
and `Q G⁻¹ Q = G` (equivalently the Hodge star `⋆ = G⁻¹ Q` satisfies `⋆² = 1` on `H²(M⁴; ℝ)`). -/
def IsHodgeMetric {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  G.PosDef ∧ latticeReal Q * G⁻¹ * latticeReal Q = G

lemma IsHodgeMetric.hodgeStar_sq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsHodgeMetric Q G) :
    (G⁻¹ * latticeReal Q) * (G⁻¹ * latticeReal Q) = 1 := by
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.1.det_pos.ne'
  calc (G⁻¹ * latticeReal Q) * (G⁻¹ * latticeReal Q)
      = G⁻¹ * (latticeReal Q * G⁻¹ * latticeReal Q) := by simp [Matrix.mul_assoc]
    _ = G⁻¹ * G := by rw [hG.2]
    _ = 1 := Matrix.nonsing_inv_mul G hdet

lemma IsHodgeMetric.transpose_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsHodgeMetric Q G) : Gᵀ = G :=
  (show G.IsSymm by simpa [conjTranspose_eq_transpose_of_trivial] using hG.1.isHermitian).eq

/-- Canonical Hodge period metric `G_Q = U diag(|λ|) Uᵀ` constructed from the real spectral
decomposition of a symmetric unimodular matrix `Q`. -/
def canonicalHodgeMetric {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact if h : (latticeReal Q).IsHermitian then
    (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      diagonal (fun i => |h.eigenvalues i|) *
      (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
  else 1

theorem isHodgeMetric_canonical {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det) :
    IsHodgeMetric Q (canonicalHodgeMetric Q) := by
  classical
  let hH := isHermitian_latticeReal hSymm
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let lam : Fin n → ℝ := hH.eigenvalues
  have hne : ∀ i, lam i ≠ 0 := eigenvalues_ne_zero_of_isUnit_det hSymm hUnim
  obtain ⟨hUU, hUUT, hspec⟩ := real_spectral_data hH
  have hGeq : canonicalHodgeMetric Q = U * diagonal (fun i => |lam i|) * Uᵀ := by
    unfold canonicalHodgeMetric; rw [dif_pos hH]
  have hPos : (canonicalHodgeMetric Q).PosDef := by
    rw [hGeq]
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    · simp only [star_trivial]
      let y : Fin n → ℝ := Uᵀ *ᵥ x
      have hy_ne : y ≠ 0 := fun hy0 => hx (by
        calc x = (U * Uᵀ) *ᵥ x := by rw [hUU, Matrix.one_mulVec]
          _ = U *ᵥ y := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hy0, Matrix.mulVec_zero])
      have hquad : x ⬝ᵥ ((U * diagonal (fun i => |lam i|) * Uᵀ) *ᵥ x) =
          ∑ i : Fin n, |lam i| * (y i) ^ 2 := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
        simp only [dotProduct, Matrix.mulVec_diagonal, y]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hquad]
      obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy_ne
      exact lt_of_lt_of_le (mul_pos (abs_pos.mpr (hne i₀)) (sq_pos_of_ne_zero hi₀))
        (Finset.single_le_sum (f := fun j => |lam j| * (y j) ^ 2)
          (fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) (Finset.mem_univ i₀))
  refine ⟨hPos, ?_⟩
  have hGinv : (canonicalHodgeMetric Q)⁻¹ = U * diagonal (fun i => |lam i|⁻¹) * Uᵀ := by
    apply Matrix.inv_eq_right_inv; rw [hGeq]
    have hdiag : diagonal (fun i => |lam i|) * diagonal (fun i => |lam i|⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (abs_ne_zero.mpr (hne i))]
      · simp [hij]
    calc (U * diagonal (fun i => |lam i|) * Uᵀ) * (U * diagonal (fun i => |lam i|⁻¹) * Uᵀ)
        = U * (diagonal (fun i => |lam i|) * (Uᵀ * U) * diagonal (fun i => |lam i|⁻¹)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUUT, Matrix.mul_one, hdiag, Matrix.mul_one, hUU]
  rw [hGinv, hGeq, hspec]
  have hdiag2 : diagonal lam * diagonal (fun i => |lam i|⁻¹) * diagonal lam =
      diagonal (fun i => |lam i|) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [diagonal_apply_eq]
      have habs : |lam i| ≠ 0 := abs_ne_zero.mpr (hne i)
      calc lam i * |lam i|⁻¹ * lam i = (lam i) ^ 2 / |lam i| := by ring
        _ = |lam i| ^ 2 / |lam i| := by rw [sq_abs]
        _ = |lam i| := by field_simp [habs]
    · simp [hij]
  calc (U * diagonal lam * Uᵀ) * (U * diagonal (fun i => |lam i|⁻¹) * Uᵀ) * (U * diagonal lam * Uᵀ)
      = U * (diagonal lam * (Uᵀ * U) * diagonal (fun i => |lam i|⁻¹) * (Uᵀ * U) * diagonal lam) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => |lam i|) * Uᵀ := by rw [hUUT, Matrix.mul_one, Matrix.mul_one, hdiag2]

/-- Sylvester's law of inertia inequality: if `Aᵀ M A = diag(dA)` and `Bᵀ M B = diag(dB)` with
`B` invertible, then `#{i | 0 < dA i} ≤ #{j | 0 < dB j}`. -/
private lemma sylvester_pos_le {n : ℕ} {M A B : Matrix (Fin n) (Fin n) ℝ}
    {dA dB : Fin n → ℝ} (hB : IsUnit B.det)
    (hMA : Aᵀ * M * A = diagonal dA) (hMB : Bᵀ * M * B = diagonal dB) :
    (Finset.univ.filter fun i => 0 < dA i).card ≤
      (Finset.univ.filter fun j => 0 < dB j).card := by
  classical
  let PA := {i : Fin n // 0 < dA i}
  let PB := {j : Fin n // 0 < dB j}
  let emb : (PA → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun c i => if h : 0 < dA i then c ⟨i, h⟩ else 0
      map_add' := fun _ _ => by ext i; by_cases h : 0 < dA i <;> simp [h]
      map_smul' := fun _ _ => by ext i; by_cases h : 0 < dA i <;> simp [h] }
  let proj : (Fin n → ℝ) →ₗ[ℝ] (PB → ℝ) :=
    { toFun := fun z j => z j.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let f : (PA → ℝ) →ₗ[ℝ] (PB → ℝ) := proj.comp ((Matrix.toLin' (B⁻¹ * A)).comp emb)
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; intro c hc
    let y : Fin n → ℝ := emb c
    let z : Fin n → ℝ := (B⁻¹ * A) *ᵥ y
    have hz_pos : ∀ j : Fin n, 0 < dB j → z j = 0 := fun j hj => by
      simpa [f, proj, z, y, Matrix.toLin'_apply] using congrFun hc ⟨j, hj⟩
    have hBz : B *ᵥ z = A *ᵥ y := by
      simp only [z, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB,
        Matrix.one_mul]
    have hqA : (A *ᵥ y) ⬝ᵥ (M *ᵥ (A *ᵥ y)) = ∑ i : Fin n, dA i * (y i) ^ 2 := by
      rw [quad_mulVec_eq, hMA]; simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hqB : (B *ᵥ z) ⬝ᵥ (M *ᵥ (B *ᵥ z)) = ∑ j : Fin n, dB j * (z j) ^ 2 := by
      rw [quad_mulVec_eq, hMB]; simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hsum_nonpos : ∑ j : Fin n, dB j * (z j) ^ 2 ≤ 0 := Finset.sum_nonpos fun j _ => by
      by_cases hj : 0 < dB j
      · rw [hz_pos j hj]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hj) (sq_nonneg _)
    have hsum_nonneg : ∀ i : Fin n, 0 ≤ dA i * (y i) ^ 2 := fun i => by
      by_cases hi : 0 < dA i
      · exact mul_nonneg hi.le (sq_nonneg _)
      · simp [y, emb, hi]
    have hsum_zero : ∑ i : Fin n, dA i * (y i) ^ 2 = 0 :=
      le_antisymm ((by rw [← hqA, ← hqB, hBz] : _ = _).trans_le hsum_nonpos)
        (Finset.sum_nonneg fun i _ => hsum_nonneg i)
    ext ⟨i, hi⟩
    have hterm : dA i * (y i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hsum_nonneg j).mp hsum_zero i (Finset.mem_univ i)
    have hy0 : y i = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hi.ne')
    simpa [y, emb, hi] using hy0
  simpa [Module.finrank_pi, Fintype.card_subtype, PA, PB] using
    LinearMap.finrank_le_finrank_of_injective hfinj

/-- Volume-preserving Hodge eigenframe for any compatible Hodge metric `G` on a unimodular
symmetric intersection form `Q`. -/
lemma exists_hodge_frame {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det)
    (hG : IsHodgeMetric Q G) :
    ∃ (M : Matrix (Fin n) (Fin n) ℝ) (ε : Fin n → ℝ),
      |M.det| = 1 ∧ (∀ j, ε j = 1 ∨ ε j = -1) ∧
      Mᵀ * G * M = 1 ∧ Mᵀ * latticeReal Q * M = diagonal ε ∧
      M * Mᵀ = G⁻¹ ∧ M * diagonal ε * Mᵀ = G⁻¹ * latticeReal Q * G⁻¹ ∧
      (Finset.univ.filter fun j => ε j = 1).card = posCount Q ∧
      (Finset.univ.filter fun j => ε j = -1).card = negCount Q := by
  classical
  let hGH := hG.1.isHermitian
  let V : Matrix (Fin n) (Fin n) ℝ := hGH.eigenvectorUnitary
  let mu : Fin n → ℝ := hGH.eigenvalues
  have hmu_pos : ∀ i, 0 < mu i := hG.1.eigenvalues_pos
  obtain ⟨hVV, hVVT, hGspec⟩ := real_spectral_data hGH
  let S : Matrix (Fin n) (Fin n) ℝ := V * diagonal (fun i => Real.sqrt (mu i)) * Vᵀ
  let Sinv : Matrix (Fin n) (Fin n) ℝ := V * diagonal (fun i => (Real.sqrt (mu i))⁻¹) * Vᵀ
  have hSinvT : Sinvᵀ = Sinv := by simp [Sinv, Matrix.transpose_mul, Matrix.mul_assoc]
  have hS_sq : S * S = G := by
    have hd : diagonal (fun i => Real.sqrt (mu i)) * diagonal (fun i => Real.sqrt (mu i)) = diagonal mu := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simp [Real.mul_self_sqrt (hmu_pos i).le]
      · simp [hij]
    calc S * S = V * (diagonal (fun i => Real.sqrt (mu i)) * (Vᵀ * V) *
          diagonal (fun i => Real.sqrt (mu i))) * Vᵀ := by simp only [S, Matrix.mul_assoc]
      _ = G := by rw [hVVT, Matrix.mul_one, hd, hGspec]
  have hS_Sinv : S * Sinv = 1 := by
    have hd : diagonal (fun i => Real.sqrt (mu i)) * diagonal (fun i => (Real.sqrt (mu i))⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hmu_pos i)).ne']
      · simp [hij]
    calc S * Sinv = V * (diagonal (fun i => Real.sqrt (mu i)) * (Vᵀ * V) *
          diagonal (fun i => (Real.sqrt (mu i))⁻¹)) * Vᵀ := by simp only [S, Sinv, Matrix.mul_assoc]
      _ = 1 := by rw [hVVT, Matrix.mul_one, hd, Matrix.mul_one, hVV]
  have hSinv_S : Sinv * S = 1 := mul_eq_one_comm.mp hS_Sinv
  have hSinv_sq : Sinv * Sinv = G⁻¹ := (Matrix.inv_eq_right_inv (by
    calc G * (Sinv * Sinv) = S * (S * Sinv) * Sinv := by rw [← hS_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_Sinv, Matrix.mul_one, hS_Sinv])).symm
  let H : Matrix (Fin n) (Fin n) ℝ := Sinv * latticeReal Q * Sinv
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [H, Matrix.transpose_mul, hSinvT, transpose_latticeReal hSymm, Matrix.mul_assoc]
  have hH_sq : H * H = 1 := by
    calc H * H = Sinv * (latticeReal Q * (Sinv * Sinv) * latticeReal Q) * Sinv := by
          simp only [H, Matrix.mul_assoc]
      _ = (Sinv * S) * (S * Sinv) := by rw [hSinv_sq, hG.2, ← hS_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSinv_S, hS_Sinv, Matrix.mul_one]
  let W : Matrix (Fin n) (Fin n) ℝ := hH_herm.eigenvectorUnitary
  let ε : Fin n → ℝ := hH_herm.eigenvalues
  obtain ⟨hWW, hWWT, hHspec⟩ := real_spectral_data hH_herm
  have hε_pm : ∀ j, ε j = 1 ∨ ε j = -1 := by
    have hdiag_sq : diagonal (fun j => ε j * ε j) = 1 := by
      have h1 : Wᵀ * (H * H) * W = diagonal (fun j => ε j * ε j) := by
        calc Wᵀ * (H * H) * W
            = (Wᵀ * W) * diagonal ε * (Wᵀ * W) * diagonal ε * (Wᵀ * W) := by
              rw [hHspec]; simp only [Matrix.mul_assoc]; rfl
          _ = diagonal (fun j => ε j * ε j) := by rw [hWWT]; simp [Matrix.diagonal_mul_diagonal]
      rw [hH_sq, Matrix.mul_one, hWWT] at h1; exact h1.symm
    intro j; exact sq_eq_one_iff.mp (by simpa [sq] using congrFun (congrFun hdiag_sq j) j)
  let M : Matrix (Fin n) (Fin n) ℝ := Sinv * W
  have hMGM : Mᵀ * G * M = 1 := by
    calc Mᵀ * G * M = Wᵀ * ((Sinv * S) * (S * Sinv)) * W := by
          simp only [M, Matrix.transpose_mul, hSinvT, ← hS_sq, Matrix.mul_assoc]
      _ = 1 := by rw [hSinv_S, hS_Sinv, Matrix.mul_one, Matrix.mul_one, hWWT]
  have hMQM : Mᵀ * latticeReal Q * M = diagonal ε := by
    calc Mᵀ * latticeReal Q * M = (Wᵀ * W) * diagonal ε * (Wᵀ * W) := by
          simp only [M, Matrix.transpose_mul, hSinvT, Matrix.mul_assoc]
          rw [show Sinv * (latticeReal Q * (Sinv * W)) = H * W by simp [H, Matrix.mul_assoc],
            hHspec]; simp only [Matrix.mul_assoc]; rfl
      _ = diagonal ε := by rw [hWWT]; simp
  have hMMT : M * Mᵀ = G⁻¹ := by
    calc M * Mᵀ = Sinv * (W * Wᵀ) * Sinv := by
          simp only [M, Matrix.transpose_mul, hSinvT, Matrix.mul_assoc]
      _ = G⁻¹ := by rw [hWW, Matrix.mul_one, hSinv_sq]
  have hMεMT : M * diagonal ε * Mᵀ = G⁻¹ * latticeReal Q * G⁻¹ := by
    calc M * diagonal ε * Mᵀ = Sinv * (W * diagonal ε * Wᵀ) * Sinv := by
          simp only [M, Matrix.transpose_mul, hSinvT, Matrix.mul_assoc]
      _ = (Sinv * Sinv) * latticeReal Q * (Sinv * Sinv) := by rw [← hHspec]; simp only [H, Matrix.mul_assoc]
      _ = G⁻¹ * latticeReal Q * G⁻¹ := by rw [hSinv_sq]
  have hMdet : |M.det| = 1 := by
    have hdet_eq : M.det * M.det * (latticeReal Q).det = ∏ j : Fin n, ε j := by
      have h := congrArg Matrix.det hMQM
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at h; linarith
    have habs_sq : |M.det| ^ 2 = 1 := by
      have hprod1 : |∏ j : Fin n, ε j| = 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_eq_one fun j _ => by rcases hε_pm j with h | h <;> simp [h]
      calc |M.det| ^ 2 = |M.det * M.det * (latticeReal Q).det| := by
            rw [abs_mul, abs_mul, abs_det_latticeReal_eq_one hUnim, mul_one, sq]
        _ = 1 := by rw [hdet_eq, hprod1]
    exact (sq_eq_one_iff.mp habs_sq).resolve_right (by linarith [abs_nonneg M.det])
  have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (abs_pos.mp (by rw [hMdet]; norm_num))
  let hQH := isHermitian_latticeReal hSymm
  let U : Matrix (Fin n) (Fin n) ℝ := hQH.eigenvectorUnitary
  obtain ⟨_, hUUT, hQspec⟩ := real_spectral_data hQH
  have hUunit : IsUnit U.det := by
    have h1 := congrArg Matrix.det hUUT
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    exact isUnit_iff_exists_inv.mpr ⟨U.det, h1⟩
  have hUQU : Uᵀ * latticeReal Q * U = diagonal hQH.eigenvalues := by
    calc Uᵀ * latticeReal Q * U = (Uᵀ * U) * diagonal hQH.eigenvalues * (Uᵀ * U) := by
          conv_lhs => rw [hQspec]
          simp only [Matrix.mul_assoc]; rfl
      _ = diagonal hQH.eigenvalues := by rw [hUUT]; simp
  have hpos_eq : (Finset.univ.filter fun j => ε j = 1).card = posCount Q := by
    have hfilt : (Finset.univ.filter fun j => ε j = 1) = (Finset.univ.filter fun j => 0 < ε j) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hε_pm j with h | h <;> rw [h] <;> norm_num
    rw [hfilt, posCount_eq hSymm]
    exact le_antisymm (sylvester_pos_le hUunit hMQM hUQU) (sylvester_pos_le hMunit hUQU hMQM)
  have hneg_eq : (Finset.univ.filter fun j => ε j = -1).card = negCount Q := by
    have hdisj : Disjoint (Finset.univ.filter fun j => ε j = 1)
        (Finset.univ.filter fun j => ε j = -1) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have hunion : (Finset.univ.filter fun j => ε j = 1) ∪
        (Finset.univ.filter fun j => ε j = -1) = Finset.univ := by ext j; simp [hε_pm j]
    have hsum : (Finset.univ.filter fun j => ε j = 1).card +
        (Finset.univ.filter fun j => ε j = -1).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hpn := posCount_add_negCount hSymm hUnim
    omega
  exact ⟨M, ε, hMdet, hε_pm, hMGM, hMQM, hMMT, hMεMT, hpos_eq, hneg_eq⟩

/-- Volume-preserving linear change of variables `x ↦ M *ᵥ x` on `ℝⁿ` for `|det M| = 1`. -/
lemma integral_det_one_comp {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hdet : |M.det| = 1)
    (F : (Fin n → ℝ) → ℂ) :
    (∫ x : Fin n → ℝ, F x) = ∫ y : Fin n → ℝ, F (M *ᵥ y) := by
  have hne : M.det ≠ 0 := abs_pos.mp (by rw [hdet]; norm_num)
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hne
  have hmap : Measure.map (⇑(Matrix.toLin' M)) (volume : Measure (Fin n → ℝ)) = volume := by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hne, abs_inv, hdet, inv_one, ENNReal.ofReal_one,
      one_smul]
  have hcont : Continuous (⇑(Matrix.toLin' M)) := LinearMap.continuous_of_finiteDimensional _
  have hmp : MeasurePreserving (⇑(Matrix.toLin' M)) volume volume := ⟨hcont.measurable, hmap⟩
  let e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    { toFun := ⇑(Matrix.toLin' M)
      invFun := ⇑(Matrix.toLin' M⁻¹)
      left_inv := fun y => by
        simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit,
          Matrix.one_mulVec]
      right_inv := fun x => by
        simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit,
          Matrix.one_mulVec]
      continuous_toFun := hcont
      continuous_invFun := LinearMap.continuous_of_finiteDimensional _ }
  simpa [Matrix.toLin'_apply] using (hmp.integral_comp e.measurableEmbedding F).symm

/-- Complexified Maxwell period matrix `A(τ) = (Im τ) G - i (Re τ) Q` on `H²(M⁴; ℂ)`. -/
def maxwellMat {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (G : Matrix (Fin n) (Fin n) ℝ)
    (τ : UHP) : Matrix (Fin n) (Fin n) ℂ :=
  (τ.1.im : ℂ) • G.map Complex.ofReal - (I * (τ.1.re : ℂ)) • Q.map (Int.cast : ℤ → ℂ)

lemma maxwellMat_isSymm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hSymm : Q.IsSymm) (hG : IsHodgeMetric Q G) (τ : UHP) :
    (maxwellMat Q G τ).IsSymm := by
  ext i j
  simp only [maxwellMat, transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul]
  rw [show G j i = G i j from congrFun (congrFun hG.transpose_eq i) j, hSymm.apply i j]

lemma realPart_maxwellMat {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (G : Matrix (Fin n) (Fin n) ℝ) (τ : UHP) :
    EverythingIsALie.Topology.VanDerBlij.realPart (maxwellMat Q G τ) = τ.1.im • G := by
  ext i j; simp [EverythingIsALie.Topology.VanDerBlij.realPart, maxwellMat, Complex.mul_re]

lemma realPart_maxwellMat_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsHodgeMetric Q G) (τ : UHP) :
    (EverythingIsALie.Topology.VanDerBlij.realPart (maxwellMat Q G τ)).PosDef := by
  rw [realPart_maxwellMat]; exact hG.1.smul τ.2

/-- Evaluates `quadC (maxwellMat Q G τ) x` in terms of `xᵀ G x` and `xᵀ Q x`. -/
lemma quadC_maxwellMat_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (G : Matrix (Fin n) (Fin n) ℝ) (τ : UHP) (x : Fin n → ℝ) :
    quadC (maxwellMat Q G τ) x =
      (τ.1.im : ℂ) * ((x ⬝ᵥ (G *ᵥ x) : ℝ) : ℂ) -
        I * (τ.1.re : ℂ) * ((x ⬝ᵥ (latticeReal Q *ᵥ x) : ℝ) : ℂ) := by
  simp only [quadC, maxwellMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, sub_mul, Finset.sum_sub_distrib, dotProduct, Matrix.mulVec, latticeReal,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
  congr 1
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

/-- Spectral self-dual / anti-self-dual form of the Maxwell action in a Hodge eigenframe:
`quadC (maxwellMat Q G τ) (M y) = ∑ j, (Im τ - i (Re τ) ε_j) y_j²`. -/
lemma quadC_maxwellMat_frame {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {G M : Matrix (Fin n) (Fin n) ℝ} {ε : Fin n → ℝ}
    (hMGM : Mᵀ * G * M = 1) (hMQM : Mᵀ * latticeReal Q * M = diagonal ε)
    (τ : UHP) (y : Fin n → ℝ) :
    quadC (maxwellMat Q G τ) (M *ᵥ y) =
      ∑ j : Fin n, ((τ.1.im : ℂ) - I * (τ.1.re : ℂ) * (ε j : ℂ)) * (y j : ℂ) ^ 2 := by
  rw [quadC_maxwellMat_eq, quad_mulVec_eq, hMGM, quad_mulVec_eq, hMQM]
  have hG_quad : y ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) = ∑ j : Fin n, (y j) ^ 2 := by
    simp [Matrix.one_mulVec, dotProduct, sq]
  have hQ_quad : y ⬝ᵥ (diagonal ε *ᵥ y) = ∑ j : Fin n, ε j * (y j) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hG_quad, hQ_quad, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by push_cast; ring

private lemma a_plus_eq (τ : UHP) : (τ.1.im : ℂ) - I * (τ.1.re : ℂ) * (1 : ℂ) = -I * τ.1 := by
  apply Complex.ext <;> simp

private lemma a_minus_eq (τ : UHP) :
    (τ.1.im : ℂ) - I * (τ.1.re : ℂ) * (-1 : ℂ) = I * starRingEnd ℂ τ.1 := by
  apply Complex.ext <;> simp

private lemma inv_a_plus_eq (τ : UHP) : (-I * τ.1)⁻¹ = -I * (sl2Act sl2S τ).1 := by
  have hτ : τ.1 ≠ 0 := fun h => by have := τ.2; simp [h] at this
  rw [sl2Act_S]; field_simp [hτ, Complex.I_ne_zero]; simp [Complex.I_sq]

private lemma inv_a_minus_eq (τ : UHP) :
    (I * starRingEnd ℂ τ.1)⁻¹ = I * starRingEnd ℂ (sl2Act sl2S τ).1 := by
  have hτ : starRingEnd ℂ τ.1 ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith [τ.2]
  rw [sl2Act_S, map_div₀, map_neg, map_one]; field_simp [hτ, Complex.I_ne_zero]; simp [Complex.I_sq]

/-- Exact multidimensional Fourier transform of the 4D Maxwell Gaussian `exp(−π xᵀ A(τ) x)` at
frequency `Q v`. -/
theorem fourier_maxwell_gaussian {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det)
    (hG : IsHodgeMetric Q G) (τ : UHP) (v : Fin n → ℝ) :
    (∫ x : Fin n → ℝ,
        Complex.exp (-2 * π * I * ∑ i : Fin n, ((latticeReal Q *ᵥ v) i : ℂ) * (x i : ℂ)) *
          Complex.exp (-π * quadC (maxwellMat Q G τ) x)) =
      (-I * τ.1) ^ (-((posCount Q : ℂ) / 2)) *
        (I * starRingEnd ℂ τ.1) ^ (-((negCount Q : ℂ) / 2)) *
        Complex.exp (-π * quadC (maxwellMat Q G (sl2Act sl2S τ)) v) := by
  classical
  obtain ⟨M, ε, hMdet, hε_pm, hMGM, hMQM, hMMT, hMεMT, hpos_card, hneg_card⟩ :=
    exists_hodge_frame hSymm hUnim hG
  let a : Fin n → ℂ := fun j => (τ.1.im : ℂ) - I * (τ.1.re : ℂ) * (ε j : ℂ)
  let w : Fin n → ℝ := Mᵀ *ᵥ (latticeReal Q *ᵥ v)
  rw [integral_det_one_comp hMdet]
  have h_integrand : ∀ y : Fin n → ℝ,
      Complex.exp (-2 * π * I * ∑ i : Fin n, ((latticeReal Q *ᵥ v) i : ℂ) * ((M *ᵥ y) i : ℂ)) *
          Complex.exp (-π * quadC (maxwellMat Q G τ) (M *ᵥ y)) =
        Complex.exp (-∑ j : Fin n, ((π : ℂ) * a j) * (y j : ℂ) ^ 2 +
          ∑ j : Fin n, (-2 * π * I * (w j : ℂ)) * (y j : ℂ)) := fun y => by
    rw [← Complex.exp_add, quadC_maxwellMat_frame hMGM hMQM τ y]; congr 1
    have hlin : (∑ i : Fin n, ((latticeReal Q *ᵥ v) i : ℂ) * ((M *ᵥ y) i : ℂ)) =
        ∑ j : Fin n, (w j : ℂ) * (y j : ℂ) := by
      have hr : (latticeReal Q *ᵥ v) ⬝ᵥ (M *ᵥ y) = w ⬝ᵥ y := by
        dsimp only [w]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hL : (∑ i : Fin n, ((latticeReal Q *ᵥ v) i : ℂ) * ((M *ᵥ y) i : ℂ)) =
          (((latticeReal Q *ᵥ v) ⬝ᵥ (M *ᵥ y) : ℝ) : ℂ) := by simp [dotProduct]
      rw [hL, hr]; simp [dotProduct]
    rw [hlin, Finset.mul_sum, Finset.mul_sum, add_comm, ← Finset.sum_neg_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => by simp only [a]; ring)
      (Finset.sum_congr rfl fun j _ => by ring)
  simp_rw [h_integrand]
  have ha_re : ∀ j : Fin n, (a j).re = τ.1.im := fun j => by simp [a, Complex.mul_re]
  have hb_pos : ∀ j : Fin n, 0 < ((π : ℂ) * a j).re := fun j => by
    rw [Complex.re_ofReal_mul, ha_re]; exact mul_pos pi_pos τ.2
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add hb_pos, Finset.prod_mul_distrib,
    ← Complex.exp_sum]
  have hpref : (∏ j : Fin n, ((π : ℂ) / ((π : ℂ) * a j)) ^ (1 / 2 : ℂ)) =
      (-I * τ.1) ^ (-((posCount Q : ℂ) / 2)) *
        (I * starRingEnd ℂ τ.1) ^ (-((negCount Q : ℂ) / 2)) := by
    have hterm : ∀ j : Fin n, ((π : ℂ) / ((π : ℂ) * a j)) ^ (1 / 2 : ℂ) = (a j) ^ (-(1 / 2 : ℂ)) := fun j => by
      have hdiv : (π : ℂ) / ((π : ℂ) * a j) = (a j)⁻¹ := by
        rw [div_mul_eq_div_div, div_self (Complex.ofReal_ne_zero.mpr pi_ne_zero), one_div]
      have harg : (a j).arg ≠ π := fun h => by linarith [(Complex.arg_eq_pi_iff.mp h).1, ha_re j, τ.2]
      rw [hdiv, Complex.inv_cpow _ _ harg, Complex.cpow_neg]
    simp_rw [hterm]
    let Sp := Finset.univ.filter fun j : Fin n => ε j = 1
    let Sm := Finset.univ.filter fun j : Fin n => ε j = -1
    have hdisj : Disjoint Sp Sm := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have hunion : Sp ∪ Sm = Finset.univ := by ext j; simp [Sp, Sm, hε_pm j]
    rw [← hunion, Finset.prod_union hdisj]
    have hp : ∏ j ∈ Sp, (a j) ^ (-(1 / 2 : ℂ)) = (-I * τ.1) ^ (-((posCount Q : ℂ) / 2)) := by
      have hc : ∀ j ∈ Sp, (a j) ^ (-(1 / 2 : ℂ)) = (-I * τ.1) ^ (-(1 / 2 : ℂ)) := fun j hj => by
        simp only [a, (Finset.mem_filter.mp hj).2, Complex.ofReal_one, a_plus_eq]
      rw [Finset.prod_congr rfl hc, Finset.prod_const, hpos_card, ← Complex.cpow_nat_mul]; congr 1; ring
    have hm : ∏ j ∈ Sm, (a j) ^ (-(1 / 2 : ℂ)) = (I * starRingEnd ℂ τ.1) ^ (-((negCount Q : ℂ) / 2)) := by
      have hc : ∀ j ∈ Sm, (a j) ^ (-(1 / 2 : ℂ)) = (I * starRingEnd ℂ τ.1) ^ (-(1 / 2 : ℂ)) := fun j hj => by
        simp only [a, (Finset.mem_filter.mp hj).2, Complex.ofReal_neg, Complex.ofReal_one, a_minus_eq]
      rw [Finset.prod_congr rfl hc, Finset.prod_const, hneg_card, ← Complex.cpow_nat_mul]; congr 1; ring
    rw [hp, hm]
  have hexp : (∑ j : Fin n, (-2 * π * I * (w j : ℂ)) ^ 2 / (4 * ((π : ℂ) * a j))) =
      -π * quadC (maxwellMat Q G (sl2Act sl2S τ)) v := by
    have hinv_a : ∀ j : Fin n, (a j)⁻¹ =
        ((sl2Act sl2S τ).1.im : ℂ) - I * ((sl2Act sl2S τ).1.re : ℂ) * (ε j : ℂ) := fun j => by
      rcases hε_pm j with h1 | h1
      · simp only [a, h1, Complex.ofReal_one, a_plus_eq, inv_a_plus_eq]
      · simp only [a, h1, Complex.ofReal_neg, Complex.ofReal_one, a_minus_eq, inv_a_minus_eq]
    have hterm_s : ∀ j : Fin n,
        (-2 * π * I * (w j : ℂ)) ^ 2 / (4 * ((π : ℂ) * a j)) = -π * (a j)⁻¹ * (w j : ℂ) ^ 2 := fun j => by
      have ha_ne : a j ≠ 0 := fun h => by
        have := congrArg Complex.re h; rw [ha_re, Complex.zero_re] at this; linarith [τ.2]
      field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero, ha_ne]; ring_nf; simp [Complex.I_sq]
    simp_rw [hterm_s, hinv_a]
    have hQT : (latticeReal Q)ᵀ = latticeReal Q := transpose_latticeReal hSymm
    have hw_sq : ∑ j : Fin n, (w j) ^ 2 = v ⬝ᵥ (G *ᵥ v) := by
      have h1 : w ⬝ᵥ w = v ⬝ᵥ (G *ᵥ v) := by
        calc w ⬝ᵥ w = (latticeReal Q *ᵥ v) ⬝ᵥ ((M * Mᵀ) *ᵥ (latticeReal Q *ᵥ v)) := by
              dsimp only [w]; rw [mulVec_dotProduct_eq, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
          _ = v ⬝ᵥ (G *ᵥ v) := by rw [hMMT, quad_mulVec_eq, hQT, hG.2]
      simpa [dotProduct, sq] using h1
    have hw_εsq : ∑ j : Fin n, ε j * (w j) ^ 2 = v ⬝ᵥ (latticeReal Q *ᵥ v) := by
      have h1 : w ⬝ᵥ (diagonal ε *ᵥ w) = v ⬝ᵥ (latticeReal Q *ᵥ v) := by
        have hdetG : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.1.det_pos.ne'
        have hQGQ : latticeReal Q * (G⁻¹ * latticeReal Q * G⁻¹) * latticeReal Q = latticeReal Q := by
          calc latticeReal Q * (G⁻¹ * latticeReal Q * G⁻¹) * latticeReal Q
              = (latticeReal Q * G⁻¹ * latticeReal Q) * (G⁻¹ * latticeReal Q) := by
                simp only [Matrix.mul_assoc]
            _ = latticeReal Q := by
                rw [hG.2, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hdetG, Matrix.one_mul]
        calc w ⬝ᵥ (diagonal ε *ᵥ w)
            = (latticeReal Q *ᵥ v) ⬝ᵥ ((M * diagonal ε * Mᵀ) *ᵥ (latticeReal Q *ᵥ v)) := by
              dsimp only [w]; rw [quad_mulVec_eq, Matrix.transpose_transpose]
          _ = v ⬝ᵥ (latticeReal Q *ᵥ v) := by rw [hMεMT, quad_mulVec_eq, hQT, hQGQ]
      simpa only [dotProduct, Matrix.mulVec_diagonal, sq, mul_comm, mul_left_comm] using h1
    have hw_sq_c : (∑ j : Fin n, (w j : ℂ) ^ 2) = ((v ⬝ᵥ (G *ᵥ v) : ℝ) : ℂ) := by rw [← hw_sq]; push_cast; rfl
    have hw_εsq_c : (∑ j : Fin n, (ε j : ℂ) * (w j : ℂ) ^ 2) = ((v ⬝ᵥ (latticeReal Q *ᵥ v) : ℝ) : ℂ) := by
      rw [← hw_εsq]; push_cast; rfl
    rw [quadC_maxwellMat_eq, ← hw_sq_c, ← hw_εsq_c, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hpref, hexp]

end

end EverythingIsALie.GeneralizedSymmetries.MaxwellSDuality
