/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinPrincipalDoubleCover
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinFrameBundle
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismCore

/-!
# Framed `(1 + k + 1) × (1 + k + 1)` Matrices and Bordism Normal-Frame Helpers

Algebraic and matrix-determinant primitives for 2-dimensional bordisms in `ℝ^{1+k+1}`:

1. **`fin2NormEmb`, `frameMat2`:** places two tangent vectors `v₁, v₂ ∈ ℝ^{1+k+1}` in columns `0`
   and `Fin.last (1 + k)` and a normal `k`-frame `F : Stiefel k (1 + k + 1)` in columns `1..k`.
2. **Orthogonality, `Spin(k)` equivariance, and determinants:** proves `frameMat2_orth`,
   `frameMat2_mul_spinEmbed_inv`, `frameMat2_det_smul`, `frameMat2_det_linearComb`,
   `frameMat2_det_comp` (scaling by `det2`), `frameMat2_snoc_det`, `frameMat2_mul_planarRot_0_last`,
   and `spinEmbed_castSucc_eq_frameMat2`.
3. **Bordism normal Gauss map frame helpers:** `stiefel_tail_zero_of_bordismNormalGaussMap` and
   `stiefel_orth_tangent_of_bordismNormalGaussMap`.
-/

noncomputable section

open Matrix Set Metric Topology Manifold ContDiff Function
open scoped RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Tubular
  SymmetryPhysics.Topology.GeometricBordism.Thom SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
  SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Embedding `Fin k ↪ Fin (1 + k + 1)` and `frameMat2` -/

/-- Embedding `Fin k ↪ Fin (1 + k + 1)` sending `a ↦ 1 + a`, leaving indices `0` and `last` free. -/
def fin2NormEmb (k : ℕ) : Fin k ↪ Fin (1 + k + 1) :=
  ⟨fun a => ⟨1 + a.1, by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

lemma fin2NormEmb_eq (k : ℕ) : (finNatAdd1Emb k).trans Fin.castSuccEmb = fin2NormEmb k := by
  ext a; rfl

lemma zero_ne_last_1k1 (k : ℕ) : (0 : Fin (1 + k + 1)) ≠ Fin.last (1 + k) := fun h => by
  have := congrArg Fin.val h; change 0 = 1 + k at this; omega

lemma zero_notMem_range_fin2NormEmb (k : ℕ) : (0 : Fin (1 + k + 1)) ∉ Set.range (fin2NormEmb k) := by
  rintro ⟨a, ha⟩; have := congrArg Fin.val ha; change 1 + a.1 = 0 at this; omega

lemma last_notMem_range_fin2NormEmb (k : ℕ) : Fin.last (1 + k) ∉ Set.range (fin2NormEmb k) := by
  rintro ⟨a, ha⟩; have := congrArg Fin.val ha; change 1 + a.1 = 1 + k at this; omega

/-- `(1 + k + 1) × (1 + k + 1)` matrix with `v₁` in column `0`, `F` in columns `1..k`, and `v₂` in
column `Fin.last (1 + k)`. -/
def frameMat2 {k : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin (1 + k + 1))) (F : Stiefel k (1 + k + 1)) :
    Matrix (Fin (1 + k + 1)) (Fin (1 + k + 1)) ℝ :=
  Matrix.of fun r j =>
    if j = 0 then v₁ r
    else if j = Fin.last (1 + k) then v₂ r
    else if hj : 1 ≤ j.1 ∧ j.1 < 1 + k then F.1 r ⟨j.1 - 1, by omega⟩
    else 0

lemma frameMat2_zero {k : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin (1 + k + 1))) (F : Stiefel k (1 + k + 1))
    (r : Fin (1 + k + 1)) : frameMat2 v₁ v₂ F r 0 = v₁ r := by simp [frameMat2]

lemma frameMat2_last {k : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin (1 + k + 1))) (F : Stiefel k (1 + k + 1))
    (r : Fin (1 + k + 1)) : frameMat2 v₁ v₂ F r (Fin.last (1 + k)) = v₂ r := by simp [frameMat2]

lemma frameMat2_norm {k : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin (1 + k + 1))) (F : Stiefel k (1 + k + 1))
    (r : Fin (1 + k + 1)) (a : Fin k) : frameMat2 v₁ v₂ F r (fin2NormEmb k a) = F.1 r a := by
  have h0 : fin2NormEmb k a ≠ 0 := fun h => zero_notMem_range_fin2NormEmb k ⟨a, h⟩
  have hL : fin2NormEmb k a ≠ Fin.last (1 + k) := fun h => last_notMem_range_fin2NormEmb k ⟨a, h⟩
  have hlt : 1 ≤ (fin2NormEmb k a).1 ∧ (fin2NormEmb k a).1 < 1 + k := by
    change 1 ≤ 1 + a.1 ∧ 1 + a.1 < 1 + k; omega
  simp only [frameMat2, Matrix.of_apply, if_neg h0, if_neg hL, dif_pos hlt]
  exact congrArg (F.1 r) (Fin.ext (by change 1 + a.1 - 1 = a.1; omega))

lemma fin_cases_2 {k : ℕ} {P : Fin (1 + k + 1) → Prop}
    (h0 : P 0) (hL : P (Fin.last (1 + k))) (hN : ∀ a : Fin k, P (fin2NormEmb k a))
    (j : Fin (1 + k + 1)) : P j := by
  by_cases hj0 : j = 0; · subst hj0; exact h0
  by_cases hjL : j = Fin.last (1 + k); · subst hjL; exact hL
  have h1 : 1 ≤ j.1 := by have := Fin.val_ne_of_ne hj0; change j.1 ≠ 0 at this; omega
  have h2 : j.1 < 1 + k := by have := Fin.val_ne_of_ne hjL; change j.1 ≠ 1 + k at this; omega
  have heq : fin2NormEmb k ⟨j.1 - 1, by omega⟩ = j := Fin.ext (by change 1 + (j.1 - 1) = j.1; omega)
  rw [← heq]; exact hN ⟨j.1 - 1, by omega⟩

/-! ### 2. Orthogonality, `Spin(k)` Equivariance, and Determinant Identities -/

lemma frameMat2_orth {k : ℕ} {v₁ v₂ : EuclideanSpace ℝ (Fin (1 + k + 1))} {F : Stiefel k (1 + k + 1)}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : ⟪v₁, v₂⟫ = 0)
    (h1F : ∀ a : Fin k, ⟪v₁, stiefelCol F a⟫ = 0) (h2F : ∀ a : Fin k, ⟪v₂, stiefelCol F a⟫ = 0) :
    frameMat2 v₁ v₂ F ∈ Matrix.orthogonalGroup (Fin (1 + k + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j; rw [Matrix.mul_apply]
  have hdot : ∀ u w : EuclideanSpace ℝ (Fin (1 + k + 1)), ∑ r, u r * w r = ⟪u, w⟫ := fun u w => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun r _ => by rw [star_trivial, mul_comm]
  have h0L := zero_ne_last_1k1 k
  refine fin_cases_2 (P := fun i => (∑ r, (frameMat2 v₁ v₂ F)ᵀ i r * frameMat2 v₁ v₂ F r j) = (1 : Matrix _ _ ℝ) i j)
    ?_ ?_ ?_ i
  · refine fin_cases_2 (P := fun j => (∑ r, (frameMat2 v₁ v₂ F)ᵀ 0 r * frameMat2 v₁ v₂ F r j) = (1 : Matrix _ _ ℝ) 0 j) ?_ ?_ ?_ j
    · simp [Matrix.transpose_apply, frameMat2_zero, hdot, hv₁]
    · simp [Matrix.transpose_apply, frameMat2_zero, frameMat2_last, hdot, h12, h0L]
    · intro a; simp only [Matrix.transpose_apply, frameMat2_zero, frameMat2_norm,
        Matrix.one_apply_ne (fun h => zero_notMem_range_fin2NormEmb k ⟨a, h.symm⟩)]
      exact (hdot v₁ (stiefelCol F a)).trans (h1F a)
  · refine fin_cases_2 (P := fun j => (∑ r, (frameMat2 v₁ v₂ F)ᵀ (Fin.last (1 + k)) r * frameMat2 v₁ v₂ F r j) = (1 : Matrix _ _ ℝ) (Fin.last (1 + k)) j) ?_ ?_ ?_ j
    · simp [Matrix.transpose_apply, frameMat2_last, frameMat2_zero, hdot, real_inner_comm, h12, h0L.symm]
    · simp [Matrix.transpose_apply, frameMat2_last, hdot, hv₂]
    · intro a; simp only [Matrix.transpose_apply, frameMat2_last, frameMat2_norm,
        Matrix.one_apply_ne (fun h => last_notMem_range_fin2NormEmb k ⟨a, h.symm⟩)]
      exact (hdot v₂ (stiefelCol F a)).trans (h2F a)
  · intro a
    refine fin_cases_2 (P := fun j => (∑ r, (frameMat2 v₁ v₂ F)ᵀ (fin2NormEmb k a) r * frameMat2 v₁ v₂ F r j) = (1 : Matrix _ _ ℝ) (fin2NormEmb k a) j) ?_ ?_ ?_ j
    · simp only [Matrix.transpose_apply, frameMat2_norm, frameMat2_zero,
        Matrix.one_apply_ne (fun h => zero_notMem_range_fin2NormEmb k ⟨a, h⟩)]
      exact (hdot (stiefelCol F a) v₁).trans (by rw [real_inner_comm]; exact h1F a)
    · simp only [Matrix.transpose_apply, frameMat2_norm, frameMat2_last,
        Matrix.one_apply_ne (fun h => last_notMem_range_fin2NormEmb k ⟨a, h⟩)]
      exact (hdot (stiefelCol F a) v₂).trans (by rw [real_inner_comm]; exact h2F a)
    · intro b
      have hF := congrFun (congrFun F.2 a) b; rw [Matrix.mul_apply] at hF
      simp only [Matrix.transpose_apply, frameMat2_norm]
      rw [show (1 : Matrix (Fin (1 + k + 1)) (Fin (1 + k + 1)) ℝ) (fin2NormEmb k a) (fin2NormEmb k b) = (1 : Matrix (Fin k) (Fin k) ℝ) a b by
        by_cases hab : a = b; · subst hab; simp
        · rw [Matrix.one_apply_ne (fun h => hab ((fin2NormEmb k).injective h)), Matrix.one_apply_ne hab]]
      exact hF

lemma frameMat2_mul_spinEmbed_inv {k : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin (1 + k + 1)))
    (F : Stiefel k (1 + k + 1)) (g : SpinGroup k) :
    frameMat2 v₁ v₂ (((soToOrthogonal k) (spinToSO k g)) • F) =
      frameMat2 v₁ v₂ F * (spinToSO (1 + k + 1) (spinEmbed (fin2NormEmb k) g)⁻¹).1 := by
  ext r j; rw [Matrix.mul_apply]
  have hM : ∀ u v : Fin (1 + k + 1), (spinToSO (1 + k + 1) (spinEmbed (fin2NormEmb k) g)⁻¹).1 u v =
      (spinToSO (1 + k + 1) (spinEmbed (fin2NormEmb k) g)).1 v u := fun u v => by
    have hinv : (spinToSO (1 + k + 1) (spinEmbed (fin2NormEmb k) g)⁻¹).1 =
        (spinToSO (1 + k + 1) (spinEmbed (fin2NormEmb k) g)).1ᵀ := by
      have h1 : (spinToSO (1 + k + 1) (spinEmbed (fin2NormEmb k) g)⁻¹).1 *
          (spinToSO (1 + k + 1) (spinEmbed (fin2NormEmb k) g)).1 = 1 := by
        have hm := congrArg Subtype.val (map_mul (spinToSO (1 + k + 1)) (spinEmbed (fin2NormEmb k) g)⁻¹ (spinEmbed (fin2NormEmb k) g))
        rw [inv_mul_cancel, map_one] at hm; exact hm.symm
      have horth := (Matrix.mem_orthogonalGroup_iff (Fin (1 + k + 1)) ℝ).mp (spinToSO (1 + k + 1) (spinEmbed (fin2NormEmb k) g)).2.1
      have h2 := congrArg (· * (spinToSO (1 + k + 1) (spinEmbed (fin2NormEmb k) g)).1ᵀ) h1
      rwa [Matrix.mul_assoc, horth, Matrix.mul_one, Matrix.one_mul] at h2
    rw [hinv, Matrix.transpose_apply]
  refine fin_cases_2 (P := fun j => frameMat2 v₁ v₂ (((soToOrthogonal k) (spinToSO k g)) • F) r j =
      ∑ u, frameMat2 v₁ v₂ F r u * (spinToSO (1 + k + 1) (spinEmbed (fin2NormEmb k) g)⁻¹).1 u j) ?_ ?_ ?_ j
  · rw [frameMat2_zero, Finset.sum_eq_single (0 : Fin (1 + k + 1))]
    · rw [frameMat2_zero, ← map_inv (spinEmbed (fin2NormEmb k)), spinToSO_spinEmbed_apply_notMem_right (fin2NormEmb k) g⁻¹ 0 (zero_notMem_range_fin2NormEmb k), if_pos rfl, mul_one]
    · intro u _ hu; rw [← map_inv (spinEmbed (fin2NormEmb k)), spinToSO_spinEmbed_apply_notMem_right (fin2NormEmb k) g⁻¹ u (zero_notMem_range_fin2NormEmb k), if_neg hu, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [frameMat2_last, Finset.sum_eq_single (Fin.last (1 + k))]
    · rw [frameMat2_last, ← map_inv (spinEmbed (fin2NormEmb k)), spinToSO_spinEmbed_apply_notMem_right (fin2NormEmb k) g⁻¹ (Fin.last (1 + k)) (last_notMem_range_fin2NormEmb k), if_pos rfl, mul_one]
    · intro u _ hu; rw [← map_inv (spinEmbed (fin2NormEmb k)), spinToSO_spinEmbed_apply_notMem_right (fin2NormEmb k) g⁻¹ u (last_notMem_range_fin2NormEmb k), if_neg hu, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a; rw [frameMat2_norm]
    have hsum : ∑ u : Fin (1 + k + 1), frameMat2 v₁ v₂ F r u * (spinToSO (1 + k + 1) (spinEmbed (fin2NormEmb k) g)⁻¹).1 u (fin2NormEmb k a) =
        ∑ b : Fin k, F.1 r b * (spinToSO k g).1 a b := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fin2NormEmb k)))]
      · rw [Finset.sum_image (fun _ _ _ _ h => (fin2NormEmb k).injective h)]
        refine Finset.sum_congr rfl fun b _ => by rw [frameMat2_norm, hM, spinToSO_spinEmbed_apply_mem]
      · intro u _ hu
        have hu' : u ∉ Set.range (fin2NormEmb k) := by rintro ⟨b, rfl⟩; exact hu (Finset.mem_image_of_mem _ (Finset.mem_univ b))
        rw [← map_inv (spinEmbed (fin2NormEmb k)), spinToSO_spinEmbed_apply_notMem_left (fin2NormEmb k) g⁻¹ hu' a, mul_zero]
    rw [hsum]; change (F.1 * (spinToSO k g).1ᵀ) r a = _; rw [Matrix.mul_apply]; rfl

lemma frameMat2_det_smul {k : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin (1 + k + 1)))
    (F : Stiefel k (1 + k + 1)) (g : SpinGroup k) :
    (frameMat2 v₁ v₂ (((soToOrthogonal k) (spinToSO k g)) • F)).det = (frameMat2 v₁ v₂ F).det := by
  rw [frameMat2_mul_spinEmbed_inv, Matrix.det_mul,
    show (spinToSO (1 + k + 1) (spinEmbed (fin2NormEmb k) g)⁻¹).1.det = 1 from (spinToSO (1 + k + 1) _).2.2, mul_one]

/-- Bilinearity and alternating scaling of `det (frameMat2 v₁ v₂ F)` in `(v₁, v₂)`. -/
lemma frameMat2_det_linearComb {k : ℕ} (a b c d : ℝ) (w₁ w₂ : EuclideanSpace ℝ (Fin (1 + k + 1)))
    (F : Stiefel k (1 + k + 1)) :
    (frameMat2 (a • w₁ + c • w₂) (b • w₁ + d • w₂) F).det = (a * d - b * c) * (frameMat2 w₁ w₂ F).det := by
  let e0 : Fin (1 + k + 1) := 0; let eL : Fin (1 + k + 1) := Fin.last (1 + k)
  have h0L : e0 ≠ eL := zero_ne_last_1k1 k
  have hupd1 : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin (1 + k + 1)),
      (frameMat2 u₁ u₂ F)ᵀ = Matrix.updateRow (frameMat2 w₁ u₂ F)ᵀ e0 (fun r => u₁ r) := fun u₁ u₂ => by
    ext j r; by_cases hj : j = 0
    · subst hj; rw [Matrix.updateRow_self, Matrix.transpose_apply, frameMat2_zero]
    · rw [Matrix.updateRow_ne hj, Matrix.transpose_apply, Matrix.transpose_apply]; simp [frameMat2, hj]
  have hupd2 : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin (1 + k + 1)),
      (frameMat2 u₁ u₂ F)ᵀ = Matrix.updateRow (frameMat2 u₁ w₂ F)ᵀ eL (fun r => u₂ r) := fun u₁ u₂ => by
    ext j r; by_cases hj : j = eL
    · subst hj; rw [Matrix.updateRow_self, Matrix.transpose_apply, frameMat2_last]
    · rw [Matrix.updateRow_ne hj, Matrix.transpose_apply, Matrix.transpose_apply]; simp [frameMat2, hj, eL]
  have hadd1 : ∀ u₁ u₁' u₂, (frameMat2 (u₁ + u₁') u₂ F).det = (frameMat2 u₁ u₂ F).det + (frameMat2 u₁' u₂ F).det := fun u₁ u₁' u₂ => by
    rw [← Matrix.det_transpose, hupd1 (u₁ + u₁') u₂,
      show (fun r => (u₁ + u₁') r) = (fun r => u₁ r) + (fun r => u₁' r) from rfl,
      Matrix.det_updateRow_add, ← hupd1 u₁ u₂, ← hupd1 u₁' u₂, Matrix.det_transpose, Matrix.det_transpose]
  have hsmul1 : ∀ (α : ℝ) u₁ u₂, (frameMat2 (α • u₁) u₂ F).det = α * (frameMat2 u₁ u₂ F).det := fun α u₁ u₂ => by
    rw [← Matrix.det_transpose, hupd1 (α • u₁) u₂, show (fun r => (α • u₁) r) = α • (fun r => u₁ r) from rfl,
      Matrix.det_updateRow_smul, ← hupd1 u₁ u₂, Matrix.det_transpose]
  have hadd2 : ∀ u₁ u₂ u₂', (frameMat2 u₁ (u₂ + u₂') F).det = (frameMat2 u₁ u₂ F).det + (frameMat2 u₁ u₂' F).det := fun u₁ u₂ u₂' => by
    rw [← Matrix.det_transpose, hupd2 u₁ (u₂ + u₂'),
      show (fun r => (u₂ + u₂') r) = (fun r => u₂ r) + (fun r => u₂' r) from rfl,
      Matrix.det_updateRow_add, ← hupd2 u₁ u₂, ← hupd2 u₁ u₂', Matrix.det_transpose, Matrix.det_transpose]
  have hsmul2 : ∀ (α : ℝ) u₁ u₂, (frameMat2 u₁ (α • u₂) F).det = α * (frameMat2 u₁ u₂ F).det := fun α u₁ u₂ => by
    rw [← Matrix.det_transpose, hupd2 u₁ (α • u₂), show (fun r => (α • u₂) r) = α • (fun r => u₂ r) from rfl,
      Matrix.det_updateRow_smul, ← hupd2 u₁ u₂, Matrix.det_transpose]
  have hsame : ∀ u, (frameMat2 u u F).det = 0 := fun u => by
    rw [← Matrix.det_transpose]
    exact Matrix.det_zero_of_row_eq h0L (funext fun r => by rw [Matrix.transpose_apply, Matrix.transpose_apply, frameMat2_zero, frameMat2_last])
  have hswap : (frameMat2 w₂ w₁ F).det = -(frameMat2 w₁ w₂ F).det := by
    rw [← Matrix.det_transpose, ← Matrix.det_transpose (frameMat2 w₁ w₂ F)]
    have hsub : (frameMat2 w₂ w₁ F)ᵀ = (frameMat2 w₁ w₂ F)ᵀ.submatrix (Equiv.swap e0 eL) id := by
      ext j r
      refine fin_cases_2 (P := fun j => (frameMat2 w₂ w₁ F)ᵀ j r = (frameMat2 w₁ w₂ F)ᵀ.submatrix (Equiv.swap e0 eL) id j r) ?_ ?_ ?_ j
      · rw [Matrix.submatrix_apply, id_eq, Equiv.swap_apply_left, Matrix.transpose_apply, Matrix.transpose_apply, frameMat2_zero, frameMat2_last]
      · rw [Matrix.submatrix_apply, id_eq, Equiv.swap_apply_right, Matrix.transpose_apply, Matrix.transpose_apply, frameMat2_zero, frameMat2_last]
      · intro a
        rw [Matrix.submatrix_apply, id_eq, Equiv.swap_apply_of_ne_of_ne
          (fun h => zero_notMem_range_fin2NormEmb k ⟨a, h⟩) (fun h => last_notMem_range_fin2NormEmb k ⟨a, h⟩),
          Matrix.transpose_apply, Matrix.transpose_apply, frameMat2_norm, frameMat2_norm]
    rw [hsub, Matrix.det_permute, Equiv.Perm.sign_swap h0L]; simp
  rw [hadd1, hsmul1, hsmul1, hadd2, hadd2, hsmul2, hsmul2, hsmul2, hsmul2, hsame, hsame, hswap]; ring

lemma frameMat2_det_comp {k : ℕ} (L : E2 →L[ℝ] EuclideanSpace ℝ (Fin (1 + k + 1))) (M : E2 →L[ℝ] E2)
    (F : Stiefel k (1 + k + 1)) :
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    (frameMat2 (L (M (e0, 0))) (L (M (0, e0))) F).det = det2 M * (frameMat2 (L (e0, 0)) (L (0, e0)) F).det := by
  intro e0
  have hdec : ∀ v : E2, L v = (v.1 0) • L (e0, 0) + (v.2 0) • L (0, e0) := fun v => by
    have hv : v = (v.1 0) • (e0, 0) + (v.2 0) • (0, e0) :=
      Prod.ext (by ext i; rw [Subsingleton.elim i 0]; simp [e0]) (by ext i; rw [Subsingleton.elim i 0]; simp [e0])
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  rw [hdec (M (e0, 0)), hdec (M (0, e0)), frameMat2_det_linearComb]; rfl

lemma frameMat2_snoc_det {k : ℕ} (v : EuclideanSpace ℝ (Fin (1 + k))) (α : ℝ) (F : Stiefel k (1 + k)) :
    (frameMat2 (snocVec (1 + k) (v, 0)) (snocVec (1 + k) (0, α)) (padStiefel (Nat.le_succ (1 + k)) F)).det =
      α * (frameMat1 v F).det := by
  let A := frameMat2 (snocVec (1 + k) (v, 0)) (snocVec (1 + k) (0, α)) (padStiefel (Nat.le_succ (1 + k)) F)
  rw [Matrix.det_succ_row A (Fin.last (1 + k)), Finset.sum_eq_single (Fin.last (1 + k))]
  · have hsign : (-1 : ℝ) ^ ((Fin.last (1 + k) : ℕ) + (Fin.last (1 + k) : ℕ)) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have hentry : A (Fin.last (1 + k)) (Fin.last (1 + k)) = α := by dsimp only [A]; rw [frameMat2_last, snocVec_last]
    have hsub : A.submatrix (Fin.last (1 + k)).succAbove (Fin.last (1 + k)).succAbove = frameMat1 v F := by
      ext r c; rw [Matrix.submatrix_apply, Fin.succAbove_last]
      refine Fin.addCases (fun c0 => ?_) (fun a => ?_) c
      · rw [Subsingleton.elim c0 0, frameMat1_castAdd]
        dsimp only [A]; rw [show (Fin.castAdd k (0 : Fin 1)).castSucc = 0 from rfl, frameMat2_zero, snocVec_castSucc]
      · rw [frameMat1_natAdd]
        dsimp only [A]; rw [show (Fin.natAdd 1 a).castSucc = fin2NormEmb k a from Fin.ext (by change 1 + a.1 = 1 + a.1; rfl), frameMat2_norm]; simp [padStiefel]
    rw [hsign, one_mul, hentry, hsub]
  · intro j _ hj
    refine fin_cases_2 (P := fun j => j ≠ Fin.last (1 + k) → (-1) ^ ((Fin.last (1 + k) : ℕ) + (j : ℕ)) * A (Fin.last (1 + k)) j *
        (A.submatrix (Fin.last (1 + k)).succAbove j.succAbove).det = 0) ?_ ?_ ?_ j hj
    · intro _; dsimp only [A]; rw [frameMat2_zero, snocVec_last, mul_zero, zero_mul]
    · intro h; exact absurd rfl h
    · intro a _; dsimp only [A]
      rw [frameMat2_norm, show (padStiefel (Nat.le_succ (1 + k)) F).1 (Fin.last (1 + k)) a = 0 by simp [padStiefel], mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma frameMat2_mul_planarRot_0_last {k : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin (1 + k + 1)))
    (F : Stiefel k (1 + k + 1)) (θ : ℝ) :
    frameMat2 v₁ v₂ F * (planarRot (0 : Fin (1 + k + 1)) (Fin.last (1 + k)) (zero_ne_last_1k1 k) θ).1 =
      frameMat2 (Real.cos θ • v₁ + Real.sin θ • v₂) ((-Real.sin θ) • v₁ + Real.cos θ • v₂) F := by
  have h0L : (0 : Fin (1 + k + 1)) ≠ Fin.last (1 + k) := zero_ne_last_1k1 k
  ext r j; rw [Matrix.mul_apply]
  refine fin_cases_2 (P := fun j => (∑ u, frameMat2 v₁ v₂ F r u * (planarRot 0 (Fin.last (1 + k)) h0L θ).1 u j) =
      frameMat2 (Real.cos θ • v₁ + Real.sin θ • v₂) ((-Real.sin θ) • v₁ + Real.cos θ • v₂) F r j) ?_ ?_ ?_ j
  · rw [Finset.sum_eq_add (0 : Fin (1 + k + 1)) (Fin.last (1 + k)) h0L
      (fun u _ hu => by simp [planarRot, planarRotMat, hu.1, hu.2]) (by simp) (by simp)]
    simp [planarRot, planarRotMat, h0L, h0L.symm, frameMat2_zero, frameMat2_last, mul_comm]
  · rw [Finset.sum_eq_add (0 : Fin (1 + k + 1)) (Fin.last (1 + k)) h0L
      (fun u _ hu => by simp [planarRot, planarRotMat, hu.1, hu.2]) (by simp) (by simp)]
    simp [planarRot, planarRotMat, h0L.symm, frameMat2_zero, frameMat2_last]; ring
  · intro a
    have ha0 : fin2NormEmb k a ≠ 0 := fun h => zero_notMem_range_fin2NormEmb k ⟨a, h⟩
    have haL : fin2NormEmb k a ≠ Fin.last (1 + k) := fun h => last_notMem_range_fin2NormEmb k ⟨a, h⟩
    rw [Finset.sum_eq_single (fin2NormEmb k a) (fun u _ hu => by simp [planarRot, planarRotMat, ha0, haL, hu]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [planarRot, planarRotMat, ha0, haL, frameMat2_norm]

lemma spinEmbed_castSucc_eq_frameMat2 {k : ℕ} (t : EuclideanSpace ℝ (Fin (1 + k)))
    (F : Stiefel k (1 + k)) (h : SpinGroup (1 + k)) (hh : (spinToSO (1 + k) h).1 = frameMat1 t F) :
    (spinToSO (1 + k + 1) (spinEmbed Fin.castSuccEmb h)).1 =
      frameMat2 (snocVec (1 + k) (t, 0)) (snocVec (1 + k) (0, 1)) (padStiefel (Nat.le_succ (1 + k)) F) := by
  have hL : Fin.last (1 + k) ∉ Set.range (Fin.castSuccEmb (n := 1 + k)) := by
    rintro ⟨r, hr⟩; have := congrArg Fin.val hr; simp at this; omega
  ext r j; refine Fin.lastCases ?_ (fun r' => ?_) r
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [spinToSO_spinEmbed_apply_notMem_right Fin.castSuccEmb h (Fin.last (1 + k)) hL, if_pos rfl, frameMat2_last, snocVec_last]
    · change (spinToSO (1 + k + 1) (spinEmbed Fin.castSuccEmb h)).1 (Fin.last (1 + k)) (Fin.castSuccEmb j') = _
      rw [spinToSO_spinEmbed_apply_notMem_left Fin.castSuccEmb h hL j']
      refine Fin.addCases (fun c0 => ?_) (fun a => ?_) j'
      · rw [Subsingleton.elim c0 0, show (Fin.castAdd k (0 : Fin 1)).castSucc = 0 from rfl, frameMat2_zero, snocVec_last]
      · rw [show (Fin.natAdd 1 a).castSucc = fin2NormEmb k a from Fin.ext (by change 1 + a.1 = 1 + a.1; rfl), frameMat2_norm]; simp [padStiefel]
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [spinToSO_spinEmbed_apply_notMem_right Fin.castSuccEmb h r'.castSucc hL, if_neg (Fin.castSucc_ne_last r'), frameMat2_last, snocVec_castSucc]; rfl
    · change (spinToSO (1 + k + 1) (spinEmbed Fin.castSuccEmb h)).1 (Fin.castSuccEmb r') (Fin.castSuccEmb j') = _
      rw [spinToSO_spinEmbed_apply_mem, hh]
      refine Fin.addCases (fun c0 => ?_) (fun a => ?_) j'
      · rw [Subsingleton.elim c0 0, frameMat1_castAdd]
        change t r' = frameMat2 _ _ _ r'.castSucc (Fin.castAdd k (0 : Fin 1)).castSucc
        rw [show (Fin.castAdd k (0 : Fin 1)).castSucc = 0 from rfl, frameMat2_zero, snocVec_castSucc]
      · rw [frameMat1_natAdd, show (Fin.natAdd 1 a).castSucc = fin2NormEmb k a from Fin.ext (by change 1 + a.1 = 1 + a.1; rfl), frameMat2_norm]; simp [padStiefel]

/-! ### 3. Bordism Normal Gauss Map Frame Helpers -/

lemma stiefel_tail_zero_of_bordismNormalGaussMap {n k N : ℕ} {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U] {E : U → EuclideanSpace ℝ (Fin (n + k + 1))}
    (himm : ∀ z, Function.Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E z)) (hN1 : n + k + 1 ≤ N)
    {z : U} {F : Stiefel k N} (hF : stiefelToGr F = bordismNormalGaussMap n E himm hN1 z)
    {i : Fin N} (hi : n + k + 1 ≤ i.1) (a : Fin k) : F.1 i a = 0 := by
  have hFFt : F.1 * F.1ᵀ = bordismNormalProjMatrix n E hN1 z := congrArg Subtype.val hF
  have hcol : F.1ᵀ *ᵥ (EuclideanSpace.single i (1 : ℝ) : Fin N → ℝ) = 0 := by
    have hnorm0 : ‖(WithLp.toLp 2 (F.1ᵀ *ᵥ (EuclideanSpace.single i (1 : ℝ) : Fin N → ℝ)) : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 0 := by
      have h1 : (F.1 * F.1ᵀ) *ᵥ (EuclideanSpace.single i (1 : ℝ) : Fin N → ℝ) = 0 := by
        rw [hFFt, bordismNormalProjMatrix_mulVec]
        have hp0 : projVec hN1 (EuclideanSpace.single i (1 : ℝ)) = 0 := by
          ext r; rw [projVec_apply, PiLp.single_apply, if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]; rfl
        ext j; change (padVec hN1 (normalProj (n + 1) E z (projVec hN1 (EuclideanSpace.single i (1 : ℝ))))) j = 0
        rw [hp0, map_zero, map_zero]; rfl
      rw [EuclideanSpace.norm_sq_eq]
      have hdot := Matrix.dotProduct_mulVec (EuclideanSpace.single i (1 : ℝ) : Fin N → ℝ) F.1 (F.1ᵀ *ᵥ (EuclideanSpace.single i (1 : ℝ) : Fin N → ℝ))
      rw [Matrix.mulVec_mulVec, h1, dotProduct_zero, ← Matrix.mulVec_transpose] at hdot
      convert hdot.symm using 1; exact Finset.sum_congr rfl fun b _ => by simp [Real.norm_eq_abs, sq]
    ext b; have h0 := sq_eq_zero_iff.mp hnorm0; rw [norm_eq_zero] at h0
    exact congrArg (fun v : EuclideanSpace ℝ (Fin k) => v b) h0
  have ha := congrFun hcol a; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at ha; exact ha

lemma stiefel_orth_tangent_of_bordismNormalGaussMap {n k N : ℕ} {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U] {E : U → EuclideanSpace ℝ (Fin (n + k + 1))}
    (himm : ∀ z, Function.Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E z)) (hN1 : n + k + 1 ≤ N)
    {z : U} {F : Stiefel k N} (hF : stiefelToGr F = bordismNormalGaussMap n E himm hN1 z)
    {v : EuclideanSpace ℝ (Fin (n + k + 1))} (hv : v ∈ tangentSubspace (n + 1) E z) (a : Fin k) :
    ⟪v, projVec hN1 (stiefelCol F a)⟫ = 0 := by
  have hFFt : F.1 * F.1ᵀ = bordismNormalProjMatrix n E hN1 z := congrArg Subtype.val hF
  have hproj0 : bordismNormalProjOp n E hN1 z (padVec hN1 v) = 0 := by
    simp only [bordismNormalProjOp, ContinuousLinearMap.comp_apply, projVec_padVec,
      normalProj_eq_id_sub, _root_.sub_apply, ContinuousLinearMap.id_apply,
      Submodule.starProjection_eq_self_iff.mpr hv, sub_self, map_zero]
  have hcol : F.1ᵀ *ᵥ (padVec hN1 v : Fin N → ℝ) = 0 := by
    have hnorm0 : ‖(WithLp.toLp 2 (F.1ᵀ *ᵥ (padVec hN1 v : Fin N → ℝ)) : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 0 := by
      have h1 : (F.1 * F.1ᵀ) *ᵥ (padVec hN1 v : Fin N → ℝ) = 0 := by
        rw [hFFt, bordismNormalProjMatrix_mulVec, hproj0]; rfl
      rw [EuclideanSpace.norm_sq_eq]
      have hdot := Matrix.dotProduct_mulVec (padVec hN1 v : Fin N → ℝ) F.1 (F.1ᵀ *ᵥ (padVec hN1 v : Fin N → ℝ))
      rw [Matrix.mulVec_mulVec, h1, dotProduct_zero, ← Matrix.mulVec_transpose] at hdot
      convert hdot.symm using 1; exact Finset.sum_congr rfl fun b _ => by simp [Real.norm_eq_abs, sq]
    ext b; have h0 := sq_eq_zero_iff.mp hnorm0; rw [norm_eq_zero] at h0
    exact congrArg (fun u : EuclideanSpace ℝ (Fin k) => u b) h0
  have ha := congrFun hcol a
  rw [Matrix.mulVec, dotProduct, sum_fin_pad_zero hN1 _ fun i hi => by rw [padVec_apply_ge hN1 _ hi, mul_zero]] at ha
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have ha' : ∑ r : Fin (n + k + 1), F.1ᵀ a ⟨r.1, lt_of_lt_of_le r.2 hN1⟩ * (padVec hN1 v) ⟨r.1, lt_of_lt_of_le r.2 hN1⟩ = 0 := ha
  rw [← ha']
  exact Finset.sum_congr rfl fun r _ => by
    rw [Matrix.transpose_apply, padVec_apply_lt hN1 _ r.2, star_trivial, projVec_apply]; rfl

end SymmetryPhysics.Topology.GeometricBordism.Theta
