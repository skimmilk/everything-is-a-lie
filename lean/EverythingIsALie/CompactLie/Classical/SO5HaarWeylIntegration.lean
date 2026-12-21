/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.Sp2HaarWeylIntegration

/-!
# Surjectivity of `Spin(5) → SO(5)`, Haar Measure, Weyl Integration, and Schur Orthogonality

Establishes the complete `SO(5) ≅ Sp(2) / ℤ₂` harmonic analysis pipeline from `CompactSp 2`:
1. **Surjectivity of `spin5ToSO5 : CompactSp 2 →* CompactSO 5`** via Clifford-algebraic 2-plane
   spin rotations in `CompactSp 2` and 4-step orthonormal frame alignment.
2. Compact topological/Borel group instances on `CompactSO 5`, continuity of `spin5ToSO5`, and the
   unique bi-invariant Haar probability measure `so5HaarMeasure := sp2HaarMeasure.map spin5ToSO5`.
3. **Haar-Measure Weyl Integration Formula for `CompactSO 5`:**
   `∫ R, f R ∂so5HaarMeasure = sp2WeylIntegral (fun θ₁ θ₂ => f (spin5ToSO5 (sp2Torus θ₁ θ₂)))`.
4. **Haar-Measure Schur Character Orthogonality for `CompactSO 5`** on all even-spin `Sp(2)`
   weights (`Even a`, matching `1, 5, 10, 14, ...`), concrete `SO(5)` matrix-trace checks, and the
   combined `Sp(2)` / `SO(5)` master theorem.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
open scoped Matrix BigOperators
open MeasureTheory
noncomputable section

private abbrev Mat4C := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Mat5R := Matrix (Fin 5) (Fin 5) ℝ

/-! ### 1. Clifford Algebra of `skew4Mat` and Surjectivity of `spin5ToSO5` -/

private lemma skew4Mat_mul_conjTranspose_self (x : Fin 6 → ℝ) :
    skew4Mat x * (skew4Mat x)ᴴ = ((dotProduct x x : ℝ) : ℂ) • (1 : Mat4C) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_six, dotProduct]
  by_cases hij : i = j
  · subst hij; fin_cases i <;> (simp [skew4Mat]; linear_combination -((x 1 : ℂ) ^ 2 + (x 3 : ℂ) ^ 2 + (x 5 : ℂ) ^ 2) * Complex.I_sq)
  · fin_cases i <;> fin_cases j <;> simp_all [skew4Mat] <;> ring

private lemma skew4Mat_mul_conjTranspose_add (x y : Fin 6 → ℝ) :
    skew4Mat x * (skew4Mat y)ᴴ + skew4Mat y * (skew4Mat x)ᴴ =
      ((2 * dotProduct x y : ℝ) : ℂ) • (1 : Mat4C) := by
  have hxy := skew4Mat_mul_conjTranspose_self (x + y)
  have hx := skew4Mat_mul_conjTranspose_self x
  have hy := skew4Mat_mul_conjTranspose_self y
  rw [skew4Mat_add, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul] at hxy
  have hdot : dotProduct (x + y) (x + y) = dotProduct x x + dotProduct y y + 2 * dotProduct x y := by
    simp only [dotProduct, Pi.add_apply]; rw [Fin.sum_univ_six]; simp only [Fin.sum_univ_six]; ring
  rw [hdot, Complex.ofReal_add, Complex.ofReal_add, add_smul, add_smul, ← hx, ← hy] at hxy
  ext i j
  have hij := congrFun (congrFun hxy i) j
  simp only [Matrix.add_apply] at hij ⊢
  linear_combination hij

private lemma skew4Mat_conjTranspose_transpose (x : Fin 6 → ℝ) :
    ((skew4Mat x)ᴴ)ᵀ = -(skew4Mat x)ᴴ := by
  ext i j
  have hT := congrFun (congrFun (skew4Mat_transpose x) j) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] at hT ⊢
  rw [hT, star_neg]

private lemma skew4Mat_conjTranspose_mul_add (x y : Fin 6 → ℝ) :
    (skew4Mat x)ᴴ * skew4Mat y + (skew4Mat y)ᴴ * skew4Mat x =
      ((2 * dotProduct x y : ℝ) : ℂ) • (1 : Mat4C) := by
  have h := congrArg Matrix.transpose (skew4Mat_mul_conjTranspose_add x y)
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one,
    skew4Mat_transpose, skew4Mat_conjTranspose_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg] at h
  rwa [add_comm] at h

private lemma skew4Mat_e0_conjTranspose :
    (skew4Mat (Pi.single 0 (1 : ℝ)))ᴴ = -skew4Mat (Pi.single 0 (1 : ℝ)) := by
  ext i j; rw [Matrix.conjTranspose_apply, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> simp [skew4Mat]

private lemma lin_comb_mul (c s : ℂ) (A B X : Mat4C) :
    (c • (1 : Mat4C) + s • A) * X * (c • (1 : Mat4C) + s • B) =
      (c ^ 2) • X + (c * s) • (A * X + X * B) + (s ^ 2) • (A * X * B) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul, smul_add, sq]
  rw [mul_comm s c]; abel

private abbrev embed5 (w : Fin 5 → ℝ) : Fin 6 → ℝ := Fin.cons 0 w

private lemma dotProduct_embed5 (u v : Fin 5 → ℝ) :
    dotProduct (embed5 u) (embed5 v) = dotProduct u v := by
  simp [dotProduct, embed5, Fin.sum_univ_succ]

private lemma dotProduct_embed5_e0 (u : Fin 5 → ℝ) :
    dotProduct (embed5 u) (Pi.single 0 (1 : ℝ)) = 0 := by
  simp [dotProduct, embed5, Fin.sum_univ_succ]

private lemma spin5Mat_mulVec_eq (U : CompactSp 2) (w : Fin 5 → ℝ) :
    spin5Mat U *ᵥ w = fun i : Fin 5 =>
      unskew4 ((sp2ToSU4 U).1 * skew4Mat (embed5 w) * (sp2ToSU4 U).1ᵀ) i.succ := by
  ext i
  have h6 : spin6Mat (sp2ToSU4 U) *ᵥ embed5 w =
      unskew4 ((sp2ToSU4 U).1 * skew4Mat (embed5 w) * (sp2ToSU4 U).1ᵀ) := by
    rw [spin6Mat, LinearMap.toMatrix'_mulVec]; rfl
  have hi := congrFun h6 i.succ
  rw [← hi]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, embed5, Fin.cons_zero,
    Fin.cons_succ, mul_zero, zero_add, spin5Mat, Matrix.submatrix_apply]

private lemma sp2_plane_rot_props {u v : Fin 5 → ℝ} (hu : dotProduct u u = 1)
    (hv : dotProduct v v = 1) (huv : dotProduct u v = 0) (θ : ℝ) :
    let A : Mat4C := skew4Mat (embed5 u) * (skew4Mat (embed5 v))ᴴ
    let M : Mat4C := (Real.cos (θ / 2) : ℂ) • (1 : Mat4C) + (Real.sin (θ / 2) : ℂ) • A
    M * Mᴴ = 1 ∧ Mᵀ * skew4Mat (Pi.single 0 (1 : ℝ)) * M = skew4Mat (Pi.single 0 (1 : ℝ)) ∧
    M * skew4Mat (embed5 u) * Mᵀ = skew4Mat (embed5 (Real.cos θ • u - Real.sin θ • v)) ∧
    M * skew4Mat (embed5 v) * Mᵀ = skew4Mat (embed5 (Real.sin θ • u + Real.cos θ • v)) ∧
    (∀ w : Fin 5 → ℝ, dotProduct u w = 0 → dotProduct v w = 0 →
      M * skew4Mat (embed5 w) * Mᵀ = skew4Mat (embed5 w)) := by
  intro A M
  set c : ℂ := (Real.cos (θ / 2) : ℂ); set s : ℂ := (Real.sin (θ / 2) : ℂ)
  set Su := skew4Mat (embed5 u); set Sv := skew4Mat (embed5 v); set J₀ := skew4Mat (Pi.single 0 (1 : ℝ))
  have hJ0H : J₀ᴴ = -J₀ := skew4Mat_e0_conjTranspose
  have hSuSu : Su * Suᴴ = 1 := by rw [skew4Mat_mul_conjTranspose_self, dotProduct_embed5, hu]; simp
  have hSvSv : Sv * Svᴴ = 1 := by rw [skew4Mat_mul_conjTranspose_self, dotProduct_embed5, hv]; simp
  have hSvSv' : Svᴴ * Sv = 1 := by
    have h := skew4Mat_conjTranspose_mul_add (embed5 v) (embed5 v)
    rw [dotProduct_embed5, hv, show (2 * (1 : ℝ) : ℝ) = 2 by norm_num] at h
    ext i j; have hij := congrFun (congrFun h i) j; simp only [Matrix.add_apply, Matrix.smul_apply,
      Complex.ofReal_ofNat, smul_eq_mul] at hij; linear_combination hij / 2
  have hSuSv : Su * Svᴴ = -(Sv * Suᴴ) := eq_neg_of_add_eq_zero_left <| by
    simpa [dotProduct_embed5, huv] using skew4Mat_mul_conjTranspose_add (embed5 u) (embed5 v)
  have hSvSu' : Svᴴ * Su = -(Suᴴ * Sv) := eq_neg_of_add_eq_zero_left <| by
    simpa [dotProduct_embed5, huv, dotProduct_comm] using skew4Mat_conjTranspose_mul_add (embed5 v) (embed5 u)
  have hAH : Aᴴ = -A := by
    change (Su * Svᴴ)ᴴ = -(Su * Svᴴ); rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSuSv, neg_neg]
  have hAT : Aᵀ = Svᴴ * Su := by
    change (Su * Svᴴ)ᵀ = _; rw [Matrix.transpose_mul, skew4Mat_transpose, skew4Mat_conjTranspose_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hA2 : A * A = -1 := by
    calc (Su * Svᴴ) * (Su * Svᴴ) = Su * (Svᴴ * Su) * Svᴴ := by simp only [Matrix.mul_assoc]
      _ = -((Su * Suᴴ) * (Sv * Svᴴ)) := by rw [hSvSu']; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -1 := by rw [hSuSu, hSvSv, Matrix.mul_one]
  have hAT2 : Aᵀ * Aᵀ = -1 := by rw [← Matrix.transpose_mul, hA2, Matrix.transpose_neg, Matrix.transpose_one]
  have hMT : Mᵀ = c • (1 : Mat4C) + s • Aᵀ := by simp [M, c, s]
  have hcs : c ^ 2 + s ^ 2 = 1 := by dsimp only [c, s]; exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have h2c : c ^ 2 - s ^ 2 = (Real.cos θ : ℂ) := by
    have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; dsimp only [c, s]; exact_mod_cast h.symm
  have h2s : 2 * c * s = (Real.sin θ : ℂ) := by
    have h := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
    have h' : 2 * Real.cos (θ / 2) * Real.sin (θ / 2) = Real.sin θ := by linarith
    dsimp only [c, s]; exact_mod_cast h'
  have hunit : M * Mᴴ = 1 := by
    have hMH : Mᴴ = c • (1 : Mat4C) + s • (-A) := by
      simp only [M, c, s, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal, hAH]
    calc M * Mᴴ = M * (1 : Mat4C) * Mᴴ := by rw [Matrix.mul_one]
      _ = (c ^ 2) • (1 : Mat4C) + (c * s) • (A * 1 + 1 * (-A)) + (s ^ 2) • (A * 1 * (-A)) := by
            rw [hMH]; exact lin_comb_mul c s A (-A) 1
      _ = (c ^ 2 + s ^ 2) • (1 : Mat4C) := by
            simp only [Matrix.mul_one, Matrix.one_mul, add_neg_cancel, smul_zero, add_zero,
              Matrix.mul_neg, hA2, neg_neg, ← add_smul]
      _ = 1 := by rw [hcs, one_smul]
  have hJ0 : Mᵀ * J₀ * M = J₀ := by
    have hATJ : Aᵀ * J₀ + J₀ * A = 0 := by
      have hv0 : Svᴴ * J₀ = -(J₀ᴴ * Sv) := eq_neg_of_add_eq_zero_left <| by
        simpa [dotProduct_embed5_e0] using skew4Mat_conjTranspose_mul_add (embed5 v) (Pi.single 0 (1 : ℝ))
      have hu0 : Su * J₀ᴴ = -(J₀ * Suᴴ) := eq_neg_of_add_eq_zero_left <| by
        simpa [dotProduct_embed5_e0] using skew4Mat_mul_conjTranspose_add (embed5 u) (Pi.single 0 (1 : ℝ))
      have h1 : Aᵀ * J₀ = -(J₀ * A) := by
        calc Aᵀ * J₀ = Svᴴ * (Su * J₀) := by rw [hAT, Matrix.mul_assoc]
          _ = Svᴴ * (-(Su * J₀ᴴ)) := by simp only [hJ0H, Matrix.mul_neg, neg_neg]
          _ = (Svᴴ * J₀) * Suᴴ := by rw [hu0, neg_neg, Matrix.mul_assoc]
          _ = -(J₀ᴴ * Sv * Suᴴ) := by rw [hv0, Matrix.neg_mul, Matrix.mul_assoc]
          _ = J₀ * (Sv * Suᴴ) := by rw [hJ0H, Matrix.neg_mul, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
          _ = -(J₀ * A) := by rw [show Sv * Suᴴ = -A from (neg_eq_iff_eq_neg.mpr hSuSv).symm, Matrix.mul_neg]
      rw [h1, neg_add_cancel]
    have hATJA : Aᵀ * J₀ * A = J₀ := by
      rw [eq_neg_of_add_eq_zero_left hATJ, Matrix.neg_mul, Matrix.mul_assoc, hA2, Matrix.mul_neg, Matrix.mul_one, neg_neg]
    rw [hMT, lin_comb_mul, hATJ, smul_zero, add_zero, hATJA, ← add_smul, hcs, one_smul]
  have hAu : A * Su = -Sv := by
    calc (Su * Svᴴ) * Su = Su * (Svᴴ * Su) := Matrix.mul_assoc _ _ _
      _ = -(Su * Suᴴ * Sv) := by rw [hSvSu']; simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -Sv := by rw [hSuSu, Matrix.one_mul]
  have hSuAT : Su * Aᵀ = -Sv := by rw [hAT, ← Matrix.mul_assoc]; exact hAu
  have hAv : A * Sv = Su := by rw [Matrix.mul_assoc, hSvSv', Matrix.mul_one]
  have hSvAT : Sv * Aᵀ = Su := by rw [hAT, ← Matrix.mul_assoc, hSvSv, Matrix.one_mul]
  have hAuAT : A * Su * Aᵀ = -Su := by rw [hAu, Matrix.neg_mul, hSvAT]
  have hAvAT : A * Sv * Aᵀ = -Sv := by rw [hAv, hSuAT]
  refine ⟨hunit, hJ0, ?_, ?_, fun w huw hvw => ?_⟩
  · have hemb : embed5 (Real.cos θ • u - Real.sin θ • v) = Real.cos θ • embed5 u + (-Real.sin θ) • embed5 v := by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [embed5, sub_eq_add_neg]
    rw [hemb, skew4Mat_add, skew4Mat_smul, skew4Mat_smul, Complex.ofReal_neg, hMT, lin_comb_mul,
      hAuAT, hAu, hSuAT, ← h2c, ← h2s, sub_smul, neg_smul, smul_neg]
    have hsum : (c * s) • (-Sv + -Sv) = -((2 * c * s) • Sv) := by
      rw [← neg_add, smul_neg, ← two_smul ℂ Sv, smul_smul]; congr 2; ring
    rw [hsum]; abel
  · have hemb : embed5 (Real.sin θ • u + Real.cos θ • v) = Real.sin θ • embed5 u + Real.cos θ • embed5 v := by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [embed5]
    rw [hemb, skew4Mat_add, skew4Mat_smul, skew4Mat_smul, hMT, lin_comb_mul,
      hAvAT, hAv, hSvAT, ← h2c, ← h2s, sub_smul, smul_neg]
    have hsum : (c * s) • (Su + Su) = (2 * c * s) • Su := by
      rw [← two_smul ℂ Su, smul_smul]; congr 1; ring
    rw [hsum]; abel
  · have h1 : Svᴴ * skew4Mat (embed5 w) = -((skew4Mat (embed5 w))ᴴ * Sv) := eq_neg_of_add_eq_zero_left <| by
      simpa [dotProduct_embed5, hvw] using skew4Mat_conjTranspose_mul_add (embed5 v) (embed5 w)
    have h2 : Su * (skew4Mat (embed5 w))ᴴ = -(skew4Mat (embed5 w) * Suᴴ) := eq_neg_of_add_eq_zero_left <| by
      simpa [dotProduct_embed5, huw] using skew4Mat_mul_conjTranspose_add (embed5 u) (embed5 w)
    have hcomm : A * skew4Mat (embed5 w) + skew4Mat (embed5 w) * Aᵀ = 0 := by
      have hAx : A * skew4Mat (embed5 w) = skew4Mat (embed5 w) * (Suᴴ * Sv) := by
        calc Su * Svᴴ * skew4Mat (embed5 w) = Su * (Svᴴ * skew4Mat (embed5 w)) := Matrix.mul_assoc _ _ _
          _ = -(Su * (skew4Mat (embed5 w))ᴴ) * Sv := by rw [h1]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          _ = skew4Mat (embed5 w) * (Suᴴ * Sv) := by rw [h2]; simp only [neg_neg, Matrix.mul_assoc]
      rw [hAx, hAT, hSvSu', Matrix.mul_neg, add_neg_cancel]
    have hAxAT : A * skew4Mat (embed5 w) * Aᵀ = skew4Mat (embed5 w) := by
      rw [eq_neg_of_add_eq_zero_left hcomm, Matrix.neg_mul, Matrix.mul_assoc, hAT2, Matrix.mul_neg, Matrix.mul_one, neg_neg]
    rw [hMT, lin_comb_mul, hcomm, smul_zero, add_zero, hAxAT, ← add_smul, hcs, one_smul]

private def sp2PlaneRot {u v : Fin 5 → ℝ} (hu : dotProduct u u = 1)
    (hv : dotProduct v v = 1) (huv : dotProduct u v = 0) (θ : ℝ) : CompactSp 2 :=
  let M : Mat4C := (Real.cos (θ / 2) : ℂ) • (1 : Mat4C) + (Real.sin (θ / 2) : ℂ) • (skew4Mat (embed5 u) * (skew4Mat (embed5 v))ᴴ)
  let hP := sp2_plane_rot_props hu hv huv θ
  ⟨⟨M.reindex fin2SumEquivFin4.symm fin2SumEquivFin4.symm, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex]
      change Matrix.reindexAlgEquiv ℂ ℂ fin2SumEquivFin4.symm M *
        Matrix.reindexAlgEquiv ℂ ℂ fin2SumEquivFin4.symm Mᴴ = 1
      rw [← map_mul, hP.1, map_one]⟩,
   by
    have hJ : (Matrix.J (Fin 2) ℂ) = (skew4Mat (Pi.single 0 (1 : ℝ))).reindex fin2SumEquivFin4.symm fin2SumEquivFin4.symm := by
      ext i j; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      fin_cases i <;> fin_cases j <;> simp [Matrix.J, skew4Mat, fin2SumEquivFin4]
    rw [Matrix.transpose_reindex, hJ]
    change Matrix.reindexAlgEquiv ℂ ℂ fin2SumEquivFin4.symm Mᵀ *
      Matrix.reindexAlgEquiv ℂ ℂ fin2SumEquivFin4.symm (skew4Mat (Pi.single 0 (1 : ℝ))) *
      Matrix.reindexAlgEquiv ℂ ℂ fin2SumEquivFin4.symm M =
      Matrix.reindexAlgEquiv ℂ ℂ fin2SumEquivFin4.symm (skew4Mat (Pi.single 0 (1 : ℝ)))
    rw [← map_mul, ← map_mul, hP.2.1]⟩

private lemma sp2ToSU4_sp2PlaneRot {u v : Fin 5 → ℝ} (hu : dotProduct u u = 1)
    (hv : dotProduct v v = 1) (huv : dotProduct u v = 0) (θ : ℝ) :
    (sp2ToSU4 (sp2PlaneRot hu hv huv θ)).1 =
      (Real.cos (θ / 2) : ℂ) • (1 : Mat4C) + (Real.sin (θ / 2) : ℂ) • (skew4Mat (embed5 u) * (skew4Mat (embed5 v))ᴴ) := by
  ext i j; simp [sp2ToSU4, sp2PlaneRot, Matrix.reindex_apply]

private lemma spin5Mat_sp2PlaneRot_act {u v : Fin 5 → ℝ} (hu : dotProduct u u = 1)
    (hv : dotProduct v v = 1) (huv : dotProduct u v = 0) (θ : ℝ) :
    spin5Mat (sp2PlaneRot hu hv huv θ) *ᵥ u = Real.cos θ • u - Real.sin θ • v ∧
    spin5Mat (sp2PlaneRot hu hv huv θ) *ᵥ v = Real.sin θ • u + Real.cos θ • v ∧
    (∀ w : Fin 5 → ℝ, dotProduct u w = 0 → dotProduct v w = 0 →
      spin5Mat (sp2PlaneRot hu hv huv θ) *ᵥ w = w) := by
  have hP := sp2_plane_rot_props hu hv huv θ
  refine ⟨by rw [spin5Mat_mulVec_eq, sp2ToSU4_sp2PlaneRot, hP.2.2.1, unskew4_skew4Mat]; rfl,
    by rw [spin5Mat_mulVec_eq, sp2ToSU4_sp2PlaneRot, hP.2.2.2.1, unskew4_skew4Mat]; rfl,
    fun w huw hvw => by rw [spin5Mat_mulVec_eq, sp2ToSU4_sp2PlaneRot, hP.2.2.2.2 w huw hvw, unskew4_skew4Mat]; rfl⟩

private lemma exists_sp2_fix_next (Q : CompactSO 5) (k : Fin 4)
    (hfix : ∀ i : Fin 5, i.1 < k.1 → Q.1.1 *ᵥ Pi.single i (1 : ℝ) = Pi.single i (1 : ℝ)) :
    ∃ U : CompactSp 2, ∀ i : Fin 5, i.1 ≤ k.1 →
      (spin5ToSO5 U * Q).1.1 *ᵥ Pi.single i (1 : ℝ) = Pi.single i (1 : ℝ) := by
  let ek : Fin 5 → ℝ := Pi.single k.castSucc (1 : ℝ); let w : Fin 5 → ℝ := Q.1.1 *ᵥ ek
  have horth : Q.1.1ᵀ * Q.1.1 = 1 := by have h := Q.1.2; rwa [Matrix.mem_orthogonalGroup_iff'] at h
  have hdotQ (x y : Fin 5 → ℝ) : dotProduct (Q.1.1 *ᵥ x) (Q.1.1 *ᵥ y) = dotProduct x y := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, horth, Matrix.vecMul_one]
  have hek_norm : dotProduct ek ek = 1 := by simp [ek, dotProduct_single]
  have hw_norm : dotProduct w w = 1 := by rw [hdotQ, hek_norm]
  have hw_lt (i : Fin 5) (hi : i.1 < k.1) : w i = 0 := by
    have h1 : dotProduct (Pi.single i (1 : ℝ)) w = 0 := by
      rw [← hfix i hi, hdotQ, dotProduct_single, mul_one]; simp [Fin.ext_iff, ne_of_lt hi]
    simpa [dotProduct_single] using h1
  let c : ℝ := w k.castSucc; let r : Fin 5 → ℝ := w - c • ek
  have hr_ek : dotProduct ek r = 0 := by simp [r, ek, c, dotProduct_sub, dotProduct_smul, dotProduct_single]
  have hr_lt (i : Fin 5) (hi : i.1 < k.1) : r i = 0 := by simp [r, ek, hw_lt i hi, Fin.ext_iff, ne_of_lt hi]
  have hcr : c ^ 2 + dotProduct r r = 1 := by
    have h1 : dotProduct w w = dotProduct (c • ek + r) (c • ek + r) := by congr 1 <;> ext i <;> simp [r]
    rw [hw_norm, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, hek_norm, hr_ek, dotProduct_comm r ek, hr_ek] at h1
    simp only [smul_eq_mul] at h1; nlinarith
  have hr_nonneg : 0 ≤ dotProduct r r := Finset.sum_nonneg fun i _ => mul_self_nonneg (r i)
  by_cases hr0 : dotProduct r r = 0
  · have hr_zero : r = 0 := funext fun i => mul_self_eq_zero.mp <| by
      have hle : r i * r i ≤ ∑ j : Fin 5, r j * r j :=
        Finset.single_le_sum (f := fun j => r j * r j) (fun j _ => mul_self_nonneg (r j)) (Finset.mem_univ i)
      change ∑ j : Fin 5, r j * r j = 0 at hr0; nlinarith [mul_self_nonneg (r i)]
    rcases sq_eq_one_iff.mp (by linarith : c ^ 2 = 1) with hc1 | hcm1
    · refine ⟨1, fun i hi => ?_⟩; rw [map_one, one_mul]
      by_cases hlt : i.1 < k.1
      · exact hfix i hlt
      · have hik : i = k.castSucc := Fin.ext (by simp [Fin.val_castSucc]; omega); subst hik; change w = ek
        ext j; have hj := congrFun hr_zero j; simp [r, hc1] at hj; linarith
    · let v : Fin 5 → ℝ := Pi.single k.succ (1 : ℝ)
      have hv_norm : dotProduct v v = 1 := by simp [v, dotProduct_single]
      have hukv : dotProduct ek v = 0 := by simp [ek, v, dotProduct_single, Fin.ext_iff]
      refine ⟨sp2PlaneRot hek_norm hv_norm hukv Real.pi, fun i hi => ?_⟩
      have hact := spin5Mat_sp2PlaneRot_act hek_norm hv_norm hukv Real.pi
      change (spin5Mat (sp2PlaneRot hek_norm hv_norm hukv Real.pi) * Q.1.1) *ᵥ Pi.single i (1 : ℝ) = _
      rw [← Matrix.mulVec_mulVec]; by_cases hlt : i.1 < k.1
      · rw [hfix i hlt]
        exact hact.2.2 _ (by simp [ek, dotProduct_single, Fin.ext_iff, ne_of_lt hlt])
          (by simp [v, dotProduct_single, Fin.ext_iff, show i.1 ≠ k.1 + 1 by omega])
      · have hik : i = k.castSucc := Fin.ext (by simp [Fin.val_castSucc]; omega); subst hik
        have hw_neg : Q.1.1 *ᵥ ek = -ek := funext fun j => by
          have hj := congrFun hr_zero j; simp only [r, hcm1, w, Pi.sub_apply, Pi.smul_apply,
            Pi.zero_apply, Pi.neg_apply, smul_eq_mul] at hj ⊢; linarith
        change spin5Mat (sp2PlaneRot hek_norm hv_norm hukv Real.pi) *ᵥ (Q.1.1 *ᵥ ek) = ek
        rw [hw_neg, Matrix.mulVec_neg, hact.1, Real.cos_pi, Real.sin_pi]; simp
  · have hr_pos : 0 < dotProduct r r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
    let s : ℝ := Real.sqrt (dotProduct r r); have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
    let v : Fin 5 → ℝ := s⁻¹ • r
    have hv_norm : dotProduct v v = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        show s⁻¹ * (s⁻¹ * dotProduct r r) = dotProduct r r / s ^ 2 by ring, Real.sq_sqrt hr_nonneg, div_self hr0]
    have hukv : dotProduct ek v = 0 := by rw [dotProduct_smul, hr_ek, smul_zero]
    let θ : ℝ := Real.arccos c
    have hcos : Real.cos θ = c := Real.cos_arccos (by nlinarith) (by nlinarith)
    have hsin : Real.sin θ = s := by rw [Real.sin_arccos, show 1 - c ^ 2 = dotProduct r r by linarith]
    refine ⟨sp2PlaneRot hek_norm hv_norm hukv θ, fun i hi => ?_⟩
    have hact := spin5Mat_sp2PlaneRot_act hek_norm hv_norm hukv θ
    change (spin5Mat (sp2PlaneRot hek_norm hv_norm hukv θ) * Q.1.1) *ᵥ Pi.single i (1 : ℝ) = _
    rw [← Matrix.mulVec_mulVec]; by_cases hlt : i.1 < k.1
    · rw [hfix i hlt]
      exact hact.2.2 _ (by simp [ek, dotProduct_single, Fin.ext_iff, ne_of_lt hlt]) (by simp [v, dotProduct_single, hr_lt i hlt])
    · have hik : i = k.castSucc := Fin.ext (by simp [Fin.val_castSucc]; omega); subst hik
      have hw_dec : Q.1.1 *ᵥ ek = c • ek + s • v := funext fun j => by
        simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, r, Pi.sub_apply, w]; field_simp [hs_pos.ne']; ring
      change spin5Mat (sp2PlaneRot hek_norm hv_norm hukv θ) *ᵥ (Q.1.1 *ᵥ ek) = ek
      rw [hw_dec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hact.1, hact.2.1, hcos, hsin]
      ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (ek j) * (by rw [Real.sq_sqrt hr_nonneg]; exact hcr : c ^ 2 + s ^ 2 = 1)

/-- **Surjectivity of `spin5ToSO5 : CompactSp 2 →* CompactSO 5`:** every special orthogonal
matrix `Q ∈ SO(5)` lifts to `CompactSp 2 = Spin(5)`. -/
theorem spin5ToSO5_surjective : Function.Surjective spin5ToSO5 := fun Q₀ => by
  obtain ⟨U₀, h0⟩ := exists_sp2_fix_next Q₀ 0 (fun i hi => absurd hi (Nat.not_lt_zero _))
  obtain ⟨U₁, h1⟩ := exists_sp2_fix_next (spin5ToSO5 U₀ * Q₀) 1 (fun i hi => h0 i (Nat.lt_succ_iff.mp hi))
  obtain ⟨U₂, h2⟩ := exists_sp2_fix_next (spin5ToSO5 U₁ * (spin5ToSO5 U₀ * Q₀)) 2 (fun i hi => h1 i (Nat.lt_succ_iff.mp hi))
  obtain ⟨U₃, h3⟩ := exists_sp2_fix_next (spin5ToSO5 U₂ * (spin5ToSO5 U₁ * (spin5ToSO5 U₀ * Q₀))) 3
    (fun i hi => h2 i (Nat.lt_succ_iff.mp hi))
  let Q : CompactSO 5 := spin5ToSO5 U₃ * (spin5ToSO5 U₂ * (spin5ToSO5 U₁ * (spin5ToSO5 U₀ * Q₀)))
  have hQ_col (j : Fin 5) (hj : j.1 ≤ 3) (i : Fin 5) : Q.1.1 i j = if i = j then 1 else 0 := by
    have h := congrFun (h3 j hj) i; simpa [Q, Matrix.mulVec_single, Pi.single_apply] using h
  have hQ_last (i : Fin 5) (hi : i.1 ≤ 3) : Q.1.1 i 4 = 0 := by
    have hQorth : Q.1.1ᵀ * Q.1.1 = 1 := by have h := Q.1.2; rwa [Matrix.mem_orthogonalGroup_iff'] at h
    have horth : (Q.1.1ᵀ * Q.1.1) i 4 = (1 : Mat5R) i 4 := congrFun (congrFun hQorth i) 4
    rw [Matrix.mul_apply, Matrix.one_apply, if_neg (by intro heq; subst heq; simp at hi)] at horth
    have hsum : ∑ k : Fin 5, Q.1.1 k i * Q.1.1 k 4 = Q.1.1 i 4 := by simp_rw [hQ_col i hi]; simp
    simpa [Matrix.transpose_apply, hsum] using horth
  have hQ_diag : Q.1.1 = Matrix.diagonal (fun i : Fin 5 => if i = 4 then Q.1.1 4 4 else 1) := by
    ext i j; by_cases hj : j = 4
    · subst hj; by_cases hi : i = 4
      · subst hi; simp
      · simp [hi, hQ_last i (by omega)]
    · rw [hQ_col j (by omega) i]; by_cases hij : i = j <;> simp [hij, hj]
  have hQ44 : Q.1.1 4 4 = 1 := by
    have hdet := Q.2; rw [hQ_diag, Matrix.det_diagonal] at hdet; simpa [Fin.prod_univ_five] using hdet
  have hQ1 : Q = 1 := Subtype.ext <| Subtype.ext <| by
    change Q.1.1 = (1 : Mat5R); rw [hQ_diag, hQ44]; ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  refine ⟨(U₃ * U₂ * U₁ * U₀)⁻¹, ?_⟩
  rw [map_inv, map_mul, map_mul, map_mul]
  exact inv_eq_of_mul_eq_one_right (by simpa [Q, mul_assoc] using hQ1)

/-! ### 2. `CompactSO 5` Haar Measure, Weyl Integration, and Even-Spin Schur Orthogonality -/

private lemma continuous_compactSO5_val : Continuous (fun Q : CompactSO 5 => Q.1.1) :=
  (continuous_subtype_val : Continuous fun O : Matrix.unitaryGroup (Fin 5) ℝ => O.1).comp
    (continuous_subtype_val : Continuous fun Q : CompactSO 5 => Q.1)

instance instIsTopologicalGroupCompactSO5 : IsTopologicalGroup (CompactSO 5) where
  continuous_mul := continuous_induced_rng.mpr <| continuous_induced_rng.mpr <|
    (continuous_compactSO5_val.comp continuous_fst).matrix_mul (continuous_compactSO5_val.comp continuous_snd)
  continuous_inv := continuous_induced_rng.mpr <| continuous_induced_rng.mpr <|
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply i).comp ((continuous_apply j).comp continuous_compactSO5_val)

instance instSecondCountableTopologyCompactSO5 : SecondCountableTopology (CompactSO 5) := by
  have : SecondCountableTopology Mat5R := (inferInstance : SecondCountableTopology (Fin 5 → Fin 5 → ℝ))
  have : SecondCountableTopology (Matrix.unitaryGroup (Fin 5) ℝ) := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

instance instMeasurableSpaceCompactSO5 : MeasurableSpace (CompactSO 5) := borel (CompactSO 5)
instance instBorelSpaceCompactSO5 : BorelSpace (CompactSO 5) := ⟨rfl⟩

/-- Continuity of the double cover `spin5ToSO5 : CompactSp 2 →* CompactSO 5`. -/
theorem continuous_spin5ToSO5 : Continuous spin5ToSO5 := by
  refine continuous_induced_rng.mpr (continuous_induced_rng.mpr (continuous_pi fun i => continuous_pi fun j => ?_))
  change Continuous (fun U : CompactSp 2 => (spin5ToSO5 U).1.1 i j)
  have hM : Continuous (fun U : CompactSp 2 => (sp2ToSU4 U).1) :=
    continuous_pi fun a => continuous_pi fun b =>
      (continuous_apply (fin2SumEquivFin4.symm b)).comp ((continuous_apply (fin2SumEquivFin4.symm a)).comp
        ((continuous_subtype_val : Continuous (fun U : Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ => U.1)).comp continuous_subtype_val))
  have hMT : Continuous (fun U : CompactSp 2 => (sp2ToSU4 U).1ᵀ) :=
    continuous_pi fun a => continuous_pi fun b => (continuous_apply a).comp ((continuous_apply b).comp hM)
  have hconj : Continuous (fun U : CompactSp 2 => (sp2ToSU4 U).1 * skew4Mat (Pi.single j.succ (1 : ℝ)) * (sp2ToSU4 U).1ᵀ) :=
    (hM.matrix_mul continuous_const).matrix_mul hMT
  have hentry : (fun U : CompactSp 2 => (spin5ToSO5 U).1.1 i j) = fun U =>
      unskew4 ((sp2ToSU4 U).1 * skew4Mat (Pi.single j.succ (1 : ℝ)) * (sp2ToSU4 U).1ᵀ) i.succ := funext fun U => by
    have h := congrFun (spin5Mat_mulVec_eq U (Pi.single j (1 : ℝ))) i
    have hemb : embed5 (Pi.single j (1 : ℝ)) = Pi.single j.succ (1 : ℝ) := by
      ext k; refine Fin.cases ?_ (fun m => ?_) k <;> simp [embed5, Pi.single_apply]
    simpa [spin5ToSO5, Matrix.mulVec_single, hemb] using h
  rw [hentry]
  fin_cases i <;> simp only [unskew4] <;> fun_prop

/-- Pushforward bi-invariant Haar probability measure on `CompactSO 5 = Sp(2) / ℤ₂`. -/
def so5HaarMeasure : Measure (CompactSO 5) := sp2HaarMeasure.map spin5ToSO5

instance so5HaarMeasure_isProbability : IsProbabilityMeasure so5HaarMeasure :=
  ⟨by rw [so5HaarMeasure, Measure.map_apply continuous_spin5ToSO5.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

instance so5HaarMeasure_isMulLeftInvariant : Measure.IsMulLeftInvariant so5HaarMeasure := ⟨fun Q => by
  obtain ⟨g, rfl⟩ := spin5ToSO5_surjective Q
  change Measure.map (spin5ToSO5 g * ·) (sp2HaarMeasure.map spin5ToSO5) = sp2HaarMeasure.map spin5ToSO5
  rw [Measure.map_map (continuous_const_mul _).measurable continuous_spin5ToSO5.measurable]
  have hcomp : (fun x => spin5ToSO5 g * x) ∘ spin5ToSO5 = spin5ToSO5 ∘ (g * ·) :=
    funext fun x => (map_mul spin5ToSO5 g x).symm
  rw [hcomp, ← Measure.map_map continuous_spin5ToSO5.measurable (continuous_const_mul g).measurable,
    Measure.IsMulLeftInvariant.map_mul_left_eq_self g]⟩

instance so5HaarMeasure_isMulRightInvariant : Measure.IsMulRightInvariant so5HaarMeasure := ⟨fun Q => by
  obtain ⟨g, rfl⟩ := spin5ToSO5_surjective Q
  change Measure.map (· * spin5ToSO5 g) (sp2HaarMeasure.map spin5ToSO5) = sp2HaarMeasure.map spin5ToSO5
  rw [Measure.map_map (continuous_mul_const _).measurable continuous_spin5ToSO5.measurable]
  have hcomp : (fun x => x * spin5ToSO5 g) ∘ spin5ToSO5 = spin5ToSO5 ∘ (· * g) :=
    funext fun x => (map_mul spin5ToSO5 x g).symm
  rw [hcomp, ← Measure.map_map continuous_spin5ToSO5.measurable (continuous_mul_const g).measurable,
    Measure.IsMulRightInvariant.map_mul_right_eq_self g]⟩

instance so5HaarMeasure_isHaarMeasure : Measure.IsHaarMeasure so5HaarMeasure :=
  Measure.isHaarMeasure_of_isCompact_nonempty_interior so5HaarMeasure Set.univ isCompact_univ
    (by simp) (by simp [measure_univ]) (by simp [measure_univ])

/-- Uniqueness of the normalized Haar probability measure on `CompactSO 5`. -/
theorem so5HaarMeasure_unique (μ : Measure (CompactSO 5)) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] : μ = so5HaarMeasure :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ so5HaarMeasure

/-- **Haar-Measure Weyl Integration Formula for Compact `SO(5)`:**
for every continuous class function `f : CompactSO 5 → ℂ`,
`∫ Q, f Q ∂so5HaarMeasure = sp2WeylIntegral (fun θ₁ θ₂ => f (spin5ToSO5 (sp2Torus θ₁ θ₂)))`. -/
theorem compactSO5_haar_weyl_integration (f : CompactSO 5 → ℂ) (hcont : Continuous f)
    (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ Q : CompactSO 5, f Q ∂so5HaarMeasure =
      sp2WeylIntegral (fun θ₁ θ₂ => f (spin5ToSO5 (sp2Torus θ₁ θ₂))) := by
  rw [so5HaarMeasure, integral_map continuous_spin5ToSO5.aemeasurable hcont.aestronglyMeasurable]
  exact compactSp2_haar_weyl_integration (fun U => f (spin5ToSO5 U)) (hcont.comp continuous_spin5ToSO5)
    (fun g h => by rw [map_mul, map_mul, map_inv, hclass])

private lemma sp2ClassChar_neg_one_mul (a b : ℕ) (U : CompactSp 2) :
    sp2ClassChar a b ((-1 : CompactSp 2) * U) = (-1 : ℂ) ^ a * sp2ClassChar a b U := by
  obtain ⟨V, θ₁, θ₂, hV⟩ := sp2_exists_conj_torus U
  have hconj : V * ((-1 : CompactSp 2) * U) * V⁻¹ = sp2Torus (θ₁ + Real.pi) (θ₂ + Real.pi) := by
    calc V * ((-1 : CompactSp 2) * U) * V⁻¹ = (V * (-1 : CompactSp 2)) * U * V⁻¹ := by group
      _ = (-1 : CompactSp 2) * (V * U * V⁻¹) := by rw [← sp2NegOne_center V]; group
      _ = sp2Torus (θ₁ + Real.pi) (θ₂ + Real.pi) := by
          rw [hV, ← sp2Torus_pi_pi, ← sp2Torus_add, add_comm Real.pi θ₁, add_comm Real.pi θ₂]
  rw [← sp2ClassChar_conj a b V ((-1) * U), hconj, sp2ClassChar_torus, sp2Char_shift_pi,
    ← sp2ClassChar_torus, ← hV, sp2ClassChar_conj]

/-- Descended `SO(5)` class character for even-spin `Sp(2)` weights (`Even a`). -/
def so5ClassChar (a b : ℕ) (Q : CompactSO 5) : ℂ :=
  sp2ClassChar a b (spin5ToSO5_surjective Q).choose

theorem so5ClassChar_spin5ToSO5 {a : ℕ} (ha : Even a) (b : ℕ) (U : CompactSp 2) :
    so5ClassChar a b (spin5ToSO5 U) = sp2ClassChar a b U := by
  unfold so5ClassChar
  set W := (spin5ToSO5_surjective (spin5ToSO5 U)).choose
  have hW : spin5ToSO5 W = spin5ToSO5 U := (spin5ToSO5_surjective (spin5ToSO5 U)).choose_spec
  have hker : spin5ToSO5 (W * U⁻¹) = 1 := by rw [map_mul, map_inv, hW, mul_inv_cancel]
  rcases (spin5ToSO5_ker_iff (W * U⁻¹)).mp hker with h1 | hm1
  · rw [mul_inv_eq_one.mp h1]
  · have hWU : W = (-1 : CompactSp 2) * U := eq_mul_of_mul_inv_eq hm1
    rw [hWU, sp2ClassChar_neg_one_mul, Even.neg_one_pow ha, one_mul]

theorem continuous_so5ClassChar {a : ℕ} (ha : Even a) (b : ℕ) : Continuous (so5ClassChar a b) := by
  have hq : Topology.IsQuotientMap spin5ToSO5 :=
    continuous_spin5ToSO5.isClosedMap.isQuotientMap continuous_spin5ToSO5 spin5ToSO5_surjective
  rw [hq.continuous_iff]
  simpa [Function.comp_def, so5ClassChar_spin5ToSO5 ha] using continuous_sp2ClassChar a b

/-- **Haar-Measure Schur Character Orthogonality for Compact `SO(5)`:**
for all even-spin `Sp(2)` dominant weights (`Even a₁`, `Even a₂`, matching `1, 5, 10, 14, ...`),
`∫ Q, star (so5ClassChar a₁ b₁ Q) * so5ClassChar a₂ b₂ Q ∂so5HaarMeasure = δ_{(a₁,b₁),(a₂,b₂)}`. -/
theorem compactSO5_haar_schur_orthogonality {a₁ a₂ : ℕ} (ha₁ : Even a₁) (ha₂ : Even a₂)
    (b₁ b₂ : ℕ) :
    ∫ Q : CompactSO 5, star (so5ClassChar a₁ b₁ Q) * so5ClassChar a₂ b₂ Q ∂so5HaarMeasure =
      if a₁ = a₂ ∧ b₁ = b₂ then (1 : ℂ) else 0 := by
  rw [so5HaarMeasure, integral_map continuous_spin5ToSO5.aemeasurable
    (f := fun Q => star (so5ClassChar a₁ b₁ Q) * so5ClassChar a₂ b₂ Q)
    ((continuous_star.comp (continuous_so5ClassChar ha₁ b₁)).mul (continuous_so5ClassChar ha₂ b₂)).aestronglyMeasurable]
  simp_rw [so5ClassChar_spin5ToSO5 ha₁, so5ClassChar_spin5ToSO5 ha₂]
  exact compactSp2_haar_schur_orthogonality a₁ b₁ a₂ b₂

/-- Concrete `SO(5)` Haar-measure matrix-trace sanity checks: `∫ 1 = 1`, `∫ Tr(Q) = 0`, `∫ (Tr Q)² = 1`. -/
theorem compactSO5_haar_concrete_sanity :
    (∫ _ : CompactSO 5, (1 : ℂ) ∂so5HaarMeasure = 1) ∧
    (∫ Q : CompactSO 5, ((Matrix.trace Q.1.1 : ℝ) : ℂ) ∂so5HaarMeasure = 0) ∧
    (∫ Q : CompactSO 5, (((Matrix.trace Q.1.1 : ℝ) : ℂ) ^ 2) ∂so5HaarMeasure = 1) := by
  have h0even : Even (0 : ℕ) := ⟨0, rfl⟩
  have htr_eq (Q : CompactSO 5) : ((Matrix.trace Q.1.1 : ℝ) : ℂ) = so5ClassChar 0 1 Q := by
    obtain ⟨U, rfl⟩ := spin5ToSO5_surjective Q
    rw [so5ClassChar_spin5ToSO5 h0even, sp2ClassChar_01_eq, spin5ToSO5_trace_eq U]; rfl
  have htr_star (Q : CompactSO 5) : star (so5ClassChar 0 1 Q) = so5ClassChar 0 1 Q := by
    rw [← htr_eq, Complex.star_def, Complex.conj_ofReal]
  refine ⟨by rw [integral_const, probReal_univ, one_smul], ?_, ?_⟩
  · have h1 : (fun Q : CompactSO 5 => ((Matrix.trace Q.1.1 : ℝ) : ℂ)) =
        fun Q => star (so5ClassChar 0 0 Q) * so5ClassChar 0 1 Q := funext fun Q => by
      obtain ⟨U, rfl⟩ := spin5ToSO5_surjective Q
      rw [htr_eq, so5ClassChar_spin5ToSO5 h0even 0 U]; simp only [sp2ClassChar]; rw [sp2CharPoly]; simp
    rw [h1, compactSO5_haar_schur_orthogonality h0even h0even]; simp
  · have h2 : (fun Q : CompactSO 5 => (((Matrix.trace Q.1.1 : ℝ) : ℂ) ^ 2)) =
        fun Q => star (so5ClassChar 0 1 Q) * so5ClassChar 0 1 Q := funext fun Q => by
      rw [htr_eq, htr_star, sq]
    rw [h2, compactSO5_haar_schur_orthogonality h0even h0even]; simp

/-! ### 3. Combined `Sp(2) = Spin(5)` and `SO(5)` Master Summary Theorem -/

/-- Master summary theorem for `CompactSp 2 = Spin(5)` and `CompactSO 5`: Haar measure uniqueness,
surjectivity of `spin5ToSO5`, Mathlib Haar-measure Weyl integration formulas, Schur character
orthogonality, and concrete matrix-trace checks. -/
theorem compact_sp2_so5_haar_weyl_integration_master :
    (∀ μ : Measure (CompactSp 2), [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = sp2HaarMeasure) ∧
    (∀ (f : CompactSp 2 → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
      ∫ U : CompactSp 2, f U ∂sp2HaarMeasure = sp2WeylIntegral (fun θ₁ θ₂ => f (sp2Torus θ₁ θ₂))) ∧
    (∀ a₁ b₁ a₂ b₂ : ℕ,
      ∫ U : CompactSp 2, star (sp2ClassChar a₁ b₁ U) * sp2ClassChar a₂ b₂ U ∂sp2HaarMeasure =
        if a₁ = a₂ ∧ b₁ = b₂ then (1 : ℂ) else 0) ∧
    (∀ a₁ b₁ a₂ b₂ : ℕ,
      ∫ U : CompactSp 2,
        star (LinearMap.trace ℂ (sp2GroupIrrepSpace a₁ b₁) (sp2GroupIrrep a₁ b₁ U)) *
        LinearMap.trace ℂ (sp2GroupIrrepSpace a₂ b₂) (sp2GroupIrrep a₂ b₂ U) ∂sp2HaarMeasure =
        if a₁ = a₂ ∧ b₁ = b₂ then (1 : ℂ) else 0) ∧
    Function.Surjective spin5ToSO5 ∧
    (∀ μ : Measure (CompactSO 5), [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = so5HaarMeasure) ∧
    (∀ (f : CompactSO 5 → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
      ∫ Q : CompactSO 5, f Q ∂so5HaarMeasure = sp2WeylIntegral (fun θ₁ θ₂ => f (spin5ToSO5 (sp2Torus θ₁ θ₂)))) ∧
    (∀ {a₁ a₂ : ℕ}, Even a₁ → Even a₂ → ∀ b₁ b₂ : ℕ,
      ∫ Q : CompactSO 5, star (so5ClassChar a₁ b₁ Q) * so5ClassChar a₂ b₂ Q ∂so5HaarMeasure =
        if a₁ = a₂ ∧ b₁ = b₂ then (1 : ℂ) else 0) ∧
    ((∫ _ : CompactSp 2, (1 : ℂ) ∂sp2HaarMeasure = 1) ∧
      (∫ U : CompactSp 2, Matrix.trace U.1.1 ∂sp2HaarMeasure = 0) ∧
      (∫ U : CompactSp 2, ((‖Matrix.trace U.1.1‖ ^ 2 : ℝ) : ℂ) ∂sp2HaarMeasure = 1) ∧
      (∫ U : CompactSp 2, sp2VecChar U ∂sp2HaarMeasure = 0) ∧
      (∫ U : CompactSp 2, ((‖sp2VecChar U‖ ^ 2 : ℝ) : ℂ) ∂sp2HaarMeasure = 1)) ∧
    ((∫ _ : CompactSO 5, (1 : ℂ) ∂so5HaarMeasure = 1) ∧
      (∫ Q : CompactSO 5, ((Matrix.trace Q.1.1 : ℝ) : ℂ) ∂so5HaarMeasure = 0) ∧
      (∫ Q : CompactSO 5, (((Matrix.trace Q.1.1 : ℝ) : ℂ) ^ 2) ∂so5HaarMeasure = 1)) :=
  ⟨fun μ _ _ => sp2HaarMeasure_unique μ, compactSp2_haar_weyl_integration,
   compactSp2_haar_schur_orthogonality, compactSp2_haar_irrep_char_orthogonality,
   spin5ToSO5_surjective, fun μ _ _ => so5HaarMeasure_unique μ,
   compactSO5_haar_weyl_integration, fun ha₁ ha₂ b₁ b₂ => compactSO5_haar_schur_orthogonality ha₁ ha₂ b₁ b₂,
   compactSp2_haar_concrete_sanity, compactSO5_haar_concrete_sanity⟩

end
end EverythingIsALie.CompactLie