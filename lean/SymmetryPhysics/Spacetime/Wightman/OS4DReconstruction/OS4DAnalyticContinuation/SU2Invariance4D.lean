/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.OneParamMatGroup4D

/-!
# `SU(2)` Spatial Rotational Invariance of `osMomDist4D`

Embeds `SU(2) ⊂ SL(2, ℂ)` into `SO(4)` fixing the Euclidean time coordinate and transfers
`schwingerDiff4D_so4_inv` through `euclidLaplaceFT` and `halfSpace_dist_eq_zero_of_euclidLaplaceFT_eq_zero`
to establish exact `SU(2)` spatial rotational invariance `osMomDist4D_su2_inv`:

1. `IsSU2`, `so4MatOfSU2`, `so4OfSU2`: explicit `SU(2) → SO(4)` embedding preserving coordinate `0`
   and 4D Euclidean norm with determinant `1`.
2. `euclidLaplaceFT_so4OfSU2`: exact intertwining `euclidLaplaceFT m (so4ConfigSchwartz m (so4OfSU2 U) G) =
   sl2ActSchwartz m U (euclidLaplaceFT m G)`.
3. `osMomDist4D_su2_inv`: `osMomDist4D E m (sl2ActSchwartz m U ψ) = osMomDist4D E m ψ` for all
   `U ∈ SU(2)` and all `ψ : SchwartzConfig m`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped Matrix BigOperators Classical

noncomputable section

/-- `SU(2)` predicate on `SL(2, ℂ)`: unitary `2 × 2` matrices with determinant `1`. -/
def IsSU2 (U : SL2C) : Prop := U.1 * U.1ᴴ = 1

lemma isSU2_one : IsSU2 (1 : SL2C) := by simp [IsSU2]

lemma isSU2_mul {U V : SL2C} (hU : IsSU2 U) (hV : IsSU2 V) : IsSU2 (U * V) := by
  unfold IsSU2 at *
  change (U.1 * V.1) * (U.1 * V.1)ᴴ = 1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V.1, hV, Matrix.one_mul, hU]

lemma inv_val_eq_conjTranspose_of_isSU2 {U : SL2C} (hU : IsSU2 U) : (U⁻¹).1 = U.1ᴴ := by
  calc (U⁻¹).1 = (U⁻¹).1 * 1 := (Matrix.mul_one _).symm
    _ = (U⁻¹).1 * (U.1 * U.1ᴴ) := by rw [hU]
    _ = ((U⁻¹ * U).1) * U.1ᴴ := by rw [← Matrix.mul_assoc]; rfl
    _ = U.1ᴴ := by rw [inv_mul_cancel]; exact Matrix.one_mul _

lemma isSU2_inv {U : SL2C} (hU : IsSU2 U) : IsSU2 U⁻¹ := by
  unfold IsSU2
  rw [inv_val_eq_conjTranspose_of_isSU2 hU, Matrix.conjTranspose_conjTranspose]
  have h1 : (U⁻¹).1 * U.1 = 1 := by change (U⁻¹ * U).1 = 1; rw [inv_mul_cancel]; rfl
  rwa [inv_val_eq_conjTranspose_of_isSU2 hU] at h1

lemma sl2Act_zero_eq_of_isSU2 {U : SL2C} (hU : IsSU2 U) (p : Momentum) :
    sl2Act U p 0 = p 0 := by
  have htr := congrArg Complex.re (pauliMat_trace (sl2Act U p))
  rw [pauliMat_sl2Act, Matrix.trace_mul_cycle, ← inv_val_eq_conjTranspose_of_isSU2 hU] at htr
  have hinv : (U⁻¹).1 * U.1 = 1 := by change (U⁻¹ * U).1 = 1; rw [inv_mul_cancel]; rfl
  rw [hinv, Matrix.one_mul, pauliMat_trace] at htr
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
    Complex.ofReal_im, mul_zero, sub_zero] at htr
  linarith

lemma sl2Act_add (A : SL2C) (p q : Momentum) : sl2Act A (p + q) = sl2Act A p + sl2Act A q :=
  pauliMat_injective (by simp [pauliMat_sl2Act, pauliMat_add, mul_add, add_mul])

lemma sl2Act_smul (A : SL2C) (c : ℝ) (p : Momentum) : sl2Act A (c • p) = c • sl2Act A p :=
  pauliMat_injective (by simp [pauliMat_sl2Act, pauliMat_smul])

/-- Continuous linear equivalence applying `sl2Act A` to all `m` coordinates. -/
def sl2ActConfigCLE (m : ℕ) (A : SL2C) : (Fin m → Momentum) ≃L[ℝ] (Fin m → Momentum) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ j => sl2Act A (ξ j)
      invFun := fun ξ j => sl2Act A⁻¹ (ξ j)
      map_add' := fun x y => funext fun j => sl2Act_add A (x j) (y j)
      map_smul' := fun c x => funext fun j => sl2Act_smul A c (x j)
      left_inv := fun x => funext fun j => by dsimp only; rw [← sl2Act_mul, inv_mul_cancel, sl2Act_one]
      right_inv := fun x => funext fun j => by dsimp only; rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one] }

/-- `4 × 4` real matrix representing `sl2Act U` on `Momentum`. -/
def so4MatOfSU2 (U : SL2C) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => sl2Act U (Pi.single j (1 : ℝ)) i

lemma so4MatOfSU2_mulVec (U : SL2C) (p : Momentum) : so4MatOfSU2 U *ᵥ p = sl2Act U p := by
  have hexp : p = ∑ j : Fin 4, (p j) • Pi.single j (1 : ℝ) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hexp]
  have hlin : ∀ (s : Finset (Fin 4)),
      sl2Act U (∑ j ∈ s, (p j) • Pi.single j (1 : ℝ)) =
        ∑ j ∈ s, (p j) • sl2Act U (Pi.single j (1 : ℝ)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [sl2Act_zero]
    | @insert a s ha ih => rw [Finset.sum_insert ha, sl2Act_add, sl2Act_smul, ih, Finset.sum_insert ha]
  rw [hlin Finset.univ]
  funext i
  simp [so4MatOfSU2, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

lemma euclidNormSq4D_sl2Act_of_isSU2 {U : SL2C} (hU : IsSU2 U) (p : Momentum) :
    euclidNormSq4D (sl2Act U p) = euclidNormSq4D p := by
  have hm := sl2Act_preserves_minkNormSq U p
  have h0 := sl2Act_zero_eq_of_isSU2 hU p
  rw [minkNormSq_eq, minkNormSq_eq, h0] at hm
  unfold euclidNormSq4D euclidDot4D
  rw [h0]; linarith

lemma euclidDot4D_sl2Act_of_isSU2 {U : SL2C} (hU : IsSU2 U) (x y : Momentum) :
    euclidDot4D (sl2Act U x) (sl2Act U y) = euclidDot4D x y := by
  have hpol (u v : Momentum) :
      2 * euclidDot4D u v = euclidNormSq4D (u + v) - euclidNormSq4D u - euclidNormSq4D v := by
    unfold euclidNormSq4D euclidDot4D; simp only [Pi.add_apply]; ring
  have h1 := euclidNormSq4D_sl2Act_of_isSU2 hU (x + y)
  rw [sl2Act_add] at h1
  have h2 := euclidNormSq4D_sl2Act_of_isSU2 hU x
  have h3 := euclidNormSq4D_sl2Act_of_isSU2 hU y
  linarith [hpol (sl2Act U x) (sl2Act U y), hpol x y]

lemma so4MatOfSU2_transpose {U : SL2C} (hU : IsSU2 U) :
    (so4MatOfSU2 U)ᵀ = so4MatOfSU2 U⁻¹ := by
  ext i j
  have hdot := euclidDot4D_sl2Act_of_isSU2 hU (Pi.single i (1 : ℝ)) (sl2Act U⁻¹ (Pi.single j (1 : ℝ)))
  rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one] at hdot
  have hL : euclidDot4D (sl2Act U (Pi.single i 1)) (Pi.single j 1) = (so4MatOfSU2 U)ᵀ i j := by
    unfold euclidDot4D so4MatOfSU2; fin_cases j <;> simp
  have hR : euclidDot4D (Pi.single i 1) (sl2Act U⁻¹ (Pi.single j 1)) = so4MatOfSU2 U⁻¹ i j := by
    unfold euclidDot4D so4MatOfSU2; fin_cases i <;> simp
  linarith

private lemma su2_entries {U : SL2C} (hU : IsSU2 U) :
    U.1 1 0 = -star (U.1 0 1) ∧ U.1 1 1 = star (U.1 0 0) ∧
      (U.1 0 0).re ^ 2 + (U.1 0 0).im ^ 2 + (U.1 0 1).re ^ 2 + (U.1 0 1).im ^ 2 = 1 := by
  have hdet : U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0 = 1 := by
    have h := U.2; rw [Matrix.det_fin_two] at h; exact h
  have hinv_alg : U.1 * !![U.1 1 1, -U.1 0 1; -U.1 1 0, U.1 0 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · exact hdet
    · ring
    · ring
    · linear_combination hdet
  have hinv_eq : !![U.1 1 1, -U.1 0 1; -U.1 1 0, U.1 0 0] = U.1ᴴ := by
    calc !![U.1 1 1, -U.1 0 1; -U.1 1 0, U.1 0 0]
        = 1 * !![U.1 1 1, -U.1 0 1; -U.1 1 0, U.1 0 0] := (Matrix.one_mul _).symm
      _ = ((U⁻¹).1 * U.1) * !![U.1 1 1, -U.1 0 1; -U.1 1 0, U.1 0 0] := by
          have h1 : (U⁻¹ * U).1 = 1 := by rw [inv_mul_cancel]; rfl
          rw [show (U⁻¹).1 * U.1 = (U⁻¹ * U).1 from rfl, h1]
      _ = (U⁻¹).1 * (U.1 * !![U.1 1 1, -U.1 0 1; -U.1 1 0, U.1 0 0]) := Matrix.mul_assoc _ _ _
      _ = (U⁻¹).1 := by rw [hinv_alg, Matrix.mul_one]
      _ = U.1ᴴ := inv_val_eq_conjTranspose_of_isSU2 hU
  have h00 := congr_fun (congr_fun hinv_eq 0) 0
  have h01 := congr_fun (congr_fun hinv_eq 0) 1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.conjTranspose_apply] at h00 h01
  have hc : U.1 1 0 = -star (U.1 0 1) := by
    have h1 := congrArg star h01
    rw [star_neg, star_star] at h1
    exact h1.symm
  have hd : U.1 1 1 = star (U.1 0 0) := h00
  have hnorm : (U.1 0 0).re ^ 2 + (U.1 0 0).im ^ 2 + (U.1 0 1).re ^ 2 + (U.1 0 1).im ^ 2 = 1 := by
    have hre := congrArg Complex.re hdet
    rw [hc, hd] at hre
    simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re] at hre
    linarith
  exact ⟨hc, hd, hnorm⟩

lemma so4MatOfSU2_det {U : SL2C} (hU : IsSU2 U) : (so4MatOfSU2 U).det = 1 := by
  obtain ⟨hc, hd, hnorm⟩ := su2_entries hU
  let a : ℂ := U.1 0 0; let b : ℂ := U.1 0 1
  let x : ℝ := a.re; let y : ℝ := a.im; let z : ℝ := b.re; let w : ℝ := b.im
  have hrow0 : ∀ j : Fin 4, so4MatOfSU2 U 0 j = if j = 0 then 1 else 0 := fun j => by
    change sl2Act U (Pi.single j (1 : ℝ)) 0 = _
    rw [sl2Act_zero_eq_of_isSU2 hU]; simp [Pi.single_apply, eq_comm]
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin 4) (fun j _ hj => by simp [hrow0 j, hj])
    (fun h => absurd (Finset.mem_univ 0) h)]
  simp only [Fin.val_zero, pow_zero, one_mul, hrow0 0, ↓reduceIte]
  let R : Matrix (Fin 3) (Fin 3) ℝ := (so4MatOfSU2 U).submatrix Fin.succ Fin.succ
  change R.det = 1
  rw [Matrix.det_fin_three]
  have hU_eq : U.1 = !![a, b; -star b, star a] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, hc, hd]
  have hR_eval (i j : Fin 3) :
      R i j = fromPauliMat (!![a, b; -star b, star a] *
        pauliMat (Pi.single j.succ (1 : ℝ)) * !![a, b; -star b, star a]ᴴ) i.succ := by
    change sl2Act U (Pi.single j.succ (1 : ℝ)) i.succ = _
    unfold sl2Act; rw [hU_eq]
  have h00 : R 0 0 = x ^ 2 - y ^ 2 - z ^ 2 + w ^ 2 := by
    rw [hR_eval]; simp [fromPauliMat, pauliMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, x, y, z, w]; ring
  have h10 : R 1 0 = 2 * z * w - 2 * x * y := by
    rw [hR_eval]; simp [fromPauliMat, pauliMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, x, y, z, w]; ring
  have h20 : R 2 0 = 2 * x * z + 2 * y * w := by
    rw [hR_eval]; simp [fromPauliMat, pauliMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, x, y, z, w]; ring
  have h01 : R 0 1 = 2 * x * y + 2 * z * w := by
    rw [hR_eval]; simp [fromPauliMat, pauliMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, x, y, z, w]; ring
  have h11 : R 1 1 = x ^ 2 - y ^ 2 + z ^ 2 - w ^ 2 := by
    rw [hR_eval]; simp [fromPauliMat, pauliMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, x, y, z, w]; ring
  have h21 : R 2 1 = 2 * y * z - 2 * x * w := by
    rw [hR_eval]; simp [fromPauliMat, pauliMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, x, y, z, w]; ring
  have h02 : R 0 2 = 2 * y * w - 2 * x * z := by
    rw [hR_eval]; simp [fromPauliMat, pauliMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, x, y, z, w]; ring
  have h12 : R 1 2 = 2 * x * w + 2 * y * z := by
    rw [hR_eval]; simp [fromPauliMat, pauliMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, x, y, z, w]; ring
  have h22 : R 2 2 = x ^ 2 + y ^ 2 - z ^ 2 - w ^ 2 := by
    rw [hR_eval]; simp [fromPauliMat, pauliMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, x, y, z, w]; ring
  rw [h00, h10, h20, h01, h11, h21, h02, h12, h22]
  have hcube : (x ^ 2 - y ^ 2 - z ^ 2 + w ^ 2) * (x ^ 2 - y ^ 2 + z ^ 2 - w ^ 2) * (x ^ 2 + y ^ 2 - z ^ 2 - w ^ 2) -
        (x ^ 2 - y ^ 2 - z ^ 2 + w ^ 2) * (2 * x * w + 2 * y * z) * (2 * y * z - 2 * x * w) -
        (2 * x * y + 2 * z * w) * (2 * z * w - 2 * x * y) * (x ^ 2 + y ^ 2 - z ^ 2 - w ^ 2) +
        (2 * x * y + 2 * z * w) * (2 * x * w + 2 * y * z) * (2 * x * z + 2 * y * w) +
        (2 * y * w - 2 * x * z) * (2 * z * w - 2 * x * y) * (2 * y * z - 2 * x * w) -
        (2 * y * w - 2 * x * z) * (x ^ 2 - y ^ 2 + z ^ 2 - w ^ 2) * (2 * x * z + 2 * y * w) =
      (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) ^ 3 := by ring
  rw [hcube]
  have hn : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1 := hnorm
  rw [hn, one_pow]

/-- Embed `U ∈ SU(2) ⊂ SL(2, ℂ)` into `SO(4)` as a spatial rotation fixing coordinate `0`. -/
def so4OfSU2 (U : SL2C) (hU : IsSU2 U) : SO4 :=
  ⟨so4MatOfSU2 U, by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        so4MatOfSU2_transpose hU]
      ext i j
      have h := congr_fun (so4MatOfSU2_mulVec U⁻¹ (sl2Act U (Pi.single j (1 : ℝ)))) i
      rw [← sl2Act_mul, inv_mul_cancel, sl2Act_one, ← so4MatOfSU2_mulVec, Matrix.mulVec_mulVec] at h
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        so4MatOfSU2_transpose hU]
      ext i j
      have h := congr_fun (so4MatOfSU2_mulVec U (sl2Act U⁻¹ (Pi.single j (1 : ℝ)))) i
      rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one, ← so4MatOfSU2_mulVec, Matrix.mulVec_mulVec] at h
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h
    · exact MonoidHom.mem_mker.mpr (so4MatOfSU2_det hU)⟩

lemma norm_so4_mulVec_le (R : SO4) (v : Momentum) : ‖R.1 *ᵥ v‖ ≤ 2 * ‖v‖ := by
  have horth : dotProduct (R.1 *ᵥ v) (R.1 *ᵥ v) = dotProduct v v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    have h1 : R.1ᵀ * R.1 = 1 := by
      have h := R.2.1.1
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    rw [h1, Matrix.one_mulVec]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg v))).mpr fun μ => ?_
  rw [Real.norm_eq_abs]
  have hsq : (R.1 *ᵥ v) μ ^ 2 ≤ dotProduct (R.1 *ᵥ v) (R.1 *ᵥ v) := by
    unfold dotProduct
    have hterm : (R.1 *ᵥ v) μ * (R.1 *ᵥ v) μ ≤ ∑ ν : Fin 4, (R.1 *ᵥ v) ν * (R.1 *ᵥ v) ν :=
      Finset.single_le_sum (fun ν _ => mul_self_nonneg _) (Finset.mem_univ μ)
    linarith [sq ((R.1 *ᵥ v) μ)]
  have hv4 : dotProduct v v ≤ (2 * ‖v‖) ^ 2 := by
    unfold dotProduct
    calc ∑ ν : Fin 4, v ν * v ν ≤ ∑ _ν : Fin 4, ‖v‖ ^ 2 := Finset.sum_le_sum fun ν _ => by
          rw [← sq, ← sq_abs (v ν)]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v ν) 2
      _ = (2 * ‖v‖) ^ 2 := by simp [Finset.sum_const]; ring
  have habs_sq : |(R.1 *ᵥ v) μ| ^ 2 ≤ (2 * ‖v‖) ^ 2 := by rw [sq_abs]; linarith
  nlinarith [abs_nonneg ((R.1 *ᵥ v) μ), norm_nonneg v]

lemma euclidLaplaceFT_so4OfSU2 {m : ℕ} (U : SL2C) (hU : IsSU2 U) (G : SchwartzConfig m)
    {δ R : ℝ} (hδ : 0 < δ) (hR0 : 0 ≤ R) (hR : ∀ ξ, G ξ ≠ 0 → ‖ξ‖ ≤ R)
    (hsupp : ∀ ξ, G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0) :
    ∃ (hR' : ∀ ξ, so4ConfigSchwartz m (so4OfSU2 U hU) G ξ ≠ 0 → ‖ξ‖ ≤ 2 * R)
      (hsupp' : ∀ ξ, so4ConfigSchwartz m (so4OfSU2 U hU) G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0),
      euclidLaplaceFT m (so4ConfigSchwartz m (so4OfSU2 U hU) G) hδ (by linarith) hR' hsupp' =
        sl2ActSchwartz m U (euclidLaplaceFT m G hδ hR0 hR hsupp) := by
  have hR' : ∀ ξ, so4ConfigSchwartz m (so4OfSU2 U hU) G ξ ≠ 0 → ‖ξ‖ ≤ 2 * R := fun ξ hne => by
    have h1 := hR (fun j => (so4OfSU2 U hU).1ᵀ *ᵥ ξ j) hne
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun j => ?_
    have hinv : ξ j = (so4OfSU2 U hU).1 *ᵥ ((so4OfSU2 U hU).1ᵀ *ᵥ ξ j) := by
      have hm1 : (so4OfSU2 U hU).1 * (so4OfSU2 U hU).1ᵀ = 1 := by
        have h := (so4OfSU2 U hU).2.1.2
        rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
      rw [Matrix.mulVec_mulVec, hm1, Matrix.one_mulVec]
    rw [hinv]
    exact (norm_so4_mulVec_le (so4OfSU2 U hU) _).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (fun k => (so4OfSU2 U hU).1ᵀ *ᵥ ξ k) j).trans h1) (by norm_num))
  have hsupp' : ∀ ξ, so4ConfigSchwartz m (so4OfSU2 U hU) G ξ ≠ 0 → ∀ j : Fin m, δ ≤ ξ j 0 :=
    fun ξ hne j => by
      have h1 := hsupp (fun k => (so4OfSU2 U hU).1ᵀ *ᵥ ξ k) hne j
      have h0 : ((so4OfSU2 U hU).1ᵀ *ᵥ ξ j) 0 = ξ j 0 := by
        change ((so4MatOfSU2 U)ᵀ *ᵥ ξ j) 0 = ξ j 0
        rw [so4MatOfSU2_transpose hU, so4MatOfSU2_mulVec, sl2Act_zero_eq_of_isSU2 (isSU2_inv hU)]
      rwa [h0] at h1
  refine ⟨hR', hsupp', ?_⟩
  ext p
  rw [euclidLaplaceFT_apply, sl2ActSchwartz_apply, euclidLaplaceFT_apply]
  have hcut : halfSpaceCutoff m (sl2ActConfig U⁻¹ p) = halfSpaceCutoff m p := by
    unfold halfSpaceCutoff
    refine Finset.prod_congr rfl fun j _ => ?_
    exact congrArg (fun t : ℝ => (halfLineCutoff t : ℂ)) (sl2Act_zero_eq_of_isSU2 (isSU2_inv hU) (p j))
  rw [hcut]; congr 1
  unfold euclidLaplaceRaw
  let e : (Fin m → Momentum) ≃ᵐ (Fin m → Momentum) :=
    (sl2ActConfigCLE m U).toHomeomorph.toMeasurableEquiv
  have hmp_e : MeasurePreserving e volume volume := by
    change MeasurePreserving (fun ξ : Fin m → Momentum => fun j => sl2Act U (ξ j)) volume volume
    rw [volume_pi]
    exact MeasureTheory.measurePreserving_pi _ _ fun _ => measurePreserving_sl2Act_volume U
  rw [← hmp_e.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only
  have he_eq : e η = fun j => sl2Act U (η j) := rfl
  rw [he_eq]
  have hG_eq : so4ConfigSchwartz m (so4OfSU2 U hU) G (fun j => sl2Act U (η j)) = G η := by
    rw [so4ConfigSchwartz_apply]; congr 1; funext j
    change (so4MatOfSU2 U)ᵀ *ᵥ sl2Act U (η j) = η j
    rw [so4MatOfSU2_transpose hU, so4MatOfSU2_mulVec, ← sl2Act_mul, inv_mul_cancel, sl2Act_one]
  have hph_eq : euclidPhase m (fun j => sl2Act U (η j)) p = euclidPhase m η (sl2ActConfig U⁻¹ p) := by
    rw [euclidPhase_apply, euclidPhase_apply]
    have ht (j : Fin m) : (sl2Act U (η j) 0 : ℂ) * (p j 0 : ℂ) =
        (η j 0 : ℂ) * ((sl2ActConfig U⁻¹ p j 0 : ℝ) : ℂ) := by
      simp [sl2ActConfig, sl2Act_zero_eq_of_isSU2 hU, sl2Act_zero_eq_of_isSU2 (isSU2_inv hU)]
    have hsp (j : Fin m) : (∑ a : Fin 3, (sl2Act U (η j) a.succ : ℂ) * (p j a.succ : ℂ)) =
        ∑ a : Fin 3, (η j a.succ : ℂ) * ((sl2ActConfig U⁻¹ p j a.succ : ℝ) : ℂ) := by
      have hdot := euclidDot4D_sl2Act_of_isSU2 hU (η j) (sl2Act U⁻¹ (p j))
      rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one] at hdot
      have h0 : sl2Act U (η j) 0 * p j 0 = η j 0 * sl2Act U⁻¹ (p j) 0 := by
        rw [sl2Act_zero_eq_of_isSU2 hU, sl2Act_zero_eq_of_isSU2 (isSU2_inv hU)]
      have h3 : sl2Act U (η j) 1 * p j 1 + sl2Act U (η j) 2 * p j 2 + sl2Act U (η j) 3 * p j 3 =
          η j 1 * sl2Act U⁻¹ (p j) 1 + η j 2 * sl2Act U⁻¹ (p j) 2 + η j 3 * sl2Act U⁻¹ (p j) 3 := by
        unfold euclidDot4D at hdot; linarith
      simp only [Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, sl2ActConfig]
      have h3C : ((sl2Act U (η j) 1 * p j 1 + sl2Act U (η j) 2 * p j 2 + sl2Act U (η j) 3 * p j 3 : ℝ) : ℂ) =
          ((η j 1 * sl2Act U⁻¹ (p j) 1 + η j 2 * sl2Act U⁻¹ (p j) 2 + η j 3 * sl2Act U⁻¹ (p j) 3 : ℝ) : ℂ) :=
        congrArg Complex.ofReal h3
      push_cast at h3C; exact h3C
    simp_rw [ht, hsp]
  rw [hG_eq, hph_eq]

/-- **`SU(2)` Spatial Rotational Invariance of `osMomDist4D E m`:**
For every `U ∈ SU(2) ⊂ SL(2, ℂ)` and every `ψ : SchwartzConfig m`,
`osMomDist4D E m (sl2ActSchwartz m U ψ) = osMomDist4D E m ψ`. -/
theorem osMomDist4D_su2_inv (E : OS1975SchwingerSystem4D) (m : ℕ) (U : SL2C) (hU : IsSU2 U)
    (ψ : SchwartzConfig m) :
    osMomDist4D E m (sl2ActSchwartz m U ψ) = osMomDist4D E m ψ := by
  let L : SchwartzConfig m →L[ℂ] ℂ :=
    (osMomDist4D E m).comp (sl2ActSchwartz m U).toContinuousLinearMap - osMomDist4D E m
  suffices hL : L ψ = 0 by
    change osMomDist4D E m (sl2ActSchwartz m U ψ) - osMomDist4D E m ψ = 0 at hL
    exact sub_eq_zero.mp hL
  refine halfSpace_dist_eq_zero_of_euclidLaplaceFT_eq_zero L ?_ ?_ ψ
  · intro φ hdisj
    change osMomDist4D E m (sl2ActSchwartz m U φ) - osMomDist4D E m φ = 0
    have hdisj' : Disjoint (tsupport (sl2ActSchwartz m U φ : (Fin m → Momentum) → ℂ)) (HalfSpaceConfig m) := by
      refine Set.disjoint_left.mpr fun p hp hhalf => ?_
      have hp' : sl2ActConfig U⁻¹ p ∈ tsupport (φ : (Fin m → Momentum) → ℂ) := by
        have hcomp : (⇑(sl2ActSchwartz m U φ) : (Fin m → Momentum) → ℂ) = (⇑φ) ∘ (sl2ActConfig U⁻¹) := rfl
        rw [hcomp] at hp
        exact tsupport_comp_subset_preimage (⇑φ) (continuous_sl2ActConfig U⁻¹) hp
      have hhalf' : sl2ActConfig U⁻¹ p ∈ HalfSpaceConfig m := fun j => by
        change 0 ≤ sl2Act U⁻¹ (p j) 0
        rw [sl2Act_zero_eq_of_isSU2 (isSU2_inv hU)]; exact hhalf j
      exact Set.disjoint_left.mp hdisj hp' hhalf'
    rw [osMomDist4D_eq_zero_of_disjoint_halfSpace E m hdisj',
      osMomDist4D_eq_zero_of_disjoint_halfSpace E m hdisj, sub_self]
  · intro G δ R hδ hR0 hR hsupp
    change osMomDist4D E m (sl2ActSchwartz m U (euclidLaplaceFT m G hδ hR0 hR hsupp)) -
      osMomDist4D E m (euclidLaplaceFT m G hδ hR0 hR hsupp) = 0
    obtain ⟨hR', hsupp', hft⟩ := euclidLaplaceFT_so4OfSU2 U hU G hδ hR0 hR hsupp
    have hR2 : 0 ≤ 2 * R := by linarith
    rw [← hft, ← schwingerDiff4D_eq_osMomDist4D_euclidLaplaceFT E _ hδ hR2 hR' hsupp',
      ← schwingerDiff4D_eq_osMomDist4D_euclidLaplaceFT E G hδ hR0 hR hsupp]
    have hG_s0 : G ∈ ZeroAtDiffCoincidences m :=
      mem_zeroAtDiffCoincidences_of_posTime fun ξ hξ j => lt_of_lt_of_le hδ (hsupp ξ hξ j)
    rw [schwingerDiff4D_so4_inv E m (so4OfSU2 U hU) ⟨G, hG_s0⟩, sub_self]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
