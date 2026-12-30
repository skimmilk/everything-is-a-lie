/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.LorentzBoostGen4D

/-!
# Full `SL(2, ℂ)` Lorentz Invariance of `osMomDist4D` and `osWightmanDiff4D`

Combines `osMomDist4D_su2_inv` and `osMomDist4D_boostZGen_eq_zero` via the Cartan decomposition
`SL(2, ℂ) = SU(2) · boostZ · SU(2)` to establish exact full `SL(2, ℂ)` invariance:

1. `boostZ`, `boostZInvGroup`, and `osMomDist4D_boostZ_inv`: integrates
   `d/dt [osMomDist4D E m (sl2ActSchwartz m (boostZ t) ψ)] = 0` to prove invariance under all
   `(0, 3)` Lorentz boosts.
2. `exists_su2_align_z` and `sl2_cartan_decomp`: explicit constructive Cartan decomposition
   `A = U * boostZ t * V` with `IsSU2 U` and `IsSU2 V` using `stabilizer_massive_iff`.
3. `osMomDist4D_sl2_inv`, `osWightmanDiff4D`, and `osWightmanDiff4D_sl2_inv`: full `SL(2, ℂ)`
   invariance of `osMomDist4D E m` and of the Minkowski difference distribution
   `osWightmanDiff4D E m := (osMomDist4D E m).comp (nPointMinkFourierPosCLE m).toContinuousLinearMap`.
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

/-! ### `(0, 3)` Lorentz Boosts and `osMomDist4D_boostZ_inv` -/

/-- `(0, 3)` Lorentz boost `diag(exp (t/2), exp (-t/2))` in `SL(2, ℂ)`. -/
def boostZ (t : ℝ) : SL2C :=
  ⟨!![(Real.exp (t / 2) : ℂ), 0; 0, (Real.exp (-t / 2) : ℂ)], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, sub_zero, ← Complex.ofReal_mul, ← Real.exp_add]
    rw [show t / 2 + -t / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one]⟩

lemma boostZ_zero : boostZ 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [boostZ]

lemma boostZ_add (s t : ℝ) : boostZ (s + t) = boostZ s * boostZ t := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boostZ, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
  · congr 1; ring
  · congr 1; ring

lemma boostZ_inv (t : ℝ) : (boostZ t)⁻¹ = boostZ (-t) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← boostZ_add, add_neg_cancel, boostZ_zero]

lemma sl2Act_boostZ (t : ℝ) (p : Momentum) :
    sl2Act (boostZ t) p =
      ![Real.cosh t * p 0 + Real.sinh t * p 3, p 1, p 2, Real.sinh t * p 0 + Real.cosh t * p 3] := by
  have hconj (x : ℝ) : (starRingEnd ℂ) (Complex.exp (x : ℂ)) = Complex.exp (x : ℂ) := by
    rw [← Complex.exp_conj, Complex.conj_ofReal]
  have hhalf_pos : Complex.exp ((t : ℂ) / 2) * Complex.exp ((t : ℂ) / 2) = Complex.exp (t : ℂ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hhalf_neg : Complex.exp (-(t : ℂ) / 2) * Complex.exp (-(t : ℂ) / 2) = Complex.exp (-(t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hhalf_one : Complex.exp ((t : ℂ) / 2) * Complex.exp (-(t : ℂ) / 2) = 1 := by
    rw [← Complex.exp_add, show (t : ℂ) / 2 + -(t : ℂ) / 2 = 0 by ring, Complex.exp_zero]
  have hconj_pos : (starRingEnd ℂ) (Complex.exp ((t : ℂ) / 2)) = Complex.exp ((t : ℂ) / 2) := by
    simpa [Complex.ofReal_div] using hconj (t / 2)
  have hconj_neg : (starRingEnd ℂ) (Complex.exp (-(t : ℂ) / 2)) = Complex.exp (-(t : ℂ) / 2) := by
    simpa [Complex.ofReal_div, Complex.ofReal_neg] using hconj (-t / 2)
  apply pauliMat_injective
  rw [pauliMat_sl2Act]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boostZ, pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Real.cosh_eq, Real.sinh_eq, hconj_pos, hconj_neg]
  · linear_combination ((p 0 : ℂ) + (p 3 : ℂ)) * hhalf_pos
  · linear_combination ((p 1 : ℂ) - (p 2 : ℂ) * I) * hhalf_one
  · linear_combination ((p 1 : ℂ) + (p 2 : ℂ) * I) * hhalf_one
  · linear_combination ((p 0 : ℂ) - (p 3 : ℂ)) * hhalf_neg

/-- `4 × 4` Lorentz matrix for `sl2Act (boostZ (-t))`. -/
def boostZInvMat (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cosh t, 0, 0, -Real.sinh t;
     0,           1, 0, 0;
     0,           0, 1, 0;
    -Real.sinh t, 0, 0, Real.cosh t]

lemma boostZInvMat_mulVec (t : ℝ) (p : Momentum) :
    boostZInvMat t *ᵥ p = sl2Act (boostZ (-t)) p := by
  rw [sl2Act_boostZ]
  funext μ; fin_cases μ <;>
    simp [boostZInvMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Real.cosh_neg, Real.sinh_neg]

private lemma hasDerivAt_cosh_zero : HasDerivAt Real.cosh 0 0 := by
  have h1 : HasDerivAt (fun x : ℝ => (Real.exp x + Real.exp (-x)) / 2)
      ((Real.exp 0 + Real.exp (-0) * (-1)) / 2) 0 :=
    ((Real.hasDerivAt_exp 0).add ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0))).div_const 2
  have hfun : (fun x : ℝ => (Real.exp x + Real.exp (-x)) / 2) = Real.cosh :=
    funext fun x => (Real.cosh_eq x).symm
  rw [hfun] at h1
  simpa using h1

private lemma hasDerivAt_sinh_zero : HasDerivAt Real.sinh 1 0 := by
  have h1 : HasDerivAt (fun x : ℝ => (Real.exp x - Real.exp (-x)) / 2)
      ((Real.exp 0 - Real.exp (-0) * (-1)) / 2) 0 :=
    ((Real.hasDerivAt_exp 0).sub ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0))).div_const 2
  have hfun : (fun x : ℝ => (Real.exp x - Real.exp (-x)) / 2) = Real.sinh :=
    funext fun x => (Real.sinh_eq x).symm
  rw [hfun] at h1
  simpa using h1

/-- Smooth one-parameter group `t ↦ boostZInvMat t` with generator `boostZGenMat`. -/
def boostZInvGroup : OneParamMatGroup4D where
  A := boostZInvMat
  X := boostZGenMat
  A_zero := by ext i j; fin_cases i <;> fin_cases j <;> simp [boostZInvMat]
  A_add s t := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [boostZInvMat, Matrix.mul_apply, Fin.sum_univ_four, Real.cosh_add, Real.sinh_add] <;> ring
  A_cont i j := by
    fin_cases i <;> fin_cases j <;> simp only [boostZInvMat, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one] <;> fun_prop
  A_deriv_zero i j := by
    fin_cases i <;> fin_cases j <;> simp only [boostZInvMat, boostZGenMat, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    all_goals try exact hasDerivAt_const 0 _
    · exact hasDerivAt_cosh_zero
    · simpa using hasDerivAt_sinh_zero.fun_neg
    · simpa using hasDerivAt_sinh_zero.fun_neg
    · exact hasDerivAt_cosh_zero

lemma boostZInvGroup_act_eq {m : ℕ} (t : ℝ) (ψ : SchwartzConfig m) :
    boostZInvGroup.act m t ψ = sl2ActSchwartz m (boostZ t) ψ := by
  ext p
  rw [OneParamMatGroup4D.act_apply, sl2ActSchwartz_apply, boostZ_inv]
  unfold sl2ActConfig
  congr 1; funext j; exact boostZInvMat_mulVec t (p j)

/-- **`(0, 3)` Lorentz Boost Invariance of `osMomDist4D E m`:**
For every `t : ℝ` and every `ψ : SchwartzConfig m`,
`osMomDist4D E m (sl2ActSchwartz m (boostZ t) ψ) = osMomDist4D E m ψ`. -/
theorem osMomDist4D_boostZ_inv (E : OS1975SchwingerSystem4D) (m : ℕ) (t : ℝ) (ψ : SchwartzConfig m) :
    osMomDist4D E m (sl2ActSchwartz m (boostZ t) ψ) = osMomDist4D E m ψ := by
  let f : ℝ → ℂ := fun s => osMomDist4D E m (boostZInvGroup.act m s ψ)
  have hf_deriv (s : ℝ) : HasDerivAt f 0 s := by
    have hd := boostZInvGroup.hasDerivAt_comp (osMomDist4D E m) ψ s
    change HasDerivAt f (osMomDist4D E m (matGenCLM m boostZGenMat (boostZInvGroup.act m s ψ))) s
      at hd
    rwa [osMomDist4D_boostZGen_eq_zero E m] at hd
  have hconst := is_const_of_deriv_eq_zero (fun s => (hf_deriv s).differentiableAt)
    (fun s => (hf_deriv s).deriv) t 0
  dsimp only [f] at hconst
  rw [boostZInvGroup_act_eq t, boostZInvGroup.act_zero] at hconst
  exact hconst

/-! ### Explicit `SU(2)` Spatial Alignment and `SL(2, ℂ)` Cartan Decomposition -/

/-- Explicit `SU(2)` rotation aligning any 4-momentum `p` onto the positive `x₃`-axis:
`sl2Act U p = (p₀, 0, 0, ‖p⃗‖)`. -/
lemma exists_su2_align_z (p : Momentum) :
    ∃ U : SL2C, IsSU2 U ∧
      sl2Act U p = ![p 0, 0, 0, Real.sqrt (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)] := by
  let r : ℝ := Real.sqrt (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := Real.sq_sqrt (by positivity)
  rcases hr_nn.eq_or_lt with hr0 | hr_pos
  · refine ⟨1, isSU2_one, ?_⟩
    rw [sl2Act_one]
    have h123 : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 0 := by rw [← hr_sq, ← hr0]; norm_num
    have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    have h2 : p 2 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    have h3 : p 3 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    ext μ; fin_cases μ <;> simp [h1, h2, h3]
  · have hp3_le : |p 3| ≤ r := by
      have hsq : p 3 ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg (p 1), sq_nonneg (p 2)]
      rw [← sq_abs (p 3)] at hsq
      nlinarith [abs_nonneg (p 3)]
    have hsum_nn : 0 ≤ r + p 3 := by linarith [neg_le_abs (p 3)]
    rcases hsum_nn.eq_or_lt with hsum0 | hsum_pos
    · have hp3 : p 3 = -r := by linarith
      have h12 : p 1 ^ 2 + p 2 ^ 2 = 0 := by nlinarith
      have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
      have h2 : p 2 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
      let U : SL2C := ⟨!![(0 : ℂ), 1; -1, 0], by rw [Matrix.det_fin_two]; simp⟩
      refine ⟨U, by ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply], ?_⟩
      apply pauliMat_injective
      rw [pauliMat_sl2Act]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, pauliMat, h1, h2, hp3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Real.sqrt_sq hr_pos.le]
      ring
    · let d : ℝ := Real.sqrt (2 * r * (r + p 3))
      have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
      have hd_sq : d ^ 2 = 2 * r * (r + p 3) := Real.sq_sqrt (by positivity)
      have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
      have hd2C : (d : ℂ) ^ 2 = 2 * (r : ℂ) * ((r : ℂ) + (p 3 : ℂ)) := by exact_mod_cast hd_sq
      have hr2C : (r : ℂ) ^ 2 = (p 1 : ℂ) ^ 2 + (p 2 : ℂ) ^ 2 + (p 3 : ℂ) ^ 2 := by exact_mod_cast hr_sq
      let w : ℂ := (p 1 : ℂ) - (p 2 : ℂ) * I
      let wc : ℂ := (p 1 : ℂ) + (p 2 : ℂ) * I
      have hwc : star w = wc := by simp [w, wc]
      have hwc_star : (starRingEnd ℂ) wc = w := by simp [w, wc]; ring
      have hw_prod : w * wc = (r : ℂ) ^ 2 - (p 3 : ℂ) ^ 2 := by
        dsimp only [w, wc]; linear_combination -(p 2 : ℂ) ^ 2 * Complex.I_sq - hr2C
      let a : ℂ := ((r : ℂ) + (p 3 : ℂ)) / (d : ℂ)
      let b : ℂ := w / (d : ℂ)
      have ha_star : (starRingEnd ℂ) a = a := by simp [a]
      have hb_star : (starRingEnd ℂ) b = wc / (d : ℂ) := by
        simpa [b, Complex.star_def] using congrArg (· / (d : ℂ)) hwc
      have hnormC : a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = 1 := by
        rw [ha_star, hb_star]; dsimp only [a, b]
        field_simp [hdC]
        linear_combination hw_prod - hd2C
      let U : SL2C := ⟨!![a, b; -(starRingEnd ℂ) b, (starRingEnd ℂ) a], by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        linear_combination hnormC⟩
      have hU_su2 : IsSU2 U := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
        · exact hnormC
        · ring
        · ring
        · linear_combination hnormC
      refine ⟨U, hU_su2, ?_⟩
      apply pauliMat_injective
      rw [pauliMat_sl2Act]
      have hsr : Real.sqrt (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) = r := rfl
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          ha_star, hb_star, hwc_star, hsr] <;>
        dsimp only [a, b] <;>
        field_simp [hdC]
      · linear_combination ((p 0 : ℂ) + 2 * (r : ℂ) + (p 3 : ℂ)) * hw_prod -
          ((p 0 : ℂ) + (r : ℂ)) * hd2C
      · linear_combination -w * hw_prod
      · linear_combination -wc * hw_prod
      · linear_combination ((p 0 : ℂ) - 2 * (r : ℂ) - (p 3 : ℂ)) * hw_prod -
          ((p 0 : ℂ) - (r : ℂ)) * hd2C

/-- **Cartan Decomposition of `SL(2, ℂ)`:** Every `A ∈ SL(2, ℂ)` factors as
`A = U * boostZ t * V` with `U, V ∈ SU(2)` and `t ∈ ℝ`. -/
theorem sl2_cartan_decomp (A : SL2C) :
    ∃ (U V : SL2C), IsSU2 U ∧ IsSU2 V ∧ ∃ t : ℝ, A = U * boostZ t * V := by
  let p : Momentum := sl2Act A (massiveRep 1)
  have hp_mass : minkNormSq p = 1 := by
    rw [sl2Act_preserves_minkNormSq]; simp [minkNormSq_eq, massiveRep]
  have hp0_pos : 0 < p 0 :=
    sl2Act_preserves_future_causal A (p := massiveRep 1)
      (by simp [minkNormSq_eq, massiveRep]) (by simp [massiveRep])
  obtain ⟨U₀, hU₀, halign⟩ := exists_su2_align_z p
  let r : ℝ := Real.sqrt (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := Real.sq_sqrt (by positivity)
  have hpr_prod : (p 0 + r) * (p 0 - r) = 1 := by
    rw [minkNormSq_eq] at hp_mass
    nlinarith
  have hpr_pos : 0 < p 0 + r := by linarith
  let t : ℝ := Real.log (p 0 + r)
  have hexp_t : Real.exp t = p 0 + r := Real.exp_log hpr_pos
  have hexp_neg_t : Real.exp (-t) = p 0 - r := by
    rw [Real.exp_neg, hexp_t]
    exact inv_eq_of_mul_eq_one_right hpr_prod
  have hsinh : Real.sinh t = r := by rw [Real.sinh_eq, hexp_t, hexp_neg_t]; ring
  have hcosh : Real.cosh t = p 0 := by rw [Real.cosh_eq, hexp_t, hexp_neg_t]; ring
  let V : SL2C := boostZ (-t) * U₀ * A
  have hV_stab : sl2Act V (massiveRep 1) = massiveRep 1 := by
    change sl2Act (boostZ (-t) * U₀ * A) (massiveRep 1) = massiveRep 1
    rw [sl2Act_mul, sl2Act_mul]
    change sl2Act (boostZ (-t)) (sl2Act U₀ p) = massiveRep 1
    rw [halign]
    have hbt : sl2Act (boostZ t) (massiveRep 1) = ![p 0, 0, 0, r] := by
      rw [sl2Act_boostZ]
      ext μ; fin_cases μ <;> simp [massiveRep, hcosh, hsinh]
    rw [← hbt, ← sl2Act_mul, ← boostZ_add, neg_add_cancel, boostZ_zero, sl2Act_one]
  have hV_su2 : IsSU2 V := ((stabilizer_massive_iff V one_ne_zero).mp hV_stab).1
  refine ⟨U₀⁻¹, V, isSU2_inv hU₀, hV_su2, t, ?_⟩
  dsimp only [V]
  rw [← mul_assoc (U₀⁻¹ * boostZ t), mul_assoc U₀⁻¹ (boostZ t),
    ← mul_assoc (boostZ t) (boostZ (-t)), ← boostZ_add, add_neg_cancel, boostZ_zero,
    one_mul, inv_mul_cancel, one_mul]

/-! ### Full `SL(2, ℂ)` Invariance of `osMomDist4D` and `osWightmanDiff4D` -/

lemma sl2ActSchwartz_mul {m : ℕ} (A B : SL2C) (ψ : SchwartzConfig m) :
    sl2ActSchwartz m (A * B) ψ = sl2ActSchwartz m A (sl2ActSchwartz m B ψ) := by
  apply SchwartzMap.ext; intro p
  have h1 := sl2ActSchwartz_apply (m := m) (A * B) ψ p
  have h2 := sl2ActSchwartz_apply (m := m) A (sl2ActSchwartz m B ψ) p
  have h3 := sl2ActSchwartz_apply (m := m) B ψ (sl2ActConfig A⁻¹ p)
  rw [h1, h2, h3]
  refine congrArg (⇑ψ) (funext fun j => ?_)
  change sl2Act (A * B)⁻¹ (p j) = sl2Act B⁻¹ (sl2Act A⁻¹ (p j))
  rw [_root_.mul_inv_rev, sl2Act_mul]

/-- **Full `SL(2, ℂ)` Lorentz Invariance of `osMomDist4D E m`:**
For every `A ∈ SL(2, ℂ)` and every `ψ : SchwartzConfig m`,
`osMomDist4D E m (sl2ActSchwartz m A ψ) = osMomDist4D E m ψ`. -/
theorem osMomDist4D_sl2_inv (E : OS1975SchwingerSystem4D) (m : ℕ) (A : SL2C) (ψ : SchwartzConfig m) :
    osMomDist4D E m (sl2ActSchwartz m A ψ) = osMomDist4D E m ψ := by
  obtain ⟨U, V, hU, hV, t, rfl⟩ := sl2_cartan_decomp A
  rw [sl2ActSchwartz_mul, sl2ActSchwartz_mul, osMomDist4D_su2_inv E m U hU,
    osMomDist4D_boostZ_inv E m t, osMomDist4D_su2_inv E m V hV]

/-- Minkowski `m`-variable tempered difference distribution reconstructed from `E`:
`osWightmanDiff4D E m φ = osMomDist4D E m (ℱ₊ φ)`. -/
def osWightmanDiff4D (E : OS1975SchwingerSystem4D) (m : ℕ) : SchwartzConfig m →L[ℂ] ℂ :=
  (osMomDist4D E m).comp (nPointMinkFourierPosCLE m).toContinuousLinearMap

lemma osWightmanDiff4D_apply (E : OS1975SchwingerSystem4D) (m : ℕ) (φ : SchwartzConfig m) :
    osWightmanDiff4D E m φ = osMomDist4D E m (nPointMinkFourierPosCLE m φ) := rfl

lemma nPointMinkFourierPosCLE_sl2ActSchwartz {m : ℕ} (A : SL2C) (φ : SchwartzConfig m) :
    nPointMinkFourierPosCLE m (sl2ActSchwartz m A φ) =
      sl2ActSchwartz m A (nPointMinkFourierPosCLE m φ) := by
  have h := congrArg (nPointMinkFourierPosCLE m)
    (nPointMinkFourierPosCLE_symm_sl2ActSchwartz A (nPointMinkFourierPosCLE m φ))
  simpa [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply] using h.symm

/-- Full `SL(2, ℂ)` Lorentz invariance of `osWightmanDiff4D E m`. -/
theorem osWightmanDiff4D_sl2_inv (E : OS1975SchwingerSystem4D) (m : ℕ) (A : SL2C)
    (φ : SchwartzConfig m) :
    osWightmanDiff4D E m (sl2ActSchwartz m A φ) = osWightmanDiff4D E m φ := by
  rw [osWightmanDiff4D_apply, nPointMinkFourierPosCLE_sl2ActSchwartz, osMomDist4D_sl2_inv]
  rfl

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
