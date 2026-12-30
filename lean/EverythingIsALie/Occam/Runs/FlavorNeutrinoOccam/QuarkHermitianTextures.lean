/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam.QuarkHermitianBase

/-!
# 4-Zero and 5-Zero Hermitian Quark Mass Textures on `Obs 10`

Establishes exact output-side parameter counts (`Parameters.paramsOn` / `predictionsOn`) on
`Obs 10 = (m_u, m_c, m_t, m_d, m_s, m_b, |V_us|², |V_cb|², |V_ub|², J_CP)` for:
1. **4-Zero Hermitian texture (`herm4ZeroObs10Map`):** `paramsOn = 10`, `predictionsOn = 0`,
   positive Lebesgue volume (`volume ≠ 0`), proved via the exact rational `4 × 4` slice Jacobian
   (`det = 7666442624 / 15255981523467 ≠ 0`).
2. **5-Zero Hermitian (Ramond–Roberts–Ross, `D_u = 0`) (`herm5ZeroObs10Map`):** `paramsOn = 9`,
   `predictionsOn = 1`, Lebesgue-null outcome set (`volume = 0`), proved via the exact `3 × 3`
   slice Jacobian (`det = 25/7776 + 5√2/972 > 0`).
-/

open Set MeasureTheory
open scoped Topology Matrix

namespace EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam
noncomputable section

open EverythingIsALie.Parameters

/-! ### 1. Exact Evaluation & Derivative Helpers for `herm2ZeroOrth` -/

private lemma hasDerivAt_sqrt_eval {f : ℝ → ℝ} {c dv r d : ℝ}
    (hf : HasDerivAt f dv c) (hr : 0 < r) (hval : f c = r ^ 2) (hd : dv / (2 * r) = d) :
    Real.sqrt (f c) = r ∧ HasDerivAt (fun x => Real.sqrt (f x)) d c := by
  have hsq : Real.sqrt (f c) = r := by rw [hval, Real.sqrt_sq hr.le]
  have hne : f c ≠ 0 := by rw [hval]; positivity
  refine ⟨hsq, ?_⟩
  have h := hf.sqrt hne
  rw [hsq, hd] at h
  exact h

private lemma hasDerivAt_neg_sqrt_eval {f : ℝ → ℝ} {c dv r d : ℝ}
    (hf : HasDerivAt f dv c) (hr : 0 < r) (hval : f c = r ^ 2) (hd : -(dv / (2 * r)) = d) :
    -Real.sqrt (f c) = -r ∧ HasDerivAt (fun x => -Real.sqrt (f x)) d c := by
  have h := hasDerivAt_sqrt_eval hf hr hval rfl
  refine ⟨congrArg Neg.neg h.1, ?_⟩
  have hn := h.2.neg
  rw [hd] at hn
  exact hn

/-- Exact rational values of `herm2ZeroOrth 1 2 4 2`. -/
def orth124Val : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 / 3, -(2 / 3), 1 / 3; 1 / 3, 2 / 3, 2 / 3; -(2 / 3), -(1 / 3), 2 / 3]

/-- Exact rational derivatives `d/dC (herm2ZeroOrth 1 2 4 C)` at `C = 2`. -/
def orth124Deriv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 6, 1 / 12, -(1 / 6); 1 / 6, 1 / 12, -(1 / 6); 1 / 4, 0, 1 / 4]

private lemma orth124_eval_deriv (i j : Fin 3) :
    herm2ZeroOrth 1 2 4 2 i j = orth124Val i j ∧
    HasDerivAt (fun C => herm2ZeroOrth 1 2 4 C i j) (orth124Deriv i j) 2 := by
  have hid := hasDerivAt_id (2 : ℝ)
  fin_cases i <;> fin_cases j <;>
    change _ = _ ∧ HasDerivAt _ _ 2
  · exact hasDerivAt_sqrt_eval (f := fun C => 2 * 4 * (C - 1) / (C * ((4 - 1) * (2 + 1))))
      (((hasDerivAt_const (2 : ℝ) (2 * 4 : ℝ)).mul (hid.sub_const 1)).div
        (hid.mul_const ((4 - 1) * (2 + 1))) (by norm_num)) (r := 2 / 3) (by norm_num) (by norm_num) (by simp [orth124Deriv]; norm_num)
  · exact hasDerivAt_neg_sqrt_eval (f := fun C => 1 * 4 * (C + 2) / (C * ((2 + 1) * (4 + 2))))
      (((hasDerivAt_const (2 : ℝ) (1 * 4 : ℝ)).mul (hid.add_const 2)).div
        (hid.mul_const ((2 + 1) * (4 + 2))) (by norm_num)) (r := 2 / 3) (by norm_num) (by norm_num) (by simp [orth124Deriv]; norm_num)
  · exact hasDerivAt_sqrt_eval (f := fun C => 1 * 2 * (4 - C) / (C * ((4 - 1) * (4 + 2))))
      (((hasDerivAt_const (2 : ℝ) (1 * 2 : ℝ)).mul ((hasDerivAt_const (2 : ℝ) 4).sub hid)).div
        (hid.mul_const ((4 - 1) * (4 + 2))) (by norm_num)) (r := 1 / 3) (by norm_num) (by norm_num) (by simp [orth124Deriv]; norm_num)
  · exact hasDerivAt_sqrt_eval (f := fun C => 1 * (C - 1) / ((4 - 1) * (2 + 1)))
      (((hasDerivAt_const (2 : ℝ) 1).mul (hid.sub_const 1)).div_const ((4 - 1) * (2 + 1)))
      (r := 1 / 3) (by norm_num) (by norm_num) (by simp [orth124Deriv]; norm_num)
  · exact hasDerivAt_sqrt_eval (f := fun C => 2 * (C + 2) / ((2 + 1) * (4 + 2)))
      (((hasDerivAt_const (2 : ℝ) 2).mul (hid.add_const 2)).div_const ((2 + 1) * (4 + 2)))
      (r := 2 / 3) (by norm_num) (by norm_num) (by simp [orth124Deriv]; norm_num)
  · exact hasDerivAt_sqrt_eval (f := fun C => 4 * (4 - C) / ((4 - 1) * (4 + 2)))
      (((hasDerivAt_const (2 : ℝ) 4).mul ((hasDerivAt_const (2 : ℝ) 4).sub hid)).div_const
        ((4 - 1) * (4 + 2))) (r := 2 / 3) (by norm_num) (by norm_num) (by simp [orth124Deriv]; norm_num)
  · exact hasDerivAt_neg_sqrt_eval (f := fun C => 1 * (4 - C) * (C + 2) / (C * ((4 - 1) * (2 + 1))))
      ((((hasDerivAt_const (2 : ℝ) 1).mul ((hasDerivAt_const (2 : ℝ) 4).sub hid)).mul
        (hid.add_const 2)).div (hid.mul_const ((4 - 1) * (2 + 1))) (by norm_num))
      (r := 2 / 3) (by norm_num) (by norm_num) (by simp [orth124Deriv]; norm_num)
  · exact hasDerivAt_neg_sqrt_eval (f := fun C => 2 * (4 - C) * (C - 1) / (C * ((2 + 1) * (4 + 2))))
      ((((hasDerivAt_const (2 : ℝ) 2).mul ((hasDerivAt_const (2 : ℝ) 4).sub hid)).mul
        (hid.sub_const 1)).div (hid.mul_const ((2 + 1) * (4 + 2))) (by norm_num))
      (r := 1 / 3) (by norm_num) (by norm_num) (by simp [orth124Deriv]; norm_num)
  · exact hasDerivAt_sqrt_eval (f := fun C => 4 * (C + 2) * (C - 1) / (C * ((4 - 1) * (4 + 2))))
      ((((hasDerivAt_const (2 : ℝ) 4).mul (hid.add_const 2)).mul (hid.sub_const 1)).div
        (hid.mul_const ((4 - 1) * (4 + 2))) (by norm_num)) (r := 2 / 3) (by norm_num) (by norm_num) (by simp [orth124Deriv]; norm_num)

/-- Exact rational values of `herm2ZeroOrth 1 16 18 2`. -/
def orth11618Val : Matrix (Fin 3) (Fin 3) ℝ :=
  !![12 / 17, -(9 / 17), 8 / 17; 1 / 17, 12 / 17, 12 / 17; -(12 / 17), -(8 / 17), 9 / 17]

/-- Exact rational derivatives `d/dC (herm2ZeroOrth 1 16 18 C)` at `C = 2`. -/
def orth11618Deriv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3 / 17, 2 / 17, -(9 / 68); 1 / 34, 1 / 51, -(3 / 136); 73 / 408, -(7 / 68), 5 / 34]

private lemma orth11618_eval_deriv (i j : Fin 3) :
    herm2ZeroOrth 1 16 18 2 i j = orth11618Val i j ∧
    HasDerivAt (fun C => herm2ZeroOrth 1 16 18 C i j) (orth11618Deriv i j) 2 := by
  have hid := hasDerivAt_id (2 : ℝ)
  fin_cases i <;> fin_cases j <;>
    change _ = _ ∧ HasDerivAt _ _ 2
  · exact hasDerivAt_sqrt_eval (f := fun C => 16 * 18 * (C - 1) / (C * ((18 - 1) * (16 + 1))))
      (((hasDerivAt_const (2 : ℝ) (16 * 18 : ℝ)).mul (hid.sub_const 1)).div
        (hid.mul_const ((18 - 1) * (16 + 1))) (by norm_num)) (r := 12 / 17) (by norm_num) (by norm_num) (by simp [orth11618Deriv]; norm_num)
  · exact hasDerivAt_neg_sqrt_eval (f := fun C => 1 * 18 * (C + 16) / (C * ((16 + 1) * (18 + 16))))
      (((hasDerivAt_const (2 : ℝ) (1 * 18 : ℝ)).mul (hid.add_const 16)).div
        (hid.mul_const ((16 + 1) * (18 + 16))) (by norm_num)) (r := 9 / 17) (by norm_num) (by norm_num) (by simp [orth11618Deriv]; norm_num)
  · exact hasDerivAt_sqrt_eval (f := fun C => 1 * 16 * (18 - C) / (C * ((18 - 1) * (18 + 16))))
      (((hasDerivAt_const (2 : ℝ) (1 * 16 : ℝ)).mul ((hasDerivAt_const (2 : ℝ) 18).sub hid)).div
        (hid.mul_const ((18 - 1) * (18 + 16))) (by norm_num)) (r := 8 / 17) (by norm_num) (by norm_num) (by simp [orth11618Deriv]; norm_num)
  · exact hasDerivAt_sqrt_eval (f := fun C => 1 * (C - 1) / ((18 - 1) * (16 + 1)))
      (((hasDerivAt_const (2 : ℝ) 1).mul (hid.sub_const 1)).div_const ((18 - 1) * (16 + 1)))
      (r := 1 / 17) (by norm_num) (by norm_num) (by simp [orth11618Deriv]; norm_num)
  · exact hasDerivAt_sqrt_eval (f := fun C => 16 * (C + 16) / ((16 + 1) * (18 + 16)))
      (((hasDerivAt_const (2 : ℝ) 16).mul (hid.add_const 16)).div_const ((16 + 1) * (18 + 16)))
      (r := 12 / 17) (by norm_num) (by norm_num) (by simp [orth11618Deriv]; norm_num)
  · exact hasDerivAt_sqrt_eval (f := fun C => 18 * (18 - C) / ((18 - 1) * (18 + 16)))
      (((hasDerivAt_const (2 : ℝ) 18).mul ((hasDerivAt_const (2 : ℝ) 18).sub hid)).div_const
        ((18 - 1) * (18 + 16))) (r := 12 / 17) (by norm_num) (by norm_num) (by simp [orth11618Deriv]; norm_num)
  · exact hasDerivAt_neg_sqrt_eval (f := fun C => 1 * (18 - C) * (C + 16) / (C * ((18 - 1) * (16 + 1))))
      ((((hasDerivAt_const (2 : ℝ) 1).mul ((hasDerivAt_const (2 : ℝ) 18).sub hid)).mul
        (hid.add_const 16)).div (hid.mul_const ((18 - 1) * (16 + 1))) (by norm_num))
      (r := 12 / 17) (by norm_num) (by norm_num) (by simp [orth11618Deriv]; norm_num)
  · exact hasDerivAt_neg_sqrt_eval (f := fun C => 16 * (18 - C) * (C - 1) / (C * ((16 + 1) * (18 + 16))))
      ((((hasDerivAt_const (2 : ℝ) 16).mul ((hasDerivAt_const (2 : ℝ) 18).sub hid)).mul
        (hid.sub_const 1)).div (hid.mul_const ((16 + 1) * (18 + 16))) (by norm_num))
      (r := 8 / 17) (by norm_num) (by norm_num) (by simp [orth11618Deriv]; norm_num)
  · exact hasDerivAt_sqrt_eval (f := fun C => 18 * (C + 16) * (C - 1) / (C * ((18 - 1) * (18 + 16))))
      ((((hasDerivAt_const (2 : ℝ) 18).mul (hid.add_const 16)).mul (hid.sub_const 1)).div
        (hid.mul_const ((18 - 1) * (18 + 16))) (by norm_num)) (r := 9 / 17) (by norm_num) (by norm_num) (by simp [orth11618Deriv]; norm_num)

/-- Exact values of `herm2ZeroOrth 1 3 5 3` in terms of `√2` and `√5`. -/
def orth135Val : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sqrt 2 * Real.sqrt 5 / 4, -Real.sqrt 5 / 4, 1 / 4;
     Real.sqrt 2 / 4, 3 / 4, Real.sqrt 5 / 4;
     -(1 / 2), -Real.sqrt 2 / 4, Real.sqrt 2 * Real.sqrt 5 / 4]

private lemma orth135_eval (i j : Fin 3) : herm2ZeroOrth 1 3 5 3 i j = orth135Val i j := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  fin_cases i <;> fin_cases j
  · change Real.sqrt (3 * 5 * (3 - 1) / (3 * ((5 - 1) * (3 + 1)))) = Real.sqrt 2 * Real.sqrt 5 / 4
    rw [show (3 * 5 * (3 - 1) / (3 * ((5 - 1) * (3 + 1))) : ℝ) = (Real.sqrt 2 * Real.sqrt 5 / 4) ^ 2 by
      nlinarith [h2, h5], Real.sqrt_sq (by positivity)]
  · change -Real.sqrt (1 * 5 * (3 + 3) / (3 * ((3 + 1) * (5 + 3)))) = -Real.sqrt 5 / 4
    rw [show (1 * 5 * (3 + 3) / (3 * ((3 + 1) * (5 + 3))) : ℝ) = (Real.sqrt 5 / 4) ^ 2 by
      nlinarith [h5], Real.sqrt_sq (by positivity)]; ring
  · change Real.sqrt (1 * 3 * (5 - 3) / (3 * ((5 - 1) * (5 + 3)))) = 1 / 4
    rw [show (1 * 3 * (5 - 3) / (3 * ((5 - 1) * (5 + 3))) : ℝ) = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · change Real.sqrt (1 * (3 - 1) / ((5 - 1) * (3 + 1))) = Real.sqrt 2 / 4
    rw [show (1 * (3 - 1) / ((5 - 1) * (3 + 1)) : ℝ) = (Real.sqrt 2 / 4) ^ 2 by
      nlinarith [h2], Real.sqrt_sq (by positivity)]
  · change Real.sqrt (3 * (3 + 3) / ((3 + 1) * (5 + 3))) = 3 / 4
    rw [show (3 * (3 + 3) / ((3 + 1) * (5 + 3)) : ℝ) = (3 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · change Real.sqrt (5 * (5 - 3) / ((5 - 1) * (5 + 3))) = Real.sqrt 5 / 4
    rw [show (5 * (5 - 3) / ((5 - 1) * (5 + 3)) : ℝ) = (Real.sqrt 5 / 4) ^ 2 by
      nlinarith [h5], Real.sqrt_sq (by positivity)]
  · change -Real.sqrt (1 * (5 - 3) * (3 + 3) / (3 * ((5 - 1) * (3 + 1)))) = -(1 / 2)
    rw [show (1 * (5 - 3) * (3 + 3) / (3 * ((5 - 1) * (3 + 1))) : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · change -Real.sqrt (3 * (5 - 3) * (3 - 1) / (3 * ((3 + 1) * (5 + 3)))) = -Real.sqrt 2 / 4
    rw [show (3 * (5 - 3) * (3 - 1) / (3 * ((3 + 1) * (5 + 3))) : ℝ) = (Real.sqrt 2 / 4) ^ 2 by
      nlinarith [h2], Real.sqrt_sq (by positivity)]; ring
  · change Real.sqrt (5 * (3 + 3) * (3 - 1) / (3 * ((5 - 1) * (5 + 3)))) = Real.sqrt 2 * Real.sqrt 5 / 4
    rw [show (5 * (3 + 3) * (3 - 1) / (3 * ((5 - 1) * (5 + 3))) : ℝ) = (Real.sqrt 2 * Real.sqrt 5 / 4) ^ 2 by
      nlinarith [h2, h5], Real.sqrt_sq (by positivity)]

/-! ### 2. Shared Smoothness Helpers -/

lemma isOpen_validSpec {n : ℕ} (a b c d : Fin n) :
    IsOpen {p : Fin n → ℝ | IsValidHerm2ZeroSpec (p a) (p b) (p c) (p d)} := by
  unfold IsValidHerm2ZeroSpec
  exact (isOpen_lt continuous_const (continuous_apply a)).inter <|
    (isOpen_lt (continuous_apply a) (continuous_apply b)).inter <|
    (isOpen_lt (continuous_apply b) (continuous_apply c)).inter <|
    (isOpen_lt (continuous_apply a) (continuous_apply d)).inter
      (isOpen_lt (continuous_apply d) (continuous_apply c))

lemma isOpen_validFritzschSpec {n : ℕ} (a b c : Fin n) :
    IsOpen {p : Fin n → ℝ | IsValidHerm2ZeroSpec (p a) (p b) (p c) (p c - p b + p a)} := by
  unfold IsValidHerm2ZeroSpec
  have cC : Continuous (fun p : Fin n → ℝ => p c - p b + p a) :=
    ((continuous_apply c).sub (continuous_apply b)).add (continuous_apply a)
  exact (isOpen_lt continuous_const (continuous_apply a)).inter <|
    (isOpen_lt (continuous_apply a) (continuous_apply b)).inter <|
    (isOpen_lt (continuous_apply b) (continuous_apply c)).inter <|
    (isOpen_lt (continuous_apply a) cC).inter (isOpen_lt cC (continuous_apply c))

lemma contDiffAt_proj {n : ℕ} (k : Fin n) (p : Fin n → ℝ) :
    ContDiffAt ℝ 1 (fun q : Fin n → ℝ => q k) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).contDiff.contDiffAt

lemma contDiffAt_herm2ZeroOrth_comp {n : ℕ} {f0 f1 f2 f3 : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ}
    (h : IsValidHerm2ZeroSpec (f0 p) (f1 p) (f2 p) (f3 p))
    (h0 : ContDiffAt ℝ 1 f0 p) (h1 : ContDiffAt ℝ 1 f1 p)
    (h2 : ContDiffAt ℝ 1 f2 p) (h3 : ContDiffAt ℝ 1 f3 p) (i j : Fin 3) :
    ContDiffAt ℝ 1 (fun q => herm2ZeroOrth (f0 q) (f1 q) (f2 q) (f3 q) i j) p := by
  have hg : ContDiffAt ℝ 1 (fun q => (![f0 q, f1 q, f2 q, f3 q] : Fin 4 → ℝ)) p :=
    contDiffAt_pi.mpr fun k : Fin 4 => by fin_cases k <;> assumption
  have hq : IsValidHerm2ZeroSpec ((![f0 p, f1 p, f2 p, f3 p] : Fin 4 → ℝ) 0)
      ((![f0 p, f1 p, f2 p, f3 p] : Fin 4 → ℝ) 1)
      ((![f0 p, f1 p, f2 p, f3 p] : Fin 4 → ℝ) 2)
      ((![f0 p, f1 p, f2 p, f3 p] : Fin 4 → ℝ) 3) := h
  simpa [Function.comp_def] using (herm2ZeroOrth_contDiffAt hq i j).comp p hg

lemma contDiffAt_ckmModSq_and_J {n : ℕ} {Ou Od : (Fin n → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {s1 s2 : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ}
    (hOu : ∀ i j, ContDiffAt ℝ 1 (fun q => Ou q i j) p)
    (hOd : ∀ i j, ContDiffAt ℝ 1 (fun q => Od q i j) p)
    (hs1 : ContDiffAt ℝ 1 s1 p) (hs2 : ContDiffAt ℝ 1 s2 p) :
    (∀ i j, ContDiffAt ℝ 1 (fun q => ckmModSq (Ou q) (Od q) (s1 q) (s2 q) i j) p) ∧
    ContDiffAt ℝ 1 (fun q => ckmJCP (Ou q) (Od q) (s1 q) (s2 q)) p := by
  have hRe : ∀ i j, ContDiffAt ℝ 1 (fun q => ckmRe (Ou q) (Od q) (s1 q) (s2 q) i j) p := fun i j =>
    (((hOu 0 i).mul (hOd 0 j)).mul hs1.cos).add (((hOu 1 i).mul (hOd 1 j)).mul hs2.cos)
      |>.add ((hOu 2 i).mul (hOd 2 j))
  have hIm : ∀ i j, ContDiffAt ℝ 1 (fun q => ckmIm (Ou q) (Od q) (s1 q) (s2 q) i j) p := fun i j =>
    (((hOu 0 i).mul (hOd 0 j)).mul hs1.sin).add (((hOu 1 i).mul (hOd 1 j)).mul hs2.sin)
  refine ⟨fun i j => ((hRe i j).pow 2).add ((hIm i j).pow 2), ?_⟩
  exact ((((hRe 0 1).mul (hRe 1 2)).sub ((hIm 0 1).mul (hIm 1 2))).mul
      (((hRe 0 2).neg.mul (hIm 1 1)).sub ((hIm 0 2).mul (hRe 1 1)))).add
    ((((hRe 0 1).mul (hIm 1 2)).add ((hIm 0 1).mul (hRe 1 2))).mul
      (((hRe 0 2).mul (hRe 1 1)).sub ((hIm 0 2).mul (hIm 1 1))))

lemma hasFDerivAt_matrix {r : ℕ} {f : (Fin r → ℝ) → (Fin r → ℝ)}
    {M : Matrix (Fin r) (Fin r) ℝ} {x₀ : Fin r → ℝ}
    (h : ∀ j : Fin r, HasFDerivAt (fun x => f x j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j).comp
        (Matrix.mulVecLin M).toContinuousLinearMap) x₀) :
    HasFDerivAt f (Matrix.mulVecLin M).toContinuousLinearMap x₀ := by
  refine (hasFDerivAt_pi.mpr h).congr_fderiv ?_
  ext v j; rfl

private lemma hasFDerivAt_comp_proj {n : ℕ} {f : ℝ → ℝ} {d : ℝ} {x₀ : Fin n → ℝ} (k : Fin n)
    (hf : HasDerivAt f d (x₀ k)) :
    HasFDerivAt (fun x : Fin n → ℝ => f (x k))
      (d • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) x₀ := by
  refine (hf.hasFDerivAt.comp x₀ (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin n => ℝ) k).hasFDerivAt).congr_fderiv ?_
  ext v; simp [mul_comm]

/-! ### 3. 4-Zero Hermitian Quark Texture (`paramsOn = 10`, `predictionsOn = 0`) -/

/-- Valid open parameter domain for the 4-zero Hermitian quark texture:
`p = (m_u, m_c, m_t, m_d, m_s, m_b, C_u, C_d, σ₁, σ₂)`. -/
def D_Herm4Zero : Set (Fin 10 → ℝ) :=
  {p | IsValidHerm2ZeroSpec (p 0) (p 1) (p 2) (p 6) ∧
       IsValidHerm2ZeroSpec (p 3) (p 4) (p 5) (p 7)}

/-- Observable map `herm4ZeroObs10Map : (Fin 10 → ℝ) → Obs 10` for the 4-zero Hermitian texture. -/
def herm4ZeroObs10Map (p : Fin 10 → ℝ) : Obs 10 :=
  let Ou := herm2ZeroOrth (p 0) (p 1) (p 2) (p 6)
  let Od := herm2ZeroOrth (p 3) (p 4) (p 5) (p 7)
  ![p 0, p 1, p 2, p 3, p 4, p 5,
    ckmModSq Ou Od (p 8) (p 9) 0 1, ckmModSq Ou Od (p 8) (p 9) 1 2,
    ckmModSq Ou Od (p 8) (p 9) 0 2, ckmJCP Ou Od (p 8) (p 9)]

/-- Exact rational `4 × 4` slice Jacobian for `herm4ZeroObs10Map` at `(1,2,4, 1,16,18, 2, 2, π/2, 0)`. -/
private def herm4ZeroSliceJac : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 18 / 289,       212 / 7803,     112 / 289,    -(48 / 289);
      26 / 2601,     -(161 / 1734),   160 / 867,    -(256 / 867);
     -(25 / 2601),   -(53 / 1734),     64 / 867,      128 / 867;
     -(216 / 4913), -(1562 / 132651), 256 / 4913,   -(1712 / 44217)]

private lemma herm4ZeroSliceJac_det : herm4ZeroSliceJac.det = 7666442624 / 15255981523467 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, herm4ZeroSliceJac, Matrix.submatrix_apply,
    Fin.succAbove]
  norm_num

private lemma hasFDerivAt_ckmReIm_4 {i j : Fin 3} :
    let x₀ : Fin 4 → ℝ := ![2, 2, Real.pi / 2, 0]
    let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
    let a0 := orth124Val 0 i * orth11618Val 0 j
    let a1 := orth124Val 1 i * orth11618Val 1 j
    let du0 := orth124Deriv 0 i * orth11618Val 0 j
    let du1 := orth124Deriv 1 i * orth11618Val 1 j
    let du2 := orth124Deriv 2 i * orth11618Val 2 j
    let dd0 := orth124Val 0 i * orth11618Deriv 0 j
    let dd1 := orth124Val 1 i * orth11618Deriv 1 j
    let dd2 := orth124Val 2 i * orth11618Deriv 2 j
    HasFDerivAt
      (fun x : Fin 4 → ℝ => ckmRe (herm2ZeroOrth 1 2 4 (x 0)) (herm2ZeroOrth 1 16 18 (x 1)) (x 2) (x 3) i j)
      ((du1 + du2) • pr 0 + (dd1 + dd2) • pr 1 + (-a0) • pr 2) x₀ ∧
    HasFDerivAt
      (fun x : Fin 4 → ℝ => ckmIm (herm2ZeroOrth 1 2 4 (x 0)) (herm2ZeroOrth 1 16 18 (x 1)) (x 2) (x 3) i j)
      (du0 • pr 0 + dd0 • pr 1 + a1 • pr 3) x₀ := by
  intro x₀ pr a0 a1 du0 du1 du2 dd0 dd1 dd2
  have hOu : ∀ k : Fin 3, HasFDerivAt (fun x : Fin 4 → ℝ => herm2ZeroOrth 1 2 4 (x 0) k i)
      (orth124Deriv k i • pr 0) x₀ := fun k => hasFDerivAt_comp_proj (x₀ := x₀) 0 (orth124_eval_deriv k i).2
  have hOd : ∀ k : Fin 3, HasFDerivAt (fun x : Fin 4 → ℝ => herm2ZeroOrth 1 16 18 (x 1) k j)
      (orth11618Deriv k j • pr 1) x₀ := fun k => hasFDerivAt_comp_proj (x₀ := x₀) 1 (orth11618_eval_deriv k j).2
  have hcos1 : HasFDerivAt (fun x : Fin 4 → ℝ => Real.cos (x 2)) ((-1 : ℝ) • pr 2) x₀ := by
    simpa [Real.sin_pi_div_two] using hasFDerivAt_comp_proj (x₀ := x₀) 2 (Real.hasDerivAt_cos (Real.pi / 2))
  have hsin1 : HasFDerivAt (fun x : Fin 4 → ℝ => Real.sin (x 2)) ((0 : ℝ) • pr 2) x₀ := by
    simpa [Real.cos_pi_div_two] using hasFDerivAt_comp_proj (x₀ := x₀) 2 (Real.hasDerivAt_sin (Real.pi / 2))
  have hcos2 : HasFDerivAt (fun x : Fin 4 → ℝ => Real.cos (x 3)) ((0 : ℝ) • pr 3) x₀ := by
    simpa [Real.sin_zero] using hasFDerivAt_comp_proj (x₀ := x₀) 3 (Real.hasDerivAt_cos (0 : ℝ))
  have hsin2 : HasFDerivAt (fun x : Fin 4 → ℝ => Real.sin (x 3)) ((1 : ℝ) • pr 3) x₀ := by
    simpa [Real.cos_zero] using hasFDerivAt_comp_proj (x₀ := x₀) 3 (Real.hasDerivAt_sin (0 : ℝ))
  have hRe := ((((hOu 0).mul (hOd 0)).mul hcos1).add (((hOu 1).mul (hOd 1)).mul hcos2)).add
    ((hOu 2).mul (hOd 2))
  have hIm := (((hOu 0).mul (hOd 0)).mul hsin1).add (((hOu 1).mul (hOd 1)).mul hsin2)
  have eOu : ∀ k, herm2ZeroOrth 1 2 4 (x₀ 0) k i = orth124Val k i := fun k => (orth124_eval_deriv k i).1
  have eOd : ∀ k, herm2ZeroOrth 1 16 18 (x₀ 1) k j = orth11618Val k j := fun k => (orth11618_eval_deriv k j).1
  have hx2 : x₀ 2 = Real.pi / 2 := rfl
  have hx3 : x₀ 3 = 0 := rfl
  constructor
  · refine hRe.congr_fderiv ?_
    ext v; simp [pr, hx2, hx3, eOu, eOd, Real.cos_pi_div_two, Real.cos_zero, a0, du1, du2, dd1, dd2]; ring
  · refine hIm.congr_fderiv ?_
    ext v; simp [pr, hx2, hx3, eOu, eOd, Real.sin_pi_div_two, Real.sin_zero, a1, du0, dd0]; ring

/-- **4-Zero Hermitian Quark Texture (`Obs 10`):**
Has `10` physical parameters, `0` predictions, and positive Lebesgue volume in `Obs 10`
(the 4 texture zeros plus Hermiticity alone do NOT yield any mass-mixing prediction). -/
theorem herm4Zero_quark_obs10_params_and_zero_predictions :
    paramsOn herm4ZeroObs10Map D_Herm4Zero = 10 ∧
    predictionsOn herm4ZeroObs10Map D_Herm4Zero = 0 ∧
    volume (herm4ZeroObs10Map '' D_Herm4Zero) ≠ 0 := by
  have hOpen : IsOpen D_Herm4Zero := (isOpen_validSpec 0 1 2 6).inter (isOpen_validSpec 3 4 5 7)
  let p₀ : Fin 10 → ℝ := ![1, 2, 4, 1, 16, 18, 2, 2, Real.pi / 2, 0]
  have hp₀ : p₀ ∈ D_Herm4Zero := by simp [D_Herm4Zero, IsValidHerm2ZeroSpec, p₀]; norm_num
  have hSmooth : ContDiffOn ℝ 1 herm4ZeroObs10Map D_Herm4Zero := by
    intro p hp; apply ContDiffAt.contDiffWithinAt
    rw [contDiffAt_pi]; intro idx
    have hOu : ∀ i j, ContDiffAt ℝ 1 (fun q : Fin 10 → ℝ => herm2ZeroOrth (q 0) (q 1) (q 2) (q 6) i j) p :=
      fun i j => contDiffAt_herm2ZeroOrth_comp hp.1 (contDiffAt_proj 0 p) (contDiffAt_proj 1 p)
        (contDiffAt_proj 2 p) (contDiffAt_proj 6 p) i j
    have hOd : ∀ i j, ContDiffAt ℝ 1 (fun q : Fin 10 → ℝ => herm2ZeroOrth (q 3) (q 4) (q 5) (q 7) i j) p :=
      fun i j => contDiffAt_herm2ZeroOrth_comp hp.2 (contDiffAt_proj 3 p) (contDiffAt_proj 4 p)
        (contDiffAt_proj 5 p) (contDiffAt_proj 7 p) i j
    have hCKM := contDiffAt_ckmModSq_and_J hOu hOd (contDiffAt_proj 8 p) (contDiffAt_proj 9 p)
    fin_cases idx <;> first | exact contDiffAt_proj _ p | exact hCKM.1 _ _ | exact hCKM.2
  have hMass : ∀ p ∈ D_Herm4Zero, ∀ i : Fin 6, herm4ZeroObs10Map p ⟨i.1, by omega⟩ = p ⟨i.1, by omega⟩ := by
    intro p _ i; fin_cases i <;> rfl
  have hSlice : HasFDerivAt
      (fun x : Fin 4 → ℝ => fun j : Fin 4 => herm4ZeroObs10Map (updateTail p₀ x) ⟨6 + j.1, by omega⟩)
      (Matrix.mulVecLin herm4ZeroSliceJac).toContinuousLinearMap
      (fun j : Fin 4 => p₀ ⟨6 + j.1, by omega⟩) := by
    have hx0 : (fun j : Fin 4 => p₀ ⟨6 + j.1, by omega⟩) = ![2, 2, Real.pi / 2, 0] := by
      ext j; fin_cases j <;> rfl
    rw [hx0]; refine hasFDerivAt_matrix fun j => ?_
    have hReIm := fun a b => hasFDerivAt_ckmReIm_4 (i := a) (j := b)
    have eRe : ∀ a b, ckmRe (herm2ZeroOrth 1 2 4 2) (herm2ZeroOrth 1 16 18 2) (Real.pi / 2) 0 a b =
        orth124Val 1 a * orth11618Val 1 b + orth124Val 2 a * orth11618Val 2 b := fun a b => by
      simp [ckmRe, (orth124_eval_deriv _ _).1, (orth11618_eval_deriv _ _).1,
        Real.cos_pi_div_two, Real.cos_zero]
    have eIm : ∀ a b, ckmIm (herm2ZeroOrth 1 2 4 2) (herm2ZeroOrth 1 16 18 2) (Real.pi / 2) 0 a b =
        orth124Val 0 a * orth11618Val 0 b := fun a b => by
      simp [ckmIm, (orth124_eval_deriv _ _).1, (orth11618_eval_deriv _ _).1,
        Real.sin_pi_div_two, Real.sin_zero]
    fin_cases j
    · refine (((hReIm 0 1).1.pow 2).add ((hReIm 0 1).2.pow 2)).congr_fderiv ?_
      ext v; simp [eRe, eIm, orth124Val, orth124Deriv, orth11618Val, orth11618Deriv,
        herm4ZeroSliceJac, dotProduct, Fin.sum_univ_four]; ring
    · refine (((hReIm 1 2).1.pow 2).add ((hReIm 1 2).2.pow 2)).congr_fderiv ?_
      ext v; simp [eRe, eIm, orth124Val, orth124Deriv, orth11618Val, orth11618Deriv,
        herm4ZeroSliceJac, dotProduct, Fin.sum_univ_four]; ring
    · refine (((hReIm 0 2).1.pow 2).add ((hReIm 0 2).2.pow 2)).congr_fderiv ?_
      ext v; simp [eRe, eIm, orth124Val, orth124Deriv, orth11618Val, orth11618Deriv,
        herm4ZeroSliceJac, dotProduct, Fin.sum_univ_four]; ring
    · have r01 := (hReIm 0 1).1; have i01 := (hReIm 0 1).2
      have r12 := (hReIm 1 2).1; have i12 := (hReIm 1 2).2
      have r02 := (hReIm 0 2).1; have i02 := (hReIm 0 2).2
      have r11 := (hReIm 1 1).1; have i11 := (hReIm 1 1).2
      refine ((((r01.mul r12).sub (i01.mul i12)).mul ((r02.neg.mul i11).sub (i02.mul r11))).add
        (((r01.mul i12).add (i01.mul r12)).mul ((r02.mul r11).sub (i02.mul i11)))).congr_fderiv ?_
      ext v; simp [eRe, eIm, orth124Val, orth124Deriv, orth11618Val, orth11618Deriv,
        herm4ZeroSliceJac, dotProduct, Fin.sum_univ_four]; ring
  have hDet : herm4ZeroSliceJac.det ≠ 0 := by rw [herm4ZeroSliceJac_det]; norm_num
  have hRes := obs10_params_of_triangular_slice (r := 4) le_rfl herm4ZeroObs10Map D_Herm4Zero
    hOpen p₀ hp₀ hSmooth hMass herm4ZeroSliceJac hDet hSlice
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.2 rfl⟩

/-! ### 4. 5-Zero Hermitian Texture (Ramond–Roberts–Ross, `D_u = 0`) (`paramsOn = 9`, `predictionsOn = 1`) -/

/-- Valid open domain for the 5-zero Hermitian texture (`D_u = 0`, `C_u = m_t - m_c + m_u`):
`p = (m_u, m_c, m_t, m_d, m_s, m_b, C_d, σ₁, σ₂)`. -/
def D_Herm5Zero : Set (Fin 9 → ℝ) :=
  {p | IsValidHerm2ZeroSpec (p 0) (p 1) (p 2) (p 2 - p 1 + p 0) ∧
       IsValidHerm2ZeroSpec (p 3) (p 4) (p 5) (p 6)}

/-- Observable map `herm5ZeroObs10Map : (Fin 9 → ℝ) → Obs 10` for the 5-zero Hermitian texture. -/
def herm5ZeroObs10Map (p : Fin 9 → ℝ) : Obs 10 :=
  let Ou := herm2ZeroOrth (p 0) (p 1) (p 2) (p 2 - p 1 + p 0)
  let Od := herm2ZeroOrth (p 3) (p 4) (p 5) (p 6)
  ![p 0, p 1, p 2, p 3, p 4, p 5,
    ckmModSq Ou Od (p 7) (p 8) 0 1, ckmModSq Ou Od (p 7) (p 8) 1 2,
    ckmModSq Ou Od (p 7) (p 8) 0 2, ckmJCP Ou Od (p 7) (p 8)]

private def herm5ZeroSliceJac : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(1 / 18) + Real.sqrt 2 / 144, Real.sqrt 2 * Real.sqrt 5 * (1 + Real.sqrt 2) / 18, -Real.sqrt 5 / 9;
     -(17 / 144) - Real.sqrt 2 / 48, Real.sqrt 5 * (3 - Real.sqrt 2) / 36, -Real.sqrt 5 / 12;
     -(Real.sqrt 2 / 72) - 1 / 72, -Real.sqrt 5 / 18 + Real.sqrt 2 * Real.sqrt 5 / 18, Real.sqrt 5 / 18]

private lemma herm5ZeroSliceJac_det_pos : 0 < herm5ZeroSliceJac.det := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h23 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hEq : herm5ZeroSliceJac.det = 25 / 7776 + 5 * Real.sqrt 2 / 972 := by
    rw [Matrix.det_fin_three]; simp [herm5ZeroSliceJac]
    ring_nf; rw [h23, h2, h5]; ring
  rw [hEq]; positivity

/-- **5-Zero Hermitian Quark Texture (`Obs 10`):**
Has `9` physical parameters, `1` genuine prediction, and Lebesgue-null outcome set (`volume = 0`). -/
theorem herm5Zero_quark_obs10_params_and_one_prediction :
    paramsOn herm5ZeroObs10Map D_Herm5Zero = 9 ∧
    predictionsOn herm5ZeroObs10Map D_Herm5Zero = 1 ∧
    volume (herm5ZeroObs10Map '' D_Herm5Zero) = 0 := by
  have hOpen : IsOpen D_Herm5Zero := (isOpen_validFritzschSpec 0 1 2).inter (isOpen_validSpec 3 4 5 6)
  let p₀ : Fin 9 → ℝ := ![1, 3, 5, 1, 2, 4, 2, Real.pi / 2, 0]
  have hp₀ : p₀ ∈ D_Herm5Zero := by simp [D_Herm5Zero, IsValidHerm2ZeroSpec, p₀]; norm_num
  have hSmooth : ContDiffOn ℝ 1 herm5ZeroObs10Map D_Herm5Zero := by
    intro p hp; apply ContDiffAt.contDiffWithinAt
    rw [contDiffAt_pi]; intro idx
    have hOu : ∀ i j, ContDiffAt ℝ 1
        (fun q : Fin 9 → ℝ => herm2ZeroOrth (q 0) (q 1) (q 2) (q 2 - q 1 + q 0) i j) p := fun i j =>
      contDiffAt_herm2ZeroOrth_comp hp.1 (contDiffAt_proj 0 p) (contDiffAt_proj 1 p)
        (contDiffAt_proj 2 p) (((contDiffAt_proj 2 p).sub (contDiffAt_proj 1 p)).add (contDiffAt_proj 0 p)) i j
    have hOd : ∀ i j, ContDiffAt ℝ 1 (fun q : Fin 9 → ℝ => herm2ZeroOrth (q 3) (q 4) (q 5) (q 6) i j) p :=
      fun i j => contDiffAt_herm2ZeroOrth_comp hp.2 (contDiffAt_proj 3 p) (contDiffAt_proj 4 p)
        (contDiffAt_proj 5 p) (contDiffAt_proj 6 p) i j
    have hCKM := contDiffAt_ckmModSq_and_J hOu hOd (contDiffAt_proj 7 p) (contDiffAt_proj 8 p)
    fin_cases idx <;> first | exact contDiffAt_proj _ p | exact hCKM.1 _ _ | exact hCKM.2
  have hMass : ∀ p ∈ D_Herm5Zero, ∀ i : Fin 6, herm5ZeroObs10Map p ⟨i.1, by omega⟩ = p ⟨i.1, by omega⟩ := by
    intro p _ i; fin_cases i <;> rfl
  have hSlice : HasFDerivAt
      (fun x : Fin 3 → ℝ => fun j : Fin 3 => herm5ZeroObs10Map (updateTail p₀ x) ⟨6 + j.1, by omega⟩)
      (Matrix.mulVecLin herm5ZeroSliceJac).toContinuousLinearMap
      (fun j : Fin 3 => p₀ ⟨6 + j.1, by omega⟩) := by
    have hx0 : (fun j : Fin 3 => p₀ ⟨6 + j.1, by omega⟩) = ![2, Real.pi / 2, 0] := by
      ext j; fin_cases j <;> rfl
    rw [hx0]; refine hasFDerivAt_matrix fun j => ?_
    let x₀ : Fin 3 → ℝ := ![2, Real.pi / 2, 0]
    let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
    have hMod : ∀ a b : Fin 3,
        HasFDerivAt (fun x : Fin 3 → ℝ =>
          ckmModSq (herm2ZeroOrth 1 3 5 3) (herm2ZeroOrth 1 2 4 (x 0)) (x 1) (x 2) a b)
          ((2 * ((orth135Val 1 a * orth124Val 1 b + orth135Val 2 a * orth124Val 2 b) *
                (orth135Val 1 a * orth124Deriv 1 b + orth135Val 2 a * orth124Deriv 2 b) +
              (orth135Val 0 a * orth124Val 0 b) * (orth135Val 0 a * orth124Deriv 0 b))) • pr 0 +
           (-2 * (orth135Val 1 a * orth124Val 1 b + orth135Val 2 a * orth124Val 2 b) *
              (orth135Val 0 a * orth124Val 0 b)) • pr 1 +
           (2 * (orth135Val 0 a * orth124Val 0 b) * (orth135Val 1 a * orth124Val 1 b)) • pr 2) x₀ := by
      intro a b
      have hOd : ∀ k : Fin 3, HasFDerivAt (fun x : Fin 3 → ℝ => herm2ZeroOrth 1 2 4 (x 0) k b)
          (orth124Deriv k b • pr 0) x₀ := fun k => hasFDerivAt_comp_proj (x₀ := x₀) 0 (orth124_eval_deriv k b).2
      have hcos1 : HasFDerivAt (fun x : Fin 3 → ℝ => Real.cos (x 1)) ((-1 : ℝ) • pr 1) x₀ := by
        simpa [Real.sin_pi_div_two] using hasFDerivAt_comp_proj (x₀ := x₀) 1 (Real.hasDerivAt_cos (Real.pi / 2))
      have hsin1 : HasFDerivAt (fun x : Fin 3 → ℝ => Real.sin (x 1)) ((0 : ℝ) • pr 1) x₀ := by
        simpa [Real.cos_pi_div_two] using hasFDerivAt_comp_proj (x₀ := x₀) 1 (Real.hasDerivAt_sin (Real.pi / 2))
      have hcos2 : HasFDerivAt (fun x : Fin 3 → ℝ => Real.cos (x 2)) ((0 : ℝ) • pr 2) x₀ := by
        simpa [Real.sin_zero] using hasFDerivAt_comp_proj (x₀ := x₀) 2 (Real.hasDerivAt_cos (0 : ℝ))
      have hsin2 : HasFDerivAt (fun x : Fin 3 → ℝ => Real.sin (x 2)) ((1 : ℝ) • pr 2) x₀ := by
        simpa [Real.cos_zero] using hasFDerivAt_comp_proj (x₀ := x₀) 2 (Real.hasDerivAt_sin (0 : ℝ))
      have hRe := ((((hOd 0).const_mul (herm2ZeroOrth 1 3 5 3 0 a)).mul hcos1).add
        (((hOd 1).const_mul (herm2ZeroOrth 1 3 5 3 1 a)).mul hcos2)).add
        ((hOd 2).const_mul (herm2ZeroOrth 1 3 5 3 2 a))
      have hIm := (((hOd 0).const_mul (herm2ZeroOrth 1 3 5 3 0 a)).mul hsin1).add
        (((hOd 1).const_mul (herm2ZeroOrth 1 3 5 3 1 a)).mul hsin2)
      have hx00 : x₀ 0 = 2 := rfl; have hx01 : x₀ 1 = Real.pi / 2 := rfl; have hx02 : x₀ 2 = 0 := rfl
      refine ((hRe.pow 2).add (hIm.pow 2)).congr_fderiv ?_
      ext v
      simp [pr, hx00, hx01, hx02, orth135_eval, (orth124_eval_deriv _ _).1,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
      ring
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h531 : (5 : ℝ) - 3 + 1 = 3 := by norm_num
    fin_cases j
    · have hEqF : (fun x : Fin 3 → ℝ => herm5ZeroObs10Map (updateTail p₀ x) ⟨6 + 0, by omega⟩) =
          (fun x => ckmModSq (herm2ZeroOrth 1 3 5 3) (herm2ZeroOrth 1 2 4 (x 0)) (x 1) (x 2) 0 1) := by
        funext x; simp [herm5ZeroObs10Map, updateTail, p₀, h531]
      rw [hEqF]; refine (hMod 0 1).congr_fderiv ?_; ext v
      simp [pr, dotProduct, Fin.sum_univ_three, orth135Val, orth124Val,
        orth124Deriv, herm5ZeroSliceJac]
      ring_nf; simp only [h2, h5]; ring
    · have hEqF : (fun x : Fin 3 → ℝ => herm5ZeroObs10Map (updateTail p₀ x) ⟨6 + 1, by omega⟩) =
          (fun x => ckmModSq (herm2ZeroOrth 1 3 5 3) (herm2ZeroOrth 1 2 4 (x 0)) (x 1) (x 2) 1 2) := by
        funext x; simp [herm5ZeroObs10Map, updateTail, p₀, h531]
      rw [hEqF]; refine (hMod 1 2).congr_fderiv ?_; ext v
      simp [pr, dotProduct, Fin.sum_univ_three, orth135Val, orth124Val,
        orth124Deriv, herm5ZeroSliceJac]
      ring_nf; simp only [h2, h5]; ring
    · have hEqF : (fun x : Fin 3 → ℝ => herm5ZeroObs10Map (updateTail p₀ x) ⟨6 + 2, by omega⟩) =
          (fun x => ckmModSq (herm2ZeroOrth 1 3 5 3) (herm2ZeroOrth 1 2 4 (x 0)) (x 1) (x 2) 0 2) := by
        funext x; simp [herm5ZeroObs10Map, updateTail, p₀, h531]
      rw [hEqF]; refine (hMod 0 2).congr_fderiv ?_; ext v
      simp [pr, dotProduct, Fin.sum_univ_three, orth135Val, orth124Val,
        orth124Deriv, herm5ZeroSliceJac]
      ring_nf; simp only [h2, h5]; ring
  have hRes := obs10_params_of_triangular_slice (r := 3) (by omega) herm5ZeroObs10Map D_Herm5Zero
    hOpen p₀ hp₀ hSmooth hMass herm5ZeroSliceJac herm5ZeroSliceJac_det_pos.ne' hSlice
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.1 (by omega)⟩

end
end EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam
