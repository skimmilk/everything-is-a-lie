/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.SchwartzKernel.SchwartzFrechetComplete
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Multidimensional Periodic Fourier Coefficients and Iterated Partial Derivatives on `[-π, π]^D`

Defines recursive `D`-dimensional periodic Fourier coefficients on `[-π, π]^D` and iterated partial
derivatives `iterPartialDeriv`:

1. **Multidimensional Periodic Fourier Coefficients (`multiFourierCoeff`):**
   Linearity, continuity in parameters, block factorization (`multiFourierCoeff_add_block`,
   `multiFourierCoeff_block_prod`), and uniform sup-norm bounds (`norm_multiFourierCoeff_le`).
2. **Iterated Partial Derivatives (`iterPartialDeriv`, `partialBasisVecs`,
   `iterPartialDeriv_eq_iteratedFDeriv`, `norm_iterPartialDeriv_le`, `contDiff_iterPartialDeriv`):**
   Expresses `iterPartialDeriv r f` as `iteratedFDeriv ℝ (∑ i, r i) f` evaluated on explicit unit
   coordinate basis vectors, yielding smoothness and norm domination.
-/

namespace SymmetryPhysics.Spacetime.Wightman.SchwartzKernel

open SymmetryPhysics.Spacetime.Wightman
open Filter Topology Metric Complex MeasureTheory

noncomputable section

/-! ### Section 1: Recursive `D`-Dimensional Periodic Fourier Coefficients on `[-π, π]^D` -/

lemma neg_pi_lt_pi : (-Real.pi : ℝ) < Real.pi := by linarith [Real.pi_pos]

lemma fourier_two_pi_apply (m : ℤ) (t : ℝ) :
    @fourier (2 * Real.pi) m (t : AddCircle (2 * Real.pi)) =
      Complex.exp (I * (m : ℂ) * (t : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp [hpi]

lemma fourierCoeffOn_neg_pi_pi_eq (g : ℝ → ℂ) (m : ℤ) :
    fourierCoeffOn neg_pi_lt_pi g m =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ∫ t in (-Real.pi)..Real.pi, Complex.exp (-I * (m : ℂ) * (t : ℂ)) * g t := by
  rw [fourierCoeffOn_eq_integral]
  have hdiff : Real.pi - (-Real.pi) = 2 * Real.pi := by ring
  rw [hdiff, Complex.real_smul, one_div]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [smul_eq_mul, fourier_two_pi_apply (-m) t]
  congr 2; push_cast; ring

/-- Recursive `D`-dimensional periodic Fourier coefficient on `[-π, π]^D`. -/
def multiFourierCoeff : (D : ℕ) → ((Fin D → ℝ) → ℂ) → (Fin D → ℤ) → ℂ
  | 0, f, _ => f Fin.elim0
  | D + 1, f, M =>
    fourierCoeffOn neg_pi_lt_pi
      (fun t : ℝ => multiFourierCoeff D (fun y => f (Fin.cons t y)) (fun j => M j.succ)) (M 0)

lemma continuous_multiFourierCoeff :
    ∀ {D : ℕ} {X : Type*} [TopologicalSpace X] (f : X → (Fin D → ℝ) → ℂ),
      Continuous (Function.uncurry f) → ∀ M : Fin D → ℤ,
        Continuous (fun x : X => multiFourierCoeff D (f x) M)
  | 0, _, _, f, hf, _ => hf.comp (continuous_id.prodMk continuous_const)
  | D + 1, X, _, f, hf, M => by
    let g : X × ℝ → (Fin D → ℝ) → ℂ := fun p y => f p.1 (Fin.cons p.2 y)
    have hg_cont : Continuous (Function.uncurry g) := by
      have hcons : Continuous fun p : (X × ℝ) × (Fin D → ℝ) =>
          (p.1.1, Fin.cons (α := fun _ => ℝ) p.1.2 p.2) :=
        continuous_fst.fst.prodMk (continuous_pi fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · exact continuous_fst.snd
          · exact (continuous_apply j).comp continuous_snd)
      exact hf.comp hcons
    have hinner : Continuous fun p : X × ℝ => multiFourierCoeff D (g p) (fun j => M j.succ) :=
      continuous_multiFourierCoeff g hg_cont (fun j => M j.succ)
    have hrew : (fun x : X => multiFourierCoeff (D + 1) (f x) M) =
        fun x => (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          ∫ t in (-Real.pi)..Real.pi,
            Complex.exp (-I * (M 0 : ℂ) * (t : ℂ)) * multiFourierCoeff D (g (x, t)) (fun j => M j.succ) :=
      funext fun x => fourierCoeffOn_neg_pi_pi_eq _ (M 0)
    rw [hrew]
    refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
    have hexp : Continuous fun p : X × ℝ => Complex.exp (-I * (M 0 : ℂ) * (p.2 : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
    exact hexp.mul hinner

lemma multiFourierCoeff_congr :
    ∀ {D : ℕ} {f g : (Fin D → ℝ) → ℂ},
      (∀ x : Fin D → ℝ, (∀ i, |x i| ≤ Real.pi) → f x = g x) →
      ∀ M : Fin D → ℤ, multiFourierCoeff D f M = multiFourierCoeff D g M
  | 0, _, _, hfg, _ => hfg Fin.elim0 fun i => Fin.elim0 i
  | D + 1, f, g, hfg, M => by
    simp only [multiFourierCoeff, fourierCoeffOn_neg_pi_pi_eq]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le neg_pi_lt_pi.le] at ht
    have htabs : |t| ≤ Real.pi := abs_le.mpr ht
    congr 1
    exact multiFourierCoeff_congr (fun y hy => hfg (Fin.cons t y) fun i => Fin.cases htabs hy i) _

lemma multiFourierCoeff_zero :
    ∀ {D : ℕ} (M : Fin D → ℤ), multiFourierCoeff D (fun _ => (0 : ℂ)) M = 0
  | 0, _ => rfl
  | D + 1, M => by
    simp only [multiFourierCoeff, fourierCoeffOn_neg_pi_pi_eq, multiFourierCoeff_zero,
      mul_zero, intervalIntegral.integral_zero]

lemma multiFourierCoeff_add :
    ∀ {D : ℕ} {f g : (Fin D → ℝ) → ℂ}, Continuous f → Continuous g → ∀ M : Fin D → ℤ,
      multiFourierCoeff D (fun x => f x + g x) M =
        multiFourierCoeff D f M + multiFourierCoeff D g M
  | 0, _, _, _, _, _ => rfl
  | D + 1, f, g, hf, hg, M => by
    have hpt (t : ℝ) :
        multiFourierCoeff D (fun y => f (Fin.cons t y) + g (Fin.cons t y)) (fun j => M j.succ) =
          multiFourierCoeff D (fun y => f (Fin.cons t y)) (fun j => M j.succ) +
          multiFourierCoeff D (fun y => g (Fin.cons t y)) (fun j => M j.succ) :=
      multiFourierCoeff_add
        (hf.comp (continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i))
        (hg.comp (continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i)) _
    simp only [multiFourierCoeff, fourierCoeffOn_neg_pi_pi_eq, hpt, mul_add]
    have hc1 : Continuous fun t : ℝ =>
        Complex.exp (-I * (M 0 : ℂ) * (t : ℂ)) *
          multiFourierCoeff D (fun y => f (Fin.cons t y)) (fun j => M j.succ) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (continuous_multiFourierCoeff (fun t y => f (Fin.cons t y))
          (hf.comp (continuous_pi fun i => Fin.cases continuous_fst
            (fun j => (continuous_apply j).comp continuous_snd) i)) _)
    have hc2 : Continuous fun t : ℝ =>
        Complex.exp (-I * (M 0 : ℂ) * (t : ℂ)) *
          multiFourierCoeff D (fun y => g (Fin.cons t y)) (fun j => M j.succ) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (continuous_multiFourierCoeff (fun t y => g (Fin.cons t y))
          (hg.comp (continuous_pi fun i => Fin.cases continuous_fst
            (fun j => (continuous_apply j).comp continuous_snd) i)) _)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _), mul_add]

lemma multiFourierCoeff_smul :
    ∀ {D : ℕ} (c : ℂ) (f : (Fin D → ℝ) → ℂ) (M : Fin D → ℤ),
      multiFourierCoeff D (fun x => c * f x) M = c * multiFourierCoeff D f M
  | 0, _, _, _ => rfl
  | D + 1, c, f, M => by
    simp only [multiFourierCoeff, fourierCoeffOn_neg_pi_pi_eq]
    have hpt (t : ℝ) :
        Complex.exp (-I * (M 0 : ℂ) * (t : ℂ)) *
          multiFourierCoeff D (fun y => c * f (Fin.cons t y)) (fun j => M j.succ) =
        c * (Complex.exp (-I * (M 0 : ℂ) * (t : ℂ)) *
          multiFourierCoeff D (fun y => f (Fin.cons t y)) (fun j => M j.succ)) := by
      rw [multiFourierCoeff_smul c (fun y => f (Fin.cons t y))]; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]; ring

lemma multiFourierCoeff_cast {D₁ D₂ : ℕ} (h : D₁ = D₂) (f : (Fin D₁ → ℝ) → ℂ) (M : Fin D₁ → ℤ) :
    multiFourierCoeff D₁ f M =
      multiFourierCoeff D₂ (fun y => f (fun i => y (i.cast h))) (fun j => M (j.cast h.symm)) := by
  subst h; rfl

/-- Block factorization of `multiFourierCoeff (A + B)` on products `f(x_1, ..., x_A) * g(y_1, ..., y_B)`. -/
lemma multiFourierCoeff_add_block :
    ∀ {A B : ℕ} (f : (Fin A → ℝ) → ℂ) (g : (Fin B → ℝ) → ℂ) (M : Fin (A + B) → ℤ),
      multiFourierCoeff (A + B)
        (fun z => f (fun i => z (Fin.castAdd B i)) * g (fun j => z (Fin.natAdd A j))) M =
      multiFourierCoeff A f (fun i => M (Fin.castAdd B i)) *
        multiFourierCoeff B g (fun j => M (Fin.natAdd A j))
  | 0, B, f, g, M => by
    have h1 : (0 + B : ℕ) = B := Nat.zero_add B
    rw [multiFourierCoeff_cast h1]
    have hfn : (fun y : Fin B → ℝ =>
        f (fun i => y ((Fin.castAdd B i).cast h1)) * g (fun j => y ((Fin.natAdd 0 j).cast h1))) =
        fun y => f Fin.elim0 * g y := funext fun y => by
      congr 1
      · congr 1; exact Subsingleton.elim _ _
      · congr 1; funext j; congr 1; ext; simp
    rw [hfn, multiFourierCoeff_smul]
    congr 1
    congr 1; funext j; congr 1; ext; simp
  | A + 1, B, f, g, M => by
    have hsucc : A + 1 + B = (A + B) + 1 := by omega
    rw [multiFourierCoeff_cast hsucc]
    simp only [multiFourierCoeff]
    have hpt (t : ℝ) :
        multiFourierCoeff (A + B)
          (fun y =>
            f (fun i => Fin.cons (α := fun _ => ℝ) t y ((Fin.castAdd B i).cast hsucc)) *
            g (fun j => Fin.cons (α := fun _ => ℝ) t y ((Fin.natAdd (A + 1) j).cast hsucc)))
          (fun k => M (k.succ.cast hsucc.symm)) =
        multiFourierCoeff A (fun u => f (Fin.cons t u)) (fun i => M ((Fin.castAdd B i.succ))) *
          multiFourierCoeff B g (fun j => M (Fin.natAdd (A + 1) j)) := by
      have hf_eq (y : Fin (A + B) → ℝ) :
          (fun i : Fin (A + 1) => Fin.cons (α := fun _ => ℝ) t y ((Fin.castAdd B i).cast hsucc)) =
            Fin.cons t (fun i' : Fin A => y (Fin.castAdd B i')) := funext fun i => by
        refine Fin.cases ?_ (fun i' => ?_) i
        · have h0 : (Fin.castAdd B (0 : Fin (A + 1))).cast hsucc = 0 := Fin.ext (by simp)
          rw [h0, Fin.cons_zero, Fin.cons_zero]
        · have hs : (Fin.castAdd B i'.succ).cast hsucc = (Fin.castAdd B i').succ := Fin.ext (by simp)
          rw [hs, Fin.cons_succ, Fin.cons_succ]
      have hg_eq (y : Fin (A + B) → ℝ) :
          (fun j : Fin B => Fin.cons (α := fun _ => ℝ) t y ((Fin.natAdd (A + 1) j).cast hsucc)) =
            fun j : Fin B => y (Fin.natAdd A j) := funext fun j => by
        have hs : (Fin.natAdd (A + 1) j).cast hsucc = (Fin.natAdd A j).succ := Fin.ext (by simp; omega)
        rw [hs, Fin.cons_succ]
      simp_rw [hf_eq, hg_eq]
      rw [multiFourierCoeff_add_block (fun u => f (Fin.cons t u)) g (fun k => M (k.succ.cast hsucc.symm))]
      congr 1; congr 1; funext j; congr 1; ext; dsimp only [Fin.val_cast, Fin.val_succ, Fin.val_natAdd]; omega
    simp_rw [hpt, fourierCoeffOn_neg_pi_pi_eq]
    have hmul (t : ℝ) :
        Complex.exp (-I * (M ((0 : Fin (A + B + 1)).cast hsucc.symm) : ℂ) * (t : ℂ)) *
          (multiFourierCoeff A (fun u => f (Fin.cons t u)) (fun i => M (Fin.castAdd B i.succ)) *
            multiFourierCoeff B g (fun j => M (Fin.natAdd (A + 1) j))) =
        multiFourierCoeff B g (fun j => M (Fin.natAdd (A + 1) j)) *
          (Complex.exp (-I * (M (Fin.castAdd B (0 : Fin (A + 1))) : ℂ) * (t : ℂ)) *
            multiFourierCoeff A (fun u => f (Fin.cons t u)) (fun i => M (Fin.castAdd B i.succ))) := by
      have h0 : (0 : Fin (A + B + 1)).cast hsucc.symm = Fin.castAdd B (0 : Fin (A + 1)) := Fin.ext (by simp)
      rw [h0]; ring
    simp_rw [hmul, intervalIntegral.integral_const_mul]; ring

/-- Block factorization over `n` 4D blocks indexed by `finProdFinEquiv : Fin n × Fin 4 ≃ Fin (n * 4)`. -/
lemma multiFourierCoeff_block_prod :
    ∀ (n : ℕ) (h : Fin n → (Fin 4 → ℝ) → ℂ) (M : Fin n → Lat4),
      multiFourierCoeff (n * 4)
        (fun z => ∏ j : Fin n, h j (fun μ => z (finProdFinEquiv (j, μ))))
        (fun i => M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) =
      ∏ j : Fin n, multiFourierCoeff 4 (h j) (M j)
  | 0, _, _ => by simp [multiFourierCoeff]
  | n + 1, h, M => by
    have hmul : (n + 1) * 4 = n * 4 + 4 := Nat.succ_mul n 4
    rw [multiFourierCoeff_cast hmul]
    have hsplit (y : Fin (n * 4 + 4) → ℝ) :
        (∏ j : Fin (n + 1), h j (fun μ => y ((finProdFinEquiv (j, μ)).cast hmul))) =
        (∏ j : Fin n, h j.castSucc (fun μ => y (Fin.castAdd 4 (finProdFinEquiv (j, μ))))) *
        h (Fin.last n) (fun μ => y (Fin.natAdd (n * 4) μ)) := by
      have hstep0 : (∏ j : Fin (n + 1), h j (fun μ => y ((finProdFinEquiv (j, μ)).cast hmul))) =
          (∏ j : Fin n, h j.castSucc (fun μ => y ((finProdFinEquiv (j.castSucc, μ)).cast hmul))) *
          h (Fin.last n) (fun μ => y ((finProdFinEquiv (Fin.last n, μ)).cast hmul)) :=
        Fin.prod_univ_castSucc _
      rw [hstep0]
      refine congr_arg₂ (· * ·)
        (Finset.prod_congr rfl fun j _ => congr_arg (h j.castSucc) (funext fun μ =>
          congr_arg y (Fin.ext (by simp [finProdFinEquiv]))))
        (congr_arg (h (Fin.last n)) (funext fun μ =>
          congr_arg y (Fin.ext (by simp [finProdFinEquiv]; omega))))
    simp_rw [hsplit]
    rw [multiFourierCoeff_add_block
      (fun u => ∏ j : Fin n, h j.castSucc (fun μ => u (finProdFinEquiv (j, μ))))
      (h (Fin.last n))]
    rw [Fin.prod_univ_castSucc (f := fun j : Fin (n + 1) => multiFourierCoeff 4 (h j) (M j))]
    congr 1
    · have hM1 : (fun i : Fin (n * 4) =>
          M (finProdFinEquiv.symm ((Fin.castAdd 4 i).cast hmul.symm)).1
            (finProdFinEquiv.symm ((Fin.castAdd 4 i).cast hmul.symm)).2) =
          fun i : Fin (n * 4) => M (finProdFinEquiv.symm i).1.castSucc (finProdFinEquiv.symm i).2 := by
        funext i
        have hidx : (Fin.castAdd 4 i).cast hmul.symm =
            finProdFinEquiv ((finProdFinEquiv.symm i).1.castSucc, (finProdFinEquiv.symm i).2) := by
          ext; simp [finProdFinEquiv]; omega
        rw [hidx, Equiv.symm_apply_apply]
      rw [hM1]
      exact multiFourierCoeff_block_prod n (fun j => h j.castSucc) (fun j => M j.castSucc)
    · congr 1; funext μ
      have hidx : (Fin.natAdd (n * 4) μ).cast hmul.symm = finProdFinEquiv (Fin.last n, μ) := by
        ext; simp [finProdFinEquiv]; omega
      rw [hidx, Equiv.symm_apply_apply]

lemma norm_multiFourierCoeff_le :
    ∀ {D : ℕ} {f : (Fin D → ℝ) → ℂ} {B : ℝ}, 0 ≤ B →
      (∀ x : Fin D → ℝ, (∀ i, |x i| ≤ Real.pi) → ‖f x‖ ≤ B) →
      ∀ M : Fin D → ℤ, ‖multiFourierCoeff D f M‖ ≤ B
  | 0, f, B, _, hB, _ => hB Fin.elim0 fun i => Fin.elim0 i
  | D + 1, f, B, hB_nn, hB, M => by
    simp only [multiFourierCoeff, fourierCoeffOn_neg_pi_pi_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))]
    have hbd : ∀ t ∈ Set.uIoc (-Real.pi) Real.pi,
        ‖Complex.exp (-I * (M 0 : ℂ) * (t : ℂ)) *
          multiFourierCoeff D (fun y => f (Fin.cons t y)) (fun j => M j.succ)‖ ≤ B := fun t ht => by
      rw [Set.uIoc_of_le neg_pi_lt_pi.le] at ht
      have htabs : |t| ≤ Real.pi := abs_le.mpr ⟨ht.1.le, ht.2⟩
      rw [norm_mul, show -I * (M 0 : ℂ) * (t : ℂ) = (((-(M 0 : ℝ) * t : ℝ) : ℂ) * I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact norm_multiFourierCoeff_le hB_nn (fun y hy => hB (Fin.cons t y) fun i =>
        Fin.cases htabs hy i) _
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
      rw [show Real.pi - (-Real.pi) = 2 * Real.pi by ring, abs_of_pos (by positivity)]
    rw [hlen] at hint
    calc (2 * Real.pi)⁻¹ * ‖∫ t in (-Real.pi)..Real.pi, _‖
        ≤ (2 * Real.pi)⁻¹ * (B * (2 * Real.pi)) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = B := by field_simp [Real.pi_pos.ne']

/-! ### Section 2: Iterated Partial Derivatives and Fréchet Derivative Representation -/

/-- Recursive iterated partial derivative `∂_0^{r 0} ⋯ ∂_{D-1}^{r (D-1)} f`. -/
def iterPartialDeriv : {D : ℕ} → (Fin D → ℕ) → ((Fin D → ℝ) → ℂ) → (Fin D → ℝ) → ℂ
  | 0, _, f, x => f x
  | _ + 1, r, f, x =>
    iteratedDeriv (r 0)
      (fun t : ℝ => iterPartialDeriv (fun j => r j.succ) (fun y => f (Fin.cons t y)) (fun j => x j.succ))
      (x 0)

/-- Explicit tuple of unit coordinate basis vectors matching `iterPartialDeriv r`. -/
def partialBasisVecs : {D : ℕ} → (r : Fin D → ℕ) → Fin (∑ i : Fin D, r i) → (Fin D → ℝ)
  | 0, _, a => Fin.elim0 (a.cast (by simp))
  | D + 1, r, a =>
    let a' : Fin (r 0 + ∑ j : Fin D, r j.succ) := a.cast (Fin.sum_univ_succ r)
    if h : a'.val < r 0 then
      Fin.cons 1 (0 : Fin D → ℝ)
    else
      Fin.cons 0 (partialBasisVecs (fun j => r j.succ) ⟨a'.val - r 0, by omega⟩)

lemma norm_partialBasisVecs_le :
    ∀ {D : ℕ} (r : Fin D → ℕ) (a : Fin (∑ i : Fin D, r i)), ‖partialBasisVecs r a‖ ≤ 1
  | 0, _, a => Fin.elim0 (a.cast (by simp))
  | D + 1, r, a => by
    dsimp only [partialBasisVecs]
    split_ifs with h
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
        Fin.cases (by simp) (fun _ => by simp) i
    · have ih := norm_partialBasisVecs_le (fun j => r j.succ) ⟨(a.cast (Fin.sum_univ_succ r)).val - r 0, by omega⟩
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
        Fin.cases (by simp) (fun j => (norm_le_pi_norm _ j).trans ih) i

private lemma iteratedDeriv_eval_iteratedFDeriv_cons {D : ℕ} (g : (Fin (D + 1) → ℝ) → ℂ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (k : ℕ) (w : Fin k → (Fin (D + 1) → ℝ)) (m : ℕ) :
    ∀ (t : ℝ) (y : Fin D → ℝ),
      iteratedDeriv m (fun s => iteratedFDeriv ℝ k g (Fin.cons s y) w) t =
        iteratedFDeriv ℝ (m + k) g (Fin.cons t y)
          (fun a : Fin (m + k) => if h : a.val < m then Fin.cons 1 (0 : Fin D → ℝ) else w ⟨a.val - m, by omega⟩) := by
  induction m with
  | zero =>
    intro t y
    simp only [iteratedDeriv_zero]
    have hstep : ∀ {p q : ℕ} (hpq : p = q) (u₁ : Fin p → (Fin (D + 1) → ℝ)) (u₂ : Fin q → (Fin (D + 1) → ℝ)),
        (∀ a : Fin q, u₁ (a.cast hpq.symm) = u₂ a) →
        iteratedFDeriv ℝ p g (Fin.cons t y) u₁ = iteratedFDeriv ℝ q g (Fin.cons t y) u₂ := by
      rintro p _ rfl u₁ u₂ hu; congr 1; funext a; exact hu a
    exact hstep (Nat.zero_add k).symm w _ fun a => by simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]; rfl
  | succ m ih =>
    intro t y
    let e0 : Fin (D + 1) → ℝ := Fin.cons 1 (0 : Fin D → ℝ)
    let v : Fin (m + k) → (Fin (D + 1) → ℝ) :=
      fun a => if h : a.val < m then e0 else w ⟨a.val - m, by omega⟩
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun s => iteratedFDeriv ℝ k g (Fin.cons s y) w) =
        fun s => iteratedFDeriv ℝ (m + k) g (Fin.cons s y) v from funext fun s => ih s y]
    have hline : HasDerivAt (fun s : ℝ => Fin.cons s y) e0 t := by
      rw [hasDerivAt_pi]; intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [e0] using hasDerivAt_id' t
      · simpa [e0] using hasDerivAt_const t (y j)
    have hdiff : HasFDerivAt (iteratedFDeriv ℝ (m + k) g)
        (fderiv ℝ (iteratedFDeriv ℝ (m + k) g) (Fin.cons t y)) (Fin.cons t y) :=
      (hg.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (m + k))) (Fin.cons t y)).hasFDerivAt
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (m + k) => Fin (D + 1) → ℝ) ℂ →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + k) => Fin (D + 1) → ℝ) ℂ v
    have hcomp : HasDerivAt (fun s : ℝ => ev (iteratedFDeriv ℝ (m + k) g (Fin.cons s y)))
        (ev (fderiv ℝ (iteratedFDeriv ℝ (m + k) g) (Fin.cons t y) e0)) t :=
      ev.hasFDerivAt.comp_hasDerivAt t (hdiff.comp_hasDerivAt t hline)
    change deriv (fun s : ℝ => ev (iteratedFDeriv ℝ (m + k) g (Fin.cons s y))) t = _
    rw [hcomp.deriv]
    have hsucc : ev (fderiv ℝ (iteratedFDeriv ℝ (m + k) g) (Fin.cons t y) e0) =
        iteratedFDeriv ℝ (m + k + 1) g (Fin.cons t y) (Fin.cons e0 v) := by
      change fderiv ℝ (iteratedFDeriv ℝ (m + k) g) (Fin.cons t y) e0 v = _
      rw [iteratedFDeriv_succ_apply_left]; simp [Fin.tail_cons]
    rw [hsucc]
    have hcast : m + k + 1 = m + 1 + k := by omega
    have hvec : ∀ a : Fin (m + 1 + k),
        Fin.cons (α := fun _ => Fin (D + 1) → ℝ) e0 v (a.cast hcast.symm) =
          if h : a.val < m + 1 then e0 else w ⟨a.val - (m + 1), by omega⟩ := fun a => by
      rcases Fin.eq_zero_or_eq_succ (a.cast hcast.symm) with h0 | ⟨b, hb⟩
      · have ha0 : a.val = 0 := by have := congr_arg Fin.val h0; simpa using this
        rw [h0, Fin.cons_zero, dif_pos (by omega)]
      · have hab : a.val = b.val + 1 := by have := congr_arg Fin.val hb; simpa using this
        rw [hb, Fin.cons_succ]; dsimp only [v]
        by_cases hbm : b.val < m
        · rw [dif_pos hbm, dif_pos (by omega)]
        · rw [dif_neg hbm, dif_neg (by omega)]; congr 1; ext; dsimp only; omega
    have hstep : ∀ {p q : ℕ} (hpq : p = q) (u₁ : Fin p → (Fin (D + 1) → ℝ)) (u₂ : Fin q → (Fin (D + 1) → ℝ)),
        (∀ a : Fin q, u₁ (a.cast hpq.symm) = u₂ a) →
        iteratedFDeriv ℝ p g (Fin.cons t y) u₁ = iteratedFDeriv ℝ q g (Fin.cons t y) u₂ := by
      rintro p _ rfl u₁ u₂ hu; congr 1; funext a; exact hu a
    exact hstep hcast (Fin.cons e0 v) _ hvec

/-- Exact formula expressing `iterPartialDeriv r f` as `iteratedFDeriv ℝ (∑ i, r i) f` evaluated on
the unit basis vectors `partialBasisVecs r`. -/
theorem iterPartialDeriv_eq_iteratedFDeriv :
    ∀ {D : ℕ} (r : Fin D → ℕ) (f : (Fin D → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ x : Fin D → ℝ, iterPartialDeriv r f x = iteratedFDeriv ℝ (∑ i : Fin D, r i) f x (partialBasisVecs r)
  | 0, r, f, _, x => by
    change f x = iteratedFDeriv ℝ (∑ i : Fin 0, r i) f x (partialBasisVecs r)
    have h0 : ∑ i : Fin 0, r i = 0 := Fin.sum_univ_zero r
    have hstep : ∀ {p : ℕ} (hp : p = 0) (u : Fin p → (Fin 0 → ℝ)),
        iteratedFDeriv ℝ p f x u = f x := by
      rintro _ rfl u; exact iteratedFDeriv_zero_apply u
    exact (hstep h0 _).symm
  | D + 1, r, f, hf, x => by
    let ι : (Fin D → ℝ) →L[ℝ] (Fin (D + 1) → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun y => Fin.cons 0 y
        map_add' := fun u v => funext fun i => Fin.cases (by simp) (fun _ => rfl) i
        map_smul' := fun c u => funext fun i => Fin.cases (by simp) (fun _ => rfl) i }
    have hinner : ∀ (s : ℝ) (y : Fin D → ℝ),
        iterPartialDeriv (fun j => r j.succ) (fun y' => f (Fin.cons s y')) y =
          iteratedFDeriv ℝ (∑ j : Fin D, r j.succ) f (Fin.cons s y)
            (fun a => Fin.cons 0 (partialBasisVecs (fun j => r j.succ) a)) := fun s y => by
      have hgt : ContDiff ℝ (⊤ : ℕ∞) (fun y' : Fin D → ℝ => f (Fin.cons s y')) :=
        hf.comp (contDiff_pi.mpr fun i => Fin.cases contDiff_const (fun j => contDiff_apply ℝ ℝ j) i)
      rw [iterPartialDeriv_eq_iteratedFDeriv (fun j => r j.succ) _ hgt y]
      have hcons_eq (y' : Fin D → ℝ) : Fin.cons s y' = ι y' + Fin.cons s (0 : Fin D → ℝ) :=
        funext fun i => Fin.cases (by simp [ι]) (fun _ => by simp [ι]) i
      let c0 : Fin (D + 1) → ℝ := Fin.cons s (0 : Fin D → ℝ)
      let hshift : (Fin (D + 1) → ℝ) → ℂ := fun z => f (z + c0)
      have hshift_cd : ContDiff ℝ (⊤ : ℕ∞) hshift :=
        hf.comp (contDiff_id.add (contDiff_const (c := c0)))
      have hcomp : (fun y' : Fin D → ℝ => f (Fin.cons s y')) = hshift ∘ ⇑ι :=
        funext fun y' => by dsimp only [Function.comp_apply, hshift]; rw [← hcons_eq]
      rw [hcomp, ι.iteratedFDeriv_comp_right (hshift_cd.of_le (WithTop.coe_le_coe.mpr le_top)) y le_rfl]
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      change iteratedFDeriv ℝ (∑ j : Fin D, r j.succ) (fun z => f (z + Fin.cons s (0 : Fin D → ℝ))) (ι y) _ = _
      rw [iteratedFDeriv_comp_add_right _ (Fin.cons s 0) (ι y), ← hcons_eq]; rfl
    change iteratedDeriv (r 0)
      (fun s => iterPartialDeriv (fun j => r j.succ) (fun y' => f (Fin.cons s y')) (fun j => x j.succ)) (x 0) = _
    simp_rw [hinner]
    rw [iteratedDeriv_eval_iteratedFDeriv_cons f hf (∑ j : Fin D, r j.succ) _ (r 0) (x 0) (fun j => x j.succ)]
    have hxt : Fin.cons (x 0) (fun j : Fin D => x j.succ) = x := Fin.cons_self_tail x
    rw [hxt]
    have hsum : r 0 + ∑ j : Fin D, r j.succ = ∑ i : Fin (D + 1), r i := (Fin.sum_univ_succ r).symm
    have hstep : ∀ {p q : ℕ} (hpq : p = q) (u₁ : Fin p → (Fin (D + 1) → ℝ)) (u₂ : Fin q → (Fin (D + 1) → ℝ)),
        (∀ a : Fin q, u₁ (a.cast hpq.symm) = u₂ a) →
        iteratedFDeriv ℝ p f x u₁ = iteratedFDeriv ℝ q f x u₂ := by
      rintro p _ rfl u₁ u₂ hu; congr 1; funext a; exact hu a
    exact hstep hsum _ (partialBasisVecs r) fun a => rfl

lemma norm_iterPartialDeriv_le {D : ℕ} (r : Fin D → ℕ) {f : (Fin D → ℝ) → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Fin D → ℝ) :
    ‖iterPartialDeriv r f x‖ ≤ ‖iteratedFDeriv ℝ (∑ i : Fin D, r i) f x‖ := by
  rw [iterPartialDeriv_eq_iteratedFDeriv r f hf x]
  refine ((iteratedFDeriv ℝ (∑ i : Fin D, r i) f x).le_opNorm (partialBasisVecs r)).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun a _ => norm_partialBasisVecs_le r a)

lemma contDiff_iterPartialDeriv {D : ℕ} (r : Fin D → ℕ) {f : (Fin D → ℝ) → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (iterPartialDeriv r f) := by
  have heq : iterPartialDeriv r f =
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin (∑ i : Fin D, r i) => Fin D → ℝ) ℂ (partialBasisVecs r) ∘
        iteratedFDeriv ℝ (∑ i : Fin D, r i) f :=
    funext fun x => iterPartialDeriv_eq_iteratedFDeriv r f hf x
  rw [heq]
  exact (ContinuousMultilinearMap.apply ℝ _ ℂ (partialBasisVecs r)).contDiff.comp
    (hf.iteratedFDeriv_right (by
      change ((⊤ : ℕ∞) : WithTop ℕ∞) + (((∑ i : Fin D, r i : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      rw [← WithTop.coe_add, top_add]))

lemma iterPartialDeriv_eq_zero_of_support {D : ℕ} (r : Fin D → ℕ) {f : (Fin D → ℝ) → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : ∀ x : Fin D → ℝ, (∃ i, 2 ≤ |x i|) → f x = 0)
    {x : Fin D → ℝ} (hx : ∃ i, 2 < |x i|) : iterPartialDeriv r f x = 0 := by
  rw [iterPartialDeriv_eq_iteratedFDeriv r f hf x]
  rcases hx with ⟨i, hi⟩
  have hopen : IsOpen { y : Fin D → ℝ | 2 < |y i| } :=
    isOpen_lt continuous_const (continuous_abs.comp (continuous_apply i))
  have hev : f =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hi) fun y hy => hsupp y ⟨i, le_of_lt hy⟩
  rw [(hev.iteratedFDeriv ℝ _).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply]
  rfl

end
end SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
