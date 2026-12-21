/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.WilsonDiracOperator4D
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact Matrix `log det(1 - A)` Formula and 4D Wilson Fermion Hopping Determinant Identity

Establishes the exact matrix logarithm-of-determinant identity:
1. `matrix_det_one_sub_eq_exp_neg_tsum_trace`: for every finite complex matrix `A` with
   `‖matOp A‖ < 1`, `(1 - A).det = Complex.exp (-∑' n, (1 / (n + 1)) * (A ^ (n + 1)).trace)`.
2. `wilsonDirac_det_re_pow_eq_exp`: specialization to the 4D gauged Wilson Dirac operator
   `D_W(U, κ) = 1 - κ H_W(U)` for every `|κ| < 1/8` and `N_f : ℕ`, giving the exact real formula
   `(wilsonDirac U κ).det.re ^ Nf = Real.exp (-Nf * ∑' n, (κ^(n+1)/(n+1)) * Tr(H_W(U)^(n+1)).re)`.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.Lie Filter Topology
open scoped BigOperators Matrix Real

noncomputable section

private lemma norm_matrix_entry_le_matOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (i j : ι) : ‖B i j‖ ≤ ‖matOp B‖ := by
  let e : EuclideanSpace ℂ ι := EuclideanSpace.single j (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e]
  have h1 : ‖B i j‖ = ‖(matOp B e).ofLp i‖ := by simp [e, matOp_apply]
  calc ‖B i j‖ = ‖(matOp B e).ofLp i‖ := h1
    _ ≤ ‖matOp B e‖ := PiLp.norm_apply_le (matOp B e) i
    _ ≤ ‖matOp B‖ * ‖e‖ := ContinuousLinearMap.le_opNorm (matOp B) e
    _ = ‖matOp B‖ := by rw [he, mul_one]

lemma norm_matrix_trace_le_card_mul_matOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : ‖B.trace‖ ≤ (Fintype.card ι : ℝ) * ‖matOp B‖ := by
  rw [Matrix.trace]
  calc ‖∑ i : ι, B i i‖ ≤ ∑ i : ι, ‖B i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖matOp B‖ := Finset.sum_le_sum fun i _ => norm_matrix_entry_le_matOp B i i
    _ = (Fintype.card ι : ℝ) * ‖matOp B‖ := by simp

private lemma isUnit_one_sub_and_inv_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (hB : ‖matOp B‖ < 1) :
    IsUnit (1 - B) ∧ ‖matOp ((1 - B)⁻¹ : Matrix ι ι ℂ)‖ ≤ (1 - ‖matOp B‖)⁻¹ := by
  have hpos : 0 < 1 - ‖matOp B‖ := by linarith
  have hlow : ∀ v : EuclideanSpace ℂ ι, (1 - ‖matOp B‖) * ‖v‖ ≤ ‖matOp (1 - B) v‖ := fun v => by
    have hsub : matOp (1 - B) v = v - matOp B v := by rw [matOp_sub, matOp_one]; rfl
    have htri := norm_sub_norm_le v (matOp B v)
    have hle := ContinuousLinearMap.le_opNorm (matOp B) v
    rw [hsub]; linarith
  have hinj : Function.Injective (Matrix.toLin' (1 - B)) := by
    intro x y hxy
    have h0 : (1 - B) *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
    have hv0 : matOp (1 - B) (WithLp.toLp 2 (x - y)) = 0 := by
      ext i; simp [matOp_apply, h0]
    have hnorm := hlow (WithLp.toLp 2 (x - y))
    rw [hv0, norm_zero] at hnorm
    have hn0 : ‖WithLp.toLp 2 (x - y)‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    have hxy0 : x - y = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hn0)
    exact sub_eq_zero.mp hxy0
  have hdet : IsUnit (1 - B).det := by
    rw [isUnit_iff_ne_zero]; intro h0
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv0 (hinj (by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_zero]; exact hMv))
  have hu : IsUnit (1 - B) := (Matrix.isUnit_iff_isUnit_det (1 - B)).mpr hdet
  refine ⟨hu, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hpos.le) fun v => ?_⟩
  have hid : matOp (1 - B) (matOp ((1 - B)⁻¹ : Matrix ι ι ℂ) v) = v := by
    ext i; simp [matOp_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet]
  have h1 := hlow (matOp ((1 - B)⁻¹ : Matrix ι ι ℂ) v)
  rw [hid] at h1
  calc ‖matOp ((1 - B)⁻¹ : Matrix ι ι ℂ) v‖ =
        (1 - ‖matOp B‖)⁻¹ * ((1 - ‖matOp B‖) * ‖matOp ((1 - B)⁻¹ : Matrix ι ι ℂ) v‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ (1 - ‖matOp B‖)⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)

private lemma hasDerivAt_finset_prod_linear {α : Type*} [DecidableEq α]
    (s : Finset α) (a b : α → ℂ) :
    HasDerivAt (fun h : ℝ => ∏ i ∈ s, (a i + (h : ℂ) * b i))
      (∑ i ∈ s, (∏ j ∈ s.erase i, a j) * b i) 0 := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact hasDerivAt_const (0 : ℝ) (1 : ℂ)
  | insert x s hx ih =>
    have h1 : HasDerivAt (fun h : ℝ => a x + (h : ℂ) * b x) (b x) 0 := by
      have h0 : HasDerivAt (fun h : ℝ => (h : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
      have hm := (h0.mul_const (b x)).const_add (a x)
      rwa [one_mul] at hm
    have hmul := h1.fun_mul ih
    have heq : (fun h : ℝ => ∏ i ∈ insert x s, (a i + (h : ℂ) * b i)) =
        fun h : ℝ => (a x + (h : ℂ) * b x) * ∏ i ∈ s, (a i + (h : ℂ) * b i) :=
      funext fun h => Finset.prod_insert hx
    rw [heq]
    have hval : b x * (∏ i ∈ s, (a i + ((0 : ℝ) : ℂ) * b i)) +
        (a x + ((0 : ℝ) : ℂ) * b x) * (∑ i ∈ s, (∏ j ∈ s.erase i, a j) * b i) =
        ∑ i ∈ insert x s, (∏ j ∈ (insert x s).erase i, a j) * b i := by
      simp only [Complex.ofReal_zero, zero_mul, add_zero, Finset.sum_insert hx,
        Finset.erase_insert hx, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hne : x ≠ i := fun h => hx (h ▸ hi)
        have hxne : x ∉ s.erase i := fun h => hx (Finset.mem_of_mem_erase h)
        rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hxne]; ring
    rwa [hval] at hmul

private lemma hasDerivAt_det_one_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) :
    HasDerivAt (fun h : ℝ => (1 + (h : ℂ) • B).det) B.trace 0 := by
  have heq : (fun h : ℝ => (1 + (h : ℂ) • B).det) =
      fun h : ℝ => ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : ι, ((1 : Matrix ι ι ℂ) (σ i) i + (h : ℂ) * B (σ i) i) := by
    funext h; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  have hsum : HasDerivAt (fun h : ℝ => ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : ι, ((1 : Matrix ι ι ℂ) (σ i) i + (h : ℂ) * B (σ i) i))
      (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ i : ι, (∏ j ∈ Finset.univ.erase i, (1 : Matrix ι ι ℂ) (σ j) j) * B (σ i) i) 0 :=
    HasDerivAt.fun_sum fun σ _ => (hasDerivAt_finset_prod_linear Finset.univ _ _).const_mul _
  convert hsum using 1
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · rw [map_one, Units.val_one, Int.cast_one, one_mul, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∏ j ∈ Finset.univ.erase i, (1 : Matrix ι ι ℂ) ((1 : Equiv.Perm ι) j) j = 1 :=
      Finset.prod_eq_one fun j _ => by rw [Equiv.Perm.one_apply, Matrix.one_apply_eq]
    rw [h1, one_mul]; rfl
  · intro σ _ hσ
    have hzero : ∀ i : ι, ∏ j ∈ Finset.univ.erase i, (1 : Matrix ι ι ℂ) (σ j) j = 0 := fun i => by
      have hex : ∃ j : ι, j ≠ i ∧ σ j ≠ j := by
        by_contra hall; push Not at hall
        apply hσ; ext k
        by_cases hki : k = i
        · subst hki
          by_contra hne
          exact hne (σ.injective (hall (σ k) hne))
        · exact hall k hki
      rcases hex with ⟨j, hji, hσj⟩
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) (by simp [hσj])
    simp [hzero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hasDerivAt_det_one_sub_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {t : ℝ} (hu : IsUnit (1 - (t : ℂ) • A)) :
    HasDerivAt (fun s : ℝ => (1 - (s : ℂ) • A).det)
      (-(1 - (t : ℂ) • A).det * ((1 - (t : ℂ) • A)⁻¹ * A).trace) t := by
  let M : Matrix ι ι ℂ := 1 - (t : ℂ) • A
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hu
  have hshift : (fun h : ℝ => (1 - ((t + h : ℝ) : ℂ) • A).det) =
      fun h : ℝ => M.det * (1 + (h : ℂ) • (-(M⁻¹ * A))).det := by
    funext h
    have hmat : 1 - ((t + h : ℝ) : ℂ) • A = M * (1 + (h : ℂ) • (-(M⁻¹ * A))) := by
      rw [Complex.ofReal_add, add_smul, mul_add, mul_one, Matrix.mul_smul, Matrix.mul_neg,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hdet, one_mul, smul_neg]
      ext i j; simp [M]; ring
    rw [hmat, Matrix.det_mul]
  have h0 : HasDerivAt (fun h : ℝ => (1 - ((t + h : ℝ) : ℂ) • A).det)
      (M.det * (-(M⁻¹ * A)).trace) (t - t) := by
    rw [sub_self, hshift]; exact (hasDerivAt_det_one_add_smul (-(M⁻¹ * A))).const_mul M.det
  have hcomp : HasDerivAt ((fun h : ℝ => (1 - ((t + h : ℝ) : ℂ) • A).det) ∘ fun s : ℝ => s - t)
      ((1 : ℝ) • (M.det * (-(M⁻¹ * A)).trace)) t :=
    h0.scomp (h := fun s : ℝ => s - t) t ((hasDerivAt_id' t).sub_const t)
  convert hcomp using 1
  · funext s; simp [Function.comp]
  · rw [one_smul, Matrix.trace_neg]; ring

private lemma one_sub_inv_sub_geom_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (hdet : IsUnit (1 - B).det) (K : ℕ) :
    (1 - B)⁻¹ - ∑ n ∈ Finset.range K, B ^ n = (1 - B)⁻¹ * B ^ K := by
  have htele : (1 - B) * (∑ n ∈ Finset.range K, B ^ n) = 1 - B ^ K := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel
  calc (1 - B)⁻¹ - ∑ n ∈ Finset.range K, B ^ n
      = (1 - B)⁻¹ * (1 - (1 - B) * ∑ n ∈ Finset.range K, B ^ n) := by
          rw [mul_sub, mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul]
    _ = (1 - B)⁻¹ * B ^ K := by rw [htele, sub_sub_cancel]

private lemma hasDerivAt_ofReal_pow (t : ℝ) :
    ∀ k : ℕ, HasDerivAt (fun s : ℝ => (s : ℂ) ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k) t
  | 0 => by
    have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    simpa using h0
  | k + 1 => by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have hm := (hasDerivAt_ofReal_pow t k).fun_mul h1
    have hfun : (fun s : ℝ => (s : ℂ) ^ (k + 1) * (s : ℂ)) = fun s : ℝ => (s : ℂ) ^ (k + 2) :=
      funext fun s => (pow_succ (s : ℂ) (k + 1)).symm
    have hval : (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k) * (t : ℂ) + (t : ℂ) ^ (k + 1) * 1 =
        (((k + 2 : ℕ) : ℂ) * (t : ℂ) ^ (k + 1)) := by
      push_cast; rw [pow_succ]; ring
    rwa [hfun, hval] at hm

/-- Exact matrix `log det(1 - A)` identity for every finite square complex matrix `A` with
`‖matOp A‖ < 1`. -/
theorem matrix_det_one_sub_eq_exp_neg_tsum_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : ‖matOp A‖ < 1) :
    (1 - A).det = Complex.exp (-∑' n : ℕ, ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) * (A ^ (n + 1)).trace) := by
  let a : ℝ := ‖matOp A‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have htr_le : ∀ n : ℕ, ‖(A ^ (n + 1)).trace‖ ≤ (Fintype.card ι : ℝ) * a ^ (n + 1) := fun n =>
    (norm_matrix_trace_le_card_mul_matOp (A ^ (n + 1))).trans
      (mul_le_mul_of_nonneg_left (by rw [matOp_pow]; exact norm_pow_le' _ (Nat.succ_pos n)) (Nat.cast_nonneg _))
  have hsumm : Summable (fun n : ℕ => ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) * (A ^ (n + 1)).trace) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => (Fintype.card ι : ℝ) * a ^ (n + 1)) ?_ fun n => ?_
    · exact (((summable_geometric_of_lt_one ha0 hA).mul_left a).mul_left (Fintype.card ι : ℝ)).congr fun n => by
        rw [pow_succ']
    · rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have h1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity)
      exact (mul_le_mul h1 (htr_le n) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  let S : ℕ → ℝ → ℂ := fun K t =>
    ∑ n ∈ Finset.range K, (((t : ℂ) ^ (n + 1)) / ((n + 1 : ℕ) : ℂ)) * (A ^ (n + 1)).trace
  let F : ℕ → ℝ → ℂ := fun K t => (1 - (t : ℂ) • A).det * Complex.exp (S K t)
  have hdet_cont : Continuous (fun t : ℝ => (1 - (t : ℂ) • A).det) := by
    have : (fun t : ℝ => (1 - (t : ℂ) • A).det) =
        fun t : ℝ => ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : ι, ((1 : Matrix ι ι ℂ) (σ i) i - (t : ℂ) * A (σ i) i) := by
      funext t; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Units.smul_def, zsmul_eq_mul]
    rw [this]
    exact continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_finsetProd _ fun i _ =>
      continuous_const.sub (Complex.continuous_ofReal.mul continuous_const))
  obtain ⟨Mdet, hMdet⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hdet_cont.continuousOn
  have hMdet_nonneg : 0 ≤ Mdet := le_trans (norm_nonneg _) (hMdet 0 ⟨le_rfl, zero_le_one⟩)
  let Cexp : ℝ := Real.exp ((Fintype.card ι : ℝ) / (1 - a))
  have hSK_bound : ∀ K : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖S K t‖ ≤ (Fintype.card ι : ℝ) / (1 - a) := fun K t ht => by
    calc ‖S K t‖ ≤ ∑ n ∈ Finset.range K, ‖(((t : ℂ) ^ (n + 1)) / ((n + 1 : ℕ) : ℂ)) * (A ^ (n + 1)).trace‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range K, (Fintype.card ι : ℝ) * a ^ n := Finset.sum_le_sum fun n _ => by
          rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
          have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
          have hpow1 : |t| ^ (n + 1) ≤ 1 := pow_le_one₀ (abs_nonneg t) ht1
          have hdiv1 : |t| ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (hpow1.trans (by exact_mod_cast Nat.succ_pos n)) (by positivity)
          have ha_pow : a ^ (n + 1) ≤ a ^ n := by
            rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg ha0 n) hA.le
          exact (mul_le_mul hdiv1 (htr_le n) (norm_nonneg _) zero_le_one).trans
            (by rw [one_mul]; exact mul_le_mul_of_nonneg_left ha_pow (Nat.cast_nonneg _))
      _ = (Fintype.card ι : ℝ) * ∑ n ∈ Finset.range K, a ^ n := (Finset.mul_sum _ _ _).symm
      _ ≤ (Fintype.card ι : ℝ) * (1 - a)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [geom_sum_eq hA.ne]
          have h1a : 0 < 1 - a := by linarith
          have hne : a - 1 ≠ 0 := by linarith
          rw [show (a ^ K - 1) / (a - 1) = (1 - a ^ K) / (1 - a) by field_simp [hne, h1a.ne']; ring]
          exact (div_le_div_of_nonneg_right (by linarith [pow_nonneg ha0 K]) h1a.le).trans_eq (one_div _)
      _ = (Fintype.card ι : ℝ) / (1 - a) := by rw [div_eq_mul_inv]
  have hFK_sub : ∀ K : ℕ, ‖F K 1 - 1‖ ≤
      (Mdet * Cexp * (Fintype.card ι : ℝ) * (1 - a)⁻¹ * a) * a ^ K := fun K => by
    let C : ℝ := Mdet * Cexp * (Fintype.card ι : ℝ) * (1 - a)⁻¹ * a * a ^ K
    let f' : ℝ → ℂ := fun t => F K t * -(((1 - (t : ℂ) • A)⁻¹ * ((t : ℂ) • A) ^ K * A).trace)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (F K) (f' t) (Set.Icc 0 1) t ∧ ‖f' t‖ ≤ C := fun t ht => by
      have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have hta : ‖matOp ((t : ℂ) • A)‖ ≤ a := by
        rw [matOp_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_of_le_one_left ha0 ht1
      have ⟨hu, hinv⟩ := isUnit_one_sub_and_inv_norm ((t : ℂ) • A) (lt_of_le_of_lt hta hA)
      have hdetU : IsUnit (1 - (t : ℂ) • A).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
      have hd1 := hasDerivAt_det_one_sub_smul A hu
      have hdS : HasDerivAt (S K) (∑ n ∈ Finset.range K, (t : ℂ) ^ n * (A ^ (n + 1)).trace) t := by
        refine HasDerivAt.fun_sum fun n _ => ?_
        have hdiv := ((hasDerivAt_ofReal_pow t n).div_const ((n + 1 : ℕ) : ℂ)).mul_const (A ^ (n + 1)).trace
        have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        rwa [mul_div_cancel_left₀ _ hne] at hdiv
      have hsum_tr : (∑ n ∈ Finset.range K, (t : ℂ) ^ n * (A ^ (n + 1)).trace) -
          ((1 - (t : ℂ) • A)⁻¹ * A).trace = -(((1 - (t : ℂ) • A)⁻¹ * ((t : ℂ) • A) ^ K * A).trace) := by
        have h1 : ∑ n ∈ Finset.range K, (t : ℂ) ^ n * (A ^ (n + 1)).trace =
            ((∑ n ∈ Finset.range K, ((t : ℂ) • A) ^ n) * A).trace := by
          rw [Finset.sum_mul, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [smul_pow, Matrix.smul_mul, Matrix.trace_smul, ← pow_succ, smul_eq_mul]
        rw [h1, ← Matrix.trace_sub, ← Matrix.sub_mul, ← neg_sub, Matrix.neg_mul, Matrix.trace_neg,
          one_sub_inv_sub_geom_sum ((t : ℂ) • A) hdetU K]
      have hd_eq : (-(1 - (t : ℂ) • A).det * ((1 - (t : ℂ) • A)⁻¹ * A).trace) * Complex.exp (S K t) +
          (1 - (t : ℂ) • A).det * (Complex.exp (S K t) * ∑ n ∈ Finset.range K, (t : ℂ) ^ n * (A ^ (n + 1)).trace) = f' t := by
        dsimp only [f', F]; rw [← hsum_tr]; ring
      refine ⟨hd_eq ▸ (hd1.mul hdS.cexp).hasDerivWithinAt, ?_⟩
      dsimp only [f']; rw [norm_mul, norm_neg]
      have hF_le : ‖F K t‖ ≤ Mdet * Cexp := by
        rw [norm_mul, Complex.norm_exp]
        exact mul_le_mul (hMdet t ht)
          (Real.exp_le_exp.mpr ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hSK_bound K t ht))))
          (Real.exp_nonneg _) hMdet_nonneg
      have hinv_le : ‖matOp ((1 - (t : ℂ) • A)⁻¹ : Matrix ι ι ℂ)‖ ≤ (1 - a)⁻¹ :=
        hinv.trans (inv_anti₀ (by linarith) (by linarith))
      have hpow_le : ∀ k : ℕ, ‖matOp (((t : ℂ) • A) ^ k)‖ ≤ a ^ k := fun k => by
        induction k with
        | zero => rw [pow_zero, pow_zero, matOp_one]; exact ContinuousLinearMap.norm_id_le
        | succ k ihk =>
          rw [pow_succ, pow_succ, matOp_mul]
          exact (norm_mul_le _ _).trans (mul_le_mul ihk hta (norm_nonneg _) (pow_nonneg ha0 k))
      have hrem_le : ‖((1 - (t : ℂ) • A)⁻¹ * ((t : ℂ) • A) ^ K * A).trace‖ ≤
          (Fintype.card ι : ℝ) * (1 - a)⁻¹ * a * a ^ K := by
        calc ‖((1 - (t : ℂ) • A)⁻¹ * ((t : ℂ) • A) ^ K * A).trace‖
            ≤ (Fintype.card ι : ℝ) * ‖matOp ((1 - (t : ℂ) • A)⁻¹ * ((t : ℂ) • A) ^ K * A)‖ :=
              norm_matrix_trace_le_card_mul_matOp _
          _ ≤ (Fintype.card ι : ℝ) * (‖matOp ((1 - (t : ℂ) • A)⁻¹ : Matrix ι ι ℂ)‖ * ‖matOp (((t : ℂ) • A) ^ K)‖ * a) := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              rw [matOp_mul, matOp_mul]
              exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) ha0)
          _ ≤ (Fintype.card ι : ℝ) * ((1 - a)⁻¹ * a ^ K * a) := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              exact mul_le_mul_of_nonneg_right (mul_le_mul hinv_le (hpow_le K) (norm_nonneg _) (by positivity)) ha0
          _ = (Fintype.card ι : ℝ) * (1 - a)⁻¹ * a * a ^ K := by ring
      calc ‖F K t‖ * ‖((1 - (t : ℂ) • A)⁻¹ * ((t : ℂ) • A) ^ K * A).trace‖
          ≤ (Mdet * Cexp) * ((Fintype.card ι : ℝ) * (1 - a)⁻¹ * a * a ^ K) :=
            mul_le_mul hF_le hrem_le (norm_nonneg _) (by positivity)
        _ = C := by simp only [C]; ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F K) (f' := f') (s := Set.Icc (0 : ℝ) 1) (C := C) (x := 0) (y := 1)
      (fun t ht => (hderiv t ht).1) (fun t ht => (hderiv t ht).2)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hF0 : F K 0 = 1 := by simp [F, S]
    simpa [hF0, C] using hmvt
  have hlim1 : Tendsto (fun K => F K 1) atTop (𝓝 (1 : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hFK_sub ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 hA).const_mul
      (Mdet * Cexp * (Fintype.card ι : ℝ) * (1 - a)⁻¹ * a)
  have hlim2 : Tendsto (fun K => F K 1) atTop
      (𝓝 ((1 - A).det * Complex.exp (∑' n : ℕ, ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) * (A ^ (n + 1)).trace))) := by
    have hS1 : Tendsto (fun K => S K 1) atTop
        (𝓝 (∑' n : ℕ, ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) * (A ^ (n + 1)).trace)) := by
      simpa [S] using hsumm.hasSum.tendsto_sum_nat
    simpa [F] using (Complex.continuous_exp.continuousAt.tendsto.comp hS1).const_mul (1 - A).det
  have hprod : (1 - A).det * Complex.exp (∑' n : ℕ, ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) * (A ^ (n + 1)).trace) = 1 :=
    tendsto_nhds_unique hlim2 hlim1
  calc (1 - A).det = (1 - A).det * Complex.exp (∑' n : ℕ, ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) * (A ^ (n + 1)).trace) *
          Complex.exp (-∑' n : ℕ, ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) * (A ^ (n + 1)).trace) := by
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (-∑' n : ℕ, ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) * (A ^ (n + 1)).trace) := by
        rw [hprod, one_mul]

/-- Exact real determinant hopping identity for 4D gauged Wilson fermions (`|κ| < 1/8`). -/
theorem wilsonDirac_det_re_pow_eq_exp {N : ℕ} {L : Fin 4 → ℕ}
    (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) (Nf : ℕ) :
    (wilsonDirac U κ).det.re ^ Nf =
      Real.exp (-(Nf : ℝ) * ∑' n : ℕ, (κ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        ((wilsonHopping U) ^ (n + 1)).trace.re) := by
  let A := (κ : ℂ) • wilsonHopping U
  have hnorm : ‖matOp A‖ < 1 := by
    rw [matOp_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h8 := wilsonHopping_opNorm_le_eight U
    nlinarith [abs_nonneg κ]
  have hdetC := matrix_det_one_sub_eq_exp_neg_tsum_trace A hnorm
  change (wilsonDirac U κ).det = _ at hdetC
  have hpos := wilsonDirac_det_re_pos U hκ
  have hreal := wilsonDirac_det_eq_ofReal U κ
  have hre_eq : (wilsonDirac U κ).det.re =
      Real.exp (-∑' n : ℕ, (κ ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * ((wilsonHopping U) ^ (n + 1)).trace.re) := by
    have hnorm_det : (wilsonDirac U κ).det.re = ‖(wilsonDirac U κ).det‖ := by
      conv_rhs => rw [hreal]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    rw [hnorm_det, hdetC, Complex.norm_exp, Complex.neg_re]
    congr 1; congr 1
    have hsumm : Summable (fun n : ℕ => ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) * (A ^ (n + 1)).trace) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => (Fintype.card (FermionIdx L N) : ℝ) * ‖matOp A‖ ^ (n + 1)) ?_ fun n => ?_
      · exact (((summable_geometric_of_lt_one (norm_nonneg _) hnorm).mul_left ‖matOp A‖).mul_left
          (Fintype.card (FermionIdx L N) : ℝ)).congr fun n => by rw [pow_succ']
      · rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
        have h1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity)
        have hpow : ‖matOp (A ^ (n + 1))‖ ≤ ‖matOp A‖ ^ (n + 1) := by
          rw [matOp_pow]; exact norm_pow_le' _ (Nat.succ_pos n)
        have ht : ‖(A ^ (n + 1)).trace‖ ≤ (Fintype.card (FermionIdx L N) : ℝ) * ‖matOp A‖ ^ (n + 1) :=
          (norm_matrix_trace_le_card_mul_matOp (A ^ (n + 1))).trans
            (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
        exact (mul_le_mul h1 ht (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumm]
    refine tsum_congr fun n => ?_
    simp only [Complex.reCLM_apply, A, smul_pow, Matrix.trace_smul, smul_eq_mul]
    rw [show ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) * ((κ : ℂ) ^ (n + 1) * ((wilsonHopping U) ^ (n + 1)).trace) =
        (((κ ^ (n + 1) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * ((wilsonHopping U) ^ (n + 1)).trace by
      push_cast; ring]
    rw [Complex.re_ofReal_mul]
  rw [hre_eq, ← Real.exp_nat_mul]; congr 1; ring

end

end EverythingIsALie.LatticeGauge.WilsonFermions4D
