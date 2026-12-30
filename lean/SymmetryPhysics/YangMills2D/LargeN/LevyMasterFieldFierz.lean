/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.LevyMasterFieldAlgebra
import SymmetryPhysics.YangMills2D.LargeN.BianeMultiTraceODE

/-!
# Single-Word and Pairwise `U(N)` Fierz Contraction for Planar Face Words

Establishes the first and second directional matrix derivatives of `wordEval U w` along every
`U(N)` generator `uNExp N a` in a single face variable `U c`, together with the exact Fierz
contraction formulas `uN_wordTrace_laplacian_eq` (planar splitting) and `uN_wordTrace_cross_eq`
(non-planar merging).
-/

namespace SymmetryPhysics.YangMills2D.LevyMasterField

open scoped Matrix Real ENNReal BigOperators
open SymmetryPhysics.CompactLie SymmetryPhysics.Lie
open SymmetryPhysics.YangMills2D.FierzIdentities
open SymmetryPhysics.YangMills2D.UNHeatEquation
open SymmetryPhysics.YangMills2D.BianeAllK

noncomputable section

/-! ### 1. Multi-Word `U(N)` Traces, Continuity, and Matrix-Entry Derivatives -/

/-- Normalized `U(N)` trace `(1 / N) Tr(wordEval U w)` of a face word `w : FaceWord r`. -/
def uNWordTrace (N : ℕ) {r : ℕ} (w : FaceWord r) (U : Fin r → CompactU N) : ℂ :=
  (1 / (N : ℂ)) * (wordEval U w).1.trace

/-- Multi-trace product `∏_{w ∈ W.words} (1 / N) Tr(wordEval U w)` on `Fin r → CompactU N`. -/
def uNMultiWord (N : ℕ) {r D : ℕ} (W : WordConfig r D) (U : Fin r → CompactU N) : ℂ :=
  (W.words.map fun w => uNWordTrace N w U).prod

lemma uNWordTrace_nil {N : ℕ} (hN : 1 ≤ N) {r : ℕ} (U : Fin r → CompactU N) :
    uNWordTrace N ([] : FaceWord r) U = 1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [uNWordTrace, Matrix.trace_one, Fintype.card_fin, hN0]

lemma continuous_stepEval {N r : ℕ} (l : Fin r × Bool) :
    Continuous fun U : Fin r → CompactU N => stepEval U l := by
  unfold stepEval; cases l.2
  · exact (continuous_apply l.1).inv
  · exact continuous_apply l.1

lemma continuous_wordEval {N r : ℕ} (w : FaceWord r) :
    Continuous fun U : Fin r → CompactU N => wordEval U w := by
  induction w with
  | nil => exact continuous_const
  | cons l w ih => exact (continuous_stepEval l).mul ih

lemma continuous_uNWordTrace {N r : ℕ} (w : FaceWord r) :
    Continuous fun U : Fin r → CompactU N => uNWordTrace N w U := by
  have hval : Continuous fun X : CompactU N => X.1 := continuous_subtype_val
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp (hval.comp (continuous_wordEval w))))

lemma continuous_list_map_prod {X α : Type*} [TopologicalSpace X] (ws : List α) (f : α → X → ℂ)
    (hf : ∀ a ∈ ws, Continuous (f a)) : Continuous fun x => (ws.map fun a => f a x).prod := by
  induction ws with
  | nil => simpa using continuous_const
  | cons a ws ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hf a List.mem_cons_self).mul (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

lemma continuous_uNMultiWord {N r D : ℕ} (W : WordConfig r D) :
    Continuous fun U : Fin r → CompactU N => uNMultiWord N W U :=
  continuous_list_map_prod W.words (uNWordTrace N) fun w _ => continuous_uNWordTrace w

lemma continuous_update_compactU {N r : ℕ} (U : Fin r → CompactU N) (c : Fin r) :
    Continuous fun X : CompactU N => Function.update U c X :=
  continuous_pi fun i => by
    by_cases hi : i = c
    · subst hi; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne hi]; exact continuous_const

private lemma uNExp_inv (N : ℕ) (a : UNGenIdx N) (s : ℝ) : (uNExp N a s)⁻¹ = uNExp N a (-s) :=
  inv_eq_of_mul_eq_one_left (by rw [← uNExp_add N a (-s) s, neg_add_cancel, uNExp_zero])

private lemma hasDerivAt_uN_mul_entry' (N : ℕ) (a : UNGenIdx N) (X : CompactU N) (i j : Fin N) :
    HasDerivAt (fun s : ℝ => (X * uNExp N a s).1 i j) ((X.1 * (Complex.I • uNGen N a)) i j) 0 := by
  change HasDerivAt (fun s : ℝ => ∑ k : Fin N, X.1 i k * (uNExp N a s).1 k j)
    (∑ k : Fin N, X.1 i k * (Complex.I • uNGen N a) k j) 0
  exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_uNExp_zero N a k j).const_mul (X.1 i k)

private lemma hasDerivAt_uN_inv_mul_entry (N : ℕ) (a : UNGenIdx N) (X : CompactU N) (i j : Fin N) :
    HasDerivAt (fun s : ℝ => ((X * uNExp N a s)⁻¹).1 i j)
      ((-(Complex.I • uNGen N a) * X⁻¹.1) i j) 0 := by
  have hfun : (fun s : ℝ => ((X * uNExp N a s)⁻¹).1 i j) =
      fun s => ∑ k : Fin N, (uNExp N a (-s)).1 i k * X⁻¹.1 k j := funext fun s => by
    rw [mul_inv_rev, uNExp_inv]; rfl
  rw [hfun]
  have hd (k : Fin N) : HasDerivAt (fun s : ℝ => (uNExp N a (-s)).1 i k) (-(Complex.I • uNGen N a) i k) 0 := by
    have h0 : HasDerivAt (fun s : ℝ => (uNExp N a s).1 i k) ((Complex.I • uNGen N a) i k) (-0) := by
      simpa using hasDerivAt_uNExp_zero N a i k
    have hc := h0.scomp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
    exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)
  exact (HasDerivAt.fun_sum fun k _ => (hd k).mul_const (X⁻¹.1 k j)).congr_deriv (by
    simp only [Matrix.mul_apply, Matrix.neg_apply, neg_mul])

/-- First directional derivative of a single oriented letter matrix along `U c * uNExp N a s`. -/
def stepMatD1 (N : ℕ) {r : ℕ} (U : Fin r → CompactU N) (c : Fin r) (a : UNGenIdx N)
    (l : Fin r × Bool) : Matrix (Fin N) (Fin N) ℂ :=
  if l.1 = c then
    if l.2 then (U c).1 * (Complex.I • uNGen N a) else -(Complex.I • uNGen N a) * (U c)⁻¹.1
  else 0

/-- Second directional derivative of a single oriented letter matrix along `U c * uNExp N a s`. -/
def stepMatD2 (N : ℕ) {r : ℕ} (U : Fin r → CompactU N) (c : Fin r) (a : UNGenIdx N)
    (l : Fin r × Bool) : Matrix (Fin N) (Fin N) ℂ :=
  if l.1 = c then
    if l.2 then -((U c).1 * (uNGen N a * uNGen N a)) else -((uNGen N a * uNGen N a) * (U c)⁻¹.1)
  else 0

private lemma continuous_stepMatD1 {N r : ℕ} (c : Fin r) (a : UNGenIdx N) (l : Fin r × Bool) :
    Continuous fun U : Fin r → CompactU N => stepMatD1 N U c a l := by
  have hval : Continuous fun X : CompactU N => X.1 := continuous_subtype_val
  unfold stepMatD1; split_ifs
  · exact (hval.comp (continuous_apply c)).mul continuous_const
  · exact continuous_const.mul (hval.comp (continuous_apply c).inv)
  · exact continuous_const

private lemma continuous_stepMatD2 {N r : ℕ} (c : Fin r) (a : UNGenIdx N) (l : Fin r × Bool) :
    Continuous fun U : Fin r → CompactU N => stepMatD2 N U c a l := by
  have hval : Continuous fun X : CompactU N => X.1 := continuous_subtype_val
  unfold stepMatD2; split_ifs
  · exact ((hval.comp (continuous_apply c)).mul continuous_const).neg
  · exact (continuous_const.mul (hval.comp (continuous_apply c).inv)).neg
  · exact continuous_const

private lemma hasDerivAt_stepEval_entry (N : ℕ) {r : ℕ} (U : Fin r → CompactU N) (c : Fin r)
    (a : UNGenIdx N) (X : CompactU N) (l : Fin r × Bool) (i j : Fin N) :
    HasDerivAt (fun s : ℝ => (stepEval (Function.update U c (X * uNExp N a s)) l).1 i j)
      (stepMatD1 N (Function.update U c X) c a l i j) 0 := by
  unfold stepEval stepMatD1
  by_cases hl : l.1 = c
  · subst hl; simp only [Function.update_self, ↓reduceIte]
    cases l.2
    · simpa using hasDerivAt_uN_inv_mul_entry N a X i j
    · simpa using hasDerivAt_uN_mul_entry' N a X i j
  · simp only [Function.update_of_ne hl, hl, ↓reduceIte, Matrix.zero_apply]; exact hasDerivAt_const 0 _

private lemma hasDerivAt_stepMatD1_entry (N : ℕ) {r : ℕ} (U : Fin r → CompactU N) (c : Fin r)
    (a : UNGenIdx N) (X : CompactU N) (l : Fin r × Bool) (i j : Fin N) :
    HasDerivAt (fun s : ℝ => stepMatD1 N (Function.update U c (X * uNExp N a s)) c a l i j)
      (stepMatD2 N (Function.update U c X) c a l i j) 0 := by
  unfold stepMatD1 stepMatD2
  by_cases hl : l.1 = c
  · simp only [hl, ↓reduceIte, Function.update_self]
    cases l.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change HasDerivAt (fun s : ℝ => ∑ k : Fin N, (-(Complex.I • uNGen N a)) i k * ((X * uNExp N a s)⁻¹).1 k j) _ 0
      refine (HasDerivAt.fun_sum fun k _ => (hasDerivAt_uN_inv_mul_entry N a X k j).const_mul _).congr_deriv ?_
      change ((-(Complex.I • uNGen N a)) * (-(Complex.I • uNGen N a) * X⁻¹.1)) i j = _
      have hsq : (-(Complex.I • uNGen N a)) * (-(Complex.I • uNGen N a)) = -(uNGen N a * uNGen N a) := by
        rw [neg_mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
      rw [← Matrix.mul_assoc, hsq, Matrix.neg_mul]
    · simp only [↓reduceIte]
      change HasDerivAt (fun s : ℝ => ∑ k : Fin N, (X * uNExp N a s).1 i k * (Complex.I • uNGen N a) k j) _ 0
      refine (HasDerivAt.fun_sum fun k _ => (hasDerivAt_uN_mul_entry' N a X i k).mul_const _).congr_deriv ?_
      change ((X.1 * (Complex.I • uNGen N a)) * (Complex.I • uNGen N a)) i j = _
      have hsq : (Complex.I • uNGen N a) * (Complex.I • uNGen N a) = -(uNGen N a * uNGen N a) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
      rw [Matrix.mul_assoc, hsq, Matrix.mul_neg]
  · simp only [hl, ↓reduceIte, Matrix.zero_apply]; exact hasDerivAt_const 0 0

private lemma hasDerivAt_mat_mul_entry {N : ℕ} {A B : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {A' B' : Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) 0)
    (hB : ∀ i j, HasDerivAt (fun s => B s i j) (B' i j) 0) (i j : Fin N) :
    HasDerivAt (fun s => (A s * B s) i j) ((A' * B 0 + A 0 * B') i j) 0 := by
  change HasDerivAt (fun s => ∑ k : Fin N, A s i k * B s k j) _ 0
  exact (HasDerivAt.fun_sum fun k _ => (hA i k).fun_mul (hB k j)).congr_deriv (by rw [Finset.sum_add_distrib]; rfl)

/-- First matrix derivative of `wordEval U w` along `U c * uNExp N a s`. -/
def wordMatD1 (N : ℕ) {r : ℕ} (U : Fin r → CompactU N) (c : Fin r) (a : UNGenIdx N)
    (w : FaceWord r) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ p : Fin w.length,
    (wordEval U (w.take p.1)).1 * stepMatD1 N U c a (w[p]) * (wordEval U (w.drop (p.1 + 1))).1

/-- Second matrix derivative of `wordEval U w` along `U c * uNExp N a s`. -/
def wordMatD2 (N : ℕ) {r : ℕ} (U : Fin r → CompactU N) (c : Fin r) (a : UNGenIdx N)
    (w : FaceWord r) : Matrix (Fin N) (Fin N) ℂ :=
  (∑ p : Fin w.length,
    (wordEval U (w.take p.1)).1 * stepMatD2 N U c a (w[p]) * (wordEval U (w.drop (p.1 + 1))).1) +
  (2 : ℂ) • ∑ p : Fin w.length, ∑ q : Fin w.length,
    if p < q then
      (wordEval U (w.take p.1)).1 * stepMatD1 N U c a (w[p]) *
      (wordEval U ((w.drop (p.1 + 1)).take (q.1 - p.1 - 1))).1 * stepMatD1 N U c a (w[q]) *
      (wordEval U (w.drop (q.1 + 1))).1
    else 0

private lemma wordMatD1_cons (N : ℕ) {r : ℕ} (U : Fin r → CompactU N) (c : Fin r) (a : UNGenIdx N)
    (l : Fin r × Bool) (w : FaceWord r) :
    wordMatD1 N U c a (l :: w) =
      stepMatD1 N U c a l * (wordEval U w).1 + (stepEval U l).1 * wordMatD1 N U c a w := by
  unfold wordMatD1; change ∑ p : Fin (w.length + 1), _ = _; rw [Fin.sum_univ_succ]; congr 1
  · simp
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    have hget : (l :: w)[p.succ] = w[p] := rfl
    rw [hget]; simp only [Fin.val_succ, List.take_succ_cons, List.drop_succ_cons, wordEval_cons]
    change ((stepEval U l).1 * (wordEval U (w.take p.1)).1) * _ * _ = _; simp only [Matrix.mul_assoc]

private lemma wordMatD2_cons (N : ℕ) {r : ℕ} (U : Fin r → CompactU N) (c : Fin r) (a : UNGenIdx N)
    (l : Fin r × Bool) (w : FaceWord r) :
    wordMatD2 N U c a (l :: w) =
      stepMatD2 N U c a l * (wordEval U w).1 +
      (2 : ℂ) • (stepMatD1 N U c a l * wordMatD1 N U c a w) +
      (stepEval U l).1 * wordMatD2 N U c a w := by
  unfold wordMatD2 wordMatD1
  have hdiag : (∑ p : Fin (l :: w).length,
        (wordEval U ((l :: w).take p.1)).1 * stepMatD2 N U c a ((l :: w)[p]) * (wordEval U ((l :: w).drop (p.1 + 1))).1) =
      stepMatD2 N U c a l * (wordEval U w).1 +
      (stepEval U l).1 * ∑ p : Fin w.length,
        (wordEval U (w.take p.1)).1 * stepMatD2 N U c a (w[p]) * (wordEval U (w.drop (p.1 + 1))).1 := by
    change ∑ p : Fin (w.length + 1), _ = _; rw [Fin.sum_univ_succ]; congr 1
    · simp
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      have hget : (l :: w)[p.succ] = w[p] := rfl
      rw [hget]; simp only [Fin.val_succ, List.take_succ_cons, List.drop_succ_cons, wordEval_cons]
      change ((stepEval U l).1 * (wordEval U (w.take p.1)).1) * _ * _ = _; simp only [Matrix.mul_assoc]
  have hoff : (∑ p : Fin (l :: w).length, ∑ q : Fin (l :: w).length,
        if p < q then
          (wordEval U ((l :: w).take p.1)).1 * stepMatD1 N U c a ((l :: w)[p]) *
          (wordEval U (((l :: w).drop (p.1 + 1)).take (q.1 - p.1 - 1))).1 * stepMatD1 N U c a ((l :: w)[q]) *
          (wordEval U ((l :: w).drop (q.1 + 1))).1
        else 0) =
      stepMatD1 N U c a l * (∑ q : Fin w.length,
        (wordEval U (w.take q.1)).1 * stepMatD1 N U c a (w[q]) * (wordEval U (w.drop (q.1 + 1))).1) +
      (stepEval U l).1 * (∑ p : Fin w.length, ∑ q : Fin w.length,
        if p < q then
          (wordEval U (w.take p.1)).1 * stepMatD1 N U c a (w[p]) *
          (wordEval U ((w.drop (p.1 + 1)).take (q.1 - p.1 - 1))).1 * stepMatD1 N U c a (w[q]) *
          (wordEval U (w.drop (q.1 + 1))).1
        else 0) := by
    change ∑ p : Fin (w.length + 1), ∑ q : Fin (w.length + 1), _ = _
    rw [Fin.sum_univ_succ]; congr 1
    · rw [Fin.sum_univ_succ, if_neg (lt_irrefl _), zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [if_pos (Fin.succ_pos q)]
      have hq : (l :: w)[q.succ] = w[q] := rfl
      have h0 : (l :: w)[(0 : Fin (w.length + 1))] = l := rfl
      rw [hq, h0]; simp only [Fin.val_zero, Fin.val_succ, List.take_zero, wordEval_nil,
        List.drop_succ_cons, List.drop_zero, Nat.sub_zero, Nat.add_sub_cancel]
      change (1 : Matrix (Fin N) (Fin N) ℂ) * _ * _ * _ * _ = _
      simp only [Matrix.one_mul, Matrix.mul_assoc]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fin.sum_univ_succ, if_neg (not_lt_of_ge (Fin.zero_le _)), zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hlt : p.succ < q.succ ↔ p < q := Fin.succ_lt_succ_iff
      by_cases hpq : p < q
      · rw [if_pos (hlt.mpr hpq), if_pos hpq]
        have hp : (l :: w)[p.succ] = w[p] := rfl
        have hq : (l :: w)[q.succ] = w[q] := rfl
        rw [hp, hq]; simp only [Fin.val_succ, List.take_succ_cons, List.drop_succ_cons, wordEval_cons, Nat.succ_sub_succ]
        change ((stepEval U l).1 * (wordEval U (w.take p.1)).1) * _ * _ * _ * _ = _; simp only [Matrix.mul_assoc]
      · rw [if_neg (mt hlt.mp hpq), if_neg hpq, Matrix.mul_zero]
  rw [hdiag, hoff, smul_add, Matrix.mul_add, Matrix.mul_smul]; abel

lemma hasDerivAt_wordEval_entry (N : ℕ) {r : ℕ} (U : Fin r → CompactU N) (c : Fin r)
    (a : UNGenIdx N) (X : CompactU N) (w : FaceWord r) :
    ∀ i j, HasDerivAt (fun s : ℝ => (wordEval (Function.update U c (X * uNExp N a s)) w).1 i j)
      (wordMatD1 N (Function.update U c X) c a w i j) 0 := by
  induction w with
  | nil => intro i j; simpa [wordMatD1] using hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin N) (Fin N) ℂ) i j)
  | cons l w ih =>
    intro i j; rw [wordMatD1_cons]
    simpa [uNExp_zero] using hasDerivAt_mat_mul_entry (hasDerivAt_stepEval_entry N U c a X l) ih i j

lemma hasDerivAt_wordMatD1_entry (N : ℕ) {r : ℕ} (U : Fin r → CompactU N) (c : Fin r)
    (a : UNGenIdx N) (X : CompactU N) (w : FaceWord r) :
    ∀ i j, HasDerivAt (fun s : ℝ => wordMatD1 N (Function.update U c (X * uNExp N a s)) c a w i j)
      (wordMatD2 N (Function.update U c X) c a w i j) 0 := by
  induction w with
  | nil => intro i j; simpa [wordMatD1, wordMatD2] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  | cons l w ih =>
    intro i j; simp_rw [wordMatD1_cons, Matrix.add_apply]
    refine ((hasDerivAt_mat_mul_entry (hasDerivAt_stepMatD1_entry N U c a X l) (hasDerivAt_wordEval_entry N U c a X w) i j).fun_add
      (hasDerivAt_mat_mul_entry (hasDerivAt_stepEval_entry N U c a X l) ih i j)).congr_deriv ?_
    rw [wordMatD2_cons]; simp only [uNExp_zero, mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma continuous_wordMatD1 {N r : ℕ} (c : Fin r) (a : UNGenIdx N) (w : FaceWord r) :
    Continuous fun U : Fin r → CompactU N => wordMatD1 N U c a w := by
  have hval : Continuous fun X : CompactU N => X.1 := continuous_subtype_val
  exact continuous_finsetSum _ fun p _ =>
    ((hval.comp (continuous_wordEval _)).mul (continuous_stepMatD1 c a _)).mul (hval.comp (continuous_wordEval _))

lemma continuous_wordMatD2 {N r : ℕ} (c : Fin r) (a : UNGenIdx N) (w : FaceWord r) :
    Continuous fun U : Fin r → CompactU N => wordMatD2 N U c a w := by
  have hval : Continuous fun X : CompactU N => X.1 := continuous_subtype_val
  refine (continuous_finsetSum _ fun p _ =>
    ((hval.comp (continuous_wordEval _)).mul (continuous_stepMatD2 c a _)).mul (hval.comp (continuous_wordEval _))).add ?_
  refine Continuous.const_smul (continuous_finsetSum Finset.univ fun p _ =>
    continuous_finsetSum Finset.univ fun q _ => ?_) (2 : ℂ)
  by_cases hpq : p < q
  · simp only [if_pos hpq]
    exact ((((hval.comp (continuous_wordEval _)).mul (continuous_stepMatD1 c a _)).mul
      (hval.comp (continuous_wordEval _))).mul (continuous_stepMatD1 c a _)).mul (hval.comp (continuous_wordEval _))
  · simp only [if_neg hpq]; exact continuous_const

/-! ### 2. Exact `U(N)` Fierz Contraction on Single Words and Word Pairs -/

private lemma uN_fierz_sq (N : ℕ) :
    ∑ a : UNGenIdx N, uNGen N a * uNGen N a = ((N : ℂ) / 2) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i k
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_comm]; simp_rw [uN_fierz_completeness]
  by_cases hik : i = k
  · subst hik; simp; ring
  · simp [hik]

private lemma uN_fierz_offdiag_step (N : ℕ) (P M Q : Matrix (Fin N) (Fin N) ℂ) (U : CompactU N)
    (b₁ b₂ : Bool) :
    let step (b : Bool) (a : UNGenIdx N) : Matrix (Fin N) (Fin N) ℂ :=
      if b then U.1 * (Complex.I • uNGen N a) else -(Complex.I • uNGen N a) * U⁻¹.1
    2 * ∑ a : UNGenIdx N, (P * step b₁ a * M * step b₂ a * Q).trace =
      (splitSign b₁ b₂ : ℂ) *
        (if b₁ = b₂ then ((if b₁ then U.1 else U⁻¹.1) * M).trace else M.trace) *
        (if b₁ = b₂ then ((if b₂ then U.1 else U⁻¹.1) * (Q * P)).trace else (Q * P).trace) := by
  set X := U.1; set X' := U⁻¹.1
  have hXX' : X * X' = 1 := U.2.2
  have htr_conj (A : Matrix (Fin N) (Fin N) ℂ) : (X' * A * X).trace = A.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hXX', Matrix.one_mul]
  have htr_cyc (A B C : Matrix (Fin N) (Fin N) ℂ) : (A * B * C).trace = (B * (C * A)).trace := by
    calc (A * B * C).trace = (C * (A * B)).trace := Matrix.trace_mul_comm _ _
      _ = ((C * A) * B).trace := by rw [Matrix.mul_assoc]
      _ = (B * (C * A)).trace := Matrix.trace_mul_comm _ _
  cases b₁ <;> cases b₂
  · simp only [Bool.false_eq_true, ↓reduceIte, splitSign, Int.cast_neg, Int.cast_one]
    have hterm (a : UNGenIdx N) :
        (P * (-(Complex.I • uNGen N a) * X') * M * (-(Complex.I • uNGen N a) * X') * Q).trace =
        -(uNGen N a * (X' * M) * uNGen N a * (X' * (Q * P))).trace := by
      rw [show -(Complex.I • uNGen N a) = (-Complex.I) • uNGen N a from (neg_smul _ _).symm]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
      rw [show (-Complex.I) * (-Complex.I) = -1 by linear_combination Complex.I_sq, neg_one_mul]
      congr 1
      calc (P * (uNGen N a * X') * M * (uNGen N a * X') * Q).trace
          = (P * ((uNGen N a * (X' * M) * uNGen N a * X')) * Q).trace := by simp only [Matrix.mul_assoc]
        _ = ((uNGen N a * (X' * M) * uNGen N a * X') * (Q * P)).trace := htr_cyc _ _ _
        _ = (uNGen N a * (X' * M) * uNGen N a * (X' * (Q * P))).trace := by simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_neg_distrib, uN_fierz_trace]; ring
  · simp only [Bool.false_eq_true, ↓reduceIte, splitSign, Int.cast_one]
    have hterm (a : UNGenIdx N) :
        (P * (-(Complex.I • uNGen N a) * X') * M * (X * (Complex.I • uNGen N a)) * Q).trace =
        (uNGen N a * (X' * M * X) * uNGen N a * (Q * P)).trace := by
      rw [show -(Complex.I • uNGen N a) = (-Complex.I) • uNGen N a from (neg_smul _ _).symm]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
      rw [show Complex.I * (-Complex.I) = 1 by linear_combination -Complex.I_sq, one_mul]
      calc (P * (uNGen N a * X') * M * (X * uNGen N a) * Q).trace
          = (P * (uNGen N a * (X' * M * X) * uNGen N a) * Q).trace := by simp only [Matrix.mul_assoc]
        _ = (uNGen N a * (X' * M * X) * uNGen N a * (Q * P)).trace := htr_cyc _ _ _
    rw [Finset.sum_congr rfl fun a _ => hterm a, uN_fierz_trace, htr_conj]; ring
  · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, splitSign, Int.cast_one]
    have hterm (a : UNGenIdx N) :
        (P * (X * (Complex.I • uNGen N a)) * M * (-(Complex.I • uNGen N a) * X') * Q).trace =
        (uNGen N a * M * uNGen N a * (X' * (Q * P) * X)).trace := by
      rw [show -(Complex.I • uNGen N a) = (-Complex.I) • uNGen N a from (neg_smul _ _).symm]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
      rw [show (-Complex.I) * Complex.I = 1 by linear_combination -Complex.I_sq, one_mul]
      calc (P * (X * uNGen N a) * M * (uNGen N a * X') * Q).trace
          = ((P * X) * (uNGen N a * M * uNGen N a * X') * Q).trace := by simp only [Matrix.mul_assoc]
        _ = ((uNGen N a * M * uNGen N a * X') * (Q * (P * X))).trace := htr_cyc _ _ _
        _ = (uNGen N a * M * uNGen N a * (X' * (Q * P) * X)).trace := by simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun a _ => hterm a, uN_fierz_trace, htr_conj]; ring
  · simp only [↓reduceIte, splitSign, Int.cast_neg, Int.cast_one]
    have hterm (a : UNGenIdx N) :
        (P * (X * (Complex.I • uNGen N a)) * M * (X * (Complex.I • uNGen N a)) * Q).trace =
        -(uNGen N a * (M * X) * uNGen N a * (Q * P * X)).trace := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
      rw [Complex.I_mul_I, neg_one_mul]
      congr 1
      calc (P * (X * uNGen N a) * M * (X * uNGen N a) * Q).trace
          = ((P * X) * (uNGen N a * (M * X) * uNGen N a) * Q).trace := by simp only [Matrix.mul_assoc]
        _ = ((uNGen N a * (M * X) * uNGen N a) * (Q * (P * X))).trace := htr_cyc _ _ _
        _ = (uNGen N a * (M * X) * uNGen N a * (Q * P * X)).trace := by simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_neg_distrib, uN_fierz_trace,
      Matrix.trace_mul_comm M X, Matrix.trace_mul_comm (Q * P) X]; ring

/-- Exact single-word `U(N)` Fierz contraction (diagonal + planar splitting). -/
theorem uN_wordTrace_laplacian_eq (N : ℕ) {r : ℕ} (U : Fin r → CompactU N) (c : Fin r)
    (w : FaceWord r) :
    ∑ a : UNGenIdx N, (wordMatD2 N U c a w).trace =
      -((wordCount c w : ℂ) / 2) * (N : ℂ) * (wordEval U w).1.trace +
      ∑ p : Fin w.length, ∑ q : Fin w.length,
        if p < q ∧ (w[p]).1 = c ∧ (w[q]).1 = c then
          (splitSign (w[p]).2 (w[q]).2 : ℂ) *
            (wordEval U (splitWordLeft w p q)).1.trace * (wordEval U (splitWordRight w p q)).1.trace
        else 0 := by
  unfold wordMatD2
  simp_rw [Matrix.trace_add, Finset.sum_add_distrib, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_sum, ← Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    have hdiag (p : Fin w.length) :
        ∑ a : UNGenIdx N, ((wordEval U (w.take p.1)).1 * stepMatD2 N U c a (w[p]) * (wordEval U (w.drop (p.1 + 1))).1).trace =
          if (w[p]).1 = c then -((N : ℂ) / 2) * (wordEval U w).1.trace else 0 := by
      have hw_split : wordEval U w = wordEval U (w.take p.1) * stepEval U (w[p]) * wordEval U (w.drop (p.1 + 1)) := by
        have h1 : w = w.take p.1 ++ ([w[p]] ++ w.drop (p.1 + 1)) := by
          have htk := List.take_append_drop p.1 w
          have hdr : w.drop p.1 = w[p] :: w.drop (p.1 + 1) := List.drop_eq_getElem_cons p.2
          rw [hdr] at htk; exact htk.symm
        conv_lhs => rw [h1, wordEval_append, wordEval_append, wordEval_singleton, ← mul_assoc]
      unfold stepMatD2
      by_cases hc : (w[p]).1 = c
      · simp only [if_pos hc]
        rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        cases hb : (w[p]).2
        · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_neg_distrib, ← Finset.sum_mul, uN_fierz_sq,
            Matrix.smul_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
            Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
          have hst : stepEval U (w[p]) = (U c)⁻¹ := by unfold stepEval; rw [hc, hb]; rfl
          rw [hw_split, hst]
          change -((N : ℂ) / 2 * ((wordEval U (w.take p.1)).1 * (U c)⁻¹.1 * (wordEval U (w.drop (p.1 + 1))).1).trace) =
            -((N : ℂ) / 2) * ((wordEval U (w.take p.1)).1 * (U c)⁻¹.1 * (wordEval U (w.drop (p.1 + 1))).1).trace
          ring
        · simp only [↓reduceIte, Finset.sum_neg_distrib, ← Finset.mul_sum, uN_fierz_sq,
            Matrix.mul_smul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
            Matrix.smul_mul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
          have hst : stepEval U (w[p]) = U c := by unfold stepEval; rw [hc, hb]; rfl
          rw [hw_split, hst]
          change -((N : ℂ) / 2 * ((wordEval U (w.take p.1)).1 * (U c).1 * (wordEval U (w.drop (p.1 + 1))).1).trace) =
            -((N : ℂ) / 2) * ((wordEval U (w.take p.1)).1 * (U c).1 * (wordEval U (w.drop (p.1 + 1))).1).trace
          ring
      · simp only [if_neg hc, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, Finset.sum_const_zero]
    simp_rw [hdiag, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← wordCount_eq_card_fin]; ring
  · rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p < q
    · simp only [if_pos hpq]
      by_cases hpc : (w[p]).1 = c
      · by_cases hqc : (w[q]).1 = c
        · rw [if_pos ⟨hpq, hpc, hqc⟩]
          have hstep := uN_fierz_offdiag_step N (wordEval U (w.take p.1)).1
            (wordEval U ((w.drop (p.1 + 1)).take (q.1 - p.1 - 1))).1
            (wordEval U (w.drop (q.1 + 1))).1 (U c) (w[p]).2 (w[q]).2
          have hstep_eq : (∑ a : UNGenIdx N, ((wordEval U (w.take p.1)).1 * stepMatD1 N U c a (w[p]) *
              (wordEval U ((w.drop (p.1 + 1)).take (q.1 - p.1 - 1))).1 * stepMatD1 N U c a (w[q]) *
              (wordEval U (w.drop (q.1 + 1))).1).trace) =
            ∑ a : UNGenIdx N, ((wordEval U (w.take p.1)).1 * (if (w[p]).2 then (U c).1 * (Complex.I • uNGen N a) else -(Complex.I • uNGen N a) * (U c)⁻¹.1) *
              (wordEval U ((w.drop (p.1 + 1)).take (q.1 - p.1 - 1))).1 *
              (if (w[q]).2 then (U c).1 * (Complex.I • uNGen N a) else -(Complex.I • uNGen N a) * (U c)⁻¹.1) *
              (wordEval U (w.drop (q.1 + 1))).1).trace :=
            Finset.sum_congr rfl fun a _ => by simp only [stepMatD1, if_pos hpc, if_pos hqc]
          rw [hstep_eq, hstep]
          have hQP : (wordEval U (w.drop (q.1 + 1))).1 * (wordEval U (w.take p.1)).1 =
              (wordEval U (w.drop (q.1 + 1) ++ w.take p.1)).1 := by rw [wordEval_append]; rfl
          unfold splitWordLeft splitWordRight
          by_cases hbb : (w[p]).2 = (w[q]).2
          · simp only [if_pos hbb, wordEval_cons, hQP]
            have hp_ev : (stepEval U (w[p])).1 = if (w[p]).2 then (U c).1 else (U c)⁻¹.1 := by
              unfold stepEval; rw [hpc]; cases (w[p]).2 <;> rfl
            have hq_ev : (stepEval U (w[q])).1 = if (w[q]).2 then (U c).1 else (U c)⁻¹.1 := by
              unfold stepEval; rw [hqc]; cases (w[q]).2 <;> rfl
            change _ = (splitSign (w[p]).2 (w[q]).2 : ℂ) * ((stepEval U (w[p])).1 * _).trace * ((stepEval U (w[q])).1 * _).trace
            rw [hp_ev, hq_ev]
          · simp only [if_neg hbb, hQP]
        · rw [if_neg (by tauto)]
          have hz (a : UNGenIdx N) : stepMatD1 N U c a (w[q]) = 0 := if_neg hqc
          simp only [hz, Matrix.zero_mul, Matrix.trace_zero, Finset.sum_const_zero, mul_zero]
      · rw [if_neg (by tauto)]
        have hz (a : UNGenIdx N) : stepMatD1 N U c a (w[p]) = 0 := if_neg hpc
        simp only [hz, Matrix.zero_mul, Matrix.trace_zero, Finset.sum_const_zero, mul_zero]
    · simp [hpq]

/-- Exact two-word `U(N)` Fierz cross contraction (non-planar genus merging). -/
theorem uN_wordTrace_cross_eq (N : ℕ) {r : ℕ} (U : Fin r → CompactU N) (c : Fin r)
    (w₁ w₂ : FaceWord r) :
    ∑ a : UNGenIdx N, (wordMatD1 N U c a w₁).trace * (wordMatD1 N U c a w₂).trace =
      ∑ p : Fin w₁.length, ∑ q : Fin w₂.length,
        if (w₁[p]).1 = c ∧ (w₂[q]).1 = c then
          ((splitSign (w₁[p]).2 (w₂[q]).2 : ℂ) / 2) * (wordEval U (mergeWord w₁ w₂ p q)).1.trace
        else 0 := by
  unfold wordMatD1
  simp_rw [Matrix.trace_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hpc : (w₁[p]).1 = c
  · by_cases hqc : (w₂[q]).1 = c
    · rw [if_pos ⟨hpc, hqc⟩]
      set P₁ := (wordEval U (w₁.take p.1)).1; set Q₁ := (wordEval U (w₁.drop (p.1 + 1))).1
      set P₂ := (wordEval U (w₂.take q.1)).1; set Q₂ := (wordEval U (w₂.drop (q.1 + 1))).1
      set A := Q₁ * P₁; set B := Q₂ * P₂
      set X := (U c).1; set X' := (U c)⁻¹.1
      have hXX' : X * X' = 1 := (U c).2.2
      have hA : A = (wordEval U (w₁.drop (p.1 + 1) ++ w₁.take p.1)).1 := by rw [wordEval_append]; rfl
      have hB : B = (wordEval U (w₂.drop (q.1 + 1) ++ w₂.take q.1)).1 := by rw [wordEval_append]; rfl
      have hAB : (A * B).trace = (wordEval U ((w₁.drop (p.1 + 1) ++ w₁.take p.1) ++ (w₂.drop (q.1 + 1) ++ w₂.take q.1))).1.trace := by
        rw [hA, hB, ← Submonoid.coe_mul, ← wordEval_append]
      have htr_neg (P Q : Matrix (Fin N) (Fin N) ℂ) (a : UNGenIdx N) :
          (P * (-(Complex.I • uNGen N a) * X') * Q).trace = -Complex.I * (uNGen N a * (X' * (Q * P))).trace := by
        rw [show -(Complex.I • uNGen N a) = (-Complex.I) • uNGen N a from (neg_smul _ _).symm]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        congr 1
        calc (P * (uNGen N a * X') * Q).trace = (Q * (P * (uNGen N a * X'))).trace := Matrix.trace_mul_comm _ _
          _ = ((Q * P) * (uNGen N a * X')).trace := by simp only [Matrix.mul_assoc]
          _ = ((uNGen N a * X') * (Q * P)).trace := Matrix.trace_mul_comm _ _
          _ = (uNGen N a * (X' * (Q * P))).trace := by simp only [Matrix.mul_assoc]
      have htr_pos (P Q : Matrix (Fin N) (Fin N) ℂ) (a : UNGenIdx N) :
          (P * (X * (Complex.I • uNGen N a)) * Q).trace = Complex.I * (uNGen N a * (Q * P * X)).trace := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        congr 1
        calc (P * (X * uNGen N a) * Q).trace = (Q * (P * (X * uNGen N a))).trace := Matrix.trace_mul_comm _ _
          _ = ((Q * P * X) * uNGen N a).trace := by simp only [Matrix.mul_assoc]
          _ = (uNGen N a * (Q * P * X)).trace := Matrix.trace_mul_comm _ _
      unfold stepMatD1 mergeWord splitSign
      simp only [hpc, hqc, ↓reduceIte]
      cases hbp : (w₁[p]).2 <;> cases hbq : (w₂[q]).2
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
        have hterm (a : UNGenIdx N) : (P₁ * (-(Complex.I • uNGen N a) * X') * Q₁).trace *
            (P₂ * (-(Complex.I • uNGen N a) * X') * Q₂).trace =
            -((uNGen N a * (X' * A)).trace * (uNGen N a * (X' * B)).trace) := by
          rw [htr_neg P₁ Q₁, htr_neg P₂ Q₂]
          linear_combination ((uNGen N a * (X' * A)).trace * (uNGen N a * (X' * B)).trace) * Complex.I_sq
        rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_neg_distrib, uN_fierz_trace_mul]
        have hM : (wordEval U ((w₁[p] :: (w₁.drop (p.1 + 1) ++ w₁.take p.1)) ++ (w₂[q] :: (w₂.drop (q.1 + 1) ++ w₂.take q.1)))).1 =
            (X' * A) * (X' * B) := by
          have hp1 : stepEval U (w₁[p]) = (U c)⁻¹ := by unfold stepEval; rw [hpc, hbp]; rfl
          have hq1 : stepEval U (w₂[q]) = (U c)⁻¹ := by unfold stepEval; rw [hqc, hbq]; rfl
          rw [wordEval_append, wordEval_cons, wordEval_cons, hp1, hq1]; change (X' * _) * (X' * _) = _; rw [← hA, ← hB]
        rw [hM]; ring
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_one]
        have hterm (a : UNGenIdx N) : (P₁ * (-(Complex.I • uNGen N a) * X') * Q₁).trace *
            (P₂ * (X * (Complex.I • uNGen N a)) * Q₂).trace =
            (uNGen N a * (X' * A)).trace * (uNGen N a * (B * X)).trace := by
          rw [htr_neg P₁ Q₁, htr_pos P₂ Q₂]
          linear_combination -((uNGen N a * (X' * A)).trace * (uNGen N a * (B * X)).trace) * Complex.I_sq
        rw [Finset.sum_congr rfl fun a _ => hterm a, uN_fierz_trace_mul]
        have htr : (X' * A * (B * X)).trace = (A * B).trace := by
          calc (X' * A * (B * X)).trace = ((X' * A * B) * X).trace := by simp only [Matrix.mul_assoc]
            _ = (X * (X' * A * B)).trace := Matrix.trace_mul_comm _ _
            _ = ((X * X') * (A * B)).trace := by simp only [Matrix.mul_assoc]
            _ = (A * B).trace := by rw [hXX', Matrix.one_mul]
        rw [htr, hAB]
      · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, Int.cast_one]
        have hterm (a : UNGenIdx N) : (P₁ * (X * (Complex.I • uNGen N a)) * Q₁).trace *
            (P₂ * (-(Complex.I • uNGen N a) * X') * Q₂).trace =
            (uNGen N a * (A * X)).trace * (uNGen N a * (X' * B)).trace := by
          rw [htr_pos P₁ Q₁, htr_neg P₂ Q₂]
          linear_combination -((uNGen N a * (A * X)).trace * (uNGen N a * (X' * B)).trace) * Complex.I_sq
        rw [Finset.sum_congr rfl fun a _ => hterm a, uN_fierz_trace_mul]
        have htr : (A * X * (X' * B)).trace = (A * B).trace := by
          rw [Matrix.mul_assoc A X, ← Matrix.mul_assoc X X', hXX', Matrix.one_mul]
        rw [htr, hAB]
      · simp only [↓reduceIte, Int.cast_neg, Int.cast_one]
        have hterm (a : UNGenIdx N) : (P₁ * (X * (Complex.I • uNGen N a)) * Q₁).trace *
            (P₂ * (X * (Complex.I • uNGen N a)) * Q₂).trace =
            -((uNGen N a * (A * X)).trace * (uNGen N a * (B * X)).trace) := by
          rw [htr_pos P₁ Q₁, htr_pos P₂ Q₂]
          linear_combination ((uNGen N a * (A * X)).trace * (uNGen N a * (B * X)).trace) * Complex.I_sq
        rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_neg_distrib, uN_fierz_trace_mul]
        have htr : (A * X * (B * X)).trace = ((X * A) * (X * B)).trace := by
          calc (A * X * (B * X)).trace = (A * (X * B * X)).trace := by simp only [Matrix.mul_assoc]
            _ = ((X * B * X) * A).trace := Matrix.trace_mul_comm _ _
            _ = ((X * B) * (X * A)).trace := by simp only [Matrix.mul_assoc]
            _ = ((X * A) * (X * B)).trace := Matrix.trace_mul_comm _ _
        have hM : (wordEval U ((w₁[p] :: (w₁.drop (p.1 + 1) ++ w₁.take p.1)) ++ (w₂[q] :: (w₂.drop (q.1 + 1) ++ w₂.take q.1)))).1 =
            (X * A) * (X * B) := by
          have hp1 : stepEval U (w₁[p]) = U c := by unfold stepEval; rw [hpc, hbp]; rfl
          have hq1 : stepEval U (w₂[q]) = U c := by unfold stepEval; rw [hqc, hbq]; rfl
          rw [wordEval_append, wordEval_cons, wordEval_cons, hp1, hq1]; change (X * _) * (X * _) = _; rw [← hA, ← hB]
        rw [htr, ← hM]; ring
    · rw [if_neg (by tauto)]
      have hz (a : UNGenIdx N) : stepMatD1 N U c a (w₂[q]) = 0 := if_neg hqc
      simp only [hz, Matrix.zero_mul, Matrix.trace_zero, mul_zero, Finset.sum_const_zero]
  · rw [if_neg (by tauto)]
    have hz (a : UNGenIdx N) : stepMatD1 N U c a (w₁[p]) = 0 := if_neg hpc
    simp only [hz, Matrix.mul_zero, Matrix.trace_zero, zero_mul, Finset.sum_const_zero]

end
end SymmetryPhysics.YangMills2D.LevyMasterField
