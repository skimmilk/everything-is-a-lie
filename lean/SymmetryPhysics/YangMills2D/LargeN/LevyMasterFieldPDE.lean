/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.LevyMasterFieldLaplacian
import SymmetryPhysics.YangMills2D.LargeN.LevyMasterFieldInit

/-!
# Finite-`N` Multi-Face `U(N)`/`SU(N)` Loop Expectations and Exact PDE Hierarchy

Defines the finite-`N` multi-face `U(N)` and `SU(N)` heat-kernel loop expectations
`uNMultiWordExpect` and `suNMultiWordExpect` on `r` independent faces with areas `t : Fin r → ℝ`,
and proves:
1. `integral_pi_update_eq`: coordinate marginalization on product Haar spaces.
2. `hasDerivAt_uNMultiWordExpect_coord`: exact individual-face finite-`N` Makeenko–Migdal PDE
   `∂_{t_c} E_N(W; t) = planarSplitGen c (E_N(·; t)) W + (1/N²) nonPlanarMergeOp c (E_N(·; t)) W`.
3. `hasDerivAt_uNMultiWordExpect_ray`: exact finite-`N` radial ODE along `s ↦ s • t`.
-/

namespace SymmetryPhysics.YangMills2D.LevyMasterField

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.CompactLie SymmetryPhysics.Lie
open SymmetryPhysics.YangMills2D.CompactGroup SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.YangMills2D.AbelianContinuum
open SymmetryPhysics.YangMills2D.UNHeatEquation
open SymmetryPhysics.YangMills2D.BianeAllK

noncomputable section

/-! ### 1. Product Measures and Multi-Face Expectations -/

/-- Product Haar measure on `(CompactU N)^r`. -/
def uNProductMeasure (N r : ℕ) : Measure (Fin r → CompactU N) :=
  Measure.pi fun _ : Fin r => uNHaarMeasure N

/-- Product Haar measure on `(CompactSU N)^r`. -/
def suNProductMeasure (N r : ℕ) : Measure (Fin r → CompactSU N) :=
  Measure.pi fun _ : Fin r => suNHaarMeasure N

instance instIsProbUNProd (N r : ℕ) [NeZero N] : IsProbabilityMeasure (uNProductMeasure N r) := by
  unfold uNProductMeasure; infer_instance

instance instIsProbSUNProd (N r : ℕ) : IsProbabilityMeasure (suNProductMeasure N r) := by
  unfold suNProductMeasure; infer_instance

/-- Normalized trace `(1 / N) Tr(wordEval U w)` for `SU(N)` face holonomies `U : Fin r → CompactSU N`. -/
def suNWordTrace (N : ℕ) {r : ℕ} (w : FaceWord r) (U : Fin r → CompactSU N) : ℂ :=
  (1 / (N : ℂ)) * (wordEval U w).1.trace

/-- Multi-word product `∏_i (1 / N) Tr(wordEval U w_i)` for `SU(N)` face holonomies. -/
def suNMultiWord (N : ℕ) {r D : ℕ} (W : WordConfig r D) (U : Fin r → CompactSU N) : ℂ :=
  (W.words.map fun w => suNWordTrace N w U).prod

/-- Total winding number of a word configuration `W` around face `c`. -/
def totalWinding {r D : ℕ} (c : Fin r) (W : WordConfig r D) : ℤ :=
  ∑ i : Fin W.words.length, wordWinding c (W.words[i])

/-- Finite-`N` `'t Hooft`-scaled (`A_c = t_c / N`) continuum `U(N)` multi-word expectation on `r` faces. -/
def uNMultiWordExpect (N : ℕ) {r D : ℕ} (W : WordConfig r D) (t : Fin r → ℝ) : ℂ :=
  if ∀ c : Fin r, 0 < t c then
    ∫ U : Fin r → CompactU N,
      (∏ c : Fin r, uNHeatKernel N (t c / (N : ℝ)) (U c)) * uNMultiWord N W U ∂(uNProductMeasure N r)
  else 1

/-- Finite-`N` `'t Hooft`-scaled (`A_c = t_c / N`) continuum `SU(N)` multi-word expectation on `r` faces. -/
def suNMultiWordExpect (N : ℕ) {r D : ℕ} (W : WordConfig r D) (t : Fin r → ℝ) : ℂ :=
  if h2 : 2 ≤ N then
    if ∀ c : Fin r, 0 < t c then
      ∫ U : Fin r → CompactSU N,
        (∏ c : Fin r, heatKernelG (suNYM2DSystem N h2) (t c / (N : ℝ)) (U c)) *
          suNMultiWord N W U ∂(suNProductMeasure N r)
    else 1
  else 0

lemma continuous_suNWordTrace {N r : ℕ} (w : FaceWord r) : Continuous (suNWordTrace N w) := by
  have hval : Continuous fun U : CompactSU N => U.1 := continuous_subtype_val
  have hev : Continuous fun U : Fin r → CompactSU N => (wordEval U w).1 := by
    induction w with
    | nil => exact continuous_const
    | cons s w ih =>
      simp only [wordEval_cons]
      have hs : Continuous fun U : Fin r → CompactSU N => (stepEval U s).1 := by
        unfold stepEval; cases hb : s.2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hval.comp (continuous_inv.comp (continuous_apply s.1))
        · simp only [↓reduceIte]
          exact hval.comp (continuous_apply s.1)
      exact hs.mul ih
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp hev))

lemma continuous_suNMultiWord {N r D : ℕ} (W : WordConfig r D) : Continuous (suNMultiWord N W) :=
  continuous_list_map_prod W.words (suNWordTrace N) fun w _ => continuous_suNWordTrace w

lemma uNMultiWord_one {N : ℕ} (hN : 1 ≤ N) {r D : ℕ} (W : WordConfig r D) :
    uNMultiWord N W (fun _ => (1 : CompactU N)) = 1 := by
  have hw (w : FaceWord r) : uNWordTrace N w (fun _ => (1 : CompactU N)) = 1 := by
    have hev : wordEval (fun _ : Fin r => (1 : CompactU N)) w = 1 := by
      induction w with
      | nil => rfl
      | cons s w ih =>
        rw [wordEval_cons, ih, mul_one]; unfold stepEval; cases s.2 <;> simp
    unfold uNWordTrace; rw [hev]
    change (1 / (N : ℂ)) * (1 : Matrix (Fin N) (Fin N) ℂ).trace = 1
    rw [Matrix.trace_one, Fintype.card_fin]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  unfold uNMultiWord; simp_rw [hw]; exact List.prod_eq_one fun x hx => by
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl

/-! ### 2. Coordinate Marginalization and Exact Finite-`N` PDE -/

/-- Integrating a continuous function on `Fin r → α` against a product probability measure equals
integrating out coordinate `c` first and then integrating over the remaining coordinates. -/
theorem integral_pi_update_eq {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] [Nonempty α]
    (ν : Measure α) [IsProbabilityMeasure ν] {r : ℕ} (c : Fin r)
    {f : (Fin r → α) → ℂ} (hf : Continuous f) :
    ∫ U : Fin r → α, f U ∂(Measure.pi fun _ : Fin r => ν) =
      ∫ U : Fin r → α, (∫ X : α, f (Function.update U c X) ∂ν) ∂(Measure.pi fun _ : Fin r => ν) := by
  cases r with
  | zero => exact c.elim0
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) c
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) c
    have hsymm (U : Fin (n + 1) → α) (X : α) : e.symm (X, (e U).2) = Function.update U c X := by
      funext i; by_cases hi : i = c
      · subst hi; simp [e]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simp [e]; rfl
    have hcont_symm : Continuous (fun p : α × (Fin n → α) => f (e.symm p)) :=
      hf.comp (continuous_pi fun i => by
        by_cases hi : i = c
        · subst hi; have h1 : (fun p : α × (Fin n → α) => e.symm p i) = Prod.fst := funext fun p => by simp [e]
          rw [h1]; exact continuous_fst
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          have h1 : (fun p : α × (Fin n → α) => e.symm p (c.succAbove j)) = fun p => p.2 j :=
            funext fun p => by simp [e]
          rw [h1]; exact (continuous_apply j).comp continuous_snd)
    have hint_prod : Integrable (fun p : α × (Fin n → α) => f (e.symm p))
        (ν.prod (Measure.pi fun _ : Fin n => ν)) :=
      hcont_symm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlhs : ∫ U : Fin (n + 1) → α, f U ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
        ∫ y : Fin n → α, (∫ X : α, f (e.symm (X, y)) ∂ν) ∂(Measure.pi fun _ : Fin n => ν) := by
      have h1 : ∫ U : Fin (n + 1) → α, f U ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
          ∫ U : Fin (n + 1) → α, (fun p => f (e.symm p)) (e U) ∂(Measure.pi fun _ : Fin (n + 1) => ν) :=
        integral_congr_ae (Filter.Eventually.of_forall fun U => by simp)
      rw [h1, hmp.integral_comp' (g := fun p => f (e.symm p)), integral_prod_symm _ hint_prod]
    have hrhs : ∫ U : Fin (n + 1) → α, (∫ X : α, f (Function.update U c X) ∂ν)
          ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
        ∫ y : Fin n → α, (∫ X : α, f (e.symm (X, y)) ∂ν) ∂(Measure.pi fun _ : Fin n => ν) := by
      have h1 : ∫ U : Fin (n + 1) → α, (∫ X : α, f (Function.update U c X) ∂ν)
            ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
          ∫ U : Fin (n + 1) → α, (fun p : α × (Fin n → α) => (1 : ℂ) * (∫ X : α, f (e.symm (X, p.2)) ∂ν)) (e U)
            ∂(Measure.pi fun _ : Fin (n + 1) => ν) :=
        integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only [one_mul, hsymm])
      rw [h1, hmp.integral_comp' (g := fun p => (1 : ℂ) * (∫ X : α, f (e.symm (X, p.2)) ∂ν)),
        integral_prod_mul (f := fun _ : α => (1 : ℂ)) (g := fun y : Fin n → α => ∫ X : α, f (e.symm (X, y)) ∂ν)]
      simp
    rw [hlhs, hrhs]

private lemma integrable_mul_planarSplitGen {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r D : ℕ} (c : Fin r) (K : α → ℂ) (F : WordConfig r D → α → ℂ)
    (hF : ∀ W' : WordConfig r D, Integrable (fun x => K x * F W' x) μ) (W : WordConfig r D) :
    Integrable (fun x => K x * planarSplitGen c (fun W' => F W' x) W) μ ∧
    ∫ x, K x * planarSplitGen c (fun W' => F W' x) W ∂μ =
      planarSplitGen c (fun W' => ∫ x, K x * F W' x ∂μ) W := by
  have hrew : (fun x => K x * planarSplitGen c (fun W' => F W' x) W) =
      fun x => ∑ idx : Fin W.words.length,
        (-((wordCount c (W.words[idx]) : ℂ) / 2) * (K x * F W x) +
        ∑ p : Fin (W.words[idx]).length, ∑ q : Fin (W.words[idx]).length,
          if h : p < q ∧ ((W.words[idx])[p]).1 = c ∧ ((W.words[idx])[q]).1 = c then
            (splitSign ((W.words[idx])[p]).2 ((W.words[idx])[q]).2 : ℂ) * (K x * F (splitConfig W idx p q h.1) x)
          else 0) := funext fun x => by
    unfold planarSplitGen; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ => ?_
    rw [mul_add, Finset.mul_sum]; congr 1; · ring
    refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_; split_ifs <;> ring
  have hint_q (idx : Fin W.words.length) (p : Fin (W.words[idx]).length) (q : Fin (W.words[idx]).length) :
      Integrable (fun x => if h : p < q ∧ ((W.words[idx])[p]).1 = c ∧ ((W.words[idx])[q]).1 = c then
        (splitSign ((W.words[idx])[p]).2 ((W.words[idx])[q]).2 : ℂ) * (K x * F (splitConfig W idx p q h.1) x)
      else 0) μ := by
    split_ifs; · exact (hF _).const_mul _
    · exact integrable_zero _ _ _
  have hint_idx (idx : Fin W.words.length) :
      Integrable (fun x => -((wordCount c (W.words[idx]) : ℂ) / 2) * (K x * F W x) +
        ∑ p : Fin (W.words[idx]).length, ∑ q : Fin (W.words[idx]).length,
          if h : p < q ∧ ((W.words[idx])[p]).1 = c ∧ ((W.words[idx])[q]).1 = c then
            (splitSign ((W.words[idx])[p]).2 ((W.words[idx])[q]).2 : ℂ) * (K x * F (splitConfig W idx p q h.1) x)
          else 0) μ :=
    ((hF W).const_mul _).add (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint_q idx p q)
  refine ⟨hrew ▸ integrable_finsetSum _ fun idx _ => hint_idx idx, ?_⟩
  rw [hrew, integral_finsetSum _ fun idx _ => hint_idx idx]; unfold planarSplitGen
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [integral_add ((hF W).const_mul _) (integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint_q idx p q),
    integral_const_mul, integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint_q idx p q]
  congr 1; refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => hint_q idx p q]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : p < q ∧ ((W.words[idx])[p]).1 = c ∧ ((W.words[idx])[q]).1 = c
  · simp_rw [dif_pos h]; rw [integral_const_mul]
  · simp_rw [dif_neg h]; rw [integral_zero]

private lemma integrable_mul_nonPlanarMergeOp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r D : ℕ} (c : Fin r) (K : α → ℂ) (F : WordConfig r D → α → ℂ)
    (hF : ∀ W' : WordConfig r D, Integrable (fun x => K x * F W' x) μ) (W : WordConfig r D) :
    Integrable (fun x => K x * nonPlanarMergeOp c (fun W' => F W' x) W) μ ∧
    ∫ x, K x * nonPlanarMergeOp c (fun W' => F W' x) W ∂μ =
      nonPlanarMergeOp c (fun W' => ∫ x, K x * F W' x ∂μ) W := by
  have hrew : (fun x => K x * nonPlanarMergeOp c (fun W' => F W' x) W) =
      fun x => ∑ i : Fin W.words.length, ∑ j : Fin W.words.length,
        if hij : i ≠ j then ∑ p : Fin (W.words[i]).length, ∑ q : Fin (W.words[j]).length,
          if ((W.words[i])[p]).1 = c ∧ ((W.words[j])[q]).1 = c then
            ((splitSign ((W.words[i])[p]).2 ((W.words[j])[q]).2 : ℂ) / 2) * (K x * F (mergeConfig W hij p q) x)
          else 0 else 0 := funext fun x => by
    unfold nonPlanarMergeOp; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · rw [dif_pos hij, dif_pos hij, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_; split_ifs <;> ring
    · rw [dif_neg hij, dif_neg hij, mul_zero]
  have hint_j (i j : Fin W.words.length) :
      Integrable (fun x => if hij : i ≠ j then ∑ p : Fin (W.words[i]).length, ∑ q : Fin (W.words[j]).length,
        if ((W.words[i])[p]).1 = c ∧ ((W.words[j])[q]).1 = c then
          ((splitSign ((W.words[i])[p]).2 ((W.words[j])[q]).2 : ℂ) / 2) * (K x * F (mergeConfig W hij p q) x)
        else 0 else 0) μ := by
    split_ifs
    · refine integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => ?_
      split_ifs; · exact (hF _).const_mul _
      · exact integrable_zero _ _ _
    · exact integrable_zero _ _ _
  refine ⟨hrew ▸ integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_j i j, ?_⟩
  rw [hrew, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_j i j]; unfold nonPlanarMergeOp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint_j i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i ≠ j
  · simp_rw [dif_pos hij]
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => by
      split_ifs; exact (hF _).const_mul _; exact integrable_zero _ _ _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun q _ => by split_ifs; exact (hF _).const_mul _; exact integrable_zero _ _ _]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hc : ((W.words[i])[p]).1 = c ∧ ((W.words[j])[q]).1 = c
    · simp_rw [if_pos hc]; rw [integral_const_mul]
    · simp_rw [if_neg hc]; rw [integral_zero]
  · simp_rw [dif_neg hij]; rw [integral_zero]

private lemma integral_laplacian_coord_inner {N : ℕ} (hN : 1 ≤ N) {r D : ℕ} (W : WordConfig r D)
    {t : Fin r → ℝ} (ht : ∀ i : Fin r, 0 < t i) (c : Fin r) (U : Fin r → CompactU N) :
    ∫ X : CompactU N,
        (∏ i ∈ Finset.univ.erase c, uNHeatKernel N (t i / (N : ℝ)) (Function.update U c X i)) *
          ((1 / (N : ℂ)) * uNGroupLaplacian N (uNHeatKernel N (t c / (N : ℝ))) (Function.update U c X c)) *
          uNMultiWord N W (Function.update U c X) ∂(uNHaarMeasure N) =
      ∫ X : CompactU N,
        (∏ i : Fin r, uNHeatKernel N (t i / (N : ℝ)) (Function.update U c X i)) *
          (planarSplitGen c (fun W' => uNMultiWord N W' (Function.update U c X)) W +
            (1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => uNMultiWord N W' (Function.update U c X)) W)
        ∂(uNHaarMeasure N) := by
  have : NeZero N := ⟨by omega⟩
  have hAc : 0 < t c / (N : ℝ) := div_pos (ht c) (by positivity)
  have herase (X : CompactU N) :
      ∏ i ∈ Finset.univ.erase c, uNHeatKernel N (t i / (N : ℝ)) (Function.update U c X i) =
        ∏ i ∈ Finset.univ.erase c, uNHeatKernel N (t i / (N : ℝ)) (U i) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hlhs : (fun X : CompactU N =>
        (∏ i ∈ Finset.univ.erase c, uNHeatKernel N (t i / (N : ℝ)) (Function.update U c X i)) *
          ((1 / (N : ℂ)) * uNGroupLaplacian N (uNHeatKernel N (t c / (N : ℝ))) (Function.update U c X c)) *
          uNMultiWord N W (Function.update U c X)) =
      fun X => ((∏ i ∈ Finset.univ.erase c, uNHeatKernel N (t i / (N : ℝ)) (U i)) * (1 / (N : ℂ))) *
        (uNGroupLaplacian N (uNHeatKernel N (t c / (N : ℝ))) X * uNMultiWord N W (Function.update U c X)) :=
    funext fun X => by rw [herase X, Function.update_self]; ring
  rw [hlhs, integral_const_mul]
  have hibp : ∫ X : CompactU N, uNGroupLaplacian N (uNHeatKernel N (t c / (N : ℝ))) X *
        uNMultiWord N W (Function.update U c X) ∂(uNHaarMeasure N) =
      ∫ X : CompactU N, uNHeatKernel N (t c / (N : ℝ)) X *
        uNGroupLaplacian N (fun Y => uNMultiWord N W (Function.update U c Y)) X ∂(uNHaarMeasure N) :=
    integral_uNGroupLaplacian_mul (continuous_uNHeatKernel hN hAc)
      ((continuous_uNMultiWord W).comp (continuous_update_compactU U c))
      (fun a => uNLeftDeriv N a (uNHeatKernel N (t c / (N : ℝ))))
      (fun a => uNLeftDeriv N a (uNLeftDeriv N a (uNHeatKernel N (t c / (N : ℝ)))))
      (fun a => uNMultiWordD1 N W U c a) (fun a => uNMultiWordD2 N W U c a)
      (fun a => (uN_heatKernel_smooth_derivs hN hAc a).1) (fun a => (uN_heatKernel_smooth_derivs hN hAc a).2.1)
      (fun a => (uNMultiWord_smooth_derivs N W U c a).1) (fun a => (uNMultiWord_smooth_derivs N W U c a).2.1)
      (fun a => (uN_heatKernel_smooth_derivs hN hAc a).2.2.1) (fun a => (uN_heatKernel_smooth_derivs hN hAc a).2.2.2)
      (fun a => (uNMultiWord_smooth_derivs N W U c a).2.2.1) (fun a => (uNMultiWord_smooth_derivs N W U c a).2.2.2)
  rw [hibp, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  have hlap := uNGroupLaplacian_uNMultiWord hN W c (Function.update U c X)
  have hup : (fun Y => uNMultiWord N W (Function.update (Function.update U c X) c Y)) =
      fun Y => uNMultiWord N W (Function.update U c Y) := funext fun Y => by simp
  rw [hup, Function.update_self] at hlap
  have hfull : ∏ i : Fin r, uNHeatKernel N (t i / (N : ℝ)) (Function.update U c X i) =
      uNHeatKernel N (t c / (N : ℝ)) X * ∏ i ∈ Finset.univ.erase c, uNHeatKernel N (t i / (N : ℝ)) (U i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c), Function.update_self, herase X]
  dsimp only; rw [hfull]; calc
    ((∏ i ∈ Finset.univ.erase c, uNHeatKernel N (t i / (N : ℝ)) (U i)) * (1 / (N : ℂ))) *
        (uNHeatKernel N (t c / (N : ℝ)) X * uNGroupLaplacian N (fun Y => uNMultiWord N W (Function.update U c Y)) X)
      = (uNHeatKernel N (t c / (N : ℝ)) X * ∏ i ∈ Finset.univ.erase c, uNHeatKernel N (t i / (N : ℝ)) (U i)) *
        ((1 / (N : ℂ)) * uNGroupLaplacian N (fun Y => uNMultiWord N W (Function.update U c Y)) X) := by ring
    _ = _ := by rw [hlap]

private lemma continuous_planarSplitGen_uNMultiWord (N : ℕ) {r D : ℕ} (c : Fin r) (W : WordConfig r D) :
    Continuous fun U : Fin r → CompactU N => planarSplitGen c (fun W' => uNMultiWord N W' U) W := by
  unfold planarSplitGen
  refine continuous_finsetSum _ fun idx _ => (continuous_const.mul (continuous_uNMultiWord W)).add
    (continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_)
  split_ifs; · exact continuous_const.mul (continuous_uNMultiWord _)
  · exact continuous_const

private lemma continuous_nonPlanarMergeOp_uNMultiWord (N : ℕ) {r D : ℕ} (c : Fin r) (W : WordConfig r D) :
    Continuous fun U : Fin r → CompactU N => nonPlanarMergeOp c (fun W' => uNMultiWord N W' U) W := by
  unfold nonPlanarMergeOp
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split_ifs
  · refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
    split_ifs; · exact continuous_const.mul (continuous_uNMultiWord _)
    · exact continuous_const
  · exact continuous_const

private lemma integral_uNProd_update_eq {N : ℕ} (hN : 1 ≤ N) {r : ℕ} (c : Fin r)
    {f : (Fin r → CompactU N) → ℂ} (hf : Continuous f) :
    ∫ U : Fin r → CompactU N, f U ∂(uNProductMeasure N r) =
      ∫ U : Fin r → CompactU N, (∫ X : CompactU N, f (Function.update U c X) ∂(uNHaarMeasure N))
        ∂(uNProductMeasure N r) := by
  have : NeZero N := ⟨by omega⟩
  exact integral_pi_update_eq (uNHaarMeasure N) c hf

private lemma integral_laplacian_coord_ibp {N : ℕ} (hN : 1 ≤ N) {r D : ℕ} (W : WordConfig r D)
    {t : Fin r → ℝ} (ht : ∀ i : Fin r, 0 < t i) (c : Fin r) :
    ∫ U : Fin r → CompactU N,
        (∏ i ∈ Finset.univ.erase c, uNHeatKernel N (t i / (N : ℝ)) (U i)) *
          ((1 / (N : ℂ)) * uNGroupLaplacian N (uNHeatKernel N (t c / (N : ℝ))) (U c)) *
          uNMultiWord N W U ∂(uNProductMeasure N r) =
      ∫ U : Fin r → CompactU N,
        (∏ i : Fin r, uNHeatKernel N (t i / (N : ℝ)) (U i)) *
          (planarSplitGen c (fun W' => uNMultiWord N W' U) W +
            (1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => uNMultiWord N W' U) W)
        ∂(uNProductMeasure N r) := by
  have hAc : 0 < t c / (N : ℝ) := div_pos (ht c) (by positivity)
  have hc_lap : Continuous (uNGroupLaplacian N (uNHeatKernel N (t c / (N : ℝ)))) :=
    continuous_finsetSum _ fun a _ => (uN_heatKernel_smooth_derivs hN hAc a).2.1
  have hc_prod : Continuous fun U : Fin r → CompactU N =>
      ∏ i ∈ Finset.univ.erase c, uNHeatKernel N (t i / (N : ℝ)) (U i) :=
    continuous_finsetProd _ fun i _ => (continuous_uNHeatKernel hN (div_pos (ht i) (by positivity))).comp (continuous_apply i)
  have hc_f : Continuous fun U : Fin r → CompactU N =>
      (∏ i ∈ Finset.univ.erase c, uNHeatKernel N (t i / (N : ℝ)) (U i)) *
        ((1 / (N : ℂ)) * uNGroupLaplacian N (uNHeatKernel N (t c / (N : ℝ))) (U c)) * uNMultiWord N W U :=
    (hc_prod.mul (continuous_const.mul (hc_lap.comp (continuous_apply c)))).mul (continuous_uNMultiWord W)
  have hcK : Continuous fun U : Fin r → CompactU N => ∏ i : Fin r, uNHeatKernel N (t i / (N : ℝ)) (U i) :=
    continuous_finsetProd _ fun i _ => (continuous_uNHeatKernel hN (div_pos (ht i) (by positivity))).comp (continuous_apply i)
  have hc_rhs : Continuous fun U : Fin r → CompactU N =>
      (∏ i : Fin r, uNHeatKernel N (t i / (N : ℝ)) (U i)) *
        (planarSplitGen c (fun W' => uNMultiWord N W' U) W +
          (1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => uNMultiWord N W' U) W) :=
    hcK.mul ((continuous_planarSplitGen_uNMultiWord N c W).add (continuous_const.mul (continuous_nonPlanarMergeOp_uNMultiWord N c W)))
  rw [integral_uNProd_update_eq hN c hc_f,
    integral_congr_ae (Filter.Eventually.of_forall (integral_laplacian_coord_inner hN W ht c)),
    ← integral_uNProd_update_eq hN c hc_rhs]

private lemma integrable_mul_split_plus_merge {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r D : ℕ} (c : Fin r) (coeff : ℂ) (K : α → ℂ) (F : WordConfig r D → α → ℂ)
    (hF : ∀ W' : WordConfig r D, Integrable (fun x => K x * F W' x) μ) (W : WordConfig r D) :
    ∫ x, K x * (planarSplitGen c (fun W' => F W' x) W + coeff * nonPlanarMergeOp c (fun W' => F W' x) W) ∂μ =
      planarSplitGen c (fun W' => ∫ x, K x * F W' x ∂μ) W +
        coeff * nonPlanarMergeOp c (fun W' => ∫ x, K x * F W' x ∂μ) W := by
  have hS := integrable_mul_planarSplitGen c K F hF W
  have hM := integrable_mul_nonPlanarMergeOp c K F hF W
  have hrew : ∫ x, K x * (planarSplitGen c (fun W' => F W' x) W + coeff * nonPlanarMergeOp c (fun W' => F W' x) W) ∂μ =
      ∫ x, (K x * planarSplitGen c (fun W' => F W' x) W + coeff * (K x * nonPlanarMergeOp c (fun W' => F W' x) W)) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [mul_add, mul_left_comm])
  rw [hrew, integral_add hS.1 (hM.1.const_mul _), integral_const_mul, hS.2, hM.2]

private lemma integrable_uNProductMeasure_of_continuous {N : ℕ} (hN : 1 ≤ N) {r : ℕ}
    {f : (Fin r → CompactU N) → ℂ} (hf : Continuous f) : Integrable f (uNProductMeasure N r) := by
  have : NeZero N := ⟨by omega⟩
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_laplacian_coord_eq {N : ℕ} (hN : 1 ≤ N) {r D : ℕ} (W : WordConfig r D)
    {t : Fin r → ℝ} (ht : ∀ i : Fin r, 0 < t i) (c : Fin r) :
    ∫ U : Fin r → CompactU N,
        (∏ i ∈ Finset.univ.erase c, uNHeatKernel N (t i / (N : ℝ)) (U i)) *
          ((1 / (N : ℂ)) * uNGroupLaplacian N (uNHeatKernel N (t c / (N : ℝ))) (U c)) *
          uNMultiWord N W U ∂(uNProductMeasure N r) =
      planarSplitGen c (fun W' => uNMultiWordExpect N W' t) W +
        (1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => uNMultiWordExpect N W' t) W := by
  have hcK : Continuous fun U : Fin r → CompactU N => ∏ i : Fin r, uNHeatKernel N (t i / (N : ℝ)) (U i) :=
    continuous_finsetProd _ fun i _ => (continuous_uNHeatKernel hN (div_pos (ht i) (by positivity))).comp (continuous_apply i)
  have hint_cfg (W' : WordConfig r D) : Integrable (fun U : Fin r → CompactU N =>
      (∏ i : Fin r, uNHeatKernel N (t i / (N : ℝ)) (U i)) * uNMultiWord N W' U) (uNProductMeasure N r) :=
    integrable_uNProductMeasure_of_continuous hN (hcK.mul (continuous_uNMultiWord W'))
  have hfun : (fun W' : WordConfig r D => ∫ U : Fin r → CompactU N,
      (∏ i : Fin r, uNHeatKernel N (t i / (N : ℝ)) (U i)) * uNMultiWord N W' U ∂(uNProductMeasure N r)) =
      fun W' => uNMultiWordExpect N W' t := funext fun W' => by simp [uNMultiWordExpect, ht]
  have hstep1 := integral_laplacian_coord_ibp hN W ht c
  have hstep2 := integrable_mul_split_plus_merge c (1 / (N : ℂ) ^ 2)
    (fun U : Fin r → CompactU N => ∏ i : Fin r, uNHeatKernel N (t i / (N : ℝ)) (U i))
    (fun W' U => uNMultiWord N W' U) hint_cfg W
  exact hstep1.trans (hstep2.trans (by rw [hfun]))

/-- **Exact Finite-`N` Multi-Face `U(N)` Makeenko–Migdal Area-Differential Equation:**
for every face `c : Fin r` and positive face areas `t`,
`∂_{t_c} E_N(W; t) = planarSplitGen c (E_N(·; t)) W + (1/N²) nonPlanarMergeOp c (E_N(·; t)) W`. -/
theorem hasDerivAt_uNMultiWordExpect_coord {N : ℕ} (hN : 1 ≤ N) {r D : ℕ} (W : WordConfig r D)
    {t : Fin r → ℝ} (ht : ∀ i : Fin r, 0 < t i) (c : Fin r) :
    HasDerivAt (fun a => uNMultiWordExpect N W (Function.update t c a))
      (planarSplitGen c (fun W' => uNMultiWordExpect N W' t) W +
        (1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => uNMultiWordExpect N W' t) W) (t c) := by
  have : NeZero N := ⟨by omega⟩
  have hAc : 0 < t c / (N : ℝ) := div_pos (ht c) (by positivity)
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let rest (U : Fin r → CompactU N) : ℂ :=
    (∏ i ∈ Finset.univ.erase c, uNHeatKernel N (t i / (N : ℝ)) (U i)) * uNMultiWord N W U
  have hrest_cont : Continuous rest :=
    (continuous_finsetProd _ fun i _ =>
      (continuous_uNHeatKernel hN (div_pos (ht i) hNpos)).comp (continuous_apply i)).mul
      (continuous_uNMultiWord W)
  obtain ⟨M, hM⟩ := uN_heatKernel_laplacian_norm_le hN (half_pos hAc)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hrest_cont.continuousOn
  have hd_A : HasDerivAt (fun A => ∫ U : Fin r → CompactU N, uNHeatKernel N A (U c) * rest U ∂(uNProductMeasure N r))
      (∫ U : Fin r → CompactU N, uNGroupLaplacian N (uNHeatKernel N (t c / (N : ℝ))) (U c) * rest U ∂(uNProductMeasure N r))
      (t c / (N : ℝ)) :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (t c / (N : ℝ)) (half_pos hAc))
      (Filter.eventually_of_mem (Ioi_mem_nhds hAc) fun s hs =>
        (((continuous_uNHeatKernel hN hs).comp (continuous_apply c)).mul hrest_cont).aestronglyMeasurable)
      ((((continuous_uNHeatKernel hN hAc).comp (continuous_apply c)).mul hrest_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((((continuous_finsetSum _ fun a _ => (uN_heatKernel_smooth_derivs hN hAc a).2.1).comp (continuous_apply c)).mul
        hrest_cont).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun U s hs => by
        rw [norm_mul]; exact mul_le_mul ((hM s (by linarith [(abs_lt.mp (Metric.mem_ball.mp hs)).1]) (U c)).trans (le_max_left _ _))
          ((hB U (Set.mem_univ U)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
      (integrable_const (μ := uNProductMeasure N r) (max M 0 * max B 0))
      (Filter.Eventually.of_forall fun U s hs =>
        (hasDerivAt_uN_heatKernel_eq_laplacian hN (by linarith [(abs_lt.mp (Metric.mem_ball.mp hs)).1]) (U c)).mul_const (rest U))).2
  have hd_tc : HasDerivAt (fun a => ∫ U : Fin r → CompactU N, uNHeatKernel N (a / (N : ℝ)) (U c) * rest U ∂(uNProductMeasure N r))
      ((1 / (N : ℂ)) * ∫ U : Fin r → CompactU N, uNGroupLaplacian N (uNHeatKernel N (t c / (N : ℝ))) (U c) * rest U ∂(uNProductMeasure N r))
      (t c) := by
    change HasDerivAt ((fun A => ∫ U, uNHeatKernel N A (U c) * rest U ∂(uNProductMeasure N r)) ∘ (fun a => id a / (N : ℝ))) _ (t c)
    exact (hd_A.scomp (t c) ((hasDerivAt_id (t c)).div_const (N : ℝ))).congr_deriv (by
      change ((1 / (N : ℝ) : ℝ) : ℂ) * _ = _; push_cast; rfl)
  refine (hd_tc.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds (ht c)) fun a ha => ?_)).congr_deriv ?_
  · have hta : ∀ i : Fin r, 0 < Function.update t c a i := fun i => by
      by_cases hi : i = c; · subst hi; simpa using ha
      · rw [Function.update_of_ne hi]; exact ht i
    simp only [uNMultiWordExpect, if_pos hta]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only [rest]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c), Function.update_self]
    have her : ∏ i ∈ Finset.univ.erase c, uNHeatKernel N (Function.update t c a i / (N : ℝ)) (U i) =
        ∏ i ∈ Finset.univ.erase c, uNHeatKernel N (t i / (N : ℝ)) (U i) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [her]; ring
  · rw [← integral_const_mul, ← integral_laplacian_coord_eq hN W ht c]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only [rest]; ring)

private lemma uN_heatKernel_norm_le_Icc {N : ℕ} (hN : 1 ≤ N) {A₀ A₁ : ℝ} (hA₀ : 0 < A₀) (h01 : A₀ ≤ A₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A ∈ Set.Icc A₀ A₁, ∀ X : CompactU N, ‖uNHeatKernel N A X‖ ≤ K := by
  obtain ⟨M, hM⟩ := uN_heatKernel_laplacian_norm_le hN hA₀
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_uNHeatKernel hN hA₀).continuousOn
  refine ⟨max B₀ 0 + max M 0 * (A₁ - A₀), add_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr h01)),
    fun A hA X => ?_⟩
  have hdiff : ∀ B ∈ Set.Icc A₀ A₁, HasDerivWithinAt (fun x => uNHeatKernel N x X)
      (uNGroupLaplacian N (uNHeatKernel N B) X) (Set.Icc A₀ A₁) B := fun B hB =>
    (hasDerivAt_uN_heatKernel_eq_laplacian hN (lt_of_lt_of_le hA₀ hB.1) X).hasDerivWithinAt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := max M 0)
    (fun B hB => hdiff B hB) (fun B hB => (hM B hB.1 X).trans (le_max_left M 0))
    (convex_Icc A₀ A₁) ⟨le_rfl, h01⟩ hA
  have hdist : ‖A - A₀‖ ≤ A₁ - A₀ := by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hA.1)]; linarith [hA.2]
  have hsub : ‖uNHeatKernel N A X‖ - ‖uNHeatKernel N A₀ X‖ ≤ ‖uNHeatKernel N A X - uNHeatKernel N A₀ X‖ :=
    norm_sub_norm_le _ _
  have h1 : ‖uNHeatKernel N A₀ X‖ ≤ max B₀ 0 := (hB₀ X (Set.mem_univ X)).trans (le_max_left _ _)
  have h2 : max M 0 * ‖A - A₀‖ ≤ max M 0 * (A₁ - A₀) :=
    mul_le_mul_of_nonneg_left hdist (le_max_right _ _)
  linarith

/-- **Exact Finite-`N` Radial ODE along `s ↦ s • t` (`s > 0`, `∀ c, 0 < t c`):** -/
theorem hasDerivAt_uNMultiWordExpect_ray {N : ℕ} (hN : 1 ≤ N) {r D : ℕ} (W : WordConfig r D)
    {t : Fin r → ℝ} (ht : ∀ c : Fin r, 0 < t c) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun σ => uNMultiWordExpect N W (σ • t))
      (∑ c : Fin r, (t c : ℂ) * (planarSplitGen c (fun W' => uNMultiWordExpect N W' (s • t)) W +
        (1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => uNMultiWordExpect N W' (s • t)) W)) s := by
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hst : ∀ c : Fin r, 0 < (s • t) c := fun c => mul_pos hs (ht c)
  have hK_deriv (c : Fin r) (U : Fin r → CompactU N) {σ : ℝ} (hσ : 0 < σ) :
      HasDerivAt (fun x => uNHeatKernel N (x * t c / (N : ℝ)) (U c))
        (((t c / (N : ℝ) : ℝ) : ℂ) * uNGroupLaplacian N (uNHeatKernel N (σ * t c / (N : ℝ))) (U c)) σ := by
    have hA : 0 < σ * t c / (N : ℝ) := div_pos (mul_pos hσ (ht c)) hNpos
    have h1 := hasDerivAt_uN_heatKernel_eq_laplacian hN hA (U c)
    have h2 : HasDerivAt (fun x => x * t c / (N : ℝ)) (t c / (N : ℝ)) σ := by
      simpa using ((hasDerivAt_id σ).mul_const (t c)).div_const (N : ℝ)
    exact h1.scomp σ h2
  have hprod_deriv (U : Fin r → CompactU N) {σ : ℝ} (hσ : 0 < σ) :
      HasDerivAt (fun x => (∏ c : Fin r, uNHeatKernel N (x * t c / (N : ℝ)) (U c)) * uNMultiWord N W U)
        ((∑ c : Fin r, (∏ i ∈ Finset.univ.erase c, uNHeatKernel N (σ * t i / (N : ℝ)) (U i)) *
          (((t c / (N : ℝ) : ℝ) : ℂ) * uNGroupLaplacian N (uNHeatKernel N (σ * t c / (N : ℝ))) (U c))) *
          uNMultiWord N W U) σ := by
    have hp := HasDerivAt.finsetProd (u := Finset.univ) fun c _ => hK_deriv c U hσ
    simpa only [Finset.prod_apply, smul_eq_mul] using hp.mul_const (uNMultiWord N W U)
  obtain ⟨Bw, hBw⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_uNMultiWord W).continuousOn
  have hbound_c (c : Fin r) : ∃ B_c : ℝ, 0 ≤ B_c ∧ ∀ U : Fin r → CompactU N, ∀ σ ∈ Metric.ball s (s / 2),
      ‖(∏ i ∈ Finset.univ.erase c, uNHeatKernel N (σ * t i / (N : ℝ)) (U i)) *
        (((t c / (N : ℝ) : ℝ) : ℂ) * uNGroupLaplacian N (uNHeatKernel N (σ * t c / (N : ℝ))) (U c)) *
        uNMultiWord N W U‖ ≤ B_c := by
    have htc0 : 0 < (s / 2) * t c / (N : ℝ) := div_pos (mul_pos (half_pos hs) (ht c)) hNpos
    obtain ⟨M_c, hM_c⟩ := uN_heatKernel_laplacian_norm_le hN htc0
    have hK_ex (i : Fin r) : ∃ K_i : ℝ, 0 ≤ K_i ∧ ∀ σ ∈ Metric.ball s (s / 2), ∀ X : CompactU N,
        ‖uNHeatKernel N (σ * t i / (N : ℝ)) X‖ ≤ K_i := by
      have hA₀ : 0 < (s / 2) * t i / (N : ℝ) := div_pos (mul_pos (half_pos hs) (ht i)) hNpos
      have h01 : (s / 2) * t i / (N : ℝ) ≤ (3 * s / 2) * t i / (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (ht i).le) hNpos.le
      obtain ⟨K_i, hKi0, hKi⟩ := uN_heatKernel_norm_le_Icc hN hA₀ h01
      refine ⟨K_i, hKi0, fun σ hσ X => hKi (σ * t i / (N : ℝ)) ⟨?_, ?_⟩ X⟩
      · have h1 := (abs_lt.mp (Metric.mem_ball.mp hσ)).1
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (ht i).le) hNpos.le
      · have h2 := (abs_lt.mp (Metric.mem_ball.mp hσ)).2
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (ht i).le) hNpos.le
    choose K hK0 hK using hK_ex
    refine ⟨(∏ i ∈ Finset.univ.erase c, K i) * ((t c / (N : ℝ)) * max M_c 0) * max Bw 0,
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => hK0 i)
        (mul_nonneg (div_nonneg (ht c).le hNpos.le) (le_max_right _ _))) (le_max_right _ _),
      fun U σ hσ => ?_⟩
    have hσ_lo : s / 2 ≤ σ := by linarith [(abs_lt.mp (Metric.mem_ball.mp hσ)).1]
    have hprod_le : ‖∏ i ∈ Finset.univ.erase c, uNHeatKernel N (σ * t i / (N : ℝ)) (U i)‖ ≤
        ∏ i ∈ Finset.univ.erase c, K i := by
      rw [norm_prod]; exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hK i σ hσ (U i)
    have hlap_le : ‖(((t c / (N : ℝ) : ℝ) : ℂ) * uNGroupLaplacian N (uNHeatKernel N (σ * t c / (N : ℝ))) (U c))‖ ≤
        (t c / (N : ℝ)) * max M_c 0 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (ht c).le hNpos.le)]
      exact mul_le_mul_of_nonneg_left ((hM_c (σ * t c / (N : ℝ))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hσ_lo (ht c).le) hNpos.le) (U c)).trans
        (le_max_left _ _)) (div_nonneg (ht c).le hNpos.le)
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hprod_le hlap_le (norm_nonneg _) (Finset.prod_nonneg fun i _ => hK0 i))
      ((hBw U (Set.mem_univ U)).trans (le_max_left _ _)) (norm_nonneg _)
      (mul_nonneg (Finset.prod_nonneg fun i _ => hK0 i) (mul_nonneg (div_nonneg (ht c).le hNpos.le) (le_max_right _ _)))
  choose Bc hBc0 hBc using hbound_c
  have hc_term (c : Fin r) : Continuous fun U : Fin r → CompactU N =>
      (∏ i ∈ Finset.univ.erase c, uNHeatKernel N (s * t i / (N : ℝ)) (U i)) *
        (((t c / (N : ℝ) : ℝ) : ℂ) * uNGroupLaplacian N (uNHeatKernel N (s * t c / (N : ℝ))) (U c)) *
        uNMultiWord N W U :=
    ((continuous_finsetProd _ fun i _ => (continuous_uNHeatKernel hN (div_pos (hst i) hNpos)).comp (continuous_apply i)).mul
      (continuous_const.mul ((continuous_finsetSum _ fun a _ =>
        (uN_heatKernel_smooth_derivs hN (div_pos (hst c) hNpos) a).2.1).comp (continuous_apply c)))).mul
      (continuous_uNMultiWord W)
  have hd_int : HasDerivAt (fun σ => ∫ U : Fin r → CompactU N,
        (∏ c : Fin r, uNHeatKernel N (σ * t c / (N : ℝ)) (U c)) * uNMultiWord N W U ∂(uNProductMeasure N r))
      (∫ U : Fin r → CompactU N,
        ((∑ c : Fin r, (∏ i ∈ Finset.univ.erase c, uNHeatKernel N (s * t i / (N : ℝ)) (U i)) *
          (((t c / (N : ℝ) : ℝ) : ℂ) * uNGroupLaplacian N (uNHeatKernel N (s * t c / (N : ℝ))) (U c))) *
          uNMultiWord N W U) ∂(uNProductMeasure N r)) s :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s (half_pos hs))
      (Filter.eventually_of_mem (Ioi_mem_nhds hs) fun σ hσ =>
        ((continuous_finsetProd _ fun c _ => (continuous_uNHeatKernel hN
          (div_pos (mul_pos (Set.mem_Ioi.mp hσ) (ht c)) hNpos)).comp (continuous_apply c)).mul
          (continuous_uNMultiWord W)).aestronglyMeasurable)
      (((continuous_finsetProd _ fun c _ => (continuous_uNHeatKernel hN (div_pos (hst c) hNpos)).comp
        (continuous_apply c)).mul (continuous_uNMultiWord W)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_finsetSum Finset.univ fun c _ => hc_term c).congr (fun U => by simp [Finset.sum_mul])).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U σ hσ => by
        rw [Finset.sum_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => hBc c U σ hσ))
      (integrable_const (μ := uNProductMeasure N r) (∑ c : Fin r, Bc c))
      (Filter.Eventually.of_forall fun U σ hσ =>
        hprod_deriv U (by linarith [(abs_lt.mp (Metric.mem_ball.mp hσ)).1]))).2
  refine (hd_int.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hs) fun σ hσ => ?_)).congr_deriv ?_
  · have hσt : ∀ c : Fin r, 0 < σ * t c := fun c => mul_pos (Set.mem_Ioi.mp hσ) (ht c)
    simp only [uNMultiWordExpect, Pi.smul_apply, smul_eq_mul]; exact if_pos hσt
  · simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun c _ => (hc_term c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← integral_laplacian_coord_eq hN W hst c, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_natCast]; ring

end
end SymmetryPhysics.YangMills2D.LevyMasterField
