/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.LevyMasterFieldFierz

/-!
# Exact `U(N)` Multi-Word Laplacian Hierarchy

Builds on `LevyMasterFieldFierz` to prove smooth left-invariant derivatives of arbitrary multi-word
products `uNMultiWord N W` and the exact finite-`N` `U(N)` multi-word Laplacian identity:
`(1 / N) Δ_{U_c} uNMultiWord N W U = planarSplitGen c (uNMultiWord N · U) W + (1 / N²) nonPlanarMergeOp c (uNMultiWord N · U) W`.
-/

namespace SymmetryPhysics.YangMills2D.LevyMasterField

open scoped Matrix Real ENNReal BigOperators
open SymmetryPhysics.CompactLie SymmetryPhysics.Lie
open SymmetryPhysics.YangMills2D.FierzIdentities
open SymmetryPhysics.YangMills2D.UNHeatEquation
open SymmetryPhysics.YangMills2D.BianeAllK

noncomputable section

/-- First directional derivative of `X ↦ uNMultiWord N W (update U c X)` along `uNExp N a`. -/
def uNMultiWordD1 (N : ℕ) {r D : ℕ} (W : WordConfig r D) (U : Fin r → CompactU N) (c : Fin r)
    (a : UNGenIdx N) (X : CompactU N) : ℂ :=
  let Ux := Function.update U c X
  ∑ i : Fin W.words.length,
    ((1 / (N : ℂ)) * (wordMatD1 N Ux c a (W.words[i])).trace) *
      ((W.words.eraseIdx i.1).map fun w => uNWordTrace N w Ux).prod

/-- Second directional derivative of `X ↦ uNMultiWord N W (update U c X)` along `uNExp N a`. -/
def uNMultiWordD2 (N : ℕ) {r D : ℕ} (W : WordConfig r D) (U : Fin r → CompactU N) (c : Fin r)
    (a : UNGenIdx N) (X : CompactU N) : ℂ :=
  let Ux := Function.update U c X
  ∑ i : Fin W.words.length,
    (((1 / (N : ℂ)) * (wordMatD2 N Ux c a (W.words[i])).trace) *
        ((W.words.eraseIdx i.1).map fun w => uNWordTrace N w Ux).prod +
      ((1 / (N : ℂ)) * (wordMatD1 N Ux c a (W.words[i])).trace) *
        ∑ j : Fin W.words.length, if i ≠ j then
          ((1 / (N : ℂ)) * (wordMatD1 N Ux c a (W.words[j])).trace) *
            ((eraseTwoIdx W.words i j).map fun w => uNWordTrace N w Ux).prod
        else 0)

private lemma list_eraseIdx_eraseIdx_comm {α : Type*} :
    ∀ (ws : List α) {i k : ℕ}, i ≤ k → (ws.eraseIdx i).eraseIdx k = (ws.eraseIdx (k + 1)).eraseIdx i
  | [], _, _, _ => rfl
  | _ :: ws, 0, k, _ => rfl
  | a :: ws, i + 1, k + 1, hik => by
    simp only [List.eraseIdx_cons_succ, list_eraseIdx_eraseIdx_comm ws (Nat.le_of_succ_le_succ hik)]
  | _ :: _, _ + 1, 0, hik => absurd hik (by omega)

private lemma sum_eraseIdx_eq_sum_ne {α : Type*} (ws : List α) (i : Fin ws.length) (g : α → ℂ)
    (h : List α → ℂ) :
    ∑ k : Fin (ws.eraseIdx i.1).length, g ((ws.eraseIdx i.1)[k]) * h ((ws.eraseIdx i.1).eraseIdx k.1) =
      ∑ j : Fin ws.length, if i ≠ j then g (ws[j]) * h (eraseTwoIdx ws i j) else 0 := by
  have hlen : (ws.eraseIdx i.1).length = ws.length - 1 := List.length_eraseIdx_of_lt i.2
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun k _ => ⟨if k.1 < i.1 then k.1 else k.1 + 1, by have := k.2; split_ifs <;> omega⟩)
    (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => by
      have hv := congrArg Fin.val heq; dsimp at hv; split_ifs at hv <;> omega⟩)
    (fun k₁ _ k₂ _ heq => Fin.ext (by
      have hv := congrArg Fin.val heq; dsimp at hv; split_ifs at hv <;> omega))
    (fun j hj => by
      have hne : i.1 ≠ j.1 := fun hv => (Finset.mem_filter.mp hj).2 (Fin.ext hv)
      refine ⟨⟨if j.1 < i.1 then j.1 else j.1 - 1, by have := j.2; split_ifs <;> omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp; split_ifs <;> omega)
    (fun k _ => ?_)
  by_cases hlt : k.1 < i.1
  · simp only [if_pos hlt]
    have hnot : ¬i.1 < k.1 := by omega
    have hget : (ws.eraseIdx i.1)[k] = ws[k.1]'(by have := k.2; omega) :=
      List.getElem_eraseIdx_of_lt k.2 hlt
    rw [hget, eraseTwoIdx, if_neg hnot]; rfl
  · simp only [if_neg hlt]
    have hge : i.1 ≤ k.1 := Nat.le_of_not_lt hlt
    have hilt : i.1 < k.1 + 1 := by omega
    have hget : (ws.eraseIdx i.1)[k] = ws[k.1 + 1]'(by have := k.2; omega) :=
      List.getElem_eraseIdx_of_ge k.2 hge
    have her : (ws.eraseIdx i.1).eraseIdx k.1 = (ws.eraseIdx (k.1 + 1)).eraseIdx i.1 :=
      list_eraseIdx_eraseIdx_comm ws hge
    rw [hget, eraseTwoIdx, if_pos hilt, her]; rfl

/-- Smoothness and exact first/second directional derivatives of `X ↦ uNMultiWord N W (update U c X)`. -/
theorem uNMultiWord_smooth_derivs (N : ℕ) {r D : ℕ} (W : WordConfig r D) (U : Fin r → CompactU N)
    (c : Fin r) (a : UNGenIdx N) :
    Continuous (uNMultiWordD1 N W U c a) ∧ Continuous (uNMultiWordD2 N W U c a) ∧
    (∀ X s, HasDerivAt (fun t => uNMultiWord N W (Function.update U c (X * uNExp N a t)))
      (uNMultiWordD1 N W U c a (X * uNExp N a s)) s) ∧
    (∀ X s, HasDerivAt (fun t => uNMultiWordD1 N W U c a (X * uNExp N a t))
      (uNMultiWordD2 N W U c a (X * uNExp N a s)) s) := by
  have hd_tr (w : FaceWord r) (X : CompactU N) :
      HasDerivAt (fun s => uNWordTrace N w (Function.update U c (X * uNExp N a s)))
        ((1 / (N : ℂ)) * (wordMatD1 N (Function.update U c X) c a w).trace) 0 :=
    (HasDerivAt.fun_sum fun i _ => hasDerivAt_wordEval_entry N U c a X w i i).const_mul (1 / (N : ℂ))
  have hd_tr2 (w : FaceWord r) (X : CompactU N) :
      HasDerivAt (fun s => (1 / (N : ℂ)) * (wordMatD1 N (Function.update U c (X * uNExp N a s)) c a w).trace)
        ((1 / (N : ℂ)) * (wordMatD2 N (Function.update U c X) c a w).trace) 0 :=
    (HasDerivAt.fun_sum fun i _ => hasDerivAt_wordMatD1_entry N U c a X w i i).const_mul (1 / (N : ℂ))
  have hF1_0 (X : CompactU N) :
      HasDerivAt (fun s => uNMultiWord N W (Function.update U c (X * uNExp N a s)))
        (uNMultiWordD1 N W U c a X) 0 := by
    simpa [uNMultiWord, uNMultiWordD1, uNExp_zero] using hasDerivAt_list_map_prod W.words
      (fun w s => uNWordTrace N w (Function.update U c (X * uNExp N a s)))
      (fun w _ => (1 / (N : ℂ)) * (wordMatD1 N (Function.update U c X) c a w).trace)
      (fun w _ => hd_tr w X)
  have hF2_0 (X : CompactU N) :
      HasDerivAt (fun s => uNMultiWordD1 N W U c a (X * uNExp N a s))
        (uNMultiWordD2 N W U c a X) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hd := (hd_tr2 (W.words[i]) X).fun_mul (hasDerivAt_list_map_prod (W.words.eraseIdx i.1)
      (fun w s => uNWordTrace N w (Function.update U c (X * uNExp N a s)))
      (fun w _ => (1 / (N : ℂ)) * (wordMatD1 N (Function.update U c X) c a w).trace)
      (fun w _ => hd_tr w X))
    refine hd.congr_deriv ?_
    simp only [uNExp_zero, mul_one]; congr 1
    rw [sum_eraseIdx_eq_sum_ne W.words i
      (fun w => (1 / (N : ℂ)) * (wordMatD1 N (Function.update U c X) c a w).trace)
      (fun ws => (ws.map fun w => uNWordTrace N w (Function.update U c X)).prod)]
  have hcu : Continuous fun X : CompactU N => Function.update U c X := continuous_update_compactU U c
  have hct1 (w : FaceWord r) : Continuous fun X : CompactU N => (1 / (N : ℂ)) * (wordMatD1 N (Function.update U c X) c a w).trace :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp ((continuous_wordMatD1 c a w).comp hcu)))
  have hct2 (w : FaceWord r) : Continuous fun X : CompactU N => (1 / (N : ℂ)) * (wordMatD2 N (Function.update U c X) c a w).trace :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp ((continuous_wordMatD2 c a w).comp hcu)))
  refine ⟨continuous_finsetSum _ fun i _ => (hct1 _).mul (continuous_list_map_prod _ _ fun w _ => (continuous_uNWordTrace w).comp hcu),
    continuous_finsetSum _ fun i _ => ((hct2 _).mul (continuous_list_map_prod _ _ fun w _ => (continuous_uNWordTrace w).comp hcu)).add
      ((hct1 _).mul (continuous_finsetSum _ fun j _ => by
        by_cases hij : i ≠ j
        · simp only [if_pos hij]; exact (hct1 _).mul (continuous_list_map_prod _ _ fun w _ => (continuous_uNWordTrace w).comp hcu)
        · simp only [if_neg hij]; exact continuous_const)),
    hasDerivAt_shift_of_zero (f := fun X => uNMultiWord N W (Function.update U c X)) (uNExp_add N a) hF1_0,
    hasDerivAt_shift_of_zero (f := uNMultiWordD1 N W U c a) (uNExp_add N a) hF2_0⟩

/-- **Exact `U(N)` Multi-Word Laplacian Identity (`N ≥ 1`, any face `c : Fin r`):**
`(1 / N) Δ_{U_c} uNMultiWord N W U = planarSplitGen c (uNMultiWord N · U) W + (1 / N²) nonPlanarMergeOp c (uNMultiWord N · U) W`. -/
theorem uNGroupLaplacian_uNMultiWord {N : ℕ} (hN : 1 ≤ N) {r D : ℕ} (W : WordConfig r D)
    (c : Fin r) (U : Fin r → CompactU N) :
    (1 / (N : ℂ)) * uNGroupLaplacian N (fun X => uNMultiWord N W (Function.update U c X)) (U c) =
      planarSplitGen c (fun W' => uNMultiWord N W' U) W +
        (1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => uNMultiWord N W' U) W := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hupd : Function.update U c (U c) = U := Function.update_eq_self c U
  have hterm (a : UNGenIdx N) :
      uNLeftDeriv N a (uNLeftDeriv N a (fun X => uNMultiWord N W (Function.update U c X))) (U c) =
        uNMultiWordD2 N W U c a (U c) := by
    have hs := uNMultiWord_smooth_derivs N W U c a
    have h1 : uNLeftDeriv N a (fun X => uNMultiWord N W (Function.update U c X)) = uNMultiWordD1 N W U c a :=
      funext fun V => by simpa [uNLeftDeriv, uNExp_zero] using (hs.2.2.1 V 0).deriv
    rw [h1, uNLeftDeriv]; simpa [uNExp_zero] using (hs.2.2.2 (U c) 0).deriv
  unfold uNGroupLaplacian
  simp_rw [hterm, uNMultiWordD2, hupd]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hsplit_sum :
      ∑ i : Fin W.words.length, (1 / (N : ℂ)) * ∑ a : UNGenIdx N,
        (((1 / (N : ℂ)) * (wordMatD2 N U c a (W.words[i])).trace) * ((W.words.eraseIdx i.1).map (uNWordTrace N · U)).prod +
         ((1 / (N : ℂ)) * (wordMatD1 N U c a (W.words[i])).trace) * ∑ j : Fin W.words.length, if i ≠ j then
           ((1 / (N : ℂ)) * (wordMatD1 N U c a (W.words[j])).trace) * ((eraseTwoIdx W.words i j).map (uNWordTrace N · U)).prod
         else 0) =
      (∑ i : Fin W.words.length, (1 / (N : ℂ) ^ 2) * (∑ a : UNGenIdx N, (wordMatD2 N U c a (W.words[i])).trace) *
        ((W.words.eraseIdx i.1).map (uNWordTrace N · U)).prod) +
      (∑ i : Fin W.words.length, ∑ j : Fin W.words.length, if i ≠ j then
        (1 / (N : ℂ) ^ 3) * (∑ a : UNGenIdx N, (wordMatD1 N U c a (W.words[i])).trace * (wordMatD1 N U c a (W.words[j])).trace) *
        ((eraseTwoIdx W.words i j).map (uNWordTrace N · U)).prod
      else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_add_distrib, mul_add]; congr 1
    · rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    · have hinner (a : UNGenIdx N) :
          (1 / (N : ℂ)) * (((1 / (N : ℂ)) * (wordMatD1 N U c a (W.words[i])).trace) *
            ∑ j : Fin W.words.length, if i ≠ j then
              ((1 / (N : ℂ)) * (wordMatD1 N U c a (W.words[j])).trace) * ((eraseTwoIdx W.words i j).map (uNWordTrace N · U)).prod
            else 0) =
          ∑ j : Fin W.words.length, if i ≠ j then
            (1 / (N : ℂ) ^ 3) * ((wordMatD1 N U c a (W.words[i])).trace * (wordMatD1 N U c a (W.words[j])).trace) *
              ((eraseTwoIdx W.words i j).map (uNWordTrace N · U)).prod
          else 0 := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [Finset.mul_sum]; simp_rw [hinner]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i ≠ j
      · simp only [if_pos hij, ← Finset.sum_mul, ← Finset.mul_sum]
      · simp [hij]
  rw [hsplit_sum]; congr 1
  · unfold planarSplitGen; refine Finset.sum_congr rfl fun idx _ => ?_
    rw [uN_wordTrace_laplacian_eq, mul_add, add_mul]; congr 1
    · have hW : uNWordTrace N (W.words[idx]) U * ((W.words.eraseIdx idx.1).map (uNWordTrace N · U)).prod = uNMultiWord N W U :=
        list_prod_eraseIdx_mul W.words idx (uNWordTrace N · U)
      dsimp only; rw [← hW, uNWordTrace]; field_simp [hN0]
    · rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h : p < q ∧ ((W.words[idx])[p]).1 = c ∧ ((W.words[idx])[q]).1 = c
      · rw [if_pos h, dif_pos h]
        dsimp only
        change (1 / (N : ℂ) ^ 2) * _ * _ = (splitSign _ _ : ℂ) * ((consNonempty _ (consNonempty _ _)).map (uNWordTrace N · U)).prod
        rw [list_prod_consNonempty (uNWordTrace_nil hN U), list_prod_consNonempty (uNWordTrace_nil hN U)]
        unfold uNWordTrace; ring
      · rw [if_neg h, dif_neg h, mul_zero, zero_mul]
  · unfold nonPlanarMergeOp; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · rw [if_pos hij, dif_pos hij, uN_wordTrace_cross_eq, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hc : ((W.words[i])[p]).1 = c ∧ ((W.words[j])[q]).1 = c
      · rw [if_pos hc, if_pos hc]; dsimp only
        change _ = (1 / (N : ℂ) ^ 2) * (((splitSign _ _ : ℂ) / 2) * ((consNonempty _ _).map (uNWordTrace N · U)).prod)
        rw [list_prod_consNonempty (uNWordTrace_nil hN U)]
        unfold uNWordTrace; ring
      · rw [if_neg hc, if_neg hc, mul_zero, zero_mul, mul_zero]
    · rw [if_neg hij, dif_neg hij, mul_zero]

end
end SymmetryPhysics.YangMills2D.LevyMasterField
