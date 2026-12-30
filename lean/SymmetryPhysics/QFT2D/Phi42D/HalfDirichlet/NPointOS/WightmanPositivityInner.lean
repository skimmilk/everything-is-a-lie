/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.WightmanPositivityBase

/-!
# Exact Analytic-Continuation Inner Product of Two `regStateTube` Vectors

Proves `regStateTube_inner_holOp_space`: for ALL `d₁, d₂ : ℕ`, `ε ∈ (0, 1]`, `ζ₁ ∈ ForwardTube2D d₁`,
`z_cut` with `0 < z_cut.re`, `a_cut : ℝ`, and `ζ₂ ∈ ForwardTube2D d₂`:
`⟪regStateTube d₁ ε (tubeToLC ζ₁), T_{z_cut} U_{a_cut} regStateTube d₂ ε (tubeToLC ζ₂)⟫_ℂ =
  regTube (d₁ + 1 + d₂) ε (concatTube ζ₁ z_cut a_cut ζ₂)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory Filter Complex

noncomputable section

section WightmanPositivityInner

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-- Exact inner product `⟪regStateTube d₁ ε ζ₁, T_{z_cut} U_{a_cut} regStateTube d₂ ε ζ₂⟫_ℂ`
on `ForwardTube2D d₁ × {Re z_cut > 0} × ℝ × ForwardTube2D d₂`. -/
theorem regStateTube_inner_holOp_space (d₁ d₂ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {ζ₁ : Fin d₁ → ℂ × ℂ} (hζ₁ : ζ₁ ∈ ForwardTube2D d₁)
    {z_cut : ℂ} (hz : 0 < z_cut.re) (a_cut : ℝ)
    {ζ₂ : Fin d₂ → ℂ × ℂ} (hζ₂ : ζ₂ ∈ ForwardTube2D d₂) :
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
    ⟪regStateTube hm hlam d₁ ε hε (tubeToLC ζ₁),
      dirHDTransferHolC m hm lam hlam hMB z_cut
        (dirHDSpaceUnitaryC m hm lam hlam hMB a_cut
          (regStateTube hm hlam d₂ ε hε (tubeToLC ζ₂)))⟫_ℂ =
    regTube hm hlam (d₁ + 1 + d₂) ε hε (concatTube ζ₁ z_cut a_cut ζ₂) := by
  intro hMB
  -- Step 1: Real Euclidean case `(τ₁, y₁)`, `s > 0`, `(τ₂, y₂)`
  have hreal (τ₁ : Fin d₁ → ℝ) (hτ₁ : ∀ j, 0 < τ₁ j) (y₁ : Fin d₁ → ℝ)
      (s : ℝ) (hs : 0 < s) (τ₂ : Fin d₂ → ℝ) (hτ₂ : ∀ j, 0 < τ₂ j) (y₂ : Fin d₂ → ℝ) :
      ⟪regStateTube hm hlam d₁ ε hε (tubeToLC (fun j => ((τ₁ j : ℂ), (y₁ j : ℂ)))),
        dirHDTransferHolC m hm lam hlam hMB (s : ℂ)
          (dirHDSpaceUnitaryC m hm lam hlam hMB a_cut
            (regStateTube hm hlam d₂ ε hε (tubeToLC (fun j => ((τ₂ j : ℂ), (y₂ j : ℂ))))))⟫_ℂ =
      regTube hm hlam (d₁ + 1 + d₂) ε hε
        (concatTube (fun j => ((τ₁ j : ℂ), (y₁ j : ℂ))) (s : ℂ) a_cut (fun j => ((τ₂ j : ℂ), (y₂ j : ℂ)))) := by
    rw [regStateTube_euclid hm hlam d₁ hε hε1 τ₁ hτ₁ y₁,
      regStateTube_euclid hm hlam d₂ hε hε1 τ₂ hτ₂ y₂,
      regStateVec, regStateVec, regStatePoly_eq_cumShift, regStatePoly_eq_cumShift,
      regStateBase_zero, regStateBase_zero, cumShift, cumShift,
      Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    let L₁_pos := cumShiftList τ₁ (fun j => (hτ₁ j).le) y₁
      (List.ofFn fun i : Fin (d₁ + 1) => (gevreyPosBump ε hε).translateTime ((i.1 : ℝ) * ε) (by positivity))
    let L₂_pos := cumShiftList τ₂ (fun j => (hτ₂ j).le) y₂
      (List.ofFn fun i : Fin (d₂ + 1) => (gevreyPosBump ε hε).translateTime ((i.1 : ℝ) * ε) (by positivity))
    have hmk (L : List PosTestFnR2) :
        dirHDOSMkCLin hm hlam (Finsupp.single L (1 : ℂ)) = dirHDOSMkC m hm lam hlam hMB (Finsupp.single L 1) := by
      rw [dirHDOSMkCLin_single, one_smul]
    rw [hmk L₁_pos, hmk L₂_pos, dirHDTransferHolC, (dirHDTransferSemigroupC m hm lam hlam hMB).holOp_ofReal hs]
    change ⟪dirHDOSMkC m hm lam hlam hMB (Finsupp.single L₁_pos 1),
      HilbertComplexification.complexifyCLM (dirHDTransferCLM m hm lam hlam hMB s hs.le)
        (HilbertComplexification.complexifyCLM (dirHDSpaceCLM m hm lam hlam hMB a_cut)
          (HilbertComplexification.ofReal (dirHDOSMk m hm lam hlam hMB (Finsupp.single L₂_pos 1))))⟫_ℂ = _
    rw [HilbertComplexification.complexifyCLM_ofReal, dirHDSpaceCLM_mk,
      HilbertComplexification.complexifyCLM_ofReal, dirHDTransferCLM_mk, ← dirHDOSMkC, dirHDOSMkC_inner]
    unfold dirHDInfOSBilinFun
    rw [posPolyTimeShift, posPolySpaceShift, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp only [one_mul]
    let τ_all : Fin (d₁ + 1 + d₂) → ℝ := fun j =>
      if h1 : j.1 < d₁ then τ₁ (Fin.rev ⟨j.1, h1⟩)
      else if h2 : j.1 = d₁ then s
      else τ₂ ⟨j.1 - (d₁ + 1), by omega⟩
    let y_all : Fin (d₁ + 1 + d₂) → ℝ := fun j =>
      if h1 : j.1 < d₁ then -y₁ (Fin.rev ⟨j.1, h1⟩)
      else if h2 : j.1 = d₁ then a_cut
      else y₂ ⟨j.1 - (d₁ + 1), by omega⟩
    have hτ_all : ∀ j, 0 < τ_all j := fun j => by
      dsimp only [τ_all]; split_ifs with h1 h2
      · exact hτ₁ _
      · exact hs
      · exact hτ₂ _
    have hcat_eq : concatTube (fun j => ((τ₁ j : ℂ), (y₁ j : ℂ))) (s : ℂ) a_cut (fun j => ((τ₂ j : ℂ), (y₂ j : ℂ))) =
        fun j => ((τ_all j : ℂ), (y_all j : ℂ)) := by
      funext j; dsimp only [concatTube, τ_all, y_all]; split_ifs <;> simp
    rw [hcat_eq, regTube_euclid hm hlam (d₁ + 1 + d₂) hε hε1 τ_all hτ_all y_all]
    congr 1
    let L_lhs : List TestFnR2 :=
      (L₁_pos.map fun f => f.fn.reflect1) ++
      ((L₂_pos.map (PosTestFnR2.translateSpace a_cut)).map (PosTestFnR2.translateTime s hs.le)).map PosTestFnR2.fn
    let p_end : ℝ × ℝ := (ε / 2 + (d₁ : ℝ) * ε + ∑ j : Fin d₁, τ₁ j, ∑ j : Fin d₁, y₁ j)
    let g_rhs (i : Fin (d₁ + 1 + d₂ + 1)) : TestFnR2 :=
      ((gevreyScaledBump ε hε).fn.translate
        ((i.1 : ℝ) * ε + ∑ j : Fin (d₁ + 1 + d₂), (if j.1 < i.1 then τ_all j else 0),
          ∑ j : Fin (d₁ + 1 + d₂), (if j.1 < i.1 then y_all j else 0))).translate (-p_end.1, p_end.2)
    have hlen1 : L₁_pos.length = d₁ + 1 := by simp [L₁_pos, cumShiftList]
    have hlen2 : L₂_pos.length = d₂ + 1 := by simp [L₂_pos, cumShiftList]
    have hlenL : L_lhs.length = d₁ + 1 + d₂ + 1 := by simp [L_lhs, hlen1, hlen2]; omega
    let eIdx : Fin (d₁ + 1 + d₂ + 1) ≃ Fin (d₁ + 1 + d₂ + 1) :=
      { toFun := fun i => if h : i.1 < d₁ + 1 then ⟨d₁ - i.1, by omega⟩ else i
        invFun := fun i => if h : i.1 < d₁ + 1 then ⟨d₁ - i.1, by omega⟩ else i
        left_inv := fun i => by
          by_cases h1 : i.1 < d₁ + 1
          · have h2 : d₁ - i.1 < d₁ + 1 := by omega
            simp only [dif_pos h1, dif_pos h2]; ext; dsimp; omega
          · simp only [dif_neg h1]
        right_inv := fun i => by
          by_cases h1 : i.1 < d₁ + 1
          · have h2 : d₁ - i.1 < d₁ + 1 := by omega
            simp only [dif_pos h1, dif_pos h2]; ext; dsimp; omega
          · simp only [dif_neg h1] }
    have hperm : dirHDInfListSchwinger m hm lam hlam L_lhs = phi4R2HDSchwinger m hm lam hlam (d₁ + 1 + d₂ + 1) g_rhs := by
      have h1 := dirHDInfListSchwinger_perm hm hlam (L₁ := L_lhs) (L₂ := List.ofFn g_rhs)
        ((finCongr hlenL).trans (eIdx.trans (finCongr (List.length_ofFn (f := g_rhs)).symm))) fun i => by
        let i' : Fin (d₁ + 1 + d₂ + 1) := finCongr hlenL i
        have hi_val : i'.1 = i.1 := rfl
        have hgetR : (List.ofFn g_rhs).get (((finCongr hlenL).trans
            (eIdx.trans (finCongr (List.length_ofFn (f := g_rhs)).symm))) i) = g_rhs (eIdx i') := by
          simp only [List.get_eq_getElem, List.getElem_ofFn, Equiv.trans_apply, finCongr_apply]
          rfl
        rw [hgetR]
        by_cases hi : i'.1 < d₁ + 1
        · have hiL : i.1 < (L₁_pos.map fun f => f.fn.reflect1).length := by simp [hlen1, ← hi_val, hi]
          have hgetL : L_lhs.get i = ((gevreyScaledBump ε hε).fn.translate
              (ε / 2 + (i'.1 : ℝ) * ε + ∑ j : Fin d₁, (if j.1 < i'.1 then τ₁ j else 0),
                ∑ j : Fin d₁, (if j.1 < i'.1 then y₁ j else 0))).reflect1 := by
            have hge : L_lhs.get i = (L₁_pos[i.1]'(by rw [hlen1, ← hi_val]; exact hi)).fn.reflect1 := by
              simp [L_lhs, List.get_eq_getElem, List.getElem_append_left hiL]
            rw [hge]; ext z
            simp only [L₁_pos, cumShiftList, List.getElem_ofFn, List.get_eq_getElem, PosTestFnR2.translateTime,
              PosTestFnR2.translateSpace, gevreyPosBump, TestFnR2.reflect1, TestFnR2.translate_toFun, i', finCongr_apply]
            congr 1; ext <;> (dsimp only [Fin.cast]; ring)
          rw [hgetL, reflect1_translate, gevreyScaledBump_reflect1_eq hε]
          have he : eIdx i' = ⟨d₁ - i'.1, by omega⟩ := dif_pos hi
          rw [he]
          have hsum_all (v : Fin d₁ → ℝ) (v_all : Fin (d₁ + 1 + d₂) → ℝ)
              (hv : ∀ j : Fin (d₁ + 1 + d₂), (h : j.1 < d₁) → v_all j = v (Fin.rev ⟨j.1, h⟩)) :
              (∑ j : Fin (d₁ + 1 + d₂), if j.1 < d₁ - i'.1 then v_all j else 0) =
                (∑ j : Fin d₁, v j) - ∑ j : Fin d₁, if j.1 < i'.1 then v j else 0 := by
            have hleft : (∑ j : Fin (d₁ + 1 + d₂), if j.1 < d₁ - i'.1 then v_all j else 0) =
                ∑ j : Fin d₁, if j.1 < d₁ - i'.1 then v (Fin.rev j) else 0 := by
              rw [← Finset.sum_subset (s₁ := Finset.univ.image fun j : Fin d₁ => (⟨j.1, by omega⟩ : Fin (d₁ + 1 + d₂)))
                (Finset.subset_univ _)]
              · rw [Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by simpa using congr_arg Fin.val h))]
                refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [hv]
              · intro j _ hnot; rw [if_neg]; intro hlt
                exact hnot (Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            rw [hleft, ← Equiv.sum_comp Fin.revPerm]
            have h2 : (∑ j : Fin d₁, if (Fin.revPerm j).1 < d₁ - i'.1 then v (Fin.rev (Fin.revPerm j)) else 0) =
                ∑ j : Fin d₁, if i'.1 ≤ j.1 then v j else 0 :=
              Finset.sum_congr rfl fun j _ => by
                simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
                have hiff : (d₁ - (j.1 + 1) < d₁ - i'.1) ↔ (i'.1 ≤ j.1) := by omega
                simp only [hiff]
            rw [h2]
            have hsplit : (∑ j : Fin d₁, if j.1 < i'.1 then v j else 0) +
                (∑ j : Fin d₁, if i'.1 ≤ j.1 then v j else 0) = ∑ j : Fin d₁, v j := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by
                by_cases hlt : j.1 < i'.1
                · rw [if_pos hlt, if_neg (not_le.mpr hlt), add_zero]
                · rw [if_neg hlt, if_pos (not_lt.mp hlt), zero_add]
            linarith
          have hs1 := hsum_all τ₁ τ_all fun j hj => by simp [τ_all, hj]
          have hs2 := hsum_all (fun j => -y₁ j) y_all fun j hj => by simp [y_all, hj]
          have hns1 : (∑ j : Fin d₁, -y₁ j) = -(∑ j : Fin d₁, y₁ j) := Finset.sum_neg_distrib (f := y₁)
          have hns2 : (∑ j : Fin d₁, if j.1 < i'.1 then -y₁ j else 0) = -(∑ j : Fin d₁, if j.1 < i'.1 then y₁ j else 0) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          rw [hns1, hns2] at hs2
          have hcast : ((d₁ - i'.1 : ℕ) : ℝ) = (d₁ : ℝ) - (i'.1 : ℝ) := Nat.cast_sub (by omega)
          ext z; simp only [g_rhs, TestFnR2.translate_toFun, p_end]
          congr 1; ext
          · rw [hs1, hcast]; ring
          · rw [hs2]; ring
        · have hiR : (L₁_pos.map fun f => f.fn.reflect1).length ≤ i.1 := by simp [hlen1, ← hi_val]; omega
          let r : ℕ := i'.1 - (d₁ + 1)
          have hr : r < d₂ + 1 := by omega
          have hgetL : L_lhs.get i = (gevreyScaledBump ε hε).fn.translate
              (s + ε / 2 + (r : ℝ) * ε + ∑ j : Fin d₂, (if j.1 < r then τ₂ j else 0),
                a_cut + ∑ j : Fin d₂, (if j.1 < r then y₂ j else 0)) := by
            have hge : L_lhs.get i = (((L₂_pos[r]'(by rw [hlen2]; exact hr)).translateSpace a_cut).translateTime s hs.le).fn := by
              simp only [L_lhs, List.get_eq_getElem, List.getElem_append_right hiR, List.getElem_map]
              have hidx : i.1 - (L₁_pos.map fun f => f.fn.reflect1).length = r := by
                rw [List.length_map, hlen1, ← hi_val]
              simp only [hidx]
            rw [hge]; ext z
            simp only [L₂_pos, cumShiftList, List.getElem_ofFn, List.get_eq_getElem, PosTestFnR2.translateTime,
              PosTestFnR2.translateSpace, gevreyPosBump, TestFnR2.translate_toFun]
            congr 1; ext <;> ring
          rw [hgetL]
          have he : eIdx i' = i' := dif_neg hi
          rw [he]
          have hsum_split (v₁ : Fin d₁ → ℝ) (v_mid : ℝ) (v₂ : Fin d₂ → ℝ) (v_all : Fin (d₁ + 1 + d₂) → ℝ)
              (h1 : ∀ j : Fin (d₁ + 1 + d₂), (h : j.1 < d₁) → v_all j = v₁ (Fin.rev ⟨j.1, h⟩))
              (h2 : ∀ j : Fin (d₁ + 1 + d₂), j.1 = d₁ → v_all j = v_mid)
              (h3 : ∀ j : Fin (d₁ + 1 + d₂), (h : d₁ + 1 ≤ j.1) → v_all j = v₂ ⟨j.1 - (d₁ + 1), by omega⟩) :
              (∑ j : Fin (d₁ + 1 + d₂), if j.1 < i'.1 then v_all j else 0) =
                (∑ j : Fin d₁, v₁ j) + v_mid + ∑ j : Fin d₂, if j.1 < r then v₂ j else 0 := by
            let A : Finset (Fin (d₁ + 1 + d₂)) := Finset.univ.filter fun j => j.1 < d₁
            let B : Finset (Fin (d₁ + 1 + d₂)) := {⟨d₁, by omega⟩}
            let C : Finset (Fin (d₁ + 1 + d₂)) := Finset.univ.filter fun j => d₁ + 1 ≤ j.1
            have hdisjAB : Disjoint A B := Finset.disjoint_singleton_right.mpr (by simp [A])
            have hdisjABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun j hj1 hj2 => by
              simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ, true_and] at hj1 hj2
              rcases hj1 with hlt | heq
              · omega
              · have := congr_arg Fin.val heq; dsimp at this; omega
            have huniv : A ∪ B ∪ C = Finset.univ := by
              ext j; simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ, true_and, iff_true]
              by_cases hlt : j.1 < d₁
              · exact Or.inl (Or.inl hlt)
              · by_cases heq : j.1 = d₁
                · exact Or.inl (Or.inr (Fin.ext heq))
                · exact Or.inr (by omega)
            rw [← huniv, Finset.sum_union hdisjABC, Finset.sum_union hdisjAB]
            have hA : (∑ j ∈ A, if j.1 < i'.1 then v_all j else 0) = ∑ j : Fin d₁, v₁ j := by
              let embA : Fin d₁ → Fin (d₁ + 1 + d₂) := fun a => ⟨a.1, by omega⟩
              have hAeq : A = Finset.univ.image embA := by
                ext j; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro h; exact ⟨⟨j.1, h⟩, Fin.ext rfl⟩
                · rintro ⟨a, ha⟩; rw [← ha]; exact a.2
              rw [hAeq, Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by simpa [embA] using congr_arg Fin.val h))]
              rw [← Equiv.sum_comp Fin.revPerm]
              refine Finset.sum_congr rfl fun j _ => by
                simp only [Fin.revPerm_apply, embA]
                have hlt : (Fin.rev j).1 < i'.1 := lt_trans (Fin.rev j).2 (by omega)
                rw [if_pos hlt, h1 _ (Fin.rev j).2, Fin.rev_rev]
            have hB : (∑ j ∈ B, if j.1 < i'.1 then v_all j else 0) = v_mid := by
              simp only [B, Finset.sum_singleton]
              rw [if_pos (by omega), h2 _ rfl]
            have hC : (∑ j ∈ C, if j.1 < i'.1 then v_all j else 0) = ∑ j : Fin d₂, if j.1 < r then v₂ j else 0 := by
              have hCeq : C = Finset.univ.image fun j : Fin d₂ => (⟨d₁ + 1 + j.1, by omega⟩ : Fin (d₁ + 1 + d₂)) := by
                ext j; simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun h => ⟨⟨j.1 - (d₁ + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩,
                  fun ⟨a, ha⟩ => by rw [← ha]; dsimp; omega⟩
              rw [hCeq, Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))]
              refine Finset.sum_congr rfl fun j _ => by
                have hiff : (d₁ + 1 + j.1 < i'.1) ↔ (j.1 < r) := by dsimp only [r]; omega
                simp only [hiff]
                split_ifs with hlt
                · rw [h3 (⟨d₁ + 1 + j.1, by omega⟩ : Fin (d₁ + 1 + d₂)) (by dsimp; omega)]
                  congr 1; ext; dsimp; omega
                · rfl
            rw [hA, hB, hC]
          have hs1 := hsum_split τ₁ s τ₂ τ_all (fun j hj => by simp [τ_all, hj])
            (fun j hj => by simp [τ_all, hj]) (fun j hj => by simp [τ_all, show ¬ j.1 < d₁ by omega, show j.1 ≠ d₁ by omega])
          have hs2 := hsum_split (fun j => -y₁ j) a_cut y₂ y_all (fun j hj => by simp [y_all, hj])
            (fun j hj => by simp [y_all, hj]) (fun j hj => by simp [y_all, show ¬ j.1 < d₁ by omega, show j.1 ≠ d₁ by omega])
          rw [Finset.sum_neg_distrib] at hs2
          have hcast : (i'.1 : ℝ) = (d₁ : ℝ) + 1 + (r : ℝ) := by
            have : i'.1 = d₁ + 1 + r := by dsimp only [r]; omega
            exact_mod_cast this
          ext z; simp only [g_rhs, TestFnR2.translate_toFun, p_end]
          congr 1; ext
          · rw [hs1, hcast]; ring
          · rw [hs2]; ring
      rw [h1, dirHDInfListSchwinger_ofFn]
    rw [hperm]
    exact phi4R2HDSchwinger_translate hm hlam (-p_end.1, p_end.2) (d₁ + 1 + d₂ + 1) _
  -- Step 2: Extend to all `ζ₂ ∈ ForwardTube2D d₂` at fixed real `(τ₁, y₁)` and `s > 0`
  have hstep2 (τ₁ : Fin d₁ → ℝ) (hτ₁ : ∀ j, 0 < τ₁ j) (y₁ : Fin d₁ → ℝ) (s : ℝ) (hs : 0 < s) :
      ⟪regStateTube hm hlam d₁ ε hε (tubeToLC (fun j => ((τ₁ j : ℂ), (y₁ j : ℂ)))),
        dirHDTransferHolC m hm lam hlam hMB (s : ℂ)
          (dirHDSpaceUnitaryC m hm lam hlam hMB a_cut
            (regStateTube hm hlam d₂ ε hε (tubeToLC ζ₂)))⟫_ℂ =
      regTube hm hlam (d₁ + 1 + d₂) ε hε
        (concatTube (fun j => ((τ₁ j : ℂ), (y₁ j : ℂ))) (s : ℂ) a_cut ζ₂) := by
    let L_op : DirHDOSHilbertC m hm lam hlam hMB →L[ℂ] ℂ :=
      (innerSL ℂ (regStateTube hm hlam d₁ ε hε (tubeToLC (fun j => ((τ₁ j : ℂ), (y₁ j : ℂ)))))).comp
        ((dirHDTransferHolC m hm lam hlam hMB (s : ℂ)).comp
          (dirHDSpaceCLMC m hm lam hlam hMB a_cut))
    have hL_diff : DifferentiableOn ℂ (fun w : Fin d₂ → ℂ × ℂ => L_op (regStateTube hm hlam d₂ ε hε (tubeToLC w)))
        (ForwardTube2D d₂) := fun w hw =>
      (L_op.differentiableAt.comp w (((regStateTube_differentiableOn hm hlam d₂ hε hε1).differentiableAt
        (isOpen_rightPolytube.mem_nhds (tubeToLC_mem_rightPolytube hw))).comp w
        (differentiable_tubeToLC d₂ w))).differentiableWithinAt
    have hcat2_diff : Differentiable ℂ (fun w : Fin d₂ → ℂ × ℂ =>
        concatTube (fun j => ((τ₁ j : ℂ), (y₁ j : ℂ))) (s : ℂ) a_cut w) :=
      differentiable_pi.mpr fun j => by
        unfold concatTube; split_ifs
        · exact differentiable_const _
        · exact differentiable_const _
        · exact differentiable_apply _
    have hR_diff : DifferentiableOn ℂ (fun w : Fin d₂ → ℂ × ℂ =>
        regTube hm hlam (d₁ + 1 + d₂) ε hε (concatTube (fun j => ((τ₁ j : ℂ), (y₁ j : ℂ))) (s : ℂ) a_cut w))
        (ForwardTube2D d₂) :=
      (regTube_differentiableOn hm hlam (d₁ + 1 + d₂) hε hε1).comp hcat2_diff.differentiableOn fun w hw =>
        concatTube_mem_forwardTube (fun j => by change |((y₁ j : ℝ) : ℂ).im| < ((τ₁ j : ℝ) : ℂ).re; simp [hτ₁ j])
          (by simpa using hs) a_cut hw
    exact forwardTube_eqOn_of_euclid hL_diff hR_diff (fun τ₂ hτ₂ y₂ => hreal τ₁ hτ₁ y₁ s hs τ₂ hτ₂ y₂) hζ₂
  -- Step 3: Extend to all `z_cut` with `0 < z_cut.re` at fixed real `(τ₁, y₁)` and arbitrary `ζ₂`
  have hstep3 (τ₁ : Fin d₁ → ℝ) (hτ₁ : ∀ j, 0 < τ₁ j) (y₁ : Fin d₁ → ℝ) :
      ⟪regStateTube hm hlam d₁ ε hε (tubeToLC (fun j => ((τ₁ j : ℂ), (y₁ j : ℂ)))),
        dirHDTransferHolC m hm lam hlam hMB z_cut
          (dirHDSpaceUnitaryC m hm lam hlam hMB a_cut
            (regStateTube hm hlam d₂ ε hε (tubeToLC ζ₂)))⟫_ℂ =
      regTube hm hlam (d₁ + 1 + d₂) ε hε
        (concatTube (fun j => ((τ₁ j : ℂ), (y₁ j : ℂ))) z_cut a_cut ζ₂) := by
    let u₁ := regStateTube hm hlam d₁ ε hε (tubeToLC (fun j => ((τ₁ j : ℂ), (y₁ j : ℂ))))
    let u₂ := dirHDSpaceUnitaryC m hm lam hlam hMB a_cut (regStateTube hm hlam d₂ ε hε (tubeToLC ζ₂))
    have hL_diff : DifferentiableOn ℂ (fun w : ℂ => ⟪u₁, dirHDTransferHolC m hm lam hlam hMB w u₂⟫_ℂ)
        {w : ℂ | 0 < w.re} := fun w hw =>
      ((innerSL ℂ u₁).differentiableAt.comp w
        (((dirHDTransferHolC_differentiableOn hMB).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw)).clm_apply
          (differentiableAt_const u₂))).differentiableWithinAt
    have hcatz_diff : Differentiable ℂ (fun w : ℂ =>
        concatTube (fun j => ((τ₁ j : ℂ), (y₁ j : ℂ))) w a_cut ζ₂) :=
      differentiable_pi.mpr fun j => by
        unfold concatTube; split_ifs
        · exact differentiable_const _
        · exact differentiable_id.prodMk (differentiable_const _)
        · exact differentiable_const _
    have hR_diff : DifferentiableOn ℂ (fun w : ℂ =>
        regTube hm hlam (d₁ + 1 + d₂) ε hε (concatTube (fun j => ((τ₁ j : ℂ), (y₁ j : ℂ))) w a_cut ζ₂))
        {w : ℂ | 0 < w.re} :=
      (regTube_differentiableOn hm hlam (d₁ + 1 + d₂) hε hε1).comp hcatz_diff.differentiableOn fun w hw =>
        concatTube_mem_forwardTube (fun j => by change |((y₁ j : ℝ) : ℂ).im| < ((τ₁ j : ℝ) : ℂ).re; simp [hτ₁ j])
          hw a_cut hζ₂
    have h0 := eq_zero_of_differentiableOn_rightHalfPlane_of_real_pos (hL_diff.sub hR_diff)
      (fun s hs => sub_eq_zero.mpr (hstep2 τ₁ hτ₁ y₁ s hs)) hz
    exact sub_eq_zero.mp h0
  -- Step 4: Extend to all `ζ₁ ∈ ForwardTube2D d₁` via Schwarz conjugation holomorphy in `η₁ = conjTube ζ₁`
  let u₂ := dirHDTransferHolC m hm lam hlam hMB z_cut
    (dirHDSpaceUnitaryC m hm lam hlam hMB a_cut (regStateTube hm hlam d₂ ε hε (tubeToLC ζ₂)))
  let F₁ (η : Fin d₁ → ℂ × ℂ) : ℂ :=
    starRingEnd ℂ (⟪u₂, regStateTube hm hlam d₁ ε hε (tubeToLC (conjTube η))⟫_ℂ)
  let F₂ (η : Fin d₁ → ℂ × ℂ) : ℂ :=
    regTube hm hlam (d₁ + 1 + d₂) ε hε (concatTube (conjTube η) z_cut a_cut ζ₂)
  have hg_diff : DifferentiableOn ℂ (fun w : Fin d₁ → ℂ × ℂ => ⟪u₂, regStateTube hm hlam d₁ ε hε (tubeToLC w)⟫_ℂ)
      (ForwardTube2D d₁) := fun w hw =>
    ((innerSL ℂ u₂).differentiableAt.comp w (((regStateTube_differentiableOn hm hlam d₁ hε hε1).differentiableAt
      (isOpen_rightPolytube.mem_nhds (tubeToLC_mem_rightPolytube hw))).comp w
      (differentiable_tubeToLC d₁ w))).differentiableWithinAt
  have hF₁_diff : DifferentiableOn ℂ F₁ (ForwardTube2D d₁) := differentiableOn_star_comp_conjTube hg_diff
  have hcat1_eq (η : Fin d₁ → ℂ × ℂ) : concatTube (conjTube η) z_cut a_cut ζ₂ = fun j =>
      if h1 : j.1 < d₁ then ((η (Fin.rev ⟨j.1, h1⟩)).1, -(η (Fin.rev ⟨j.1, h1⟩)).2)
      else if h2 : j.1 = d₁ then (z_cut, (a_cut : ℂ))
      else ζ₂ ⟨j.1 - (d₁ + 1), by omega⟩ := by
    funext j; dsimp only [concatTube, conjTube]; split_ifs <;> simp
  have hcat1_diff : Differentiable ℂ (fun η : Fin d₁ → ℂ × ℂ => concatTube (conjTube η) z_cut a_cut ζ₂) := by
    simp_rw [hcat1_eq]
    refine differentiable_pi.mpr fun j => by
      split_ifs
      · exact (differentiable_fst.comp (differentiable_apply _)).prodMk (differentiable_snd.comp (differentiable_apply _)).neg
      · exact differentiable_const _
      · exact differentiable_const _
  have hF₂_diff : DifferentiableOn ℂ F₂ (ForwardTube2D d₁) :=
    (regTube_differentiableOn hm hlam (d₁ + 1 + d₂) hε hε1).comp hcat1_diff.differentiableOn fun η hη =>
      concatTube_mem_forwardTube (conjTube_mem_forwardTube hη) hz a_cut hζ₂
  have hEq := forwardTube_eqOn_of_euclid hF₁_diff hF₂_diff (fun τ₁ hτ₁ y₁ => by
    have hconj_real : conjTube (fun j : Fin d₁ => ((τ₁ j : ℂ), (y₁ j : ℂ))) = fun j => ((τ₁ j : ℂ), (y₁ j : ℂ)) := by
      funext j; ext <;> simp [conjTube]
    dsimp only [F₁, F₂]
    rw [hconj_real, inner_conj_symm]
    exact hstep3 τ₁ hτ₁ y₁) (conjTube_mem_forwardTube hζ₁)
  dsimp only [F₁, F₂] at hEq
  rw [conjTube_invol, inner_conj_symm] at hEq
  exact hEq

end WightmanPositivityInner

end

end SymmetryPhysics.QFT2D.Phi42D
