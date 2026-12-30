/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DFreeBulkLimit
import SymmetryPhysics.LatticeGauge.U1Deconfinement.InteriorAreaLaw

/-!
# Small-`β` Free-BC Area Law and Dual Large-`β` Cold-BC 't Hooft Area Law for 4D `ℤ_N` Villain

Proves the position-, volume-, and `N`-uniform small-`β` confining area law (`0 < β ≤ 1 / 210`)
for 4D `ℤ_N` Villain lattice gauge theory (`N ≥ 1`) with free boundary conditions, and its exact
dual large-`β` area law for cold-BC 't Hooft magnetic disorder loops:

1. **Mod-`N` Minimal-Area Obstruction (`zn_interior_area_le_card_supp_of_bdAdj_eq`):**
   For any charge `q : ℤ` with `(q : ZMod N) ≠ 0`, any valid interior `R × T` rectangle `(x₀, R, T)`
   in `Λ_L`, and any `m : BCochain (ZMod N) L 2` with `d₁* m = -J_{x₀, q, R, T}` (mod `N`),
   `R * T ≤ |supp m|`.
2. **Shared Cluster Tail Bound (`zn_cluster_tail_bound_le_exp`):**
   For `0 < β ≤ 1 / 210`, `1 ≤ R`, `1 ≤ T`, and any root plaquette set `rootPlaqs` of cardinality
   `≤ 24 * (R * T)`, the dual integer Gaussian weight summed over all clusters of size `≥ R * T`
   rooted at `rootPlaqs` is bounded by `exp(-(1 / (4 * β)) * (R * T))`.
3. **Free-BC Finite-Box & Infinite-Volume Small-`β` Area Law (`znFree_interiorRect_area_law`,
   `znFreeBulkWilson_area_law`):**
   For every `N ≥ 1`, `0 < β ≤ 1 / 210`, and `q : ℤ` with `(q : ZMod N) ≠ 0`,
   `0 < znFreeBulkWilson N β v₀ q R T ≤ exp(-(1 / (4 * β)) * (R * T))`.
4. **Dual Large-`β` Cold-BC 't Hooft Area Law (`znColdBulkThooft_area_law`):**
   By exact all-`N`, all-`β` duality, for `znDualBeta N (1 / 210) ≤ β` and `(q : ZMod N) ≠ 0`,
   `0 < znColdBulkThooft N β v₀ q R T ≤ exp(-(1 / (4 * znDualBeta N β)) * (R * T))`.
-/

namespace SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

open scoped Real BigOperators
open Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement

noncomputable section

/-! ### 1. Mod-`N` Minimal-Area Obstruction and Shared Cluster Tail Bound -/

/-- **Mod-`N` Half-Hyperplane Minimal-Area Obstruction:**
For any `N ≥ 1`, any charge `q : ℤ` with `(q : ZMod N) ≠ 0`, any valid interior `R × T` rectangle
`(x₀, R, T)` in `Λ_L`, and any `m : BCochain (ZMod N) L 2` satisfying
`d₁* m = -znRectLoopCurrent L N x₀ q R T`, we have `R * T ≤ (supp m).card`. -/
theorem zn_interior_area_le_card_supp_of_bdAdj_eq (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    (x₀ : Fin 4 → ℕ) (R T : ℕ) (hV : InteriorRectValid L x₀ R T)
    {q : ℤ} (hq : (q : ZMod N) ≠ 0) {m : BCochain (ZMod N) L 2}
    (hm : bdAdj (ZMod N) L 1 m = -(znRectLoopCurrent L N x₀ q R T)) :
    R * T ≤ ((Finset.univ : Finset (BoxCell L 2)).filter (fun p => m p ≠ 0)).card := by
  rcases hV with ⟨hR, hRL, h1L, h2L, hT, hTL⟩
  have hHit : ∀ ij : Fin R × Fin T,
      ∃ p : BoxCell L 2, m p ≠ 0 ∧ p.1.1 = dir03 ∧
        (p.1.2 0).val = x₀ 0 + ij.1.val ∧ (p.1.2 3).val = x₀ 3 + ij.2.val := by
    intro ⟨i, j⟩
    let f : BCochain (ZMod N) L 1 := fun e =>
      if e.1.1 = dir1 0 ∧ (e.1.2 0).val = x₀ 0 + i.val ∧ (e.1.2 3).val ≤ x₀ 3 + j.val then 1 else 0
    have hDot := bDot_bd_eq_bdAdj (ZMod N) f m
    rw [hm] at hDot
    let e₀ : BoxCell L 1 :=
      ⟨(dir1 0, fun μ =>
          if h0 : μ = 0 then ⟨x₀ 0 + i.val, by subst h0; have := i.isLt; omega⟩
          else if h1 : μ = 1 then ⟨x₀ 1, by subst h1; exact h1L⟩
          else if h2 : μ = 2 then ⟨x₀ 2, by subst h2; exact h2L⟩
          else ⟨x₀ 3, by have h3 : μ = 3 := (by fin_cases μ <;> simp_all); rw [h3]; omega⟩),
        fun μ hμ => by
          have h0 : μ = 0 := Finset.mem_singleton.mp hμ
          subst h0; simp only [↓reduceDIte]; have := i.isLt; omega⟩
    have hRHS : bDot (ZMod N) f (-(znRectLoopCurrent L N x₀ q R T)) = -(q : ZMod N) := by
      unfold bDot; rw [Finset.sum_eq_single e₀]
      · have hfe₀ : f e₀ = 1 := by simp [f, e₀]
        have hJe₀ : boxInteriorRectLoopCurrent L x₀ R T e₀ = 1 := by
          rw [boxInteriorRectLoopCurrent_apply L x₀ R T ⟨hR, hRL, h1L, h2L, hT, hTL⟩ e₀]
          simp [e₀, i.isLt]
        simp [znRectLoopCurrent, hfe₀, hJe₀]
      · intro e _ hne
        by_cases hfe : f e = 0
        · rw [hfe, zero_mul]
        · have hCond : e.1.1 = dir1 0 ∧ (e.1.2 0).val = x₀ 0 + i.val ∧ (e.1.2 3).val ≤ x₀ 3 + j.val := by
            dsimp only [f] at hfe; split_ifs at hfe with hc; exact hc; exact absurd rfl hfe
          have hJe : boxInteriorRectLoopCurrent L x₀ R T e = 0 := by
            rw [boxInteriorRectLoopCurrent_apply L x₀ R T ⟨hR, hRL, h1L, h2L, hT, hTL⟩ e, if_pos hCond.1]
            have hNotT : (e.1.2 3).val ≠ x₀ 3 + T := by have := j.isLt; omega
            have hNotBase : ¬ ((e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧ (e.1.2 3).val = x₀ 3) :=
              fun h0 => hne (by
                refine boxCell_ext (congrArg Subtype.val hCond.1) fun ρ => ?_
                fin_cases ρ <;> simp [e₀, hCond.2.1, h0.1, h0.2.1, h0.2.2])
            split_ifs with h1 h2
            · exact absurd ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩ hNotBase
            · exact absurd h2.2.2.2.2 hNotT
            · rfl
          simp [znRectLoopCurrent, hJe]
      · intro h; exact absurd (Finset.mem_univ e₀) h
    by_contra hNo; push Not at hNo
    have hLHS : bDot (ZMod N) (bd (ZMod N) L 1 f) m = 0 := by
      unfold bDot; refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hFiber : p.1.1 = dir03 ∧ (p.1.2 0).val = x₀ 0 + i.val ∧ (p.1.2 3).val = x₀ 3 + j.val
      · have hmp0 : m p = 0 := by by_contra hne; exact hNo p hne hFiber.1 hFiber.2.1 hFiber.2.2
        rw [hmp0, mul_zero]
      · refine mul_eq_zero_of_left ?_ _
        simp only [bd, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_eq_zero fun μ _ => ?_
        by_cases hμ : μ ∈ p.1.1.1
        · rw [dif_pos hμ]
          by_cases hDir0 : (0 : Fin 4) ∈ p.1.1.1.erase μ
          · have hEr0 : (⟨p.1.1.1.erase μ, card_erase_of_mem p.1.1.2 hμ⟩ : Dir 1) = dir1 0 := by
              apply Subtype.ext; dsimp only
              exact (Finset.card_eq_one.mp (card_erase_of_mem p.1.1.2 hμ)).elim fun a ha => by
                have : (0 : Fin 4) = a := Finset.mem_singleton.mp (ha ▸ hDir0)
                rw [ha, ← this]; rfl
            have hμne0 : μ ≠ 0 := (Finset.mem_erase.mp hDir0).1.symm
            by_cases hμ3 : μ = 3
            · subst hμ3
              have hp03 : p.1.1 = dir03 := by
                apply Subtype.ext
                have hIns := Finset.insert_erase hμ
                rw [show p.1.1.1.erase 3 = {0} from congrArg Subtype.val hEr0] at hIns
                rw [← hIns]; decide
              have hStep0 : (boxStep p.1.2 3 (p.2 3 hμ) 0).val = (p.1.2 0).val := by simp [boxStep]
              have hStep3 : (boxStep p.1.2 3 (p.2 3 hμ) 3).val = (p.1.2 3).val + 1 :=
                boxStep_self p.1.2 3 (p.2 3 hμ)
              have hEqF : f (boxFacePlus p 3 hμ) = f (boxFaceMinus p 3 hμ) := by
                simp only [f, boxFacePlus, boxFaceMinus, hEr0, hStep0, hStep3, true_and]
                by_cases hi : (p.1.2 0).val = x₀ 0 + i.val
                · have hjne : (p.1.2 3).val ≠ x₀ 3 + j.val := fun hj => hFiber ⟨hp03, hi, hj⟩
                  rcases lt_or_gt_of_ne hjne with hlt | hgt
                  · simp [hi, hlt.le, show (p.1.2 3).val + 1 ≤ x₀ 3 + j.val by omega]
                  · simp [hi, show ¬ (p.1.2 3).val ≤ x₀ 3 + j.val by omega,
                      show ¬ (p.1.2 3).val + 1 ≤ x₀ 3 + j.val by omega]
                · simp [hi]
              rw [hEqF, sub_self, mul_zero]
            · have hEqF : f (boxFacePlus p μ hμ) = f (boxFaceMinus p μ hμ) := by
                have h0 : (boxStep p.1.2 μ (p.2 μ hμ) 0).val = (p.1.2 0).val := by
                  simp [boxStep, hμne0.symm]
                have h3 : (boxStep p.1.2 μ (p.2 μ hμ) 3).val = (p.1.2 3).val := by
                  simp [boxStep, Ne.symm hμ3]
                simp only [f, boxFacePlus, boxFaceMinus, h0, h3]
              rw [hEqF, sub_self, mul_zero]
          · have hNot0 : (⟨p.1.1.1.erase μ, card_erase_of_mem p.1.1.2 hμ⟩ : Dir 1) ≠ dir1 0 := fun h => by
              have h' := congrArg Subtype.val h; dsimp only at h'
              exact hDir0 (by rw [h']; exact Finset.mem_singleton_self 0)
            have h1 : f (boxFacePlus p μ hμ) = 0 := by dsimp only [f]; simp [boxFacePlus, hNot0]
            have h2 : f (boxFaceMinus p μ hμ) = 0 := by dsimp only [f]; simp [boxFaceMinus, hNot0]
            rw [h1, h2, sub_self, mul_zero]
        · rw [dif_neg hμ]
    rw [hLHS, hRHS] at hDot; exact hq (neg_eq_zero.mp hDot.symm)
  choose g hg using hHit
  have hInj : Set.InjOn g (Finset.univ : Finset (Fin R × Fin T)) := fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hEq => by
    have h1 := hg (i₁, j₁); have h2 := hg (i₂, j₂)
    exact Prod.ext (Fin.ext (by have := h1.2.2.1.symm.trans (hEq ▸ h2.2.2.1); omega))
      (Fin.ext (by have := h1.2.2.2.symm.trans (hEq ▸ h2.2.2.2); omega))
  have hMap : ∀ ij ∈ (Finset.univ : Finset (Fin R × Fin T)),
      g ij ∈ (Finset.univ : Finset (BoxCell L 2)).filter (fun p => m p ≠ 0) :=
    fun ij _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hg ij).1⟩
  simpa [Fintype.card_prod] using Finset.card_le_card_of_injOn g hMap hInj

/-- Integer corollary of `zn_interior_area_le_card_supp_of_bdAdj_eq`. -/
lemma zn_int_area_le_card_supp_of_bdAdj_eq (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    (x₀ : Fin 4 → ℕ) (R T : ℕ) (hV : InteriorRectValid L x₀ R T)
    {q : ℤ} (hq : (q : ZMod N) ≠ 0) {m : BCochain ℤ L 2}
    (hm : bdAdj (ZMod N) L 1 (intToZModCochain N m) = -(znRectLoopCurrent L N x₀ q R T)) :
    R * T ≤ ((Finset.univ : Finset (BoxCell L 2)).filter (fun p => m p ≠ 0)).card := by
  refine (zn_interior_area_le_card_supp_of_bdAdj_eq L N x₀ R T hV hq hm).trans ?_
  refine Finset.card_le_card fun p hp => ?_
  rw [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, fun h0 => hp.2 ?_⟩
  simp [intToZModCochain, h0]

/-- Shared `bdAdj` locality lemma over `ZMod N`: if `f` vanishes on every plaquette incident to
edge `e`, then `d₁* f e = 0`. -/
lemma zn_bdAdj_zero_of_incPlaqs_zero (L : Fin 4 → ℕ) (N : ℕ) (f : BCochain (ZMod N) L 2)
    (e : BoxCell L 1) (hf : ∀ p ∈ edgeIncPlaqs e, f p = 0) :
    bdAdj (ZMod N) L 1 f e = 0 := by
  simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero fun μ _ => ?_
  by_cases hμ : μ ∉ e.1.1.1
  · rw [dif_pos hμ]
    have h1 : (if hpos : 0 < (e.1.2 μ).val then f (boxCofaceBack e μ hμ hpos) else 0) = 0 := by
      split_ifs with hpos
      · exact hf _ (Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by
          rw [dif_pos hμ, Finset.mem_union]; left; rw [dif_pos hpos]; exact Finset.mem_singleton_self _⟩)
      · rfl
    have h2 : (if hlt : (e.1.2 μ).val + 1 < L μ then f (boxCofaceFwd e μ hμ hlt) else 0) = 0 := by
      split_ifs with hlt
      · exact hf _ (Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by
          rw [dif_pos hμ, Finset.mem_union]; right; rw [dif_pos hlt]; exact Finset.mem_singleton_self _⟩)
      · rfl
    rw [h1, h2, sub_self, mul_zero]
  · rw [dif_neg hμ]

/-- Root plaquette cardinality bound `|rootPlaqs| ≤ 24 * (R * T)` for any valid interior `R × T`
rectangle in `Λ_L`. -/
lemma zn_card_rootPlaqs_le (L : Fin 4 → ℕ) (x₀ : Fin 4 → ℕ) (R T : ℕ)
    (hV : InteriorRectValid L x₀ R T) :
    (((Finset.univ : Finset (BoxCell L 1)).filter
      (fun e => boxInteriorRectLoopCurrent L x₀ R T e ≠ 0)).biUnion edgeIncPlaqs).card ≤
      24 * (R * T) := by
  rcases hV with ⟨hR, hRL, h1L, h2L, hT, hTL⟩
  have hV' : InteriorRectValid L x₀ R T := ⟨hR, hRL, h1L, h2L, hT, hTL⟩
  let F0b : Finset (BoxCell L 1) := Finset.univ.image fun k : Fin R =>
    ⟨(dir1 0, fun μ => if h0 : μ = 0 then ⟨x₀ 0 + k.val, by subst h0; have := k.isLt; omega⟩
        else if h1 : μ = 1 then ⟨x₀ 1, by subst h1; exact h1L⟩ else if h2 : μ = 2 then ⟨x₀ 2, by subst h2; exact h2L⟩
        else ⟨x₀ 3, by have h3 : μ = 3 := (by fin_cases μ <;> simp_all); rw [h3]; omega⟩),
      fun μ hμ => by have h0 : μ = 0 := Finset.mem_singleton.mp hμ; subst h0; simp only [↓reduceDIte]; have := k.isLt; omega⟩
  let F0t : Finset (BoxCell L 1) := Finset.univ.image fun k : Fin R =>
    ⟨(dir1 0, fun μ => if h0 : μ = 0 then ⟨x₀ 0 + k.val, by subst h0; have := k.isLt; omega⟩
        else if h1 : μ = 1 then ⟨x₀ 1, by subst h1; exact h1L⟩ else if h2 : μ = 2 then ⟨x₀ 2, by subst h2; exact h2L⟩
        else ⟨x₀ 3 + T, by have h3 : μ = 3 := (by fin_cases μ <;> simp_all); rw [h3]; exact hTL⟩),
      fun μ hμ => by have h0 : μ = 0 := Finset.mem_singleton.mp hμ; subst h0; simp only [↓reduceDIte]; have := k.isLt; omega⟩
  let F3r : Finset (BoxCell L 1) := Finset.univ.image fun k : Fin T =>
    ⟨(dir1 3, fun μ => if h0 : μ = 0 then ⟨x₀ 0 + R, by subst h0; exact hRL⟩
        else if h1 : μ = 1 then ⟨x₀ 1, by subst h1; exact h1L⟩ else if h2 : μ = 2 then ⟨x₀ 2, by subst h2; exact h2L⟩
        else ⟨x₀ 3 + k.val, by have h3 : μ = 3 := (by fin_cases μ <;> simp_all); rw [h3]; have := k.isLt; omega⟩),
      fun μ hμ => by have h3 : μ = 3 := Finset.mem_singleton.mp hμ; subst h3; simp only [↓reduceDIte, (by decide : (3 : Fin 4) ≠ 0), (by decide : (3 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 2)]; have := k.isLt; omega⟩
  let F3l : Finset (BoxCell L 1) := Finset.univ.image fun k : Fin T =>
    ⟨(dir1 3, fun μ => if h0 : μ = 0 then ⟨x₀ 0, by subst h0; omega⟩
        else if h1 : μ = 1 then ⟨x₀ 1, by subst h1; exact h1L⟩ else if h2 : μ = 2 then ⟨x₀ 2, by subst h2; exact h2L⟩
        else ⟨x₀ 3 + k.val, by have h3 : μ = 3 := (by fin_cases μ <;> simp_all); rw [h3]; have := k.isLt; omega⟩),
      fun μ hμ => by have h3 : μ = 3 := Finset.mem_singleton.mp hμ; subst h3; simp only [↓reduceDIte, (by decide : (3 : Fin 4) ≠ 0), (by decide : (3 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 2)]; have := k.isLt; omega⟩
  let B := (Finset.univ : Finset (BoxCell L 1)).filter (fun e => boxInteriorRectLoopCurrent L x₀ R T e ≠ 0)
  have hSub : B ⊆ (F0b ∪ F0t) ∪ (F3r ∪ F3l) := fun e he => by
    have hne : boxInteriorRectLoopCurrent L x₀ R T e ≠ 0 := (Finset.mem_filter.mp he).2
    rw [boxInteriorRectLoopCurrent_apply L x₀ R T hV' e] at hne
    simp only [Finset.mem_union]
    by_cases h0 : e.1.1 = dir1 0
    · rw [if_pos h0] at hne; left
      by_cases hb : x₀ 0 ≤ (e.1.2 0).val ∧ (e.1.2 0).val < x₀ 0 + R ∧ (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧ (e.1.2 3).val = x₀ 3
      · left; refine Finset.mem_image.mpr ⟨⟨(e.1.2 0).val - x₀ 0, by omega⟩, Finset.mem_univ _,
          boxCell_ext (congrArg Subtype.val h0.symm) fun ρ => by fin_cases ρ <;> simp [hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2]; omega⟩
      · rw [if_neg hb] at hne
        by_cases ht : x₀ 0 ≤ (e.1.2 0).val ∧ (e.1.2 0).val < x₀ 0 + R ∧ (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧ (e.1.2 3).val = x₀ 3 + T
        · right; refine Finset.mem_image.mpr ⟨⟨(e.1.2 0).val - x₀ 0, by omega⟩, Finset.mem_univ _,
            boxCell_ext (congrArg Subtype.val h0.symm) fun ρ => by fin_cases ρ <;> simp [ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2]; omega⟩
        · rw [if_neg ht] at hne; exact absurd rfl hne
    · rw [if_neg h0] at hne
      by_cases h3 : e.1.1 = dir1 3
      · rw [if_pos h3] at hne; right
        by_cases hr : (e.1.2 0).val = x₀ 0 + R ∧ (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧ x₀ 3 ≤ (e.1.2 3).val ∧ (e.1.2 3).val < x₀ 3 + T
        · left; refine Finset.mem_image.mpr ⟨⟨(e.1.2 3).val - x₀ 3, by omega⟩, Finset.mem_univ _,
            boxCell_ext (congrArg Subtype.val h3.symm) fun ρ => by fin_cases ρ <;> simp [hr.1, hr.2.1, hr.2.2.1]; omega⟩
        · rw [if_neg hr] at hne
          by_cases hl : (e.1.2 0).val = x₀ 0 ∧ (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧ x₀ 3 ≤ (e.1.2 3).val ∧ (e.1.2 3).val < x₀ 3 + T
          · right; refine Finset.mem_image.mpr ⟨⟨(e.1.2 3).val - x₀ 3, by omega⟩, Finset.mem_univ _,
              boxCell_ext (congrArg Subtype.val h3.symm) fun ρ => by fin_cases ρ <;> simp [hl.1, hl.2.1, hl.2.2.1]; omega⟩
          · rw [if_neg hl] at hne; exact absurd rfl hne
      · rw [if_neg h3] at hne; exact absurd rfl hne
  have hCardB : B.card ≤ 2 * R + 2 * T := by
    calc B.card ≤ ((F0b ∪ F0t) ∪ (F3r ∪ F3l)).card := Finset.card_le_card hSub
      _ ≤ (F0b ∪ F0t).card + (F3r ∪ F3l).card := Finset.card_union_le _ _
      _ ≤ (F0b.card + F0t.card) + (F3r.card + F3l.card) :=
          Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ ≤ (R + R) + (T + T) := by
          have c1 : F0b.card ≤ R := Finset.card_image_le.trans (by simp)
          have c2 : F0t.card ≤ R := Finset.card_image_le.trans (by simp)
          have c3 : F3r.card ≤ T := Finset.card_image_le.trans (by simp)
          have c4 : F3l.card ≤ T := Finset.card_image_le.trans (by simp); omega
      _ = 2 * R + 2 * T := by omega
  have h1 : (B.biUnion edgeIncPlaqs).card ≤ B.card * 6 := by
    calc (B.biUnion edgeIncPlaqs).card ≤ ∑ e ∈ B, (edgeIncPlaqs e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ B, 6 := Finset.sum_le_sum fun e _ => card_edgeIncPlaqs_le e
      _ = B.card * 6 := by simp
  have h2 : 2 * R + 2 * T ≤ 4 * (R * T) := by nlinarith
  change (B.biUnion edgeIncPlaqs).card ≤ 24 * (R * T); omega

/-- **Shared Cluster Tail Bound (`0 < β ≤ 1 / 210`):**
Sums `exp(-‖m₀‖₂² / (2β))` over all integer 2-cochains `m₀` whose support lies in the family of
connected clusters of size `≥ R * T` rooted at `rootPlaqs` (`|rootPlaqs| ≤ 24 * R * T`). -/
theorem zn_cluster_tail_bound_le_exp (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (hβSmall : β ≤ 1 / 210)
    (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) (rootPlaqs : Finset (BoxCell L 2))
    (hCardRoot : rootPlaqs.card ≤ 24 * (R * T)) :
    let BClust := (Finset.Icc (R * T) (Fintype.card (BoxCell L 2))).biUnion (frontierSets boxPlaqAdj rootPlaqs)
    (∑' m₀ : { m₀ : BCochain ℤ L 2 // (Finset.univ.filter (fun p => m₀ p ≠ 0)) ∈ BClust },
      Real.exp (-((bDot ℤ m₀.1 m₀.1 : ℝ) / (2 * β)))) ≤
      Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ)) := by
  classical
  intro BClust
  let M_all := Fintype.card (BoxCell L 2)
  let w : BCochain ℤ L 2 → ℝ := fun m => Real.exp (-((bDot ℤ m m : ℝ) / (2 * β)))
  have hSumAll := summable_dual_m_weight L hβ
  let g1 : { r : ℤ // r ≠ 0 } → ℝ := fun r => Real.exp (-((1 / (2 * β)) * (r.1 : ℝ) ^ 2))
  let c₁ : ℝ := ∑' r : { r : ℤ // r ≠ 0 }, g1 r
  have hcGe2 : 2 ≤ 1 / (2 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hc1Le : c₁ ≤ 4 * Real.exp (-(1 / (2 * β))) := tsum_exp_neg_mul_sq_ne_zero_le hcGe2
  have hc1nn : 0 ≤ c₁ := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hSumG1 : Summable g1 :=
    (summable_exp_neg_mul_sq (by positivity)).comp_injective Subtype.val_injective
  have hFiber : ∀ C₀ ∈ BClust,
      (∑' m₀ : { m₀ : BCochain ℤ L 2 // Finset.univ.filter (fun p => m₀ p ≠ 0) = C₀ }, w m₀.1) =
        c₁ ^ C₀.card := by
    intro C₀ _
    let eqv : { m₀ : BCochain ℤ L 2 // Finset.univ.filter (fun p => m₀ p ≠ 0) = C₀ } ≃
        (C₀ → { r : ℤ // r ≠ 0 }) :=
      { toFun := fun ⟨m₀, hm₀⟩ p => ⟨m₀ p.1, by have hp := p.2; simp only [← hm₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp⟩
        invFun := fun f => ⟨fun p => if h : p ∈ C₀ then (f ⟨p, h⟩).1 else 0, by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : p ∈ C₀; (rw [dif_pos h]; simp [h, (f ⟨p, h⟩).2]); rw [dif_neg h]; simp [h]⟩
        left_inv := fun ⟨m₀, hm₀⟩ => Subtype.ext (funext fun p => by
          dsimp only; by_cases h : p ∈ C₀; (exact dif_pos h)
          rw [dif_neg h]; by_contra hne; exact h (hm₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => hne h0.symm⟩))
        right_inv := fun f => funext fun ⟨p, hp⟩ => by apply Subtype.ext; dsimp only; exact dif_pos hp }
    have hwEq : ∀ f : C₀ → { r : ℤ // r ≠ 0 }, w (eqv.symm f).1 = ∏ p : C₀, g1 (f p) := fun f => by
      dsimp only [w, eqv, g1, Equiv.coe_fn_symm_mk]; rw [← Real.exp_sum]; congr 1
      unfold bDot
      rw [show ∑ p : BoxCell L 2, (if h : p ∈ C₀ then (f ⟨p, h⟩).1 else 0) * (if h : p ∈ C₀ then (f ⟨p, h⟩).1 else 0) =
          ∑ p ∈ C₀, (if h : p ∈ C₀ then (f ⟨p, h⟩).1 * (f ⟨p, h⟩).1 else 0) from by
        rw [Finset.sum_subset (Finset.subset_univ C₀)]
        · exact Finset.sum_congr rfl fun p _ => by by_cases hp : p ∈ C₀ <;> simp [hp]
        · intro p _ hp; simp [hp]]
      rw [← Finset.sum_coe_sort C₀]; push_cast; rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => by simp only [dif_pos p.2]; push_cast; ring
    rw [← eqv.symm.tsum_eq]; simp_rw [hwEq]
    exact (tsum_finset_pi_prod (fun _ => (Real.exp_pos _).le) hSumG1 C₀).2
  have hGroupSum :
      (∑' m₀ : { m₀ : BCochain ℤ L 2 // Finset.univ.filter (fun p => m₀ p ≠ 0) ∈ BClust }, w m₀.1) =
        ∑ C₀ ∈ BClust, c₁ ^ C₀.card := by
    rw [tsum_subtype_mem_finset w (fun m₀ => Finset.univ.filter fun p => m₀ p ≠ 0) BClust hSumAll
      (fun _ => (Real.exp_pos _).le)]
    exact Finset.sum_congr rfl fun C₀ hC₀ => hFiber C₀ hC₀
  change (∑' m₀ : { m₀ : BCochain ℤ L 2 // Finset.univ.filter (fun p => m₀ p ≠ 0) ∈ BClust }, w m₀.1) ≤ _
  rw [hGroupSum]
  have hBaseLe : (2 : ℝ) ^ 48 * c₁ ≤ (1 / 2 : ℝ) * Real.exp (-(1 / (4 * β))) := by
    have hExp51 : (2 : ℝ) ^ 51 ≤ Real.exp (1 / (4 * β)) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h51 : (51 : ℝ) ≤ 1 / (4 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
      calc (2 : ℝ) ^ 51 ≤ (Real.exp 1) ^ 51 := pow_le_pow_left₀ (by norm_num) h2e 51
        _ = Real.exp 51 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (1 / (4 * β)) := Real.exp_le_exp.mpr h51
    calc (2 : ℝ) ^ 48 * c₁ ≤ (2 : ℝ) ^ 48 * (4 * Real.exp (-(1 / (2 * β)))) :=
          mul_le_mul_of_nonneg_left hc1Le (by positivity)
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ 51 * Real.exp (-(1 / (2 * β)))) := by ring
      _ ≤ (1 / 2 : ℝ) * (Real.exp (1 / (4 * β)) * Real.exp (-(1 / (2 * β)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExp51 (Real.exp_pos _).le) (by norm_num)
      _ = (1 / 2 : ℝ) * Real.exp (-(1 / (4 * β))) := by rw [← Real.exp_add]; congr 2; ring
  have hDisj : Set.PairwiseDisjoint (Finset.Icc (R * T) M_all : Set ℕ) (frontierSets boxPlaqAdj rootPlaqs) :=
    fun n₁ _ n₂ _ hne => Finset.disjoint_left.mpr fun C h1 h2 => by
      simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  rw [show BClust = (Finset.Icc (R * T) M_all).biUnion (frontierSets boxPlaqAdj rootPlaqs) from rfl,
    Finset.sum_biUnion hDisj]
  have hEachN : ∀ n ∈ Finset.Icc (R * T) M_all,
      ∑ C₀ ∈ frontierSets boxPlaqAdj rootPlaqs n, c₁ ^ C₀.card ≤
        ((1 / 2 : ℝ) * Real.exp (-(1 / (4 * β)))) ^ n := fun n hn => by
    have hnGe : R * T ≤ n := (Finset.mem_Icc.mp hn).1
    have hCardF := card_frontierSets_le boxPlaqAdj card_boxPlaqAdj_le n rootPlaqs
    have hCard48 : ((frontierSets boxPlaqAdj rootPlaqs n).card : ℝ) ≤ ((2 : ℝ) ^ 48) ^ n := by
      have hNat : (frontierSets boxPlaqAdj rootPlaqs n).card ≤ (2 ^ 48) ^ n :=
        hCardF.trans (by
          calc 2 ^ rootPlaqs.card * (2 ^ 24) ^ n ≤ 2 ^ (24 * n) * (2 ^ 24) ^ n :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega)
                  (hCardRoot.trans (Nat.mul_le_mul_left 24 hnGe)))
            _ = (2 ^ 24) ^ n * (2 ^ 24) ^ n := by rw [pow_mul]
            _ = (2 ^ 48) ^ n := by rw [← mul_pow]; norm_num)
      exact_mod_cast hNat
    calc ∑ C₀ ∈ frontierSets boxPlaqAdj rootPlaqs n, c₁ ^ C₀.card
        = ∑ _C₀ ∈ frontierSets boxPlaqAdj rootPlaqs n, c₁ ^ n := Finset.sum_congr rfl fun C₀ hC₀ => by
            simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and] at hC₀; rw [hC₀.1]
      _ = ((frontierSets boxPlaqAdj rootPlaqs n).card : ℝ) * c₁ ^ n := by simp
      _ ≤ ((2 : ℝ) ^ 48) ^ n * c₁ ^ n := mul_le_mul_of_nonneg_right hCard48 (pow_nonneg hc1nn n)
      _ = ((2 : ℝ) ^ 48 * c₁) ^ n := (mul_pow _ _ _).symm
      _ ≤ ((1 / 2 : ℝ) * Real.exp (-(1 / (4 * β)))) ^ n := pow_le_pow_left₀ (by positivity) hBaseLe n
  set u : ℝ := (1 / 2 : ℝ) * Real.exp (-(1 / (4 * β)))
  have hu0 : 0 ≤ u := by positivity
  have huLe : u ≤ 1 / 2 := by
    have hE : Real.exp (-(1 / (4 * β))) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
    simpa [u] using mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hRTpos : 1 ≤ R * T := Nat.mul_pos hR hT
  calc ∑ n ∈ Finset.Icc (R * T) M_all, ∑ C₀ ∈ frontierSets boxPlaqAdj rootPlaqs n, c₁ ^ C₀.card
      ≤ ∑ n ∈ Finset.Icc (R * T) M_all, u ^ n := Finset.sum_le_sum hEachN
    _ ≤ ∑' k : ℕ, u ^ (R * T + k) := by
        have hSumK : Summable (fun k : ℕ => u ^ (R * T + k)) := by
          simp_rw [pow_add]; exact (summable_geometric_of_lt_one hu0 (by linarith)).mul_left _
        have hInj : Function.Injective (fun n : Finset.Icc (R * T) M_all => n.1 - R * T) := fun a b h => by
          apply Subtype.ext; dsimp only at h
          have ha := (Finset.mem_Icc.mp a.2).1; have hb := (Finset.mem_Icc.mp b.2).1; omega
        rw [← Finset.sum_coe_sort (Finset.Icc (R * T) M_all)]
        have hRe : ∑ n : Finset.Icc (R * T) M_all, u ^ n.1 =
            ∑ n : Finset.Icc (R * T) M_all, u ^ (R * T + (n.1 - R * T)) :=
          Finset.sum_congr rfl fun n _ => by rw [Nat.add_sub_of_le (Finset.mem_Icc.mp n.2).1]
        rw [hRe, ← Finset.sum_image (s := Finset.univ) (f := fun k => u ^ (R * T + k))
            (g := fun n : Finset.Icc (R * T) M_all => n.1 - R * T) (fun _ _ _ _ h => hInj h)]
        exact hSumK.sum_le_tsum _ fun _ _ => pow_nonneg hu0 _
    _ = u ^ (R * T) * (1 - u)⁻¹ := by
        simp_rw [pow_add]; rw [tsum_mul_left, tsum_geometric_of_lt_one hu0 (by linarith)]
    _ ≤ (1 / 2 : ℝ) ^ (R * T) * Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ)) * 2 := by
        have hInv : (1 - u)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have huPow : u ^ (R * T) =
            (1 / 2 : ℝ) ^ (R * T) * Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ)) := by
          simp only [u, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        rw [huPow]; exact mul_le_mul_of_nonneg_left hInv (by positivity)
    _ ≤ Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ)) := by
        have hPow : (1 / 2 : ℝ) ^ (R * T) ≤ 1 / 2 := by
          calc (1 / 2 : ℝ) ^ (R * T) ≤ (1 / 2 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hRTpos
            _ = 1 / 2 := pow_one _
        nlinarith [Real.exp_pos (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ))]

/-! ### 2. Free-BC Small-`β` Area Law and Dual Large-`β` Cold-BC 't Hooft Area Law -/

/-- **Free-BC Position-, Volume-, and `N`-Uniform Small-`β` Area Law (`0 < β ≤ 1 / 210`):**
For every `N ≥ 1`, `0 < β ≤ 1 / 210`, every charge `q : ℤ` with `(q : ZMod N) ≠ 0`, every box
`Λ_L`, and every valid interior `R × T` rectangle `(x₀, R, T)` in `Λ_L`,
`0 < znFreeWilsonExpectRe L N β (znRectLoopCurrent L N x₀ q R T) ≤ exp(-(1 / (4 * β)) * (R * T))`. -/
theorem znFree_interiorRect_area_law (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    {β : ℝ} (hβ : 0 < β) (hβSmall : β ≤ 1 / 210)
    (x₀ : Fin 4 → ℕ) {q : ℤ} (hq : (q : ZMod N) ≠ 0) (R T : ℕ)
    (hV : InteriorRectValid L x₀ R T) :
    0 < znFreeWilsonExpectRe L N β (znRectLoopCurrent L N x₀ q R T) ∧
    znFreeWilsonExpectRe L N β (znRectLoopCurrent L N x₀ q R T) ≤
      Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ)) := by
  classical
  have hR : 1 ≤ R := hV.1
  have hT : 1 ≤ T := hV.2.2.2.2.1
  have hPos : 0 < znFreeWilsonExpectRe L N β (znRectLoopCurrent L N x₀ q R T) := by
    have hDom := boxVillainWilsonExpect_le_znFreeWilsonExpectRe L N hβ q (boxInteriorRectLoopCurrent L x₀ R T)
    have hU1Pos := boxVillainWilsonExpect_re_pos L hβ q (boxInteriorRectSurface L x₀ R T) rfl
    exact lt_of_lt_of_le hU1Pos hDom
  refine ⟨hPos, ?_⟩
  let J := znRectLoopCurrent L N x₀ q R T
  rw [znFreeWilsonExpectRe_eq_dual_int L N hβ J]
  let B : Finset (BoxCell L 1) :=
    (Finset.univ : Finset (BoxCell L 1)).filter (fun e => boxInteriorRectLoopCurrent L x₀ R T e ≠ 0)
  let rootPlaqs : Finset (BoxCell L 2) := B.biUnion edgeIncPlaqs
  let w : BCochain ℤ L 2 → ℝ := fun m => Real.exp (-((bDot ℤ m m : ℝ) / (2 * β)))
  have hSumAll := summable_dual_m_weight L hβ
  have hSumDen : Summable (fun m : { m : BCochain ℤ L 2 // bdAdj (ZMod N) L 1 (intToZModCochain N m) = 0 } => w m.1) :=
    hSumAll.comp_injective Subtype.val_injective
  have hDenPos : 0 < ∑' m : { m : BCochain ℤ L 2 // bdAdj (ZMod N) L 1 (intToZModCochain N m) = 0 }, w m.1 :=
    lt_of_lt_of_le (Real.exp_pos _)
      (hSumDen.le_tsum ⟨0, by rw [show intToZModCochain N (0 : BCochain ℤ L 2) = 0 from funext fun _ => Int.cast_zero, map_zero]⟩
        fun _ _ => (Real.exp_pos _).le)
  have hCardRoot : rootPlaqs.card ≤ 24 * (R * T) := zn_card_rootPlaqs_le L x₀ R T hV
  let BClust := (Finset.Icc (R * T) (Fintype.card (BoxCell L 2))).biUnion (frontierSets boxPlaqAdj rootPlaqs)
  let bdryType := { m₀ : BCochain ℤ L 2 // (Finset.univ.filter (fun p => m₀ p ≠ 0)) ∈ BClust }
  have hSumBdry : Summable (fun m₀ : bdryType => w m₀.1) := hSumAll.comp_injective Subtype.val_injective
  have hNumLe : (∑' m : { m : BCochain ℤ L 2 // bdAdj (ZMod N) L 1 (intToZModCochain N m) = -J }, w m.1) ≤
      (∑' m₀ : bdryType, w m₀.1) *
        (∑' m_ext : { m : BCochain ℤ L 2 // bdAdj (ZMod N) L 1 (intToZModCochain N m) = 0 }, w m_ext.1) := by
    have hProdSum : Summable (fun p : bdryType × { m : BCochain ℤ L 2 // bdAdj (ZMod N) L 1 (intToZModCochain N m) = 0 } =>
        w p.1.1 * w p.2.1) := by
      refine summable_of_sum_le (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (c := (∑' m₀ : bdryType, w m₀.1) *
          (∑' m_ext : { m : BCochain ℤ L 2 // bdAdj (ZMod N) L 1 (intToZModCochain N m) = 0 }, w m_ext.1)) fun F => ?_
      calc ∑ p ∈ F, w p.1.1 * w p.2.1
          ≤ ∑ p ∈ F.image Prod.fst ×ˢ F.image Prod.snd, w p.1.1 * w p.2.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩)
              fun _ _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        _ = (∑ a ∈ F.image Prod.fst, w a.1) * (∑ b ∈ F.image Prod.snd, w b.1) := by
            rw [Finset.sum_product, Finset.sum_mul_sum]
        _ ≤ _ := mul_le_mul (hSumBdry.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le)
            (hSumDen.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le)
            (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (tsum_nonneg fun _ => (Real.exp_pos _).le)
    rw [hSumBdry.tsum_mul_tsum hSumDen hProdSum]
    let split : { m : BCochain ℤ L 2 // bdAdj (ZMod N) L 1 (intToZModCochain N m) = -J } →
        bdryType × { m : BCochain ℤ L 2 // bdAdj (ZMod N) L 1 (intToZModCochain N m) = 0 } := fun ⟨m, hm⟩ =>
      let S := (Finset.univ : Finset (BoxCell L 2)).filter (fun p => m p ≠ 0)
      let C₀ := S.filter (fun p => reachInGraph boxPlaqAdj rootPlaqs S p)
      let m₀ : BCochain ℤ L 2 := fun p => if p ∈ C₀ then m p else 0
      let m_ext : BCochain ℤ L 2 := fun p => if p ∈ C₀ then 0 else m p
      have hSupp0 : (Finset.univ : Finset (BoxCell L 2)).filter (fun p => m₀ p ≠ 0) = C₀ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, m₀, C₀, S]
        by_cases h : m p ≠ 0 ∧ reachInGraph boxPlaqAdj rootPlaqs (Finset.univ.filter fun p => m p ≠ 0) p <;> simp [h]
      have hAdjSplit : bdAdj (ZMod N) L 1 (intToZModCochain N m₀) = -J ∧
          bdAdj (ZMod N) L 1 (intToZModCochain N m_ext) = 0 := by
        have hSum : intToZModCochain N m = intToZModCochain N m₀ + intToZModCochain N m_ext :=
          funext fun p => by simp only [Pi.add_apply, intToZModCochain, m₀, m_ext]; split_ifs <;> simp
        have hAdjSum : ∀ e, bdAdj (ZMod N) L 1 (intToZModCochain N m₀) e +
            bdAdj (ZMod N) L 1 (intToZModCochain N m_ext) e = -(J e) := fun e =>
          congrFun (by rw [← map_add, ← hSum, hm] :
            bdAdj (ZMod N) L 1 (intToZModCochain N m₀) + bdAdj (ZMod N) L 1 (intToZModCochain N m_ext) = -J) e
        have hExtZero : bdAdj (ZMod N) L 1 (intToZModCochain N m_ext) = 0 := by
          ext e; by_cases hTouch : ∃ p ∈ C₀, p ∈ edgeIncPlaqs e
          · obtain ⟨p₀, hp₀C, hp₀e⟩ := hTouch
            refine zn_bdAdj_zero_of_incPlaqs_zero L N (intToZModCochain N m_ext) e fun p hpe => ?_
            simp only [intToZModCochain, m_ext]; by_cases hpC : p ∈ C₀
            · rw [if_pos hpC, Int.cast_zero]
            · rw [if_neg hpC]; by_contra hmpZ
              have hmp : m p ≠ 0 := fun h0 => hmpZ (by simp [h0])
              have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmp⟩
              have hAdj : boxPlaqAdj p₀ p := ⟨e, (mem_boxPlaqEdges_iff_mem_edgeIncPlaqs p₀ e).mpr hp₀e,
                (mem_boxPlaqEdges_iff_mem_edgeIncPlaqs p e).mpr hpe⟩
              rcases Finset.mem_filter.mp hp₀C with ⟨hp₀S, r, hrR, hrS, hrp₀⟩
              exact hpC (Finset.mem_filter.mpr ⟨hpS, r, hrR, hrS, hrp₀.tail ⟨hp₀S, hpS, hAdj⟩⟩)
          · push Not at hTouch
            have h0Zero : bdAdj (ZMod N) L 1 (intToZModCochain N m₀) e = 0 :=
              zn_bdAdj_zero_of_incPlaqs_zero L N (intToZModCochain N m₀) e fun p hpe => by
                simp only [intToZModCochain, m₀, if_neg (fun hpC => hTouch p hpC hpe), Int.cast_zero]
            have hJe0 : J e = 0 := by
              by_contra hJe
              have hIntJe : boxInteriorRectLoopCurrent L x₀ R T e ≠ 0 := fun h0 => hJe (by
                simp [J, znRectLoopCurrent, h0])
              have hme : bdAdj (ZMod N) L 1 (intToZModCochain N m) e ≠ 0 := by
                rw [hm]; simp [hJe]
              have hEx : ∃ p ∈ edgeIncPlaqs e, intToZModCochain N m p ≠ 0 := by
                by_contra hAll; push Not at hAll
                exact hme (zn_bdAdj_zero_of_incPlaqs_zero L N (intToZModCochain N m) e hAll)
              obtain ⟨p, hpe, hmpZ⟩ := hEx
              have hmp : m p ≠ 0 := fun h0 => hmpZ (by simp [intToZModCochain, h0])
              have hpR : p ∈ rootPlaqs := Finset.mem_biUnion.mpr
                ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIntJe⟩, hpe⟩
              have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmp⟩
              exact hTouch p (Finset.mem_filter.mpr ⟨hpS, p, hpR, hpS, .refl⟩) hpe
            have hA := hAdjSum e; rw [h0Zero, hJe0, neg_zero, zero_add] at hA; exact hA
        exact ⟨by ext e; have hA := hAdjSum e; rw [hExtZero, Pi.zero_apply, add_zero] at hA; exact hA, hExtZero⟩
      have hC0Mem : C₀ ∈ BClust := by
        refine Finset.mem_biUnion.mpr ⟨C₀.card, Finset.mem_Icc.mpr ⟨?_, Finset.card_le_univ C₀⟩, ?_⟩
        · have hArea := zn_int_area_le_card_supp_of_bdAdj_eq L N x₀ R T hV hq hAdjSplit.1
          rwa [hSupp0] at hArea
        · simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and]
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨_, r, hrR, hrS, hrPath⟩
          refine ⟨r, hrR, Finset.mem_filter.mpr ⟨hrS, r, hrR, hrS, .refl⟩, ?_⟩
          clear hx; induction hrPath with
          | refl => exact .refl
          | @tail a b hra hab ih =>
            exact (ih hab.1).tail ⟨Finset.mem_filter.mpr ⟨hab.1, r, hrR, hrS, hra⟩,
              Finset.mem_filter.mpr ⟨hab.2.1, r, hrR, hrS, hra.tail hab⟩, hab.2.2⟩
      (⟨m₀, by rwa [hSupp0]⟩, ⟨m_ext, hAdjSplit.2⟩)
    have hSplitInj : Function.Injective split := fun ⟨m₁, _⟩ ⟨m₂, _⟩ hEq => by
      apply Subtype.ext; funext p
      have h1 := congrFun (congrArg (fun x => x.1.1) hEq) p
      have h2 := congrFun (congrArg (fun x => x.2.1) hEq) p
      dsimp only [split] at h1 h2
      have hSum1 : (if p ∈ (Finset.univ.filter fun q => m₁ q ≠ 0).filter (reachInGraph boxPlaqAdj rootPlaqs (Finset.univ.filter fun q => m₁ q ≠ 0)) then m₁ p else 0) +
          (if p ∈ (Finset.univ.filter fun q => m₁ q ≠ 0).filter (reachInGraph boxPlaqAdj rootPlaqs (Finset.univ.filter fun q => m₁ q ≠ 0)) then 0 else m₁ p) = m₁ p := by
        split_ifs <;> simp
      have hSum2 : (if p ∈ (Finset.univ.filter fun q => m₂ q ≠ 0).filter (reachInGraph boxPlaqAdj rootPlaqs (Finset.univ.filter fun q => m₂ q ≠ 0)) then m₂ p else 0) +
          (if p ∈ (Finset.univ.filter fun q => m₂ q ≠ 0).filter (reachInGraph boxPlaqAdj rootPlaqs (Finset.univ.filter fun q => m₂ q ≠ 0)) then 0 else m₂ p) = m₂ p := by
        split_ifs <;> simp
      linarith
    have hSplitW : ∀ m : { m : BCochain ℤ L 2 // bdAdj (ZMod N) L 1 (intToZModCochain N m) = -J },
        w m.1 = w (split m).1.1 * w (split m).2.1 := fun ⟨m, _⟩ => by
      dsimp only [w, split]; rw [← Real.exp_add]; congr 1
      have hDot : bDot ℤ m m = bDot ℤ (fun p => if p ∈ (Finset.univ.filter fun q => m q ≠ 0).filter (reachInGraph boxPlaqAdj rootPlaqs (Finset.univ.filter fun q => m q ≠ 0)) then m p else 0)
            (fun p => if p ∈ (Finset.univ.filter fun q => m q ≠ 0).filter (reachInGraph boxPlaqAdj rootPlaqs (Finset.univ.filter fun q => m q ≠ 0)) then m p else 0) +
          bDot ℤ (fun p => if p ∈ (Finset.univ.filter fun q => m q ≠ 0).filter (reachInGraph boxPlaqAdj rootPlaqs (Finset.univ.filter fun q => m q ≠ 0)) then 0 else m p)
            (fun p => if p ∈ (Finset.univ.filter fun q => m q ≠ 0).filter (reachInGraph boxPlaqAdj rootPlaqs (Finset.univ.filter fun q => m q ≠ 0)) then 0 else m p) := by
        unfold bDot; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by dsimp only; split_ifs <;> ring
      rw [hDot, Int.cast_add]; ring
    simp_rw [hSplitW]
    exact le_of_tendsto ((hProdSum.comp_injective hSplitInj).hasSum) (Eventually.of_forall fun F => by
      dsimp only [Function.comp_apply]
      rw [← Finset.sum_image (f := fun p : bdryType × { m : BCochain ℤ L 2 // bdAdj (ZMod N) L 1 (intToZModCochain N m) = 0 } => w p.1.1 * w p.2.1)
        (g := split) (fun _ _ _ _ h => hSplitInj h)]
      exact hProdSum.sum_le_tsum _ fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hRatioLe : (∑' m : { m : BCochain ℤ L 2 // bdAdj (ZMod N) L 1 (intToZModCochain N m) = -J }, w m.1) /
      (∑' m : { m : BCochain ℤ L 2 // bdAdj (ZMod N) L 1 (intToZModCochain N m) = 0 }, w m.1) ≤
      ∑' m₀ : bdryType, w m₀.1 := by
    rw [div_le_iff₀ hDenPos]; exact hNumLe
  exact hRatioLe.trans (zn_cluster_tail_bound_le_exp L hβ hβSmall R T hR hT rootPlaqs hCardRoot)

/-- **Infinite-Volume Free-BC Small-`β` Area Law (`0 < β ≤ 1 / 210`, `(q : ZMod N) ≠ 0`):**
`0 < znFreeBulkWilson N β v₀ q R T ≤ exp(-(1 / (4 * β)) * (R * T))`. -/
theorem znFreeBulkWilson_area_law (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) (hβSmall : β ≤ 1 / 210)
    (v₀ : SiteZ4U1) {q : ℤ} (hq : (q : ZMod N) ≠ 0) (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) :
    0 < znFreeBulkWilson N β v₀ q R T ∧
    znFreeBulkWilson N β v₀ q R T ≤ Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ)) := by
  have hDom := u1VillainBulkWilson_le_znFreeBulkWilson N v₀ q R T hR hT hβ
  have hU1B := u1VillainBulkWilson_bounds v₀ q R T hR hT hβ
  refine ⟨lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos _) hU1B.1) hDom.1, ?_⟩
  refine le_of_tendsto (tendsto_znFreeRectBulk_centeredBox N v₀ q R T hR hT hβ) ?_
  filter_upwards [isExhaustionU1_centeredBox v₀ (minBoxL R T)] with n hBox
  have hIn : RectInBoxU1 (centeredBoxLo n) (centeredBoxL n) v₀ R T := ⟨hR, hT, hBox⟩
  unfold znFreeRectBulkExpect; rw [if_pos hIn]
  exact (znFree_interiorRect_area_law (centeredBoxL n) N hβ hβSmall _ hq R T
    (rectInBoxU1_to_interiorValid hIn)).2

/-- **Infinite-Volume Cold-BC 't Hooft Large-`β` Area Law (`znDualBeta N (1 / 210) ≤ β`,
`(q : ZMod N) ≠ 0`):** by exact all-`N`, all-`β` free-Wilson ↔ cold-'t Hooft duality,
`0 < znColdBulkThooft N β v₀ q R T ≤ exp(-(1 / (4 * znDualBeta N β)) * (R * T))`. -/
theorem znColdBulkThooft_area_law (N : ℕ) [NeZero N] {β : ℝ}
    (hβLarge : znDualBeta N (1 / 210) ≤ β)
    (v₀ : SiteZ4U1) {q : ℤ} (hq : (q : ZMod N) ≠ 0) (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) :
    0 < znColdBulkThooft N β v₀ q R T ∧
    znColdBulkThooft N β v₀ q R T ≤
      Real.exp (-(1 / (4 * znDualBeta N β)) * ((R * T : ℕ) : ℝ)) := by
  have hβPos : 0 < β := lt_of_lt_of_le (znDualBeta_pos (N := N) (by norm_num : (0 : ℝ) < 1 / 210)) hβLarge
  have hDualPos : 0 < znDualBeta N β := znDualBeta_pos (N := N) hβPos
  have hDualSmall : znDualBeta N β ≤ 1 / 210 := by
    have hAnti := znDualBeta_antitone (N := N) (znDualBeta_pos (N := N) (by norm_num : (0 : ℝ) < 1 / 210)) hβLarge
    rwa [znDualBeta_involutive (N := N) (by norm_num : (0 : ℝ) < 1 / 210)] at hAnti
  rw [znColdBulkThooft_eq_znFreeBulkWilson_dual N hβPos v₀ q R T]
  exact znFreeBulkWilson_area_law N hDualPos hDualSmall v₀ hq R T hR hT

end
end SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality
