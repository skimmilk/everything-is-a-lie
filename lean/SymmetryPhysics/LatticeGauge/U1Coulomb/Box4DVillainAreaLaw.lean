/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.Box4DVillainModel
import SymmetryPhysics.LatticeGauge.U1Coulomb.LatticeAnimal

/-!
# Small-`β` Finite-Box Area Law for 4D Compact `U(1)` Villain Lattice Gauge Theory on `Λ_N`

Establishes the volume-uniform finite-box small-`β` Wilson-loop area law for 4D compact `U(1)`
Villain lattice gauge theory on the free-boundary cubical box `Λ_N = [0, N - 1]^4` (`N ≥ 2`, where
`H²(Λ_N; ℤ) = H³(Λ_N; ℤ) = 0`), on the exact same model, boundary conditions, and corner/boundary
rectangular `R × T` Wilson loop at `x₁ = x₂ = 0` used for the large-`β` perimeter law:

1. **Plaquette-Edge Adjacency on `Λ_N` (`D = 24`) & Half-Hyperplane Minimal-Area Obstruction**
   (`area_le_card_supp_of_bdAdj_eq`): for every `q ≠ 0` and every `m ∈ ℤ^{C²(Λ_N)}` obeying
   `d₁* m = -q J_{R×T}`, `R * T ≤ |supp m|`.
2. **Dual Positivity Component Splitting & Volume-Uniform Area Law**
   (`boxVillain_rect_area_law`): for every `0 < β ≤ 1 / 210`, every `q ≠ 0`, every `N ≥ 2`,
   and every `1 ≤ R, T < N`,
   `0 < (boxVillainWilsonExpect (isoL N) β q (boxRectLoopCurrent N R T)).re ≤ exp(-(1 / (4 * β)) * (R * T))`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave

noncomputable section

/-! ### 1. Plaquette-Edge Adjacency & Half-Hyperplane Minimal-Area Obstruction on `Λ_N` -/

section BoxAreaObstruction

/-- The 4 boundary edges of a 2-cell (plaquette) `p` in `Λ_L`. -/
def boxPlaqEdges {L : Fin 4 → ℕ} (p : BoxCell L 2) : Finset (BoxCell L 1) :=
  (Finset.univ : Finset (Fin 4)).biUnion fun μ =>
    if h : μ ∈ p.1.1.1 then {boxFacePlus p μ h, boxFaceMinus p μ h} else ∅

/-- Two plaquettes in `Λ_L` are adjacent iff they share a boundary edge. -/
def boxPlaqAdj {L : Fin 4 → ℕ} (p q : BoxCell L 2) : Prop :=
  ∃ e : BoxCell L 1, e ∈ boxPlaqEdges p ∧ e ∈ boxPlaqEdges q

instance instDecidableBoxPlaqAdj {L : Fin 4 → ℕ} : DecidableRel (@boxPlaqAdj L) := fun _ _ => by
  unfold boxPlaqAdj; infer_instance

lemma boxPlaqAdj_symm {L : Fin 4 → ℕ} {p q : BoxCell L 2} (h : boxPlaqAdj p q) : boxPlaqAdj q p :=
  let ⟨e, hp, hq⟩ := h; ⟨e, hq, hp⟩

/-- The set of plaquettes in `Λ_L` incident to a given edge `e` (at most 6). -/
def edgeIncPlaqs {L : Fin 4 → ℕ} (e : BoxCell L 1) : Finset (BoxCell L 2) :=
  (Finset.univ : Finset (Fin 4)).biUnion fun μ =>
    if h : μ ∉ e.1.1.1 then
      (if hpos : 0 < (e.1.2 μ).val then {boxCofaceBack e μ h hpos} else ∅) ∪
      (if hlt : (e.1.2 μ).val + 1 < L μ then {boxCofaceFwd e μ h hlt} else ∅)
    else ∅

lemma mem_boxPlaqEdges_iff_mem_edgeIncPlaqs {L : Fin 4 → ℕ} (p : BoxCell L 2) (e : BoxCell L 1) :
    e ∈ boxPlaqEdges p ↔ p ∈ edgeIncPlaqs e := by
  constructor
  · intro he; unfold boxPlaqEdges at he; rcases Finset.mem_biUnion.mp he with ⟨μ, _, hμe⟩
    by_cases hμ : μ ∈ p.1.1.1
    · rw [dif_pos hμ, Finset.mem_insert, Finset.mem_singleton] at hμe
      unfold edgeIncPlaqs; refine Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, ?_⟩
      rcases hμe with rfl | rfl
      · have hNot : μ ∉ (boxFacePlus p μ hμ).1.1.1 := Finset.notMem_erase μ p.1.1.1
        have hpos : 0 < ((boxFacePlus p μ hμ).1.2 μ).val := by
          change 0 < (boxStep p.1.2 μ (p.2 μ hμ) μ).val; rw [boxStep_self]; omega
        rw [dif_pos hNot, Finset.mem_union]; left; rw [dif_pos hpos, Finset.mem_singleton]
        exact boxCell_ext (Finset.insert_erase hμ).symm fun ρ => by
          by_cases hρ : ρ = μ
          · subst hρ; simp [boxCofaceBack, boxFacePlus, boxStepBack, boxStep]
          · simp [boxCofaceBack, boxFacePlus, boxStepBack, boxStep]
      · have hNot : μ ∉ (boxFaceMinus p μ hμ).1.1.1 := Finset.notMem_erase μ p.1.1.1
        have hlt : ((boxFaceMinus p μ hμ).1.2 μ).val + 1 < L μ := p.2 μ hμ
        rw [dif_pos hNot, Finset.mem_union]; right; rw [dif_pos hlt, Finset.mem_singleton]
        exact boxCell_ext (Finset.insert_erase hμ).symm fun _ => rfl
    · rw [dif_neg hμ] at hμe; exact absurd hμe (Finset.notMem_empty _)
  · intro hp; unfold edgeIncPlaqs at hp; rcases Finset.mem_biUnion.mp hp with ⟨μ, _, hμp⟩
    by_cases hμ : μ ∉ e.1.1.1
    · rw [dif_pos hμ, Finset.mem_union] at hμp
      unfold boxPlaqEdges; refine Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, ?_⟩
      rcases hμp with hBack | hFwd
      · by_cases hpos : 0 < (e.1.2 μ).val
        · rw [dif_pos hpos, Finset.mem_singleton] at hBack; subst hBack
          have hIn : μ ∈ (boxCofaceBack e μ hμ hpos).1.1.1 := Finset.mem_insert_self μ e.1.1.1
          rw [dif_pos hIn, Finset.mem_insert]; left
          exact boxCell_ext (Finset.erase_insert hμ).symm fun ρ => by
            by_cases hρ : ρ = μ
            · subst hρ; simp [boxFacePlus, boxCofaceBack, boxStep, boxStepBack]; omega
            · simp [boxFacePlus, boxCofaceBack, boxStep, boxStepBack, hρ]
        · rw [dif_neg hpos] at hBack; exact absurd hBack (Finset.notMem_empty _)
      · by_cases hlt : (e.1.2 μ).val + 1 < L μ
        · rw [dif_pos hlt, Finset.mem_singleton] at hFwd; subst hFwd
          have hIn : μ ∈ (boxCofaceFwd e μ hμ hlt).1.1.1 := Finset.mem_insert_self μ e.1.1.1
          rw [dif_pos hIn, Finset.mem_insert, Finset.mem_singleton]; right
          exact boxCell_ext (Finset.erase_insert hμ).symm fun _ => rfl
        · rw [dif_neg hlt] at hFwd; exact absurd hFwd (Finset.notMem_empty _)
    · rw [dif_neg hμ] at hμp; exact absurd hμp (Finset.notMem_empty _)

lemma card_edgeIncPlaqs_le {L : Fin 4 → ℕ} (e : BoxCell L 1) : (edgeIncPlaqs e).card ≤ 6 := by
  let S := (Finset.univ : Finset (Fin 4)).filter (fun μ => μ ∉ e.1.1.1)
  have hCardS : S.card = 3 := by
    rw [show S = e.1.1.1ᶜ by ext μ; simp [S], Finset.card_compl, Fintype.card_fin, e.1.1.2]
  let g : Fin 4 → Finset (BoxCell L 2) := fun μ =>
    if h : μ ∉ e.1.1.1 then
      (if hpos : 0 < (e.1.2 μ).val then {boxCofaceBack e μ h hpos} else ∅) ∪
      (if hlt : (e.1.2 μ).val + 1 < L μ then {boxCofaceFwd e μ h hlt} else ∅)
    else ∅
  have hSub : edgeIncPlaqs e ⊆ S.biUnion g := fun p hp => by
    rcases Finset.mem_biUnion.mp hp with ⟨μ, _, hμp⟩
    by_cases h : μ ∉ e.1.1.1
    · exact Finset.mem_biUnion.mpr ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hμp⟩
    · rw [dif_neg h] at hμp; exact absurd hμp (Finset.notMem_empty _)
  calc (edgeIncPlaqs e).card ≤ (S.biUnion g).card := Finset.card_le_card hSub
    _ ≤ ∑ μ ∈ S, (g μ).card := Finset.card_biUnion_le
    _ ≤ ∑ _μ ∈ S, 2 := Finset.sum_le_sum fun μ _ => by
        dsimp only [g]; by_cases h : μ ∉ e.1.1.1
        · rw [dif_pos h]; refine (Finset.card_union_le _ _).trans ?_
          have c1 : (if hpos : 0 < (e.1.2 μ).val then ({boxCofaceBack e μ h hpos} : Finset _) else ∅).card ≤ 1 := by
            split_ifs <;> simp
          have c2 : (if hlt : (e.1.2 μ).val + 1 < L μ then ({boxCofaceFwd e μ h hlt} : Finset _) else ∅).card ≤ 1 := by
            split_ifs <;> simp
          omega
        · rw [dif_neg h]; simp
    _ = 6 := by rw [Finset.sum_const, hCardS]; norm_num

lemma card_boxPlaqEdges_le {L : Fin 4 → ℕ} (p : BoxCell L 2) : (boxPlaqEdges p).card ≤ 4 := by
  let g : Fin 4 → Finset (BoxCell L 1) := fun μ =>
    if h : μ ∈ p.1.1.1 then {boxFacePlus p μ h, boxFaceMinus p μ h} else ∅
  have hSub : boxPlaqEdges p ⊆ p.1.1.1.biUnion g := fun e he => by
    rcases Finset.mem_biUnion.mp he with ⟨μ, _, hμe⟩
    by_cases h : μ ∈ p.1.1.1
    · exact Finset.mem_biUnion.mpr ⟨μ, h, hμe⟩
    · rw [dif_neg h] at hμe; exact absurd hμe (Finset.notMem_empty _)
  calc (boxPlaqEdges p).card ≤ (p.1.1.1.biUnion g).card := Finset.card_le_card hSub
    _ ≤ ∑ μ ∈ p.1.1.1, (g μ).card := Finset.card_biUnion_le
    _ ≤ ∑ _μ ∈ p.1.1.1, 2 := Finset.sum_le_sum fun μ hμ => by dsimp only [g]; rw [dif_pos hμ]; exact Finset.card_le_two
    _ = 4 := by rw [Finset.sum_const, p.1.1.2]; norm_num

lemma card_boxPlaqAdj_le {L : Fin 4 → ℕ} (p : BoxCell L 2) :
    ((Finset.univ : Finset (BoxCell L 2)).filter (boxPlaqAdj p)).card ≤ 24 := by
  have hSub : (Finset.univ : Finset (BoxCell L 2)).filter (boxPlaqAdj p) ⊆
      (boxPlaqEdges p).biUnion edgeIncPlaqs := fun q hq => by
    rcases (Finset.mem_filter.mp hq).2 with ⟨e, hep, heq⟩
    exact Finset.mem_biUnion.mpr ⟨e, hep, (mem_boxPlaqEdges_iff_mem_edgeIncPlaqs q e).mp heq⟩
  calc _ ≤ ((boxPlaqEdges p).biUnion edgeIncPlaqs).card := Finset.card_le_card hSub
    _ ≤ ∑ e ∈ boxPlaqEdges p, (edgeIncPlaqs e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ boxPlaqEdges p, 6 := Finset.sum_le_sum fun e _ => card_edgeIncPlaqs_le e
    _ = (boxPlaqEdges p).card * 6 := by simp
    _ ≤ 4 * 6 := Nat.mul_le_mul_right 6 (card_boxPlaqEdges_le p)

/-- **Half-Hyperplane Minimal-Area Obstruction:** for every `q ≠ 0`, `1 ≤ R, T < N`, and every
`m ∈ ℤ^{C²(Λ_N)}` with `d₁* m = -q J_{R×T}`, `R * T ≤ (supp m).card`. -/
theorem area_le_card_supp_of_bdAdj_eq (N R T : ℕ) (hR : 1 ≤ R) (hRN : R < N)
    (hT : 1 ≤ T) (hTN : T < N) {q : ℤ} (hq : q ≠ 0) {m : BCochain ℤ (isoL N) 2}
    (hm : bdAdj ℤ (isoL N) 1 m = -(q • boxRectLoopCurrent N R T)) :
    R * T ≤ ((Finset.univ : Finset (BoxCell (isoL N) 2)).filter (fun p => m p ≠ 0)).card := by
  have hHit : ∀ ij : Fin R × Fin T,
      ∃ p : BoxCell (isoL N) 2, m p ≠ 0 ∧ p.1.1 = dir03 ∧ (p.1.2 0).val = ij.1.val ∧ (p.1.2 3).val = ij.2.val := by
    intro ⟨i, j⟩
    let f : BCochain ℤ (isoL N) 1 := fun e =>
      if e.1.1 = dir1 0 ∧ (e.1.2 0).val = i.val ∧ (e.1.2 3).val ≤ j.val then 1 else 0
    have hDot := bDot_bd_eq_bdAdj ℤ f m
    rw [hm] at hDot
    let e₀ : BoxCell (isoL N) 1 :=
      ⟨(dir1 0, fun μ => if μ = 0 then ⟨i.val, lt_trans i.isLt hRN⟩ else ⟨0, by dsimp only [isoL]; omega⟩), fun μ hμ => by
        have h0 : μ = 0 := Finset.mem_singleton.mp hμ
        subst h0; simp only [↓reduceIte, isoL]; have := i.isLt; omega⟩
    have hRHS : bDot ℤ f (-(q • boxRectLoopCurrent N R T)) = -q := by
      unfold bDot; rw [Finset.sum_eq_single e₀]
      · have hfe₀ : f e₀ = 1 := by simp [f, e₀]
        have hJe₀ : boxRectLoopCurrent N R T e₀ = 1 := by
          rw [boxRectLoopCurrent_apply N R T hR hRN hT hTN e₀]; simp [e₀, i.isLt]
        simp [hfe₀, hJe₀]
      · intro e _ hne
        by_cases hfe : f e = 0
        · rw [hfe, zero_mul]
        · have hCond : e.1.1 = dir1 0 ∧ (e.1.2 0).val = i.val ∧ (e.1.2 3).val ≤ j.val := by
            dsimp only [f] at hfe; split_ifs at hfe with hc; exact hc; exact absurd rfl hfe
          have hJe : boxRectLoopCurrent N R T e = 0 := by
            rw [boxRectLoopCurrent_apply N R T hR hRN hT hTN e, if_pos hCond.1]
            have hNotT : (e.1.2 3).val ≠ T := by have := j.isLt; omega
            have hNotAll0 : ¬ ((e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0 ∧ (e.1.2 3).val = 0) := fun h0 => hne (by
              refine boxCell_ext (congrArg Subtype.val hCond.1) fun ρ => ?_
              fin_cases ρ <;> simp [e₀, hCond.2.1, h0.1, h0.2.1, h0.2.2])
            split_ifs with h1 h2
            · exact absurd ⟨h1.2.1, h1.2.2.1, h1.2.2.2⟩ hNotAll0
            · exact absurd h2.2.2.2 hNotT
            · rfl
          simp [hJe]
      · intro h; exact absurd (Finset.mem_univ e₀) h
    by_contra hNo; push Not at hNo
    have hLHS : bDot ℤ (bd ℤ (isoL N) 1 f) m = 0 := by
      unfold bDot; refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hFiber : p.1.1 = dir03 ∧ (p.1.2 0).val = i.val ∧ (p.1.2 3).val = j.val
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
              have hStep3 : (boxStep p.1.2 3 (p.2 3 hμ) 3).val = (p.1.2 3).val + 1 := boxStep_self p.1.2 3 (p.2 3 hμ)
              have hEqF : f (boxFacePlus p 3 hμ) = f (boxFaceMinus p 3 hμ) := by
                simp only [f, boxFacePlus, boxFaceMinus, hEr0, hStep0, hStep3, true_and]
                by_cases hi : (p.1.2 0).val = i.val
                · have hjne : (p.1.2 3).val ≠ j.val := fun hj => hFiber ⟨hp03, hi, hj⟩
                  rcases lt_or_gt_of_ne hjne with hlt | hgt
                  · simp [hi, hlt.le, show (p.1.2 3).val + 1 ≤ j.val by omega]
                  · simp [hi, show ¬ (p.1.2 3).val ≤ j.val by omega, show ¬ (p.1.2 3).val + 1 ≤ j.val by omega]
                · simp [hi]
              rw [hEqF, sub_self, mul_zero]
            · have hEqF : f (boxFacePlus p μ hμ) = f (boxFaceMinus p μ hμ) := by
                have h0 : (boxStep p.1.2 μ (p.2 μ hμ) 0).val = (p.1.2 0).val := by simp [boxStep, hμne0.symm]
                have h3 : (boxStep p.1.2 μ (p.2 μ hμ) 3).val = (p.1.2 3).val := by simp [boxStep, Ne.symm hμ3]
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
    exact Prod.ext (Fin.ext (by rw [← h1.2.2.1, hEq, h2.2.2.1])) (Fin.ext (by rw [← h1.2.2.2, hEq, h2.2.2.2]))
  have hMap : ∀ ij ∈ (Finset.univ : Finset (Fin R × Fin T)),
      g ij ∈ (Finset.univ : Finset (BoxCell (isoL N) 2)).filter (fun p => m p ≠ 0) :=
    fun ij _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hg ij).1⟩
  simpa [Fintype.card_prod] using Finset.card_le_card_of_injOn g hMap hInj

end BoxAreaObstruction

/-! ### 2. Dual Positivity Splitting & Volume-Uniform Small-`β` Confinement Area Law -/

section VillainAreaLaw

lemma tsum_subtype_mem_finset {α β : Type*} [DecidableEq β] (f : α → ℝ) (g : α → β)
    (S : Finset β) (hf : Summable f) (hf_nn : ∀ a, 0 ≤ f a) :
    (∑' x : { a : α // g a ∈ S }, f x.1) = ∑ b ∈ S, ∑' x : { a : α // g a = b }, f x.1 := by
  have hSub : ∀ P : α → Prop, [DecidablePred P] →
      (∑' x : { a : α // P a }, f x.1) = ∑' a : α, if P a then f a else 0 := fun P _ => by
    change (∑' x : ↑({ a : α | P a } : Set α), f x.1) = _
    rw [tsum_subtype]; exact tsum_congr fun a => by simp [Set.indicator]
  rw [hSub (fun a => g a ∈ S)]
  have hSumInd : ∀ b : β, Summable (fun a : α => if g a = b then f a else 0) := fun b =>
    hf.of_nonneg_of_le (fun a => by split_ifs; exact hf_nn a; exact le_rfl)
      (fun a => by split_ifs; exact le_rfl; exact hf_nn a)
  have hPt : ∀ a : α, (if g a ∈ S then f a else 0) = ∑ b ∈ S, if g a = b then f a else 0 := fun a => by
    by_cases h : g a ∈ S
    · rw [if_pos h, Finset.sum_eq_single (g a) (fun b _ hne => if_neg hne.symm) (fun hn => absurd h hn), if_pos rfl]
    · rw [if_neg h, Finset.sum_eq_zero fun b hb => if_neg (fun heq : g a = b => h (heq ▸ hb))]
  simp_rw [hPt]
  rw [Summable.tsum_finsetSum fun b _ => hSumInd b]
  exact Finset.sum_congr rfl fun b _ => (hSub (fun a => g a = b)).symm

/-- **Volume-Uniform Finite-Box Small-`β` Area Law for 4D Compact `U(1)` Villain LGT on `Λ_N`:**
For every `0 < β ≤ 1 / 210`, every nonzero charge `q ≠ 0`, every box size `N ≥ 2`, and every
corner/boundary rectangular `R × T` Wilson loop `boxRectLoopCurrent N R T` at `x₁ = x₂ = 0`
(`1 ≤ R, T < N`),
`0 < (boxVillainWilsonExpect (isoL N) β q (boxRectLoopCurrent N R T)).re ≤ exp(-(1 / (4 * β)) * (R * T))`. -/
theorem boxVillain_rect_area_law {β : ℝ} (hβ : 0 < β) (hβSmall : β ≤ 1 / 210)
    {q : ℤ} (hq : q ≠ 0) (N R T : ℕ) (hN : 2 ≤ N)
    (hR : 1 ≤ R) (hRN : R < N) (hT : 1 ≤ T) (hTN : T < N) :
    0 < (boxVillainWilsonExpect (isoL N) β q (boxRectLoopCurrent N R T)).re ∧
    (boxVillainWilsonExpect (isoL N) β q (boxRectLoopCurrent N R T)).re ≤
      Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ)) := by
  classical
  let J := boxRectLoopCurrent N R T
  have hPos := boxVillainWilsonExpect_re_pos (isoL N) hβ q (boxRectSurface N R T) rfl
  refine ⟨hPos, ?_⟩
  rw [boxVillainWilsonExpect_eq_dual_m (isoL N) hβ q J, Complex.ofReal_re]
  let B : Finset (BoxCell (isoL N) 1) := (Finset.univ : Finset (BoxCell (isoL N) 1)).filter (fun e => J e ≠ 0)
  let R₀ : Finset (BoxCell (isoL N) 2) := B.biUnion edgeIncPlaqs
  let w : BCochain ℤ (isoL N) 2 → ℝ := fun m => Real.exp (-((bDot ℤ m m : ℝ) / (2 * β)))
  have hSumAll := summable_dual_m_weight (isoL N) hβ
  have hSumDen : Summable (fun m : { m : BCochain ℤ (isoL N) 2 // bdAdj ℤ (isoL N) 1 m = 0 } => w m.1) :=
    hSumAll.comp_injective Subtype.val_injective
  have hDenPos : 0 < ∑' m : { m : BCochain ℤ (isoL N) 2 // bdAdj ℤ (isoL N) 1 m = 0 }, w m.1 :=
    lt_of_lt_of_le (Real.exp_pos _) (hSumDen.le_tsum ⟨0, map_zero _⟩ fun _ _ => (Real.exp_pos _).le)
  have hCardB : B.card ≤ 2 * R + 2 * T := by
    let F0b : Finset (BoxCell (isoL N) 1) := Finset.univ.image fun k : Fin R =>
      ⟨(dir1 0, fun μ => if μ = 0 then ⟨k.val, lt_trans k.isLt hRN⟩ else ⟨0, by dsimp only [isoL]; omega⟩), fun μ hμ => by
        have h0 : μ = 0 := Finset.mem_singleton.mp hμ; subst h0; simp only [↓reduceIte, isoL]; have := k.isLt; omega⟩
    let F0t : Finset (BoxCell (isoL N) 1) := Finset.univ.image fun k : Fin R =>
      ⟨(dir1 0, fun μ => if μ = 0 then ⟨k.val, lt_trans k.isLt hRN⟩ else if μ = 3 then ⟨T, hTN⟩ else ⟨0, by dsimp only [isoL]; omega⟩), fun μ hμ => by
        have h0 : μ = 0 := Finset.mem_singleton.mp hμ; subst h0; simp only [↓reduceIte, isoL]; have := k.isLt; omega⟩
    let F3r : Finset (BoxCell (isoL N) 1) := Finset.univ.image fun k : Fin T =>
      ⟨(dir1 3, fun μ => if μ = 0 then ⟨R, hRN⟩ else if μ = 3 then ⟨k.val, lt_trans k.isLt hTN⟩ else ⟨0, by dsimp only [isoL]; omega⟩), fun μ hμ => by
        have h3 : μ = 3 := Finset.mem_singleton.mp hμ; subst h3; simp only [↓reduceIte, (by decide : (3 : Fin 4) ≠ 0), isoL]; have := k.isLt; omega⟩
    let F3l : Finset (BoxCell (isoL N) 1) := Finset.univ.image fun k : Fin T =>
      ⟨(dir1 3, fun μ => if μ = 3 then ⟨k.val, lt_trans k.isLt hTN⟩ else ⟨0, by dsimp only [isoL]; omega⟩), fun μ hμ => by
        have h3 : μ = 3 := Finset.mem_singleton.mp hμ; subst h3; simp only [↓reduceIte, isoL]; have := k.isLt; omega⟩
    have hSub : B ⊆ (F0b ∪ F0t) ∪ (F3r ∪ F3l) := fun e he => by
      have hne : J e ≠ 0 := (Finset.mem_filter.mp he).2
      rw [show J e = boxRectLoopCurrent N R T e from rfl, boxRectLoopCurrent_apply N R T hR hRN hT hTN e] at hne
      simp only [Finset.mem_union]
      by_cases h0 : e.1.1 = dir1 0
      · rw [if_pos h0] at hne; left
        by_cases hb : (e.1.2 0).val < R ∧ (e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0 ∧ (e.1.2 3).val = 0
        · left; refine Finset.mem_image.mpr ⟨⟨(e.1.2 0).val, hb.1⟩, Finset.mem_univ _,
            boxCell_ext (congrArg Subtype.val h0.symm) fun ρ => by fin_cases ρ <;> simp [hb.2.1, hb.2.2.1, hb.2.2.2]⟩
        · rw [if_neg hb] at hne
          by_cases ht : (e.1.2 0).val < R ∧ (e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0 ∧ (e.1.2 3).val = T
          · right; refine Finset.mem_image.mpr ⟨⟨(e.1.2 0).val, ht.1⟩, Finset.mem_univ _,
              boxCell_ext (congrArg Subtype.val h0.symm) fun ρ => by fin_cases ρ <;> simp [ht.2.1, ht.2.2.1, ht.2.2.2]⟩
          · rw [if_neg ht] at hne; exact absurd rfl hne
      · rw [if_neg h0] at hne
        by_cases h3 : e.1.1 = dir1 3
        · rw [if_pos h3] at hne; right
          by_cases hr : (e.1.2 0).val = R ∧ (e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0 ∧ (e.1.2 3).val < T
          · left; refine Finset.mem_image.mpr ⟨⟨(e.1.2 3).val, hr.2.2.2⟩, Finset.mem_univ _,
              boxCell_ext (congrArg Subtype.val h3.symm) fun ρ => by fin_cases ρ <;> simp [hr.1, hr.2.1, hr.2.2.1]⟩
          · rw [if_neg hr] at hne
            by_cases hl : (e.1.2 0).val = 0 ∧ (e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0 ∧ (e.1.2 3).val < T
            · right; refine Finset.mem_image.mpr ⟨⟨(e.1.2 3).val, hl.2.2.2⟩, Finset.mem_univ _,
                boxCell_ext (congrArg Subtype.val h3.symm) fun ρ => by fin_cases ρ <;> simp [hl.1, hl.2.1, hl.2.2.1]⟩
            · rw [if_neg hl] at hne; exact absurd rfl hne
        · rw [if_neg h3] at hne; exact absurd rfl hne
    calc B.card ≤ ((F0b ∪ F0t) ∪ (F3r ∪ F3l)).card := Finset.card_le_card hSub
      _ ≤ (F0b ∪ F0t).card + (F3r ∪ F3l).card := Finset.card_union_le _ _
      _ ≤ (F0b.card + F0t.card) + (F3r.card + F3l.card) := Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ ≤ (R + R) + (T + T) := by
          have c1 : F0b.card ≤ R := Finset.card_image_le.trans (by simp)
          have c2 : F0t.card ≤ R := Finset.card_image_le.trans (by simp)
          have c3 : F3r.card ≤ T := Finset.card_image_le.trans (by simp)
          have c4 : F3l.card ≤ T := Finset.card_image_le.trans (by simp)
          omega
      _ = 2 * R + 2 * T := by omega
  have hCardR0 : R₀.card ≤ 24 * (R * T) := by
    have h1 : R₀.card ≤ B.card * 6 := by
      calc R₀.card ≤ ∑ e ∈ B, (edgeIncPlaqs e).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ B, 6 := Finset.sum_le_sum fun e _ => card_edgeIncPlaqs_le e
        _ = B.card * 6 := by simp
    have h2 : 2 * R + 2 * T ≤ 4 * (R * T) := by nlinarith
    omega
  let M_all := Fintype.card (BoxCell (isoL N) 2)
  let BClust := (Finset.Icc (R * T) M_all).biUnion (frontierSets boxPlaqAdj R₀)
  let bdryType := { m₀ : BCochain ℤ (isoL N) 2 // (Finset.univ.filter (fun p => m₀ p ≠ 0)) ∈ BClust }
  have hSumBdry : Summable (fun m₀ : bdryType => w m₀.1) := hSumAll.comp_injective Subtype.val_injective
  have hNumLe : (∑' m : { m : BCochain ℤ (isoL N) 2 // bdAdj ℤ (isoL N) 1 m = -(q • J) }, w m.1) ≤
      (∑' m₀ : bdryType, w m₀.1) * (∑' m_ext : { m : BCochain ℤ (isoL N) 2 // bdAdj ℤ (isoL N) 1 m = 0 }, w m_ext.1) := by
    have hProdSum : Summable (fun p : bdryType × { m : BCochain ℤ (isoL N) 2 // bdAdj ℤ (isoL N) 1 m = 0 } => w p.1.1 * w p.2.1) := by
      refine summable_of_sum_le (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (c := (∑' m₀ : bdryType, w m₀.1) * (∑' m_ext : { m : BCochain ℤ (isoL N) 2 // bdAdj ℤ (isoL N) 1 m = 0 }, w m_ext.1)) fun F => ?_
      calc ∑ p ∈ F, w p.1.1 * w p.2.1
          ≤ ∑ p ∈ F.image Prod.fst ×ˢ F.image Prod.snd, w p.1.1 * w p.2.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩) fun _ _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        _ = (∑ a ∈ F.image Prod.fst, w a.1) * (∑ b ∈ F.image Prod.snd, w b.1) := by rw [Finset.sum_product, Finset.sum_mul_sum]
        _ ≤ _ := mul_le_mul (hSumBdry.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le)
            (hSumDen.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le)
            (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (tsum_nonneg fun _ => (Real.exp_pos _).le)
    rw [hSumBdry.tsum_mul_tsum hSumDen hProdSum]
    let split : { m : BCochain ℤ (isoL N) 2 // bdAdj ℤ (isoL N) 1 m = -(q • J) } →
        bdryType × { m : BCochain ℤ (isoL N) 2 // bdAdj ℤ (isoL N) 1 m = 0 } := fun ⟨m, hm⟩ =>
      let S := (Finset.univ : Finset (BoxCell (isoL N) 2)).filter (fun p => m p ≠ 0)
      let C₀ := S.filter (fun p => reachInGraph boxPlaqAdj R₀ S p)
      let m₀ : BCochain ℤ (isoL N) 2 := fun p => if p ∈ C₀ then m p else 0
      let m_ext : BCochain ℤ (isoL N) 2 := fun p => if p ∈ C₀ then 0 else m p
      have hSupp0 : (Finset.univ : Finset (BoxCell (isoL N) 2)).filter (fun p => m₀ p ≠ 0) = C₀ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, m₀, C₀, S]
        by_cases h : m p ≠ 0 ∧ reachInGraph boxPlaqAdj R₀ (Finset.univ.filter fun p => m p ≠ 0) p <;> simp [h]
      have hAdjSplit : bdAdj ℤ (isoL N) 1 m₀ = -(q • J) ∧ bdAdj ℤ (isoL N) 1 m_ext = 0 := by
        have hSum : m = m₀ + m_ext := funext fun p => by simp only [Pi.add_apply, m₀, m_ext]; split_ifs <;> simp
        have hAdjSum : ∀ e, bdAdj ℤ (isoL N) 1 m₀ e + bdAdj ℤ (isoL N) 1 m_ext e = -(q * J e) := fun e =>
          congrFun (by rw [← map_add, ← hSum, hm] : bdAdj ℤ (isoL N) 1 m₀ + bdAdj ℤ (isoL N) 1 m_ext = -(q • J)) e
        have hZeroOn : ∀ (f : BCochain ℤ (isoL N) 2) (e : BoxCell (isoL N) 1),
            (∀ p ∈ edgeIncPlaqs e, f p = 0) → bdAdj ℤ (isoL N) 1 f e = 0 := fun f e hf => by
          simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk]
          refine Finset.sum_eq_zero fun μ _ => ?_; by_cases hμ : μ ∉ e.1.1.1
          · rw [dif_pos hμ]
            have h1 : (if hpos : 0 < (e.1.2 μ).val then f (boxCofaceBack e μ hμ hpos) else 0) = 0 := by
              split_ifs with hpos
              · exact hf _ (Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by rw [dif_pos hμ, Finset.mem_union]; left; rw [dif_pos hpos]; exact Finset.mem_singleton_self _⟩)
              · rfl
            have h2 : (if hlt : (e.1.2 μ).val + 1 < N then f (boxCofaceFwd e μ hμ hlt) else 0) = 0 := by
              split_ifs with hlt
              · exact hf _ (Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by rw [dif_pos hμ, Finset.mem_union]; right; rw [dif_pos hlt]; exact Finset.mem_singleton_self _⟩)
              · rfl
            rw [h1, h2, sub_self, mul_zero]
          · rw [dif_neg hμ]
        have hExtZero : bdAdj ℤ (isoL N) 1 m_ext = 0 := by
          ext e; by_cases hTouch : ∃ p ∈ C₀, p ∈ edgeIncPlaqs e
          · obtain ⟨p₀, hp₀C, hp₀e⟩ := hTouch
            refine hZeroOn m_ext e fun p hpe => ?_
            dsimp only [m_ext]; by_cases hpC : p ∈ C₀
            · exact if_pos hpC
            · rw [if_neg hpC]; by_contra hmp
              have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmp⟩
              have hAdj : boxPlaqAdj p₀ p := ⟨e, (mem_boxPlaqEdges_iff_mem_edgeIncPlaqs p₀ e).mpr hp₀e,
                (mem_boxPlaqEdges_iff_mem_edgeIncPlaqs p e).mpr hpe⟩
              rcases Finset.mem_filter.mp hp₀C with ⟨hp₀S, r, hrR, hrS, hrp₀⟩
              exact hpC (Finset.mem_filter.mpr ⟨hpS, r, hrR, hrS, hrp₀.tail ⟨hp₀S, hpS, hAdj⟩⟩)
          · push Not at hTouch
            have h0Zero : bdAdj ℤ (isoL N) 1 m₀ e = 0 := hZeroOn m₀ e fun p hpe => by
              dsimp only [m₀]; exact if_neg fun hpC => hTouch p hpC hpe
            have hJe0 : J e = 0 := by
              by_contra hJe
              have hme : bdAdj ℤ (isoL N) 1 m e ≠ 0 := by rw [hm]; simp [hq, hJe]
              have hEx : ∃ p ∈ edgeIncPlaqs e, m p ≠ 0 := by
                by_contra hAll; push Not at hAll; exact hme (hZeroOn m e hAll)
              obtain ⟨p, hpe, hmp⟩ := hEx
              have hpR : p ∈ R₀ := Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJe⟩, hpe⟩
              have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmp⟩
              exact hTouch p (Finset.mem_filter.mpr ⟨hpS, p, hpR, hpS, .refl⟩) hpe
            have hA := hAdjSum e; rw [h0Zero, hJe0, mul_zero, neg_zero, zero_add] at hA; exact hA
        exact ⟨by ext e; have hA := hAdjSum e; rw [hExtZero, Pi.zero_apply, add_zero] at hA; exact hA, hExtZero⟩
      have hC0Mem : C₀ ∈ BClust := by
        refine Finset.mem_biUnion.mpr ⟨C₀.card, Finset.mem_Icc.mpr ⟨?_, Finset.card_le_univ C₀⟩, ?_⟩
        · have hArea := area_le_card_supp_of_bdAdj_eq N R T hR hRN hT hTN hq hAdjSplit.1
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
      have hSum1 : (if p ∈ (Finset.univ.filter fun q => m₁ q ≠ 0).filter (reachInGraph boxPlaqAdj R₀ (Finset.univ.filter fun q => m₁ q ≠ 0)) then m₁ p else 0) +
          (if p ∈ (Finset.univ.filter fun q => m₁ q ≠ 0).filter (reachInGraph boxPlaqAdj R₀ (Finset.univ.filter fun q => m₁ q ≠ 0)) then 0 else m₁ p) = m₁ p := by
        split_ifs <;> simp
      have hSum2 : (if p ∈ (Finset.univ.filter fun q => m₂ q ≠ 0).filter (reachInGraph boxPlaqAdj R₀ (Finset.univ.filter fun q => m₂ q ≠ 0)) then m₂ p else 0) +
          (if p ∈ (Finset.univ.filter fun q => m₂ q ≠ 0).filter (reachInGraph boxPlaqAdj R₀ (Finset.univ.filter fun q => m₂ q ≠ 0)) then 0 else m₂ p) = m₂ p := by
        split_ifs <;> simp
      linarith
    have hSplitW : ∀ m : { m : BCochain ℤ (isoL N) 2 // bdAdj ℤ (isoL N) 1 m = -(q • J) },
        w m.1 = w (split m).1.1 * w (split m).2.1 := fun ⟨m, _⟩ => by
      dsimp only [w, split]; rw [← Real.exp_add]; congr 1
      have hDot : bDot ℤ m m = bDot ℤ (fun p => if p ∈ (Finset.univ.filter fun q => m q ≠ 0).filter (reachInGraph boxPlaqAdj R₀ (Finset.univ.filter fun q => m q ≠ 0)) then m p else 0)
            (fun p => if p ∈ (Finset.univ.filter fun q => m q ≠ 0).filter (reachInGraph boxPlaqAdj R₀ (Finset.univ.filter fun q => m q ≠ 0)) then m p else 0) +
          bDot ℤ (fun p => if p ∈ (Finset.univ.filter fun q => m q ≠ 0).filter (reachInGraph boxPlaqAdj R₀ (Finset.univ.filter fun q => m q ≠ 0)) then 0 else m p)
            (fun p => if p ∈ (Finset.univ.filter fun q => m q ≠ 0).filter (reachInGraph boxPlaqAdj R₀ (Finset.univ.filter fun q => m q ≠ 0)) then 0 else m p) := by
        unfold bDot; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by dsimp only; split_ifs <;> ring
      rw [hDot, Int.cast_add]; ring
    simp_rw [hSplitW]
    exact le_of_tendsto ((hProdSum.comp_injective hSplitInj).hasSum) (Filter.Eventually.of_forall fun F => by
      dsimp only [Function.comp_apply]
      rw [← Finset.sum_image (f := fun p : bdryType × { m : BCochain ℤ (isoL N) 2 // bdAdj ℤ (isoL N) 1 m = 0 } => w p.1.1 * w p.2.1)
        (g := split) (fun _ _ _ _ h => hSplitInj h)]
      exact hProdSum.sum_le_tsum _ fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hRatioLe : (∑' m : { m : BCochain ℤ (isoL N) 2 // bdAdj ℤ (isoL N) 1 m = -(q • J) }, w m.1) /
      (∑' m : { m : BCochain ℤ (isoL N) 2 // bdAdj ℤ (isoL N) 1 m = 0 }, w m.1) ≤ ∑' m₀ : bdryType, w m₀.1 := by
    rw [div_le_iff₀ hDenPos]; exact hNumLe
  refine hRatioLe.trans ?_
  let g1 : { r : ℤ // r ≠ 0 } → ℝ := fun r => Real.exp (-((1 / (2 * β)) * (r.1 : ℝ) ^ 2))
  let c₁ : ℝ := ∑' r : { r : ℤ // r ≠ 0 }, g1 r
  have hcGe2 : 2 ≤ 1 / (2 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hc1Le : c₁ ≤ 4 * Real.exp (-(1 / (2 * β))) := tsum_exp_neg_mul_sq_ne_zero_le hcGe2
  have hc1nn : 0 ≤ c₁ := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hSumG1 : Summable g1 := (summable_exp_neg_mul_sq (by positivity)).comp_injective Subtype.val_injective
  have hFiber : ∀ C₀ ∈ BClust,
      (∑' m₀ : { m₀ : BCochain ℤ (isoL N) 2 // Finset.univ.filter (fun p => m₀ p ≠ 0) = C₀ }, w m₀.1) = c₁ ^ C₀.card := by
    intro C₀ _
    let eqv : { m₀ : BCochain ℤ (isoL N) 2 // Finset.univ.filter (fun p => m₀ p ≠ 0) = C₀ } ≃
        (C₀ → { r : ℤ // r ≠ 0 }) :=
      { toFun := fun ⟨m₀, hm₀⟩ p => ⟨m₀ p.1, by have hp := p.2; simp only [← hm₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp⟩
        invFun := fun f => ⟨fun p => if h : p ∈ C₀ then (f ⟨p, h⟩).1 else 0, by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : p ∈ C₀; (rw [dif_pos h]; simp [h, (f ⟨p, h⟩).2]); rw [dif_neg h]; simp [h]⟩
        left_inv := fun ⟨m₀, hm₀⟩ => Subtype.ext (funext fun p => by
          dsimp only; by_cases h : p ∈ C₀; (exact dif_pos h)
          rw [dif_neg h]; by_contra hne; exact h (hm₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => hne h0.symm⟩))
        right_inv := fun f => funext fun ⟨p, hp⟩ => Subtype.ext (dif_pos hp) }
    have hwEq : ∀ f : C₀ → { r : ℤ // r ≠ 0 }, w (eqv.symm f).1 = ∏ p : C₀, g1 (f p) := fun f => by
      dsimp only [w, eqv, g1, Equiv.coe_fn_symm_mk]; rw [← Real.exp_sum]; congr 1
      unfold bDot; rw [show ∑ p : BoxCell (isoL N) 2, (if h : p ∈ C₀ then (f ⟨p, h⟩).1 else 0) * (if h : p ∈ C₀ then (f ⟨p, h⟩).1 else 0) =
          ∑ p ∈ C₀, (if h : p ∈ C₀ then (f ⟨p, h⟩).1 * (f ⟨p, h⟩).1 else 0) from by
        rw [Finset.sum_subset (Finset.subset_univ C₀)]
        · exact Finset.sum_congr rfl fun p _ => by by_cases hp : p ∈ C₀ <;> simp [hp]
        · intro p _ hp; simp [hp]]
      rw [← Finset.sum_coe_sort C₀]; push_cast; rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => by simp only [dif_pos p.2]; push_cast; ring
    rw [← eqv.symm.tsum_eq]; simp_rw [hwEq]
    exact (tsum_finset_pi_prod (fun _ => (Real.exp_pos _).le) hSumG1 C₀).2
  have hGroupSum : ∑' m₀ : bdryType, w m₀.1 = ∑ C₀ ∈ BClust, c₁ ^ C₀.card := by
    rw [tsum_subtype_mem_finset w (fun m₀ => Finset.univ.filter fun p => m₀ p ≠ 0) BClust hSumAll (fun _ => (Real.exp_pos _).le)]
    exact Finset.sum_congr rfl fun C₀ hC₀ => hFiber C₀ hC₀
  rw [hGroupSum]
  have hBaseLe : (2 : ℝ) ^ 48 * c₁ ≤ (1 / 2 : ℝ) * Real.exp (-(1 / (4 * β))) := by
    have hExp51 : (2 : ℝ) ^ 51 ≤ Real.exp (1 / (4 * β)) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h51 : (51 : ℝ) ≤ 1 / (4 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
      calc (2 : ℝ) ^ 51 ≤ (Real.exp 1) ^ 51 := pow_le_pow_left₀ (by norm_num) h2e 51
        _ = Real.exp 51 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (1 / (4 * β)) := Real.exp_le_exp.mpr h51
    calc (2 : ℝ) ^ 48 * c₁ ≤ (2 : ℝ) ^ 48 * (4 * Real.exp (-(1 / (2 * β)))) := mul_le_mul_of_nonneg_left hc1Le (by positivity)
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ 51 * Real.exp (-(1 / (2 * β)))) := by ring
      _ ≤ (1 / 2 : ℝ) * (Real.exp (1 / (4 * β)) * Real.exp (-(1 / (2 * β)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExp51 (Real.exp_pos _).le) (by norm_num)
      _ = (1 / 2 : ℝ) * Real.exp (-(1 / (4 * β))) := by rw [← Real.exp_add]; congr 2; ring
  have hDisj : Set.PairwiseDisjoint (Finset.Icc (R * T) M_all : Set ℕ) (frontierSets boxPlaqAdj R₀) :=
    fun n₁ _ n₂ _ hne => Finset.disjoint_left.mpr fun C h1 h2 => by
      simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.1.symm.trans h2.1)
  rw [Finset.sum_biUnion hDisj]
  have hEachN : ∀ n ∈ Finset.Icc (R * T) M_all,
      ∑ C₀ ∈ frontierSets boxPlaqAdj R₀ n, c₁ ^ C₀.card ≤ ((1 / 2 : ℝ) * Real.exp (-(1 / (4 * β)))) ^ n := fun n hn => by
    have hnGe : R * T ≤ n := (Finset.mem_Icc.mp hn).1
    have hCardF := card_frontierSets_le boxPlaqAdj card_boxPlaqAdj_le n R₀
    have hCard48 : ((frontierSets boxPlaqAdj R₀ n).card : ℝ) ≤ ((2 : ℝ) ^ 48) ^ n := by
      have hNat : (frontierSets boxPlaqAdj R₀ n).card ≤ (2 ^ 48) ^ n :=
        hCardF.trans (by
          calc 2 ^ R₀.card * (2 ^ 24) ^ n ≤ 2 ^ (24 * n) * (2 ^ 24) ^ n :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (hCardR0.trans (Nat.mul_le_mul_left 24 hnGe)))
            _ = (2 ^ 24) ^ n * (2 ^ 24) ^ n := by rw [pow_mul]
            _ = (2 ^ 48) ^ n := by rw [← mul_pow]; norm_num)
      exact_mod_cast hNat
    calc ∑ C₀ ∈ frontierSets boxPlaqAdj R₀ n, c₁ ^ C₀.card
        = ∑ _C₀ ∈ frontierSets boxPlaqAdj R₀ n, c₁ ^ n := Finset.sum_congr rfl fun C₀ hC₀ => by
            simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and] at hC₀; rw [hC₀.1]
      _ = ((frontierSets boxPlaqAdj R₀ n).card : ℝ) * c₁ ^ n := by simp
      _ ≤ ((2 : ℝ) ^ 48) ^ n * c₁ ^ n := mul_le_mul_of_nonneg_right hCard48 (pow_nonneg hc1nn n)
      _ = ((2 : ℝ) ^ 48 * c₁) ^ n := (mul_pow _ _ _).symm
      _ ≤ ((1 / 2 : ℝ) * Real.exp (-(1 / (4 * β)))) ^ n := pow_le_pow_left₀ (by positivity) hBaseLe n
  set u : ℝ := (1 / 2 : ℝ) * Real.exp (-(1 / (4 * β)))
  have hu0 : 0 ≤ u := by positivity
  have huLe : u ≤ 1 / 2 := by
    have hE : Real.exp (-(1 / (4 * β))) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
    simpa [u] using mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hRTpos : 1 ≤ R * T := Nat.mul_pos hR hT
  calc ∑ n ∈ Finset.Icc (R * T) M_all, ∑ C₀ ∈ frontierSets boxPlaqAdj R₀ n, c₁ ^ C₀.card
      ≤ ∑ n ∈ Finset.Icc (R * T) M_all, u ^ n := Finset.sum_le_sum hEachN
    _ ≤ ∑' k : ℕ, u ^ (R * T + k) := by
        have hSumK : Summable (fun k : ℕ => u ^ (R * T + k)) := by
          simp_rw [pow_add]; exact (summable_geometric_of_lt_one hu0 (by linarith)).mul_left _
        have hInj : Function.Injective (fun n : Finset.Icc (R * T) M_all => n.1 - R * T) := fun a b h => by
          apply Subtype.ext; dsimp only at h
          have ha := (Finset.mem_Icc.mp a.2).1; have hb := (Finset.mem_Icc.mp b.2).1; omega
        rw [← Finset.sum_coe_sort (Finset.Icc (R * T) M_all)]
        have hRe : ∑ n : Finset.Icc (R * T) M_all, u ^ n.1 = ∑ n : Finset.Icc (R * T) M_all, u ^ (R * T + (n.1 - R * T)) :=
          Finset.sum_congr rfl fun n _ => by rw [Nat.add_sub_of_le (Finset.mem_Icc.mp n.2).1]
        rw [hRe, ← Finset.sum_image (s := Finset.univ) (f := fun k => u ^ (R * T + k))
            (g := fun n : Finset.Icc (R * T) M_all => n.1 - R * T) (fun _ _ _ _ h => hInj h)]
        exact hSumK.sum_le_tsum _ fun _ _ => pow_nonneg hu0 _
    _ = u ^ (R * T) * (1 - u)⁻¹ := by
        simp_rw [pow_add]; rw [tsum_mul_left, tsum_geometric_of_lt_one hu0 (by linarith)]
    _ ≤ (1 / 2 : ℝ) ^ (R * T) * Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ)) * 2 := by
        have hInv : (1 - u)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have huPow : u ^ (R * T) = (1 / 2 : ℝ) ^ (R * T) * Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ)) := by
          simp only [u, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        rw [huPow]; exact mul_le_mul_of_nonneg_left hInv (by positivity)
    _ ≤ Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ)) := by
        have hPow : (1 / 2 : ℝ) ^ (R * T) ≤ 1 / 2 := by
          calc (1 / 2 : ℝ) ^ (R * T) ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hRTpos
            _ = 1 / 2 := pow_one _
        nlinarith [Real.exp_pos (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ))]

end VillainAreaLaw

end
end SymmetryPhysics.LatticeGauge.U1Coulomb
