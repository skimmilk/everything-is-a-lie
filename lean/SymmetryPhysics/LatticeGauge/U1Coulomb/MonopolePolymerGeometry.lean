/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.Box4DPoincare
import SymmetryPhysics.LatticeGauge.U1Coulomb.LatticeAnimal
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.U1D4SpinWave

/-!
# 3-Cell Adjacency, Monopole Polymers & Bounding-Box Geometry on `Λ_N`

Constructs the geometric polymer infrastructure on the contractible free-boundary 4D cubical box
`Λ_N = [0, N - 1]^4` (`N ≥ 2`), where `H²(Λ_N; ℤ) = H³(Λ_N; ℤ) = 0` (contrasting with periodic
`T⁴(N)`):

1. 4-cell incidence (`box4Faces`, `cell3Inc4`), 3-cell adjacency `box3Adj` (sharing a 4-cell)
   with uniform degree bound `(univ.filter (box3Adj c)).card ≤ 16`.
2. Connected 3-cell polymers `Polymer3 N` with symmetric reflexive incompatibility `incompat3`
   and coordinate diameter bound `coord_diff_le_of_isConnected3` (`≤ |γ| - 1`).
3. Incident 4-cell bounding box `[min4 hN γ μ, max4 hN γ μ]` with exact interior/boundary
   characterization `poly_coord_bounds`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped BigOperators
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave

noncomputable section

section PolymerGeometry

lemma boxCell4_dir {L : Fin 4 → ℕ} (q : BoxCell L 4) : q.1.1.1 = Finset.univ :=
  Finset.eq_univ_of_card _ (by simp [q.1.1.2])

/-- The 8 boundary 3-cells of a 4-cell `q` on `Λ_N`. -/
def box4Faces {N : ℕ} (q : BoxCell (isoL N) 4) : Finset (BoxCell (isoL N) 3) :=
  Finset.univ.biUnion fun μ : Fin 4 =>
    {boxFacePlus q μ (by rw [boxCell4_dir]; exact Finset.mem_univ μ),
     boxFaceMinus q μ (by rw [boxCell4_dir]; exact Finset.mem_univ μ)}

lemma card_box4Faces_le {N : ℕ} (q : BoxCell (isoL N) 4) : (box4Faces q).card ≤ 8 := by
  calc (box4Faces q).card
      ≤ ∑ μ : Fin 4, ({boxFacePlus q μ (by rw [boxCell4_dir]; exact Finset.mem_univ μ),
          boxFaceMinus q μ (by rw [boxCell4_dir]; exact Finset.mem_univ μ)} : Finset _).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _μ : Fin 4, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = 8 := by decide

/-- The unique missing direction `μ ∉ c.dir` of a 3-cell `c`. -/
def missingDir {L : Fin 4 → ℕ} (c : BoxCell L 3) : Fin 4 :=
  (Finset.univ \ c.1.1.1).min' (by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    have hc : (Finset.univ \ c.1.1.1).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, c.1.1.2]
    rw [h, Finset.card_empty] at hc; omega)

lemma missingDir_not_mem {L : Fin 4 → ℕ} (c : BoxCell L 3) : missingDir c ∉ c.1.1.1 :=
  (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).2

lemma mem_dir_iff_ne_missingDir {L : Fin 4 → ℕ} (c : BoxCell L 3) (μ : Fin 4) :
    μ ∈ c.1.1.1 ↔ μ ≠ missingDir c := by
  constructor
  · intro h hEq; exact missingDir_not_mem c (hEq ▸ h)
  · intro hNe
    have hCard : (Finset.univ \ c.1.1.1).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, c.1.1.2]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hCard
    have hm : missingDir c = a := by
      have h1 : missingDir c ∈ ({a} : Finset (Fin 4)) := ha ▸ Finset.min'_mem _ _
      exact Finset.mem_singleton.mp h1
    by_contra hNot
    have h2 : μ ∈ ({a} : Finset (Fin 4)) := ha ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ μ, hNot⟩
    exact hNe ((Finset.mem_singleton.mp h2).trans hm.symm)

/-- The (at most 2) 4-cells incident to a 3-cell `c` on `Λ_N`. -/
def cell3Inc4 {N : ℕ} (c : BoxCell (isoL N) 3) : Finset (BoxCell (isoL N) 4) :=
  Finset.univ.filter fun q => c ∈ box4Faces q

lemma mem_cell3Inc4_iff {N : ℕ} {c : BoxCell (isoL N) 3} {q : BoxCell (isoL N) 4} :
    q ∈ cell3Inc4 c ↔ c ∈ box4Faces q := by
  simp [cell3Inc4]

lemma mem_cell3Inc4_iff_coface {N : ℕ} (c : BoxCell (isoL N) 3) (q : BoxCell (isoL N) 4) :
    q ∈ cell3Inc4 c ↔
      (∃ hlt : (c.1.2 (missingDir c)).val + 1 < N, q = boxCofaceFwd c (missingDir c) (missingDir_not_mem c) hlt) ∨
      (∃ hpos : 0 < (c.1.2 (missingDir c)).val, q = boxCofaceBack c (missingDir c) (missingDir_not_mem c) hpos) := by
  rw [mem_cell3Inc4_iff, box4Faces, Finset.mem_biUnion]
  constructor
  · rintro ⟨μ, _, hMem⟩
    rcases Finset.mem_insert.mp hMem with hPlus | hMin
    · have hDir : c.1.1.1 = Finset.univ.erase μ := by
        have := congrArg (fun x : BoxCell (isoL N) 3 => x.1.1.1) hPlus
        simpa [boxFacePlus, boxCell4_dir] using this
      have hμ : μ = missingDir c := by
        by_contra hne; have h1 := (mem_dir_iff_ne_missingDir c μ).mpr hne
        rw [hDir] at h1; exact (Finset.mem_erase.mp h1).1 rfl
      subst hμ
      have hPos : 0 < (c.1.2 (missingDir c)).val := by
        have hx := congrArg (fun x : BoxCell (isoL N) 3 => (x.1.2 (missingDir c)).val) hPlus
        simp [boxFacePlus, boxStep] at hx; omega
      right; refine ⟨hPos, boxCell_ext (by simp [boxCell4_dir, boxCofaceBack]; exact (Finset.insert_erase (Finset.mem_univ (missingDir c))).symm.trans (by rw [hDir])) fun ρ => ?_⟩
      have hx := congrArg (fun x : BoxCell (isoL N) 3 => (x.1.2 ρ).val) hPlus
      by_cases hρ : ρ = missingDir c
      · subst hρ; simp [boxFacePlus, boxCofaceBack, boxStep, boxStepBack] at hx ⊢; omega
      · simp [boxFacePlus, boxCofaceBack, boxStep, boxStepBack, hρ] at hx ⊢; omega
    · rw [Finset.mem_singleton] at hMin
      have hDir : c.1.1.1 = Finset.univ.erase μ := by
        have := congrArg (fun x : BoxCell (isoL N) 3 => x.1.1.1) hMin
        simpa [boxFaceMinus, boxCell4_dir] using this
      have hμ : μ = missingDir c := by
        by_contra hne; have h1 := (mem_dir_iff_ne_missingDir c μ).mpr hne
        rw [hDir] at h1; exact (Finset.mem_erase.mp h1).1 rfl
      subst hμ
      have hLt : (c.1.2 (missingDir c)).val + 1 < N := by
        have hx := congrArg (fun x : BoxCell (isoL N) 3 => (x.1.2 (missingDir c)).val) hMin
        have hq := q.2 (missingDir c) (by rw [boxCell4_dir]; exact Finset.mem_univ (missingDir c))
        simp [boxFaceMinus] at hx; dsimp only [isoL] at hq; omega
      left; refine ⟨hLt, boxCell_ext (by simp [boxCell4_dir, boxCofaceFwd]; exact (Finset.insert_erase (Finset.mem_univ (missingDir c))).symm.trans (by rw [hDir])) fun ρ => ?_⟩
      have hx := congrArg (fun x : BoxCell (isoL N) 3 => (x.1.2 ρ).val) hMin
      simpa [boxFaceMinus, boxCofaceFwd] using hx.symm
  · rintro (⟨hlt, rfl⟩ | ⟨hpos, rfl⟩)
    · refine ⟨missingDir c, Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)⟩
      exact boxCell_ext (by simp [boxFaceMinus, boxCofaceFwd, missingDir_not_mem]) fun _ => rfl
    · refine ⟨missingDir c, Finset.mem_univ _, Finset.mem_insert.mpr (Or.inl ?_)⟩
      exact boxCell_ext (by simp [boxFacePlus, boxCofaceBack, missingDir_not_mem]) fun ρ => by
        by_cases hρ : ρ = missingDir c
        · subst hρ; simp [boxFacePlus, boxCofaceBack, boxStep, boxStepBack]; omega
        · simp [boxFacePlus, boxCofaceBack, boxStep, boxStepBack, hρ]

lemma card_cell3Inc4_le {N : ℕ} (c : BoxCell (isoL N) 3) : (cell3Inc4 c).card ≤ 2 := by
  let μ := missingDir c
  let S : Finset (BoxCell (isoL N) 4) :=
    (if h : (c.1.2 μ).val + 1 < N then {boxCofaceFwd c μ (missingDir_not_mem c) h} else ∅) ∪
    (if h : 0 < (c.1.2 μ).val then {boxCofaceBack c μ (missingDir_not_mem c) h} else ∅)
  have hSub : cell3Inc4 c ⊆ S := fun q hq => by
    rcases (mem_cell3Inc4_iff_coface c q).mp hq with ⟨hlt, rfl⟩ | ⟨hpos, rfl⟩
    · exact Finset.mem_union_left _ (by dsimp only [μ]; rw [dif_pos hlt]; exact Finset.mem_singleton_self _)
    · exact Finset.mem_union_right _ (by dsimp only [μ]; rw [dif_pos hpos]; exact Finset.mem_singleton_self _)
  calc (cell3Inc4 c).card ≤ S.card := Finset.card_le_card hSub
    _ ≤ (if h : (c.1.2 μ).val + 1 < N then ({boxCofaceFwd c μ (missingDir_not_mem c) h} : Finset _) else ∅).card +
        (if h : 0 < (c.1.2 μ).val then ({boxCofaceBack c μ (missingDir_not_mem c) h} : Finset _) else ∅).card :=
      Finset.card_union_le _ _
    _ ≤ 1 + 1 := add_le_add (by split_ifs <;> simp) (by split_ifs <;> simp)
    _ = 2 := rfl

lemma cell3Inc4_nonempty {N : ℕ} (hN : 2 ≤ N) (c : BoxCell (isoL N) 3) :
    (cell3Inc4 c).Nonempty := by
  by_cases h0 : (c.1.2 (missingDir c)).val = 0
  · refine ⟨boxCofaceFwd c (missingDir c) (missingDir_not_mem c) (by dsimp only [isoL]; rw [h0]; omega), ?_⟩
    exact (mem_cell3Inc4_iff_coface c _).mpr (Or.inl ⟨by dsimp only [isoL]; rw [h0]; omega, rfl⟩)
  · have hPos : 0 < (c.1.2 (missingDir c)).val := Nat.pos_of_ne_zero h0
    refine ⟨boxCofaceBack c (missingDir c) (missingDir_not_mem c) hPos, ?_⟩
    exact (mem_cell3Inc4_iff_coface c _).mpr (Or.inr ⟨hPos, rfl⟩)

lemma coord_of_mem_cell3Inc4 {N : ℕ} {c : BoxCell (isoL N) 3} {q : BoxCell (isoL N) 4}
    (hq : q ∈ cell3Inc4 c) (ν : Fin 4) :
    (q.1.2 ν).val ≤ (c.1.2 ν).val ∧ (c.1.2 ν).val ≤ (q.1.2 ν).val + 1 ∧
    (ν ∈ c.1.1.1 → (q.1.2 ν).val = (c.1.2 ν).val) := by
  rcases (mem_cell3Inc4_iff_coface c q).mp hq with ⟨hlt, rfl⟩ | ⟨hpos, rfl⟩
  · exact ⟨le_rfl, Nat.le_succ _, fun _ => rfl⟩
  · by_cases hν : ν = missingDir c
    · subst hν; simp only [boxCofaceBack, boxStepBack_self]
      exact ⟨by omega, by omega, fun h => absurd h (missingDir_not_mem c)⟩
    · exact ⟨by simp [boxCofaceBack, boxStepBack_ne _ _ hν],
        by simp [boxCofaceBack, boxStepBack_ne _ _ hν],
        fun _ => by simp [boxCofaceBack, boxStepBack_ne _ _ hν]⟩

/-- Two 3-cells on `Λ_N` are adjacent iff they share a common incident 4-cell. -/
def box3Adj {N : ℕ} (c₁ c₂ : BoxCell (isoL N) 3) : Prop :=
  (cell3Inc4 c₁ ∩ cell3Inc4 c₂).Nonempty

instance instDecidableBox3Adj (N : ℕ) : DecidableRel (@box3Adj N) := fun c₁ c₂ =>
  inferInstanceAs (Decidable (cell3Inc4 c₁ ∩ cell3Inc4 c₂).Nonempty)

lemma box3Adj_symm {N : ℕ} {c₁ c₂ : BoxCell (isoL N) 3} (h : box3Adj c₁ c₂) : box3Adj c₂ c₁ := by
  rwa [box3Adj, Finset.inter_comm]

lemma box3Adj_refl {N : ℕ} (hN : 2 ≤ N) (c : BoxCell (isoL N) 3) : box3Adj c c := by
  simpa [box3Adj] using cell3Inc4_nonempty hN c

lemma card_box3Adj_le {N : ℕ} (c : BoxCell (isoL N) 3) :
    ((Finset.univ : Finset (BoxCell (isoL N) 3)).filter (box3Adj c)).card ≤ 16 := by
  have hSub : (Finset.univ : Finset (BoxCell (isoL N) 3)).filter (box3Adj c) ⊆ (cell3Inc4 c).biUnion box4Faces := by
    intro c₂ hc₂
    obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hc₂).2
    rw [Finset.mem_inter] at hq
    exact Finset.mem_biUnion.mpr ⟨q, hq.1, (mem_cell3Inc4_iff).mp hq.2⟩
  calc ((Finset.univ : Finset (BoxCell (isoL N) 3)).filter (box3Adj c)).card
      ≤ ((cell3Inc4 c).biUnion box4Faces).card := Finset.card_le_card hSub
    _ ≤ ∑ q ∈ cell3Inc4 c, (box4Faces q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ cell3Inc4 c, 8 := Finset.sum_le_sum fun q _ => card_box4Faces_le q
    _ = (cell3Inc4 c).card * 8 := by simp
    _ ≤ 2 * 8 := Nat.mul_le_mul_right 8 (card_cell3Inc4_le c)
    _ = 16 := rfl

lemma coord_diff_le_one_of_box3Adj {N : ℕ} {c₁ c₂ : BoxCell (isoL N) 3}
    (h : box3Adj c₁ c₂) (ν : Fin 4) :
    (c₁.1.2 ν).val ≤ (c₂.1.2 ν).val + 1 ∧ (c₂.1.2 ν).val ≤ (c₁.1.2 ν).val + 1 := by
  obtain ⟨q, hq⟩ := h; rw [Finset.mem_inter] at hq
  have h1 := coord_of_mem_cell3Inc4 hq.1 ν
  have h2 := coord_of_mem_cell3Inc4 hq.2 ν
  omega

/-- Connected nonempty finite sets of 3-cells under `box3Adj`. -/
def IsConnected3 {N : ℕ} (S : Finset (BoxCell (isoL N) 3)) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ box3Adj a b) u v

/-- Connected 3-cell polymers on `Λ_N`. -/
abbrev Polymer3 (N : ℕ) := { S : Finset (BoxCell (isoL N) 3) // IsConnected3 S }

noncomputable instance instDecidableEqPolymer3 (N : ℕ) : DecidableEq (Polymer3 N) :=
  Classical.decEq _

noncomputable instance instFintypePolymer3 (N : ℕ) : Fintype (Polymer3 N) :=
  @Subtype.fintype _ _ (fun _ => Classical.propDecidable _) inferInstance

/-- Two monopole polymers are incompatible iff they contain `box3Adj`-adjacent 3-cells. -/
def incompat3 {N : ℕ} (γ₁ γ₂ : Polymer3 N) : Prop :=
  ∃ c₁ ∈ γ₁.1, ∃ c₂ ∈ γ₂.1, box3Adj c₁ c₂

instance instDecidableIncompat3 (N : ℕ) : DecidableRel (@incompat3 N) := fun γ₁ γ₂ =>
  inferInstanceAs (Decidable (∃ c₁ ∈ γ₁.1, ∃ c₂ ∈ γ₂.1, box3Adj c₁ c₂))

lemma incompat3_refl {N : ℕ} (hN : 2 ≤ N) (γ : Polymer3 N) : incompat3 γ γ := by
  obtain ⟨c, hc⟩ := γ.2.1; exact ⟨c, hc, c, hc, box3Adj_refl hN c⟩

lemma incompat3_symm {N : ℕ} {γ₁ γ₂ : Polymer3 N} (h : incompat3 γ₁ γ₂) : incompat3 γ₂ γ₁ := by
  obtain ⟨c₁, h₁, c₂, h₂, hadj⟩ := h; exact ⟨c₂, h₂, c₁, h₁, box3Adj_symm hadj⟩

/-- Coordinate diameter bound: any two 3-cells in a connected polymer `γ` differ by at most
`|γ| - 1` in every coordinate. -/
theorem coord_diff_le_of_isConnected3 {N : ℕ} {S : Finset (BoxCell (isoL N) 3)}
    (hConn : IsConnected3 S) {u v : BoxCell (isoL N) 3} (hu : u ∈ S) (hv : v ∈ S) (ν : Fin 4) :
    (v.1.2 ν).val ≤ (u.1.2 ν).val + (S.card - 1) := by
  let ball : ℕ → Finset (BoxCell (isoL N) 3) :=
    Nat.rec {u} fun _ B => B ∪ S.filter fun w => ∃ x ∈ B, box3Adj x w
  have hSub : ∀ k, ball k ⊆ S := fun k => by
    induction k with
    | zero => exact Finset.singleton_subset_iff.mpr hu
    | succ k ih => exact Finset.union_subset ih (Finset.filter_subset _ _)
  have hMono : ∀ k, ball k ⊆ ball (k + 1) := fun k => Finset.subset_union_left
  have hDist : ∀ k, ∀ w ∈ ball k, (w.1.2 ν).val ≤ (u.1.2 ν).val + k := fun k => by
    induction k with
    | zero => intro w hw; rw [Finset.mem_singleton.mp hw]; omega
    | succ k ih =>
      intro w hw; rcases Finset.mem_union.mp hw with hw1 | hw2
      · have := ih w hw1; omega
      · obtain ⟨x, hx, hadj⟩ := (Finset.mem_filter.mp hw2).2
        have h1 := ih x hx; have h2 := (coord_diff_le_one_of_box3Adj hadj ν).2; omega
  have hStepOrFull : ∀ k, ball k = S ∨ k + 1 ≤ (ball k).card := fun k => by
    induction k with
    | zero => right; simp [ball]
    | succ k ih =>
      rcases ih with hEq | hCard
      · left; exact Finset.Subset.antisymm (hSub (k + 1)) (hEq ▸ hMono k)
      · by_cases hStay : ball (k + 1) = ball k
        · left; refine Finset.Subset.antisymm (hSub (k + 1)) fun w hw => ?_
          have hPath := hConn.2 u hu w hw
          have hIn : ∀ {a b}, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ box3Adj x y) a b →
              a ∈ ball k → b ∈ ball k := fun {a b} hp ha => by
            induction hp with
            | refl => exact ha
            | tail _ hstep ihp =>
              rw [← hStay]; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hstep.2.1, _, ihp, hstep.2.2⟩)
          exact hStay ▸ hIn hPath (by
            have h0 : u ∈ ball 0 := Finset.mem_singleton_self u
            clear hStay hPath hCard hIn; induction k with
            | zero => exact h0
            | succ j ihj => exact hMono j ihj)
        · right
          have hSS : ball k ⊂ ball (k + 1) := ssubset_iff_subset_ne.mpr ⟨hMono k, fun h => hStay h.symm⟩
          have hLt := Finset.card_lt_card hSS; omega
  have hAll : v ∈ ball (S.card - 1) := by
    have hPos : 1 ≤ S.card := Finset.Nonempty.card_pos hConn.1
    rcases hStepOrFull (S.card - 1) with hEq | hCard
    · rw [hEq]; exact hv
    · have hEq : ball (S.card - 1) = S := Finset.eq_of_subset_of_card_le (hSub _) (by omega)
      rw [hEq]; exact hv
  exact hDist (S.card - 1) v hAll

/-- Incident 4-cells of a polymer `γ`. -/
def polyInc4 {N : ℕ} (γ : Polymer3 N) : Finset (BoxCell (isoL N) 4) :=
  γ.1.biUnion cell3Inc4

lemma polyInc4_nonempty {N : ℕ} (hN : 2 ≤ N) (γ : Polymer3 N) : (polyInc4 γ).Nonempty := by
  obtain ⟨c, hc⟩ := γ.2.1; obtain ⟨q, hq⟩ := cell3Inc4_nonempty hN c
  exact ⟨q, Finset.mem_biUnion.mpr ⟨c, hc, hq⟩⟩

def min4 {N : ℕ} (hN : 2 ≤ N) (γ : Polymer3 N) (μ : Fin 4) : ℕ :=
  ((polyInc4 γ).image fun q => (q.1.2 μ).val).min' ((polyInc4_nonempty hN γ).image _)

def max4 {N : ℕ} (hN : 2 ≤ N) (γ : Polymer3 N) (μ : Fin 4) : ℕ :=
  ((polyInc4 γ).image fun q => (q.1.2 μ).val).max' ((polyInc4_nonempty hN γ).image _)

lemma min4_le_max4 {N : ℕ} (hN : 2 ≤ N) (γ : Polymer3 N) (μ : Fin 4) :
    min4 hN γ μ ≤ max4 hN γ μ ∧ max4 hN γ μ + 1 < N ∧ max4 hN γ μ - min4 hN γ μ ≤ γ.1.card := by
  let f : BoxCell (isoL N) 4 → ℕ := fun q => (q.1.2 μ).val
  obtain ⟨q1, hq1, hEq1⟩ := Finset.mem_image.mp (Finset.min'_mem ((polyInc4 γ).image f) ((polyInc4_nonempty hN γ).image f))
  obtain ⟨q2, hq2, hEq2⟩ := Finset.mem_image.mp (Finset.max'_mem ((polyInc4 γ).image f) ((polyInc4_nonempty hN γ).image f))
  have hLe : min4 hN γ μ ≤ max4 hN γ μ := by
    unfold min4 max4
    exact Finset.min'_le ((polyInc4 γ).image fun q : BoxCell (isoL N) 4 => (q.1.2 μ).val) _
      (Finset.max'_mem ((polyInc4 γ).image fun q : BoxCell (isoL N) 4 => (q.1.2 μ).val) _)
  have hLt : max4 hN γ μ + 1 < N := by
    have := q2.2 μ (by rw [boxCell4_dir]; exact Finset.mem_univ μ)
    dsimp only [isoL] at this; change (q2.1.2 μ).val = max4 hN γ μ at hEq2; omega
  obtain ⟨c1, hc1, hq1c⟩ := Finset.mem_biUnion.mp hq1
  obtain ⟨c2, hc2, hq2c⟩ := Finset.mem_biUnion.mp hq2
  have h1 := coord_of_mem_cell3Inc4 hq1c μ
  have h2 := coord_of_mem_cell3Inc4 hq2c μ
  have hDiam := coord_diff_le_of_isConnected3 γ.2 hc1 hc2 μ
  have hPos : 1 ≤ γ.1.card := Finset.Nonempty.card_pos γ.2.1
  change (q1.1.2 μ).val = min4 hN γ μ at hEq1
  change (q2.1.2 μ).val = max4 hN γ μ at hEq2
  exact ⟨hLe, hLt, by omega⟩

lemma poly_coord_bounds {N : ℕ} (hN : 2 ≤ N) (γ : Polymer3 N) {c : BoxCell (isoL N) 3}
    (hc : c ∈ γ.1) (μ : Fin 4) :
    min4 hN γ μ ≤ (c.1.2 μ).val ∧ (c.1.2 μ).val ≤ max4 hN γ μ + 1 ∧
    (μ ∈ c.1.1.1 → (c.1.2 μ).val ≤ max4 hN γ μ) ∧
    (μ ∉ c.1.1.1 → 0 < min4 hN γ μ → min4 hN γ μ < (c.1.2 μ).val) ∧
    (μ ∉ c.1.1.1 → max4 hN γ μ + 1 < N - 1 → (c.1.2 μ).val ≤ max4 hN γ μ) := by
  obtain ⟨q, hq⟩ := cell3Inc4_nonempty hN c
  have hqMem : q ∈ polyInc4 γ := Finset.mem_biUnion.mpr ⟨c, hc, hq⟩
  have hqLo : min4 hN γ μ ≤ (q.1.2 μ).val := by
    unfold min4; exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun q' : BoxCell (isoL N) 4 => (q'.1.2 μ).val) hqMem)
  have hqHi : (q.1.2 μ).val ≤ max4 hN γ μ := by
    unfold max4; exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun q' : BoxCell (isoL N) 4 => (q'.1.2 μ).val) hqMem)
  have hcq := coord_of_mem_cell3Inc4 hq μ
  refine ⟨by omega, by omega, fun hIn => by have := hcq.2.2 hIn; omega, fun hNot hMinPos => ?_, fun hNot hMaxLt => ?_⟩
  · by_contra hLe; push Not at hLe
    have hPos : 0 < (c.1.2 μ).val := by omega
    have hM : μ = missingDir c := by by_contra hne; exact hNot ((mem_dir_iff_ne_missingDir c μ).mpr hne)
    let qB := boxCofaceBack c μ hNot hPos
    have hqB : qB ∈ polyInc4 γ := Finset.mem_biUnion.mpr ⟨c, hc, (mem_cell3Inc4_iff_coface c qB).mpr (Or.inr ⟨by rw [← hM]; exact hPos, by subst hM; rfl⟩)⟩
    have hLoB : min4 hN γ μ ≤ (qB.1.2 μ).val := by
      unfold min4; exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun q' : BoxCell (isoL N) 4 => (q'.1.2 μ).val) hqB)
    simp [qB, boxCofaceBack, boxStepBack_self] at hLoB; omega
  · by_contra hGt; push Not at hGt
    have hLt : (c.1.2 μ).val + 1 < N := by omega
    have hM : μ = missingDir c := by by_contra hne; exact hNot ((mem_dir_iff_ne_missingDir c μ).mpr hne)
    let qF := boxCofaceFwd c μ hNot hLt
    have hqF : qF ∈ polyInc4 γ := Finset.mem_biUnion.mpr ⟨c, hc, (mem_cell3Inc4_iff_coface c qF).mpr (Or.inl ⟨by rw [← hM]; exact hLt, by subst hM; rfl⟩)⟩
    have hHiF : (qF.1.2 μ).val ≤ max4 hN γ μ := by
      unfold max4; exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun q' : BoxCell (isoL N) 4 => (q'.1.2 μ).val) hqF)
    simp [qF, boxCofaceFwd] at hHiF; omega

end PolymerGeometry

end
end SymmetryPhysics.LatticeGauge.U1Coulomb
