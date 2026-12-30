/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.PeierlsCounting

/-!
# Planar `ℤ²` Dual-Edge Boundaries and Mod-2 Ray Parity

Establishes the discrete Jordan-separation machinery on `ℤ²`:
- `ZDualEdge`, `zDualVert`, `ZDualEdgeAdj`, `zBoundary`, `zComp`,
- `zBoundary_deg_even`, `zComp_deg_even` (every dual-connected component of a finite boundary has
  even vertex degree),
- `rayParity`, `rayParity_step_x`, `rayParity_step_y`, `rayParity_zBoundary` (exact mod-2
  horizontal ray-parity telescoping),
- `four_le_card_of_deg_even` (every nonempty finite even-degree `ℤ²` dual-edge set has `≥ 4` edges).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped BigOperators

/-- An undirected dual edge on `ℤ²`. -/
@[ext]
structure ZDualEdge where
  isVert : Bool
  base : ℤ × ℤ
  deriving DecidableEq

/-- Endpoints of a `ℤ²` dual edge. -/
def ZDualEdge.cellA (e : ZDualEdge) : ℤ × ℤ := e.base

def ZDualEdge.cellB (e : ZDualEdge) : ℤ × ℤ :=
  if e.isVert then (e.base.1, e.base.2 + 1) else (e.base.1 + 1, e.base.2)

/-- The two dual-lattice vertices of a `ℤ²` dual edge. -/
def zDualVert (e : ZDualEdge) (b : Bool) : ℤ × ℤ :=
  if e.isVert then
    if b then (e.base.1 + 1, e.base.2 + 1) else (e.base.1, e.base.2 + 1)
  else
    if b then (e.base.1 + 1, e.base.2 + 1) else (e.base.1 + 1, e.base.2)

/-- Adjacency of `ℤ²` dual edges (sharing a dual vertex). -/
def ZDualEdgeAdj (e₁ e₂ : ZDualEdge) : Prop :=
  ∃ b₁ b₂ : Bool, zDualVert e₁ b₁ = zDualVert e₂ b₂

instance instDecidableRelZDualEdgeAdj : DecidableRel ZDualEdgeAdj :=
  fun _ _ => inferInstanceAs (Decidable (∃ _ _ : Bool, _))

theorem zDualEdgeAdj_symm {e₁ e₂ : ZDualEdge} (h : ZDualEdgeAdj e₁ e₂) : ZDualEdgeAdj e₂ e₁ :=
  let ⟨b₁, b₂, heq⟩ := h; ⟨b₂, b₁, heq.symm⟩

/-- Every `ZDualEdgeAdj` step changes both coordinates of `base` by at most `1`. -/
theorem zDualEdgeAdj_base_le {e₁ e₂ : ZDualEdge} (h : ZDualEdgeAdj e₁ e₂) :
    |e₁.base.1 - e₂.base.1| ≤ 1 ∧ |e₁.base.2 - e₂.base.2| ≤ 1 := by
  rcases h with ⟨b₁, b₂, heq⟩
  rcases e₁ with ⟨iv₁, ⟨x₁, y₁⟩⟩; rcases e₂ with ⟨iv₂, ⟨x₂, y₂⟩⟩
  cases iv₁ <;> cases iv₂ <;> cases b₁ <;> cases b₂ <;>
    simp only [zDualVert, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq <;>
    rcases heq with ⟨hx, hy⟩ <;>
    exact ⟨by dsimp only; exact abs_le.mpr ⟨by omega, by omega⟩, by dsimp only; exact abs_le.mpr ⟨by omega, by omega⟩⟩

/-- The 4 `ℤ²` dual edges incident to a dual vertex `v : ℤ × ℤ`. -/
def zIncEdges (v : ℤ × ℤ) : Finset ZDualEdge :=
  { ⟨false, (v.1 - 1, v.2)⟩, ⟨false, (v.1 - 1, v.2 - 1)⟩,
    ⟨true, (v.1, v.2 - 1)⟩, ⟨true, (v.1 - 1, v.2 - 1)⟩ }

theorem mem_zIncEdges_iff (v : ℤ × ℤ) (e : ZDualEdge) :
    e ∈ zIncEdges v ↔ ∃ b : Bool, zDualVert e b = v := by
  rcases e with ⟨iv, ⟨x, y⟩⟩
  simp only [zIncEdges, Finset.mem_insert, Finset.mem_singleton, ZDualEdge.ext_iff, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩)
    · exact ⟨false, by simp [zDualVert, hx, hy]⟩
    · exact ⟨true, by simp [zDualVert, hx, hy]⟩
    · exact ⟨false, by simp [zDualVert, hx, hy]⟩
    · exact ⟨true, by simp [zDualVert, hx, hy]⟩
  · rintro ⟨b, hb⟩; cases iv <;> cases b <;>
      simp only [zDualVert, Bool.false_eq_true, ↓reduceIte] at hb <;>
      rcases Prod.mk.inj hb with ⟨hx, hy⟩
    · left; exact ⟨rfl, by omega, by omega⟩
    · right; left; exact ⟨rfl, by omega, by omega⟩
    · right; right; left; exact ⟨rfl, by omega, by omega⟩
    · right; right; right; exact ⟨rfl, by omega, by omega⟩

/-- Degree parity at a dual vertex `v`: XOR of membership in `Γ` over the 4 incident edges. -/
def zDegOdd (Γ : Finset ZDualEdge) (v : ℤ × ℤ) : Bool :=
  xor (xor (decide (⟨false, (v.1 - 1, v.2)⟩ ∈ Γ)) (decide (⟨false, (v.1 - 1, v.2 - 1)⟩ ∈ Γ)))
      (xor (decide (⟨true, (v.1, v.2 - 1)⟩ ∈ Γ)) (decide (⟨true, (v.1 - 1, v.2 - 1)⟩ ∈ Γ)))

/-- The finite boundary `∂ A` of a finite cell set `A ⊆ ℤ²`. -/
def zBoundary (A : Finset (ℤ × ℤ)) : Finset ZDualEdge :=
  (A.biUnion fun c => {⟨false, c⟩, ⟨false, (c.1 - 1, c.2)⟩, ⟨true, c⟩, ⟨true, (c.1, c.2 - 1)⟩}).filter
    fun e => decide (e.cellA ∈ A) ≠ decide (e.cellB ∈ A)

theorem mem_zBoundary_iff (A : Finset (ℤ × ℤ)) (e : ZDualEdge) :
    e ∈ zBoundary A ↔ decide (e.cellA ∈ A) ≠ decide (e.cellB ∈ A) := by
  simp only [zBoundary, Finset.mem_filter, Finset.mem_biUnion, and_iff_right_iff_imp]
  intro hne
  by_cases hA : e.cellA ∈ A
  · refine ⟨e.cellA, hA, ?_⟩; rcases e with ⟨iv, c⟩; cases iv <;> simp [ZDualEdge.cellA]
  · have hB : e.cellB ∈ A := by by_contra hB; exact hne (by simp [hA, hB])
    refine ⟨e.cellB, hB, ?_⟩; rcases e with ⟨iv, ⟨x, y⟩⟩; cases iv <;> simp [ZDualEdge.cellB]

theorem zBoundary_deg_even (A : Finset (ℤ × ℤ)) (v : ℤ × ℤ) :
    zDegOdd (zBoundary A) v = false := by
  dsimp only [zDegOdd]
  have h1 : decide (⟨false, (v.1 - 1, v.2)⟩ ∈ zBoundary A) =
      decide (decide ((v.1 - 1, v.2) ∈ A) ≠ decide ((v.1, v.2) ∈ A)) :=
    decide_eq_decide.mpr (by rw [mem_zBoundary_iff]; simp only [ZDualEdge.cellA, ZDualEdge.cellB, Bool.false_eq_true, ↓reduceIte, sub_add_cancel]; rfl)
  have h2 : decide (⟨false, (v.1 - 1, v.2 - 1)⟩ ∈ zBoundary A) =
      decide (decide ((v.1 - 1, v.2 - 1) ∈ A) ≠ decide ((v.1, v.2 - 1) ∈ A)) :=
    decide_eq_decide.mpr (by rw [mem_zBoundary_iff]; simp only [ZDualEdge.cellA, ZDualEdge.cellB, Bool.false_eq_true, ↓reduceIte, sub_add_cancel]; rfl)
  have h3 : decide (⟨true, (v.1, v.2 - 1)⟩ ∈ zBoundary A) =
      decide (decide ((v.1, v.2 - 1) ∈ A) ≠ decide ((v.1, v.2) ∈ A)) :=
    decide_eq_decide.mpr (by rw [mem_zBoundary_iff]; simp only [ZDualEdge.cellA, ZDualEdge.cellB, ↓reduceIte, sub_add_cancel]; rfl)
  have h4 : decide (⟨true, (v.1 - 1, v.2 - 1)⟩ ∈ zBoundary A) =
      decide (decide ((v.1 - 1, v.2 - 1) ∈ A) ≠ decide ((v.1 - 1, v.2) ∈ A)) :=
    decide_eq_decide.mpr (by rw [mem_zBoundary_iff]; simp only [ZDualEdge.cellA, ZDualEdge.cellB, ↓reduceIte, sub_add_cancel]; rfl)
  rw [h1, h2, h3, h4]
  generalize decide ((v.1 - 1, v.2) ∈ A) = a
  generalize decide ((v.1, v.2) ∈ A) = b
  generalize decide ((v.1 - 1, v.2 - 1) ∈ A) = c
  generalize decide ((v.1, v.2 - 1) ∈ A) = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Connected component of `e₀` inside a finite `ℤ²` dual-edge set `E`. -/
noncomputable def zComp (E : Finset ZDualEdge) (e₀ : ZDualEdge) : Finset ZDualEdge := by
  classical
  exact E.filter fun e => Relation.ReflTransGen (fun a b => a ∈ E ∧ b ∈ E ∧ ZDualEdgeAdj a b) e₀ e

theorem mem_zComp_iff {E : Finset ZDualEdge} {e₀ e : ZDualEdge} :
    e ∈ zComp E e₀ ↔ e ∈ E ∧ Relation.ReflTransGen (fun a b => a ∈ E ∧ b ∈ E ∧ ZDualEdgeAdj a b) e₀ e := by
  classical simp [zComp]

theorem zComp_deg_even {E : Finset ZDualEdge} (heven : ∀ v, zDegOdd E v = false)
    (e₀ : ZDualEdge) (v : ℤ × ℤ) : zDegOdd (zComp E e₀) v = false := by
  by_cases hhit : ∃ e ∈ zComp E e₀, e ∈ zIncEdges v
  · obtain ⟨e₁, he₁C, he₁v⟩ := hhit
    have heq : ∀ e ∈ zIncEdges v, e ∈ zComp E e₀ ↔ e ∈ E := fun e hev => by
      constructor
      · exact fun h => (mem_zComp_iff.mp h).1
      · intro heE
        refine mem_zComp_iff.mpr ⟨heE, (mem_zComp_iff.mp he₁C).2.tail ⟨(mem_zComp_iff.mp he₁C).1, heE, ?_⟩⟩
        obtain ⟨b₁, hb₁⟩ := (mem_zIncEdges_iff v e₁).mp he₁v
        obtain ⟨b₂, hb₂⟩ := (mem_zIncEdges_iff v e).mp hev
        exact ⟨b₁, b₂, hb₁.trans hb₂.symm⟩
    have h1 : decide (⟨false, (v.1 - 1, v.2)⟩ ∈ zComp E e₀) = decide (⟨false, (v.1 - 1, v.2)⟩ ∈ E) :=
      decide_eq_decide.mpr (heq _ (by simp [zIncEdges]))
    have h2 : decide (⟨false, (v.1 - 1, v.2 - 1)⟩ ∈ zComp E e₀) = decide (⟨false, (v.1 - 1, v.2 - 1)⟩ ∈ E) :=
      decide_eq_decide.mpr (heq _ (by simp [zIncEdges]))
    have h3 : decide (⟨true, (v.1, v.2 - 1)⟩ ∈ zComp E e₀) = decide (⟨true, (v.1, v.2 - 1)⟩ ∈ E) :=
      decide_eq_decide.mpr (heq _ (by simp [zIncEdges]))
    have h4 : decide (⟨true, (v.1 - 1, v.2 - 1)⟩ ∈ zComp E e₀) = decide (⟨true, (v.1 - 1, v.2 - 1)⟩ ∈ E) :=
      decide_eq_decide.mpr (heq _ (by simp [zIncEdges]))
    dsimp only [zDegOdd]; rw [h1, h2, h3, h4]; exact heven v
  · push Not at hhit
    have h1 : ⟨false, (v.1 - 1, v.2)⟩ ∉ zComp E e₀ := fun h => hhit _ h (by simp [zIncEdges])
    have h2 : ⟨false, (v.1 - 1, v.2 - 1)⟩ ∉ zComp E e₀ := fun h => hhit _ h (by simp [zIncEdges])
    have h3 : ⟨true, (v.1, v.2 - 1)⟩ ∉ zComp E e₀ := fun h => hhit _ h (by simp [zIncEdges])
    have h4 : ⟨true, (v.1 - 1, v.2 - 1)⟩ ∉ zComp E e₀ := fun h => hhit _ h (by simp [zIncEdges])
    simp [zDegOdd, h1, h2, h3, h4]

/-- Horizontal ray parity: parity of the number of vertical-segment dual edges `⟨false, (x', y)⟩ ∈ Γ`
with `x' ≥ c.1`. -/
def rayParity (Γ : Finset ZDualEdge) (c : ℤ × ℤ) : Bool :=
  (Γ.filter fun e => !e.isVert ∧ e.base.2 = c.2 ∧ c.1 ≤ e.base.1).card % 2 == 1

theorem rayParity_of_gt_max (Γ : Finset ZDualEdge) (c : ℤ × ℤ)
    (hgt : ∀ e ∈ Γ, e.base.1 < c.1) : rayParity Γ c = false := by
  have hempty : (Γ.filter fun e => !e.isVert ∧ e.base.2 = c.2 ∧ c.1 ≤ e.base.1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro e he ⟨_, _, hle⟩; exact absurd (hgt e he) (not_lt.mpr hle)
  unfold rayParity; rw [hempty]; rfl

theorem rayParity_step_x (Γ : Finset ZDualEdge) (x y : ℤ) :
    xor (rayParity Γ (x, y)) (rayParity Γ (x + 1, y)) = decide (⟨false, (x, y)⟩ ∈ Γ) := by
  let S₁ := Γ.filter fun e => !e.isVert ∧ e.base.2 = y ∧ x ≤ e.base.1
  let S₂ := Γ.filter fun e => !e.isVert ∧ e.base.2 = y ∧ x + 1 ≤ e.base.1
  by_cases hm : ⟨false, (x, y)⟩ ∈ Γ
  · have heq : S₁ = insert ⟨false, (x, y)⟩ S₂ := by
      ext e; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_insert, ZDualEdge.ext_iff]
      constructor
      · rintro ⟨he, hiv, hy, hx⟩
        by_cases hxe : e.base.1 = x
        · left; exact ⟨by cases h : e.isVert <;> simp_all, Prod.ext hxe hy⟩
        · right; exact ⟨he, hiv, hy, by omega⟩
      · rintro (⟨hiv, hbase⟩ | ⟨he, hiv, hy, hx⟩)
        · have heq : e = ⟨false, (x, y)⟩ := ZDualEdge.ext hiv hbase
          rw [heq]; exact ⟨hm, rfl, rfl, le_rfl⟩
        · exact ⟨he, hiv, hy, by omega⟩
    have hnot : ⟨false, (x, y)⟩ ∉ S₂ := by simp [S₂]
    have hcard : S₁.card = S₂.card + 1 := by rw [heq, Finset.card_insert_of_notMem hnot]
    simp only [rayParity, hm, decide_true]; change xor (S₁.card % 2 == 1) (S₂.card % 2 == 1) = true
    rw [hcard]; cases h : S₂.card % 2 with
    | zero => simp [Nat.add_mod, h]
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; simp [Nat.add_mod, h]
  · have heq : S₁ = S₂ := by
      ext e; simp only [S₁, S₂, Finset.mem_filter]
      refine ⟨fun ⟨he, hiv, hy, hx⟩ => ⟨he, hiv, hy, ?_⟩, fun ⟨he, hiv, hy, hx⟩ => ⟨he, hiv, hy, by omega⟩⟩
      by_contra hlt; have hxe : e.base.1 = x := by omega
      have : e = ⟨false, (x, y)⟩ := ZDualEdge.ext (by cases h : e.isVert <;> simp_all) (Prod.ext hxe hy)
      exact hm (this ▸ he)
    simp only [rayParity, hm, decide_false]; change xor (S₁.card % 2 == 1) (S₂.card % 2 == 1) = false
    rw [heq, Bool.xor_self]

theorem rayParity_step_y {Γ : Finset ZDualEdge} (heven : ∀ v, zDegOdd Γ v = false) (x y : ℤ) :
    xor (rayParity Γ (x, y)) (rayParity Γ (x, y + 1)) = decide (⟨true, (x, y)⟩ ∈ Γ) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ e ∈ Γ, e.base.1 < x + (M : ℤ) := by
    by_cases hne : Γ.Nonempty
    · obtain ⟨e, _, hmax⟩ := Γ.exists_max_image (fun e => e.base.1) hne
      obtain ⟨M, _⟩ := Int.exists_add_of_le (show (0 : ℤ) ≤ max (e.base.1 - x + 1) 0 from le_max_right _ _)
      refine ⟨M, fun e' he' => ?_⟩
      have := hmax e' he'; have := le_max_left (e.base.1 - x + 1) 0; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; exact ⟨0, fun _ h => by simp at h⟩
  suffices htel : ∀ n : ℕ, n ≤ M →
      xor (rayParity Γ (x + (n : ℤ), y)) (rayParity Γ (x + (n : ℤ), y + 1)) =
        decide (⟨true, (x + (n : ℤ), y)⟩ ∈ Γ) by
    simpa using htel 0 (Nat.zero_le M)
  intro n hn
  induction hd : M - n generalizing n with
  | zero =>
    have hEq : n = M := by omega
    rw [hEq, rayParity_of_gt_max Γ _ hM, rayParity_of_gt_max Γ _ hM]
    have hnot : ⟨true, (x + (M : ℤ), y)⟩ ∉ Γ := fun h => by have := hM _ h; dsimp only at this; omega
    simp [hnot]
  | succ d ih =>
    have hstep := ih (n + 1) (by omega) (by omega)
    have hdeg := heven (x + (n : ℤ) + 1, y + 1)
    dsimp only [zDegOdd] at hdeg
    simp only [add_sub_cancel_right] at hdeg
    have hx0 := rayParity_step_x Γ (x + (n : ℤ)) y
    have hx1 := rayParity_step_x Γ (x + (n : ℤ)) (y + 1)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at hstep
    generalize rayParity Γ (x + (n : ℤ), y) = a0 at hx0 ⊢
    generalize rayParity Γ (x + (n : ℤ) + 1, y) = a1 at hx0 hstep
    generalize rayParity Γ (x + (n : ℤ), y + 1) = b0 at hx1 ⊢
    generalize rayParity Γ (x + (n : ℤ) + 1, y + 1) = b1 at hx1 hstep
    generalize decide (⟨false, (x + (n : ℤ), y)⟩ ∈ Γ) = eS at hx0 hdeg
    generalize decide (⟨false, (x + (n : ℤ), y + 1)⟩ ∈ Γ) = eN at hx1 hdeg
    generalize decide (⟨true, (x + (n : ℤ) + 1, y)⟩ ∈ Γ) = eE at hstep hdeg
    generalize decide (⟨true, (x + (n : ℤ), y)⟩ ∈ Γ) = eW at hdeg ⊢
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
      cases eS <;> cases eN <;> cases eE <;> cases eW <;> simp_all

theorem rayParity_union_disjoint {Γ₁ Γ₂ : Finset ZDualEdge} (hd : Disjoint Γ₁ Γ₂) (c : ℤ × ℤ) :
    rayParity (Γ₁ ∪ Γ₂) c = xor (rayParity Γ₁ c) (rayParity Γ₂ c) := by
  simp only [rayParity, Finset.filter_union]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]
  have h1 : (Γ₁.filter fun e => !e.isVert ∧ e.base.2 = c.2 ∧ c.1 ≤ e.base.1).card % 2 < 2 := Nat.mod_lt _ (by omega)
  have h2 : (Γ₂.filter fun e => !e.isVert ∧ e.base.2 = c.2 ∧ c.1 ≤ e.base.1).card % 2 < 2 := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod]
  generalize (Γ₁.filter fun e => !e.isVert ∧ e.base.2 = c.2 ∧ c.1 ≤ e.base.1).card % 2 = a at h1 ⊢
  generalize (Γ₂.filter fun e => !e.isVert ∧ e.base.2 = c.2 ∧ c.1 ≤ e.base.1).card % 2 = b at h2 ⊢
  interval_cases a <;> interval_cases b <;> rfl

theorem rayParity_zBoundary (A : Finset (ℤ × ℤ)) (c : ℤ × ℤ) :
    rayParity (zBoundary A) c = decide (c ∈ A) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ a ∈ A, a.1 < c.1 + (M : ℤ) := by
    by_cases hne : A.Nonempty
    · obtain ⟨a, _, hmax⟩ := A.exists_max_image (fun a => a.1) hne
      obtain ⟨M, _⟩ := Int.exists_add_of_le (show (0 : ℤ) ≤ max (a.1 - c.1 + 1) 0 from le_max_right _ _)
      refine ⟨M, fun a' ha' => ?_⟩
      have := hmax a' ha'; have := le_max_left (a.1 - c.1 + 1) 0; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; exact ⟨0, fun _ h => by simp at h⟩
  suffices h : ∀ n : ℕ, n ≤ M → rayParity (zBoundary A) (c.1 + (n : ℤ), c.2) = decide ((c.1 + (n : ℤ), c.2) ∈ A) by
    simpa using h 0 (Nat.zero_le M)
  intro n hn
  induction hd : M - n generalizing n with
  | zero =>
    have hEq : n = M := by omega
    rw [hEq]
    have hnot : (c.1 + (M : ℤ), c.2) ∉ A := fun h => by have := hM _ h; omega
    rw [rayParity_of_gt_max (zBoundary A) _ (fun e he => by
      have hne := (mem_zBoundary_iff A e).mp he
      by_cases hA : e.cellA ∈ A
      · have := hM _ hA; dsimp [ZDualEdge.cellA] at this; exact this
      · have hB : e.cellB ∈ A := by by_contra hB; exact hne (by simp [hA, hB])
        have := hM _ hB; rcases e with ⟨iv, ⟨x, y⟩⟩; cases iv <;> simp [ZDualEdge.cellB] at this <;> dsimp only <;> omega)]
    simp [hnot]
  | succ d ih =>
    have hnext := ih (n + 1) (by omega) (by omega)
    have hstep := rayParity_step_x (zBoundary A) (c.1 + (n : ℤ)) c.2
    have hbd : decide (⟨false, (c.1 + (n : ℤ), c.2)⟩ ∈ zBoundary A) =
        decide (decide ((c.1 + (n : ℤ), c.2) ∈ A) ≠ decide ((c.1 + (n : ℤ) + 1, c.2) ∈ A)) :=
      decide_eq_decide.mpr (by rw [mem_zBoundary_iff]; rfl)
    rw [hbd] at hstep
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at hnext
    rw [hnext] at hstep
    generalize rayParity (zBoundary A) (c.1 + (n : ℤ), c.2) = r at hstep ⊢
    generalize decide ((c.1 + (n : ℤ), c.2) ∈ A) = b1 at hstep ⊢
    generalize decide ((c.1 + (n : ℤ) + 1, c.2) ∈ A) = b2 at hstep
    cases b1 <;> cases b2 <;> cases r <;> simp_all

/-- Any nonempty finite even-degree `ℤ²` dual-edge set has at least 4 edges (by bipartiteness of `ℤ²`). -/
theorem four_le_card_of_deg_even {Γ : Finset ZDualEdge} (hne : Γ.Nonempty)
    (heven : ∀ v, zDegOdd Γ v = false) : 4 ≤ Γ.card := by
  have hex_other : ∀ (v : ℤ × ℤ) (e : ZDualEdge), e ∈ Γ → e ∈ zIncEdges v →
      ∃ e' ∈ Γ, e' ∈ zIncEdges v ∧ e' ≠ e := fun v e he hev => by
    have hdeg := heven v; dsimp only [zDegOdd] at hdeg
    simp only [zIncEdges, Finset.mem_insert, Finset.mem_singleton] at hev
    rcases hev with rfl | rfl | rfl | rfl
    · by_cases h2 : ⟨false, (v.1 - 1, v.2 - 1)⟩ ∈ Γ
      · exact ⟨_, h2, by simp [zIncEdges], fun h => by simp [ZDualEdge.ext_iff] at h⟩
      · by_cases h3 : ⟨true, (v.1, v.2 - 1)⟩ ∈ Γ
        · exact ⟨_, h3, by simp [zIncEdges], fun h => by simp [ZDualEdge.ext_iff] at h⟩
        · by_cases h4 : ⟨true, (v.1 - 1, v.2 - 1)⟩ ∈ Γ
          · exact ⟨_, h4, by simp [zIncEdges], fun h => by simp [ZDualEdge.ext_iff] at h⟩
          · simp [he, h2, h3, h4] at hdeg
    · by_cases h1 : ⟨false, (v.1 - 1, v.2)⟩ ∈ Γ
      · exact ⟨_, h1, by simp [zIncEdges], fun h => by simp [ZDualEdge.ext_iff] at h; omega⟩
      · by_cases h3 : ⟨true, (v.1, v.2 - 1)⟩ ∈ Γ
        · exact ⟨_, h3, by simp [zIncEdges], fun h => by simp [ZDualEdge.ext_iff] at h⟩
        · by_cases h4 : ⟨true, (v.1 - 1, v.2 - 1)⟩ ∈ Γ
          · exact ⟨_, h4, by simp [zIncEdges], fun h => by simp [ZDualEdge.ext_iff] at h⟩
          · simp [he, h1, h3, h4] at hdeg
    · by_cases h1 : ⟨false, (v.1 - 1, v.2)⟩ ∈ Γ
      · exact ⟨_, h1, by simp [zIncEdges], fun h => by simp [ZDualEdge.ext_iff] at h⟩
      · by_cases h2 : ⟨false, (v.1 - 1, v.2 - 1)⟩ ∈ Γ
        · exact ⟨_, h2, by simp [zIncEdges], fun h => by simp [ZDualEdge.ext_iff] at h⟩
        · by_cases h4 : ⟨true, (v.1 - 1, v.2 - 1)⟩ ∈ Γ
          · exact ⟨_, h4, by simp [zIncEdges], fun h => by simp [ZDualEdge.ext_iff] at h⟩
          · simp [he, h1, h2, h4] at hdeg
    · by_cases h1 : ⟨false, (v.1 - 1, v.2)⟩ ∈ Γ
      · exact ⟨_, h1, by simp [zIncEdges], fun h => by simp [ZDualEdge.ext_iff] at h⟩
      · by_cases h2 : ⟨false, (v.1 - 1, v.2 - 1)⟩ ∈ Γ
        · exact ⟨_, h2, by simp [zIncEdges], fun h => by simp [ZDualEdge.ext_iff] at h⟩
        · by_cases h3 : ⟨true, (v.1, v.2 - 1)⟩ ∈ Γ
          · exact ⟨_, h3, by simp [zIncEdges], fun h => by simp [ZDualEdge.ext_iff] at h; omega⟩
          · simp [he, h1, h2, h3] at hdeg
  let otherVert : ZDualEdge → ℤ × ℤ → ℤ × ℤ := fun e v =>
    if zDualVert e false = v then zDualVert e true else zDualVert e false
  have hother_inc : ∀ e v, e ∈ zIncEdges v → e ∈ zIncEdges (otherVert e v) := fun e v hev => by
    obtain ⟨_, _⟩ := (mem_zIncEdges_iff v e).mp hev
    rw [mem_zIncEdges_iff]; dsimp only [otherVert]
    split_ifs; exact ⟨true, rfl⟩; exact ⟨false, rfl⟩
  have hother_ne : ∀ e v, e ∈ zIncEdges v → otherVert e v ≠ v := fun e v hev => by
    obtain ⟨b, hb⟩ := (mem_zIncEdges_iff v e).mp hev; subst hb
    dsimp only [otherVert]; rcases e with ⟨iv, ⟨x, y⟩⟩
    cases iv <;> cases b <;> simp [zDualVert]
  have hother_par : ∀ e v, e ∈ zIncEdges v →
      ((otherVert e v).1 + (otherVert e v).2) % 2 ≠ (v.1 + v.2) % 2 := fun e v hev => by
    obtain ⟨b, hb⟩ := (mem_zIncEdges_iff v e).mp hev; subst hb
    dsimp only [otherVert]; rcases e with ⟨iv, ⟨x, y⟩⟩
    cases iv <;> cases b <;> simp only [zDualVert, Bool.false_eq_true, ↓reduceIte] <;>
      first | omega | (rw [if_neg (by intro h; rcases Prod.mk.inj h with ⟨_, _⟩; omega)]; dsimp only; omega)
  have hother_inj : ∀ e₁ e₂ v, e₁ ∈ zIncEdges v → e₂ ∈ zIncEdges v →
      otherVert e₁ v = otherVert e₂ v → e₁ = e₂ := fun e₁ e₂ v h1 h2 heq => by
    have hov : ∀ (w : ℤ × ℤ),
        otherVert ⟨false, (w.1 - 1, w.2)⟩ w = (w.1, w.2 + 1) ∧
        otherVert ⟨false, (w.1 - 1, w.2 - 1)⟩ w = (w.1, w.2 - 1) ∧
        otherVert ⟨true, (w.1, w.2 - 1)⟩ w = (w.1 + 1, w.2) ∧
        otherVert ⟨true, (w.1 - 1, w.2 - 1)⟩ w = (w.1 - 1, w.2) := fun w => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [otherVert, zDualVert, Bool.false_eq_true, ↓reduceIte, sub_add_cancel]
      · simp only [otherVert, zDualVert, Bool.false_eq_true, ↓reduceIte, sub_add_cancel]
        rw [if_neg (by intro h; rcases Prod.mk.inj h with ⟨_, _⟩; omega)]
      · simp only [otherVert, zDualVert, Bool.false_eq_true, ↓reduceIte, sub_add_cancel]
      · simp only [otherVert, zDualVert, Bool.false_eq_true, ↓reduceIte, sub_add_cancel]
        rw [if_neg (by intro h; rcases Prod.mk.inj h with ⟨_, _⟩; omega)]
    obtain ⟨o1, o2, o3, o4⟩ := hov v
    simp only [zIncEdges, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
      simp only [o1, o2, o3, o4, Prod.mk.injEq] at heq <;> first | rfl | omega
  obtain ⟨e₁, he₁⟩ := hne
  let v₀ := zDualVert e₁ false
  have he₁v₀ : e₁ ∈ zIncEdges v₀ := (mem_zIncEdges_iff v₀ e₁).mpr ⟨false, rfl⟩
  obtain ⟨e₂, he₂, he₂v₀, h21⟩ := hex_other v₀ e₁ he₁ he₁v₀
  let v₁ := otherVert e₁ v₀
  let v₂ := otherVert e₂ v₀
  have hv12 : v₁ ≠ v₂ := fun heq => h21 (hother_inj e₁ e₂ v₀ he₁v₀ he₂v₀ heq).symm
  obtain ⟨e₃, he₃, he₃v₁, h31⟩ := hex_other v₁ e₁ he₁ (hother_inc e₁ v₀ he₁v₀)
  obtain ⟨e₄, he₄, he₄v₂, h42⟩ := hex_other v₂ e₂ he₂ (hother_inc e₂ v₀ he₂v₀)
  have h32 : e₃ ≠ e₂ := fun heq => by
    rw [heq] at he₃v₁
    obtain ⟨b, hb⟩ := (mem_zIncEdges_iff v₁ e₂).mp he₃v₁
    have : v₁ = v₀ ∨ v₁ = v₂ := by
      dsimp only [v₂, otherVert]
      by_cases h0 : zDualVert e₂ false = v₀
      · rw [if_pos h0]; cases b
        · left; exact hb.symm.trans h0
        · right; exact hb.symm
      · rw [if_neg h0]
        obtain ⟨b0, hb0⟩ := (mem_zIncEdges_iff v₀ e₂).mp he₂v₀
        cases b0
        · exact absurd hb0 h0
        · cases b
          · right; exact hb.symm
          · left; exact hb.symm.trans hb0
    rcases this with h | h
    · exact hother_ne e₁ v₀ he₁v₀ h
    · exact hv12 h
  have h41 : e₄ ≠ e₁ := fun heq => by
    rw [heq] at he₄v₂
    obtain ⟨b, hb⟩ := (mem_zIncEdges_iff v₂ e₁).mp he₄v₂
    cases b
    · exact hother_ne e₂ v₀ he₂v₀ hb.symm
    · have : v₁ = zDualVert e₁ true := by dsimp [v₁, otherVert, v₀]; simp
      exact hv12 (this.trans hb)
  have h43 : e₄ ≠ e₃ := fun heq => by
    rw [heq] at he₄v₂
    have hp1 : (v₁.1 + v₁.2) % 2 = (v₂.1 + v₂.2) % 2 := by
      have ha := hother_par e₁ v₀ he₁v₀; have hb := hother_par e₂ v₀ he₂v₀
      dsimp only [v₁, v₂]; omega
    obtain ⟨b1, hb1⟩ := (mem_zIncEdges_iff v₁ e₃).mp he₃v₁
    obtain ⟨b2, hb2⟩ := (mem_zIncEdges_iff v₂ e₃).mp he₄v₂
    by_cases hbb : b1 = b2
    · subst hbb; exact hv12 (hb1.symm.trans hb2)
    · have hv2eq : v₂ = otherVert e₃ v₁ := by
        dsimp only [otherVert]; cases b1 <;> cases b2 <;> simp_all
      have hpar3 := hother_par e₃ v₁ he₃v₁
      rw [← hv2eq] at hpar3; omega
  have hsub : ({e₁, e₂, e₃, e₄} : Finset ZDualEdge) ⊆ Γ := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  calc 4 = ({e₁, e₂, e₃, e₄} : Finset ZDualEdge).card := by
        rw [Finset.card_insert_of_notMem (by simp [h21.symm, h31.symm, h41.symm]),
          Finset.card_insert_of_notMem (by simp [h32.symm, h42.symm]),
          Finset.card_insert_of_notMem (by simp [h43.symm]), Finset.card_singleton]
    _ ≤ Γ.card := Finset.card_le_card hsub

/-- Shortest-path `L^∞` distance bound inside any connected `ℤ²` dual-edge set `Γ`. -/
theorem zConnected_base_dist_lt {Γ : Finset ZDualEdge}
    (hconn : ∀ e₁ ∈ Γ, ∀ e₂ ∈ Γ, Relation.ReflTransGen (fun a b => a ∈ Γ ∧ b ∈ Γ ∧ ZDualEdgeAdj a b) e₁ e₂)
    {e₁ e₂ : ZDualEdge} (he₁ : e₁ ∈ Γ) (he₂ : e₂ ∈ Γ) :
    |e₁.base.1 - e₂.base.1| < (Γ.card : ℤ) ∧ |e₁.base.2 - e₂.base.2| < (Γ.card : ℤ) := by
  have hex_rt : ∀ e, Relation.ReflTransGen (fun a b => a ∈ Γ ∧ b ∈ Γ ∧ ZDualEdgeAdj a b) e₁ e →
      ∃ k : ℕ, ∃ p : ℕ → ZDualEdge, p 0 = e₁ ∧ p k = e ∧
        (∀ i ≤ k, p i ∈ Γ) ∧ (∀ i < k, ZDualEdgeAdj (p i) (p (i + 1))) := by
    intro e hrt
    induction hrt with
    | refl => exact ⟨0, fun _ => e₁, rfl, rfl, fun _ _ => he₁, fun _ h => by omega⟩
    | @tail b c _ hbc ih =>
      obtain ⟨k, p, hp0, hpk, hpm, hps⟩ := ih
      refine ⟨k + 1, fun i => if i ≤ k then p i else c, by simp [hp0], by simp, fun i hi => ?_, fun i hi => ?_⟩
      · dsimp only; split_ifs with h; exact hpm i h; exact hbc.2.1
      · by_cases hik : i < k
        · dsimp only; simp only [show i ≤ k by omega, show i + 1 ≤ k by omega, ↓reduceIte]; exact hps i hik
        · have heqi : i = k := by omega
          dsimp only; rw [heqi]; simp only [le_refl, ↓reduceIte, show ¬ (k + 1 ≤ k) by omega, hpk]; exact hbc.2.2
  have hex := hex_rt e₂ (hconn e₁ he₁ e₂ he₂)
  classical
  obtain ⟨p, hp0, hpk, hpm, hps⟩ := Nat.find_spec hex
  set k := Nat.find hex
  have hk_lt : k < Γ.card := by
    have hinj : Set.InjOn p (Finset.range (k + 1) : Set ℕ) := by
      have hmain : ∀ a b : ℕ, a < k + 1 → b < k + 1 → a < b → p a = p b → False := fun i j hi hj hlt hpij => by
        let q : ℕ → ZDualEdge := fun r => if r ≤ i then p r else p (r + (j - i))
        have hshorter : k ≤ k - (j - i) := Nat.find_min' hex
          ⟨q, by dsimp [q]; simp [hp0],
            by
              dsimp only [q]; by_cases hjk : j = k
              · rw [if_pos (by omega), show k - (j - i) = i by omega, hpij, hjk, hpk]
              · rw [if_neg (by omega), show k - (j - i) + (j - i) = k by omega, hpk],
            fun r hr => by dsimp only [q]; split_ifs; exact hpm r (by omega); exact hpm _ (by omega),
            fun r hr => by
              dsimp only [q]; by_cases hri : r < i
              · rw [if_pos (by omega), if_pos (by omega)]; exact hps r (by omega)
              · by_cases hreq : r = i
                · rw [hreq, if_pos le_rfl, if_neg (by omega), show i + 1 + (j - i) = j + 1 by omega, hpij]
                  exact hps j (by omega)
                · rw [if_neg (by omega), if_neg (by omega), show r + 1 + (j - i) = (r + (j - i)) + 1 by omega]
                  exact hps (r + (j - i)) (by omega)⟩
        omega
      intro i hi j hj hpij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hmain i j hi hj hlt hpij
      · exact hmain j i hj hi hlt hpij.symm
    have hle : k + 1 ≤ Γ.card := by
      calc k + 1 = (Finset.range (k + 1)).card := (Finset.card_range _).symm
        _ = ((Finset.range (k + 1)).image p).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Γ.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun i hi =>
            hpm i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    omega
  have hwalk_bd : ∀ i ≤ k, |e₁.base.1 - (p i).base.1| ≤ (i : ℤ) ∧ |e₁.base.2 - (p i).base.2| ≤ (i : ℤ) := by
    intro i; induction i with
    | zero => intro _; rw [hp0]; simp
    | succ j ih =>
      intro hj
      have ⟨hp1, hp2⟩ := ih (by omega)
      have ⟨hs1, hs2⟩ := zDualEdgeAdj_base_le (hps j (by omega))
      rw [abs_le] at hp1 hp2 hs1 hs2
      exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
  have ⟨hb1, hb2⟩ := hwalk_bd k le_rfl
  rw [hpk] at hb1 hb2; exact ⟨by omega, by omega⟩

/-- If `rayParity Γ₀ z = true` for a finite connected even-degree `ℤ²` dual-edge set `Γ₀`,
then `Γ₀` crosses the rightward horizontal ray from `z` at distance `t < Γ₀.card`. -/
theorem exists_ray_crossing_lt_card {Γ₀ : Finset ZDualEdge}
    (hΓ₀_even : ∀ v, zDegOdd Γ₀ v = false)
    (hΓ₀_conn : ∀ e₁ ∈ Γ₀, ∀ e₂ ∈ Γ₀, Relation.ReflTransGen (fun a b => a ∈ Γ₀ ∧ b ∈ Γ₀ ∧ ZDualEdgeAdj a b) e₁ e₂)
    {z : ℤ × ℤ} (hrz : rayParity Γ₀ z = true) :
    ∃ t < Γ₀.card, ⟨false, (z.1 + (t : ℤ), z.2)⟩ ∈ Γ₀ := by
  have hpos_r : (Γ₀.filter fun e => !e.isVert ∧ e.base.2 = z.2 ∧ z.1 ≤ e.base.1).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    unfold rayParity at hrz; rw [hempty] at hrz; simp at hrz
  obtain ⟨eR, heR_mem, _⟩ := (Γ₀.filter fun e => !e.isVert ∧ e.base.2 = z.2 ∧ z.1 ≤ e.base.1).exists_min_image (fun e => e.base.1) hpos_r
  rcases Finset.mem_filter.mp heR_mem with ⟨heRΓ, heRiv, heRy, heRx⟩
  have hex_left : ∃ eL ∈ Γ₀, eL.base.1 < z.1 := by
    have hxor : ∀ a b : Bool, xor a b = false → a = b := by decide
    by_contra hno; push Not at hno
    have hconst_y : ∀ k : ℕ, rayParity Γ₀ (z.1 - 1, z.2 + (k : ℤ)) = true := by
      intro k; induction k with
      | zero =>
        have hs := rayParity_step_x Γ₀ (z.1 - 1) z.2
        have hnot : ⟨false, (z.1 - 1, z.2)⟩ ∉ Γ₀ := fun h => by have := hno _ h; dsimp only at this; omega
        simp only [sub_add_cancel, hrz, hnot, decide_false] at hs
        simpa using hxor _ _ hs
      | succ k ih =>
        have hs := rayParity_step_y hΓ₀_even (z.1 - 1) (z.2 + (k : ℤ))
        have hnot : ⟨true, (z.1 - 1, z.2 + (k : ℤ))⟩ ∉ Γ₀ := fun h => by have := hno _ h; dsimp only at this; omega
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
        simp only [ih, hnot, decide_false] at hs
        exact (hxor _ _ hs).symm
    obtain ⟨My, hMy⟩ : ∃ My : ℕ, ∀ e ∈ Γ₀, e.base.2 < z.2 + (My : ℤ) := by
      obtain ⟨em, _, hmax⟩ := Γ₀.exists_max_image (fun e => e.base.2) ⟨eR, heRΓ⟩
      obtain ⟨My, _⟩ := Int.exists_add_of_le (show (0 : ℤ) ≤ max (em.base.2 - z.2 + 1) 0 from le_max_right _ _)
      refine ⟨My, fun e he => ?_⟩
      have := hmax e he; have := le_max_left (em.base.2 - z.2 + 1) 0; omega
    have hfalse : rayParity Γ₀ (z.1 - 1, z.2 + (My : ℤ)) = false := by
      have hempty : (Γ₀.filter fun e => !e.isVert ∧ e.base.2 = z.2 + (My : ℤ) ∧ z.1 - 1 ≤ e.base.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro e he ⟨_, hy, _⟩; have := hMy e he; omega
      unfold rayParity; rw [hempty]; rfl
    exact absurd ((hconst_y My).symm.trans hfalse) (by decide)
  obtain ⟨eL, heLΓ, heLx⟩ := hex_left
  have hdist := abs_lt.mp (zConnected_base_dist_lt hΓ₀_conn heLΓ heRΓ).1
  refine ⟨(eR.base.1 - z.1).toNat, by omega, ?_⟩
  have heReq : eR = ⟨false, (z.1 + ((eR.base.1 - z.1).toNat : ℤ), z.2)⟩ := by
    refine ZDualEdge.ext (by cases h : eR.isVert <;> simp_all) (Prod.ext (by dsimp only; omega) heRy)
  rwa [← heReq]

end SymmetryPhysics.QFT2D.Phi42D
