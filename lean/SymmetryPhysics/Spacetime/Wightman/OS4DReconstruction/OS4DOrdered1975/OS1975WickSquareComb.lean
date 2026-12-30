/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975WickSquareDist

/-!
# Partial Loop-Free Wick Diagrams and `r!`-to-1 Cross-Edge Gluing

Provides the exact combinatorial decomposition of `LoopFreePairing (n₁ + n₂)` by cross-edge count
`r : ℕ` used to prove strictly time-ordered reflection positivity `(E2)` of the 4D massive Wick
square `:φ²:`:

1. `PartialLFDiagram n r`: an injective labeling `emb : Fin r ↪ Fin n × Fin 2` of `r` unmatched
   cross half-edges together with a loop-free involution `inv : Perm (Fin n × Fin 2)` fixing
   `Set.range emb` and pairing all other half-edges across distinct vertices.
2. `glueDiagrams`: glues `(D₁ : PartialLFDiagram n₁ r)` and `(D₂ : PartialLFDiagram n₂ r)` into
   a `LoopFreePairing (n₁ + n₂)` with exactly `r` cross-edges.
3. `sum_loopFreePairing_eq_sum_partial`: exact `r!`-to-1 fiber-counting identity
   `∑ P : LoopFreePairing (n₁ + n₂), F P = ∑ r ∈ range (2 * min n₁ n₂ + 1), (r! : ℂ)⁻¹ * ∑ D₁, ∑ D₂, F (glueDiagrams D₁ D₂)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open scoped BigOperators Classical

noncomputable section

/-- A partial loop-free Wick diagram on `n` composite `:φ²:` vertices with `r` labeled unmatched
half-edges (`emb : Fin r ↪ Fin n × Fin 2`). The involution `inv` fixes every `emb j` and pairs
every remaining half-edge with one at a different vertex. -/
@[ext]
structure PartialLFDiagram (n r : ℕ) where
  emb : Fin r ↪ Fin n × Fin 2
  inv : Equiv.Perm (Fin n × Fin 2)
  inv_invol : ∀ e, inv (inv e) = e
  inv_fix_range : ∀ j : Fin r, inv (emb j) = emb j
  inv_loopfree : ∀ e, e ∉ Set.range emb → (inv e).1 ≠ e.1

instance (n r : ℕ) : Fintype (PartialLFDiagram n r) :=
  Fintype.ofEquiv
    { p : (Fin r ↪ Fin n × Fin 2) × Equiv.Perm (Fin n × Fin 2) //
        (∀ e, p.2 (p.2 e) = e) ∧ (∀ j, p.2 (p.1 j) = p.1 j) ∧
        (∀ e, e ∉ Set.range p.1 → (p.2 e).1 ≠ e.1) }
    { toFun := fun ⟨⟨emb, inv⟩, h1, h2, h3⟩ => ⟨emb, inv, h1, h2, h3⟩
      invFun := fun D => ⟨⟨D.emb, D.inv⟩, D.inv_invol, D.inv_fix_range, D.inv_loopfree⟩
      left_inv := fun ⟨⟨_, _⟩, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

/-- Oriented internal edges of a partial loop-free diagram: `{ e | e.1 < (D.inv e).1 }`. -/
def intPairsOf {n r : ℕ} (D : PartialLFDiagram n r) : Finset (Fin n × Fin 2) :=
  Finset.univ.filter fun e : Fin n × Fin 2 => e.1 < (D.inv e).1

lemma intPairsOf_card_le {n r : ℕ} (D : PartialLFDiagram n r) : (intPairsOf D).card ≤ n := by
  have hdisj : Disjoint (intPairsOf D) ((intPairsOf D).image D.inv) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h2
    have hlt1 := (Finset.mem_filter.mp h1).2
    have hlt2 := (Finset.mem_filter.mp hf).2
    rw [D.inv_invol f] at hlt1; exact lt_asymm hlt1 hlt2
  have hle : (intPairsOf D ∪ (intPairsOf D).image D.inv).card ≤ (Finset.univ : Finset (Fin n × Fin 2)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ D.inv.injective] at hle
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hle
  omega

lemma not_mem_range_of_mem_intPairsOf {n r : ℕ} (D : PartialLFDiagram n r) {e : Fin n × Fin 2}
    (he : e ∈ intPairsOf D) : e ∉ Set.range D.emb := by
  rintro ⟨j, rfl⟩
  have hlt := (Finset.mem_filter.mp he).2
  rw [D.inv_fix_range j] at hlt
  exact lt_irrefl _ hlt

/-- Left-block and right-block embeddings into `Fin (n₁ + n₂) × Fin 2`. -/
def leftHalf (n₁ n₂ : ℕ) (e : Fin n₁ × Fin 2) : Fin (n₁ + n₂) × Fin 2 :=
  (Fin.castAdd n₂ e.1, e.2)

def rightHalf (n₁ n₂ : ℕ) (e : Fin n₂ × Fin 2) : Fin (n₁ + n₂) × Fin 2 :=
  (Fin.natAdd n₁ e.1, e.2)

/-- Number of cross-edges of `P : LoopFreePairing (n₁ + n₂)` connecting `{0, …, n₁ - 1}` to `{n₁, …, n₁ + n₂ - 1}`. -/
def crossFinset {n₁ n₂ : ℕ} (P : LoopFreePairing (n₁ + n₂)) : Finset (Fin n₁ × Fin 2) :=
  Finset.univ.filter fun e : Fin n₁ × Fin 2 => n₁ ≤ (P.1 (leftHalf n₁ n₂ e)).1.1

def crossCount {n₁ n₂ : ℕ} (P : LoopFreePairing (n₁ + n₂)) : ℕ := (crossFinset P).card

lemma crossCount_le_min {n₁ n₂ : ℕ} (P : LoopFreePairing (n₁ + n₂)) :
    crossCount P ≤ 2 * min n₁ n₂ := by
  have hle1 : crossCount P ≤ 2 * n₁ := by
    calc (crossFinset P).card ≤ (Finset.univ : Finset (Fin n₁ × Fin 2)).card := Finset.card_le_univ _
      _ = 2 * n₁ := by simp [Fintype.card_prod]; ring
  have hle2 : crossCount P ≤ 2 * n₂ := by
    by_cases hn2 : n₂ = 0
    · subst hn2
      have hempty : crossFinset P = ∅ := by
        ext e; simp only [crossFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_le]
        exact (P.1 (leftHalf n₁ 0 e)).1.isLt
      simp [crossCount, hempty]
    · let g : Fin n₁ × Fin 2 → Fin n₂ × Fin 2 := fun e =>
        if n₁ ≤ (P.1 (leftHalf n₁ n₂ e)).1.1 then
          (⟨(P.1 (leftHalf n₁ n₂ e)).1.1 - n₁, by have := (P.1 (leftHalf n₁ n₂ e)).1.isLt; omega⟩,
           (P.1 (leftHalf n₁ n₂ e)).2)
        else (⟨0, Nat.pos_of_ne_zero hn2⟩, 0)
      have hinj : Set.InjOn g (crossFinset P : Set (Fin n₁ × Fin 2)) := fun e₁ he₁ e₂ he₂ heq => by
        have h1 : n₁ ≤ (P.1 (leftHalf n₁ n₂ e₁)).1.1 := (Finset.mem_filter.mp he₁).2
        have h2 : n₁ ≤ (P.1 (leftHalf n₁ n₂ e₂)).1.1 := (Finset.mem_filter.mp he₂).2
        simp only [g, if_pos h1, if_pos h2, Prod.mk.injEq, Fin.mk.injEq] at heq
        have hP : P.1 (leftHalf n₁ n₂ e₁) = P.1 (leftHalf n₁ n₂ e₂) :=
          Prod.ext (Fin.ext (by omega)) heq.2
        have hL := P.1.injective hP
        exact Prod.ext (Fin.ext (by simpa [leftHalf] using congrArg (fun p => p.1.1) hL))
          (by simpa [leftHalf] using congrArg Prod.snd hL)
      calc (crossFinset P).card = ((crossFinset P).image g).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin n₂ × Fin 2)).card := Finset.card_le_univ _
        _ = 2 * n₂ := by simp [Fintype.card_prod]; ring
  omega

/-- Auxiliary function gluing `(D₁, D₂)` into a permutation of `Fin (n₁ + n₂) × Fin 2`. -/
private def glueFun {n₁ n₂ r : ℕ} (D₁ : PartialLFDiagram n₁ r) (D₂ : PartialLFDiagram n₂ r)
    (e : Fin (n₁ + n₂) × Fin 2) : Fin (n₁ + n₂) × Fin 2 :=
  if h : e.1.1 < n₁ then
    let e₁ : Fin n₁ × Fin 2 := (⟨e.1.1, h⟩, e.2)
    if hm : e₁ ∈ Set.range D₁.emb then rightHalf n₁ n₂ (D₂.emb (Classical.choose hm))
    else leftHalf n₁ n₂ (D₁.inv e₁)
  else
    let e₂ : Fin n₂ × Fin 2 := (⟨e.1.1 - n₁, by omega⟩, e.2)
    if hm : e₂ ∈ Set.range D₂.emb then leftHalf n₁ n₂ (D₁.emb (Classical.choose hm))
    else rightHalf n₁ n₂ (D₂.inv e₂)

private lemma glueFun_left_emb {n₁ n₂ r : ℕ} (D₁ : PartialLFDiagram n₁ r) (D₂ : PartialLFDiagram n₂ r)
    (j : Fin r) : glueFun D₁ D₂ (leftHalf n₁ n₂ (D₁.emb j)) = rightHalf n₁ n₂ (D₂.emb j) := by
  unfold glueFun
  have hlt : (leftHalf n₁ n₂ (D₁.emb j)).1.1 < n₁ := (D₁.emb j).1.isLt
  rw [dif_pos hlt]
  have heq : ((⟨(leftHalf n₁ n₂ (D₁.emb j)).1.1, hlt⟩, (leftHalf n₁ n₂ (D₁.emb j)).2) : Fin n₁ × Fin 2) = D₁.emb j :=
    Prod.ext (Fin.ext rfl) rfl
  have hm : (⟨(leftHalf n₁ n₂ (D₁.emb j)).1.1, hlt⟩, (leftHalf n₁ n₂ (D₁.emb j)).2) ∈ Set.range D₁.emb :=
    ⟨j, heq.symm⟩
  rw [dif_pos hm]
  congr 2; exact D₁.emb.injective ((Classical.choose_spec hm).trans heq)

private lemma glueFun_right_emb {n₁ n₂ r : ℕ} (D₁ : PartialLFDiagram n₁ r) (D₂ : PartialLFDiagram n₂ r)
    (j : Fin r) : glueFun D₁ D₂ (rightHalf n₁ n₂ (D₂.emb j)) = leftHalf n₁ n₂ (D₁.emb j) := by
  unfold glueFun
  have hge : ¬ (rightHalf n₁ n₂ (D₂.emb j)).1.1 < n₁ := by simp [rightHalf]
  rw [dif_neg hge]
  have heq : ((⟨(rightHalf n₁ n₂ (D₂.emb j)).1.1 - n₁, by have := (rightHalf n₁ n₂ (D₂.emb j)).1.isLt; omega⟩,
      (rightHalf n₁ n₂ (D₂.emb j)).2) : Fin n₂ × Fin 2) = D₂.emb j :=
    Prod.ext (Fin.ext (by simp [rightHalf])) rfl
  have hm : (⟨(rightHalf n₁ n₂ (D₂.emb j)).1.1 - n₁, by have := (rightHalf n₁ n₂ (D₂.emb j)).1.isLt; omega⟩,
      (rightHalf n₁ n₂ (D₂.emb j)).2) ∈ Set.range D₂.emb := ⟨j, heq.symm⟩
  rw [dif_pos hm]
  congr 2; exact D₂.emb.injective ((Classical.choose_spec hm).trans heq)

private lemma glueFun_left_int {n₁ n₂ r : ℕ} (D₁ : PartialLFDiagram n₁ r) (D₂ : PartialLFDiagram n₂ r)
    {e₁ : Fin n₁ × Fin 2} (hnot : e₁ ∉ Set.range D₁.emb) :
    glueFun D₁ D₂ (leftHalf n₁ n₂ e₁) = leftHalf n₁ n₂ (D₁.inv e₁) := by
  unfold glueFun
  have hlt : (leftHalf n₁ n₂ e₁).1.1 < n₁ := e₁.1.isLt
  rw [dif_pos hlt]
  have heq : ((⟨(leftHalf n₁ n₂ e₁).1.1, hlt⟩, (leftHalf n₁ n₂ e₁).2) : Fin n₁ × Fin 2) = e₁ :=
    Prod.ext (Fin.ext rfl) rfl
  rw [dif_neg (by rwa [heq]), heq]

private lemma glueFun_right_int {n₁ n₂ r : ℕ} (D₁ : PartialLFDiagram n₁ r) (D₂ : PartialLFDiagram n₂ r)
    {e₂ : Fin n₂ × Fin 2} (hnot : e₂ ∉ Set.range D₂.emb) :
    glueFun D₁ D₂ (rightHalf n₁ n₂ e₂) = rightHalf n₁ n₂ (D₂.inv e₂) := by
  unfold glueFun
  have hge : ¬ (rightHalf n₁ n₂ e₂).1.1 < n₁ := by simp [rightHalf]
  rw [dif_neg hge]
  have heq : ((⟨(rightHalf n₁ n₂ e₂).1.1 - n₁, by have := (rightHalf n₁ n₂ e₂).1.isLt; omega⟩,
      (rightHalf n₁ n₂ e₂).2) : Fin n₂ × Fin 2) = e₂ :=
    Prod.ext (Fin.ext (by simp [rightHalf])) rfl
  rw [dif_neg (by rwa [heq]), heq]

private lemma glueFun_invol {n₁ n₂ r : ℕ} (D₁ : PartialLFDiagram n₁ r) (D₂ : PartialLFDiagram n₂ r)
    (e : Fin (n₁ + n₂) × Fin 2) : glueFun D₁ D₂ (glueFun D₁ D₂ e) = e := by
  by_cases h : e.1.1 < n₁
  · let e₁ : Fin n₁ × Fin 2 := (⟨e.1.1, h⟩, e.2)
    have he : e = leftHalf n₁ n₂ e₁ := Prod.ext (Fin.ext rfl) rfl
    rw [he]
    by_cases hm : e₁ ∈ Set.range D₁.emb
    · obtain ⟨j, hj⟩ := hm
      rw [← hj, glueFun_left_emb, glueFun_right_emb]
    · have hnot' : D₁.inv e₁ ∉ Set.range D₁.emb := by
        rintro ⟨j, hj⟩; apply hm; refine ⟨j, ?_⟩
        have := congrArg D₁.inv hj; rw [D₁.inv_fix_range, D₁.inv_invol] at this; exact this
      rw [glueFun_left_int D₁ D₂ hm, glueFun_left_int D₁ D₂ hnot', D₁.inv_invol]
  · let e₂ : Fin n₂ × Fin 2 := (⟨e.1.1 - n₁, by omega⟩, e.2)
    have he : e = rightHalf n₁ n₂ e₂ := Prod.ext (Fin.ext (by simp [rightHalf, e₂]; omega)) rfl
    rw [he]
    by_cases hm : e₂ ∈ Set.range D₂.emb
    · obtain ⟨j, hj⟩ := hm
      rw [← hj, glueFun_right_emb, glueFun_left_emb]
    · have hnot' : D₂.inv e₂ ∉ Set.range D₂.emb := by
        rintro ⟨j, hj⟩; apply hm; refine ⟨j, ?_⟩
        have := congrArg D₂.inv hj; rw [D₂.inv_fix_range, D₂.inv_invol] at this; exact this
      rw [glueFun_right_int D₁ D₂ hm, glueFun_right_int D₁ D₂ hnot', D₂.inv_invol]

/-- Glue `(D₁ : PartialLFDiagram n₁ r)` and `(D₂ : PartialLFDiagram n₂ r)` into a loop-free pairing
on `Fin (n₁ + n₂) × Fin 2` with exactly `r` cross-edges. -/
def glueDiagrams {n₁ n₂ r : ℕ} (D₁ : PartialLFDiagram n₁ r) (D₂ : PartialLFDiagram n₂ r) :
    LoopFreePairing (n₁ + n₂) :=
  ⟨Equiv.ofBijective (glueFun D₁ D₂)
    ⟨fun a b hab => by have := congrArg (glueFun D₁ D₂) hab; rwa [glueFun_invol, glueFun_invol] at this,
     fun a => ⟨glueFun D₁ D₂ a, glueFun_invol D₁ D₂ a⟩⟩,
   glueFun_invol D₁ D₂,
   fun e heq => by
    by_cases h : e.1.1 < n₁
    · let e₁ : Fin n₁ × Fin 2 := (⟨e.1.1, h⟩, e.2)
      have he : e = leftHalf n₁ n₂ e₁ := Prod.ext (Fin.ext rfl) rfl
      rw [he] at heq
      by_cases hm : e₁ ∈ Set.range D₁.emb
      · obtain ⟨j, hj⟩ := hm
        rw [← hj] at heq
        change (glueFun D₁ D₂ (leftHalf n₁ n₂ (D₁.emb j))).1 = (leftHalf n₁ n₂ (D₁.emb j)).1 at heq
        rw [glueFun_left_emb] at heq
        have := congrArg Fin.val heq; simp [leftHalf, rightHalf] at this; omega
      · change (glueFun D₁ D₂ (leftHalf n₁ n₂ e₁)).1 = (leftHalf n₁ n₂ e₁).1 at heq
        rw [glueFun_left_int D₁ D₂ hm] at heq
        exact D₁.inv_loopfree e₁ hm (Fin.ext (by simpa [leftHalf] using congrArg Fin.val heq))
    · let e₂ : Fin n₂ × Fin 2 := (⟨e.1.1 - n₁, by omega⟩, e.2)
      have he : e = rightHalf n₁ n₂ e₂ := Prod.ext (Fin.ext (by simp [rightHalf, e₂]; omega)) rfl
      rw [he] at heq
      by_cases hm : e₂ ∈ Set.range D₂.emb
      · obtain ⟨j, hj⟩ := hm
        rw [← hj] at heq
        change (glueFun D₁ D₂ (rightHalf n₁ n₂ (D₂.emb j))).1 = (rightHalf n₁ n₂ (D₂.emb j)).1 at heq
        rw [glueFun_right_emb] at heq
        have := congrArg Fin.val heq; simp [leftHalf, rightHalf] at this; omega
      · change (glueFun D₁ D₂ (rightHalf n₁ n₂ e₂)).1 = (rightHalf n₁ n₂ e₂).1 at heq
        rw [glueFun_right_int D₁ D₂ hm] at heq
        exact D₂.inv_loopfree e₂ hm (Fin.ext (by have := congrArg Fin.val heq; simp [rightHalf] at this; omega))⟩

lemma glueDiagrams_left_emb {n₁ n₂ r : ℕ} (D₁ : PartialLFDiagram n₁ r) (D₂ : PartialLFDiagram n₂ r)
    (j : Fin r) : (glueDiagrams D₁ D₂).1 (leftHalf n₁ n₂ (D₁.emb j)) = rightHalf n₁ n₂ (D₂.emb j) :=
  glueFun_left_emb D₁ D₂ j

lemma glueDiagrams_left_int {n₁ n₂ r : ℕ} (D₁ : PartialLFDiagram n₁ r) (D₂ : PartialLFDiagram n₂ r)
    {e₁ : Fin n₁ × Fin 2} (hnot : e₁ ∉ Set.range D₁.emb) :
    (glueDiagrams D₁ D₂).1 (leftHalf n₁ n₂ e₁) = leftHalf n₁ n₂ (D₁.inv e₁) :=
  glueFun_left_int D₁ D₂ hnot

lemma glueDiagrams_right_int {n₁ n₂ r : ℕ} (D₁ : PartialLFDiagram n₁ r) (D₂ : PartialLFDiagram n₂ r)
    {e₂ : Fin n₂ × Fin 2} (hnot : e₂ ∉ Set.range D₂.emb) :
    (glueDiagrams D₁ D₂).1 (rightHalf n₁ n₂ e₂) = rightHalf n₁ n₂ (D₂.inv e₂) :=
  glueFun_right_int D₁ D₂ hnot

lemma crossCount_glueDiagrams {n₁ n₂ r : ℕ} (D₁ : PartialLFDiagram n₁ r) (D₂ : PartialLFDiagram n₂ r) :
    crossCount (glueDiagrams D₁ D₂) = r := by
  have hset : crossFinset (glueDiagrams D₁ D₂) = Finset.univ.image D₁.emb := by
    ext e₁; simp only [crossFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hge
      by_contra hnot
      have hnot' : e₁ ∉ Set.range D₁.emb := by rintro ⟨j, rfl⟩; exact hnot ⟨j, rfl⟩
      change n₁ ≤ (glueFun D₁ D₂ (leftHalf n₁ n₂ e₁)).1.1 at hge
      rw [glueFun_left_int D₁ D₂ hnot'] at hge
      have := (D₁.inv e₁).1.isLt; simp [leftHalf] at hge; omega
    · rintro ⟨j, rfl⟩
      change n₁ ≤ (glueFun D₁ D₂ (leftHalf n₁ n₂ (D₁.emb j))).1.1
      rw [glueFun_left_emb]; simp [rightHalf]
  rw [crossCount, hset, Finset.card_image_of_injective _ D₁.emb.injective, Finset.card_univ, Fintype.card_fin]

/-- Exact edge partition of `lfPairsOf (glueDiagrams D₁ D₂)` into left internal, right internal,
and `r` cross-edges. -/
lemma lfPairsOf_glueDiagrams {n₁ n₂ r : ℕ} (D₁ : PartialLFDiagram n₁ r) (D₂ : PartialLFDiagram n₂ r) :
    lfPairsOf (glueDiagrams D₁ D₂) =
      (intPairsOf D₁).image (leftHalf n₁ n₂) ∪
      ((intPairsOf D₂).image (rightHalf n₁ n₂) ∪
        Finset.univ.image (fun j : Fin r => leftHalf n₁ n₂ (D₁.emb j))) := by
  ext e
  simp only [lfPairsOf, intPairsOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
  by_cases h : e.1.1 < n₁
  · let e₁ : Fin n₁ × Fin 2 := (⟨e.1.1, h⟩, e.2)
    have he : e = leftHalf n₁ n₂ e₁ := Prod.ext (Fin.ext rfl) rfl
    rw [he]
    have hnotR : ¬ ∃ a, (a.1 < (D₂.inv a).1) ∧ rightHalf n₁ n₂ a = leftHalf n₁ n₂ e₁ := by
      rintro ⟨a, _, ha⟩; have := congrArg (fun p => p.1.1) ha; simp [leftHalf, rightHalf] at this; omega
    constructor
    · intro hlt
      by_cases hm : e₁ ∈ Set.range D₁.emb
      · obtain ⟨j, hj⟩ := hm; exact Or.inr (Or.inr ⟨j, congrArg (leftHalf n₁ n₂) hj⟩)
      · left; refine ⟨e₁, ?_, rfl⟩
        change (leftHalf n₁ n₂ e₁).1 < (glueFun D₁ D₂ (leftHalf n₁ n₂ e₁)).1 at hlt
        rw [glueFun_left_int D₁ D₂ hm] at hlt; exact hlt
    · rintro (⟨a, ha, hEq⟩ | hR | ⟨j, hj⟩)
      · have hae : a = e₁ := Prod.ext (Fin.ext (by simpa [leftHalf] using congrArg (fun p => p.1.1) hEq))
          (by simpa [leftHalf] using congrArg Prod.snd hEq)
        rw [← hae]
        have hnot : a ∉ Set.range D₁.emb := not_mem_range_of_mem_intPairsOf D₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
        change (leftHalf n₁ n₂ a).1 < (glueFun D₁ D₂ (leftHalf n₁ n₂ a)).1
        rw [glueFun_left_int D₁ D₂ hnot]; exact ha
      · exact absurd hR hnotR
      · have hje : D₁.emb j = e₁ := Prod.ext (Fin.ext (by simpa [leftHalf] using congrArg (fun p => p.1.1) hj))
          (by simpa [leftHalf] using congrArg Prod.snd hj)
        rw [← hje]
        change (leftHalf n₁ n₂ (D₁.emb j)).1 < (glueFun D₁ D₂ (leftHalf n₁ n₂ (D₁.emb j))).1
        rw [glueFun_left_emb]
        exact Fin.mk_lt_mk.mpr (by have := (D₁.emb j).1.isLt; change (D₁.emb j).1.1 < n₁ + (D₂.emb j).1.1; omega)
  · let e₂ : Fin n₂ × Fin 2 := (⟨e.1.1 - n₁, by omega⟩, e.2)
    have he : e = rightHalf n₁ n₂ e₂ := Prod.ext (Fin.ext (by simp [rightHalf, e₂]; omega)) rfl
    rw [he]
    have hnotL1 : ¬ ∃ a, (a.1 < (D₁.inv a).1) ∧ leftHalf n₁ n₂ a = rightHalf n₁ n₂ e₂ := by
      rintro ⟨a, _, ha⟩; have := congrArg (fun p => p.1.1) ha; simp [leftHalf, rightHalf] at this; omega
    have hnotL2 : ¬ ∃ j : Fin r, leftHalf n₁ n₂ (D₁.emb j) = rightHalf n₁ n₂ e₂ := by
      rintro ⟨j, hj⟩; have := congrArg (fun p => p.1.1) hj; simp [leftHalf, rightHalf] at this; omega
    constructor
    · intro hlt
      by_cases hm : e₂ ∈ Set.range D₂.emb
      · obtain ⟨j, hj⟩ := hm
        rw [← hj] at hlt
        change (rightHalf n₁ n₂ (D₂.emb j)).1 < (glueFun D₁ D₂ (rightHalf n₁ n₂ (D₂.emb j))).1 at hlt
        rw [glueFun_right_emb] at hlt
        have : (rightHalf n₁ n₂ (D₂.emb j)).1.1 < (leftHalf n₁ n₂ (D₁.emb j)).1.1 := hlt
        simp [leftHalf, rightHalf] at this; omega
      · right; left; refine ⟨e₂, ?_, rfl⟩
        change (rightHalf n₁ n₂ e₂).1 < (glueFun D₁ D₂ (rightHalf n₁ n₂ e₂)).1 at hlt
        rw [glueFun_right_int D₁ D₂ hm] at hlt
        have : (rightHalf n₁ n₂ e₂).1.1 < (rightHalf n₁ n₂ (D₂.inv e₂)).1.1 := hlt
        simp [rightHalf] at this; exact Fin.mk_lt_mk.mpr (by omega)
    · rintro (hL | ⟨a, ha, hEq⟩ | hL)
      · exact absurd hL hnotL1
      · have hae : a = e₂ := Prod.ext (Fin.ext (by have := congrArg (fun p => p.1.1) hEq; simp [rightHalf] at this; omega))
          (by simpa [rightHalf] using congrArg Prod.snd hEq)
        rw [← hae]
        have hnot : a ∉ Set.range D₂.emb := not_mem_range_of_mem_intPairsOf D₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
        change (rightHalf n₁ n₂ a).1 < (glueFun D₁ D₂ (rightHalf n₁ n₂ a)).1
        rw [glueFun_right_int D₁ D₂ hnot]
        exact Fin.mk_lt_mk.mpr (by simp; exact ha)
      · exact absurd hL hnotL2

/-- Exact `r!`-to-1 fiber cardinality of `glueDiagrams` over any `P : LoopFreePairing (n₁ + n₂)`
with `crossCount P = r`. -/
lemma card_fiber_glueDiagrams {n₁ n₂ r : ℕ} (P : LoopFreePairing (n₁ + n₂))
    (hr : crossCount P = r) :
    (Finset.univ.filter fun q : PartialLFDiagram n₁ r × PartialLFDiagram n₂ r =>
        glueDiagrams q.1 q.2 = P).card = Nat.factorial r := by
  -- Biject the fiber with `{ emb : Fin r ↪ Fin n₁ × Fin 2 // Set.range emb = (crossFinset P : Set _) }`
  -- which has cardinality `r!`.
  let S : Finset (Fin n₁ × Fin 2) := crossFinset P
  have hScard : S.card = r := hr
  let eS : Fin r ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
  -- Build a bijection `Equiv.Perm (Fin r) ≃ fiber`!
  let toFiber (σ : Equiv.Perm (Fin r)) :
      { q : PartialLFDiagram n₁ r × PartialLFDiagram n₂ r // glueDiagrams q.1 q.2 = P } := by
    let emb₁ : Fin r ↪ Fin n₁ × Fin 2 := ⟨fun j => (eS (σ j)).1, fun i j h =>
      σ.injective (eS.injective (Subtype.ext h))⟩
    have hrange₁ : Set.range emb₁ = (S : Set (Fin n₁ × Fin 2)) := by
      ext e; simp only [Set.mem_range, Finset.mem_coe]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ (eS (σ j)).2, fun he => ⟨σ.symm (eS.symm ⟨e, he⟩), by
        change (eS (σ (σ.symm (eS.symm ⟨e, he⟩)))).1 = e
        simp⟩⟩
    have hcross_ge (j : Fin r) : n₁ ≤ (P.1 (leftHalf n₁ n₂ (emb₁ j))).1.1 :=
      (Finset.mem_filter.mp (eS (σ j)).2).2
    let emb₂ : Fin r ↪ Fin n₂ × Fin 2 :=
      ⟨fun j => (⟨(P.1 (leftHalf n₁ n₂ (emb₁ j))).1.1 - n₁,
          by have := (P.1 (leftHalf n₁ n₂ (emb₁ j))).1.isLt; have := hcross_ge j; omega⟩,
        (P.1 (leftHalf n₁ n₂ (emb₁ j))).2),
       fun i j h => by
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        have hi := hcross_ge i; have hj := hcross_ge j
        have hP : P.1 (leftHalf n₁ n₂ (emb₁ i)) = P.1 (leftHalf n₁ n₂ (emb₁ j)) :=
          Prod.ext (Fin.ext (by omega)) h.2
        have hL := P.1.injective hP
        exact emb₁.injective (Prod.ext (Fin.ext (by simpa [leftHalf] using congrArg (fun p => p.1.1) hL))
          (by simpa [leftHalf] using congrArg Prod.snd hL))⟩
    let hinv₁_fun : (Fin n₁ × Fin 2) → (Fin n₁ × Fin 2) := fun e =>
      if h : (P.1 (leftHalf n₁ n₂ e)).1.1 < n₁ then
        (⟨(P.1 (leftHalf n₁ n₂ e)).1.1, h⟩, (P.1 (leftHalf n₁ n₂ e)).2)
      else e
    have hinv₁_invol : ∀ e, hinv₁_fun (hinv₁_fun e) = e := fun e => by
      dsimp only [hinv₁_fun]
      by_cases h : (P.1 (leftHalf n₁ n₂ e)).1.1 < n₁
      · rw [dif_pos h]
        have hL : leftHalf n₁ n₂ (⟨(P.1 (leftHalf n₁ n₂ e)).1.1, h⟩, (P.1 (leftHalf n₁ n₂ e)).2) =
            P.1 (leftHalf n₁ n₂ e) := Prod.ext (Fin.ext rfl) rfl
        rw [hL, P.2.1, dif_pos (show (leftHalf n₁ n₂ e).1.1 < n₁ from e.1.isLt)]; exact Prod.ext (Fin.ext rfl) rfl
      · rw [dif_neg h, dif_neg h]
    let D₁ : PartialLFDiagram n₁ r :=
      ⟨emb₁, Equiv.ofBijective hinv₁_fun
        ⟨fun a b hab => by have := congrArg hinv₁_fun hab; rwa [hinv₁_invol, hinv₁_invol] at this,
         fun a => ⟨hinv₁_fun a, hinv₁_invol a⟩⟩,
       hinv₁_invol,
       fun j => by
        change hinv₁_fun (emb₁ j) = emb₁ j
        dsimp only [hinv₁_fun]; rw [dif_neg (not_lt.mpr (hcross_ge j))],
       fun e hnot => by
        have hlt : (P.1 (leftHalf n₁ n₂ e)).1.1 < n₁ := by
          by_contra hge; push Not at hge
          apply hnot; rw [hrange₁]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
        change (hinv₁_fun e).1 ≠ e.1
        dsimp only [hinv₁_fun]; rw [dif_pos hlt]
        intro heq; exact P.2.2 (leftHalf n₁ n₂ e) (Fin.ext (by have := congrArg Fin.val heq; exact this))⟩
    let hinv₂_fun : (Fin n₂ × Fin 2) → (Fin n₂ × Fin 2) := fun e =>
      if h : n₁ ≤ (P.1 (rightHalf n₁ n₂ e)).1.1 then
        (⟨(P.1 (rightHalf n₁ n₂ e)).1.1 - n₁, by have := (P.1 (rightHalf n₁ n₂ e)).1.isLt; omega⟩,
         (P.1 (rightHalf n₁ n₂ e)).2)
      else e
    have hinv₂_invol : ∀ e, hinv₂_fun (hinv₂_fun e) = e := fun e => by
      dsimp only [hinv₂_fun]
      by_cases h : n₁ ≤ (P.1 (rightHalf n₁ n₂ e)).1.1
      · rw [dif_pos h]
        have hR : rightHalf n₁ n₂ (⟨(P.1 (rightHalf n₁ n₂ e)).1.1 - n₁, by have := (P.1 (rightHalf n₁ n₂ e)).1.isLt; omega⟩,
            (P.1 (rightHalf n₁ n₂ e)).2) = P.1 (rightHalf n₁ n₂ e) :=
          Prod.ext (Fin.ext (by change n₁ + ((P.1 (rightHalf n₁ n₂ e)).1.1 - n₁) = _; omega)) rfl
        simp only [hR, P.2.1]
        rw [dif_pos (show n₁ ≤ (rightHalf n₁ n₂ e).1.1 by simp [rightHalf])]
        exact Prod.ext (Fin.ext (by simp [rightHalf])) rfl
      · rw [dif_neg h, dif_neg h]
    have hright_emb (j : Fin r) : rightHalf n₁ n₂ (emb₂ j) = P.1 (leftHalf n₁ n₂ (emb₁ j)) :=
      Prod.ext (Fin.ext (by change n₁ + ((P.1 (leftHalf n₁ n₂ (emb₁ j))).1.1 - n₁) = _; have := hcross_ge j; omega)) rfl
    let D₂ : PartialLFDiagram n₂ r :=
      ⟨emb₂, Equiv.ofBijective hinv₂_fun
        ⟨fun a b hab => by have := congrArg hinv₂_fun hab; rwa [hinv₂_invol, hinv₂_invol] at this,
         fun a => ⟨hinv₂_fun a, hinv₂_invol a⟩⟩,
       hinv₂_invol,
       fun j => by
        change hinv₂_fun (emb₂ j) = emb₂ j
        dsimp only [hinv₂_fun]
        simp only [hright_emb j, P.2.1]
        rw [dif_neg (show ¬ n₁ ≤ (leftHalf n₁ n₂ (emb₁ j)).1.1 by simp [leftHalf])],
       fun e hnot => by
        have hge : n₁ ≤ (P.1 (rightHalf n₁ n₂ e)).1.1 := by
          by_contra hlt; push Not at hlt
          apply hnot
          let e₁ : Fin n₁ × Fin 2 := (⟨(P.1 (rightHalf n₁ n₂ e)).1.1, hlt⟩, (P.1 (rightHalf n₁ n₂ e)).2)
          have hL : leftHalf n₁ n₂ e₁ = P.1 (rightHalf n₁ n₂ e) := Prod.ext (Fin.ext rfl) rfl
          have he1_S : e₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hL, P.2.1]; simp [rightHalf]⟩
          obtain ⟨j, hj⟩ := hrange₁.symm.subset he1_S
          refine ⟨j, ?_⟩
          have hR := hright_emb j
          rw [hj, hL, P.2.1] at hR
          exact Prod.ext (Fin.ext (by have := congrArg (fun p => p.1.1) hR; simp [rightHalf] at this; omega))
            (by simpa [rightHalf] using congrArg Prod.snd hR)
        change (hinv₂_fun e).1 ≠ e.1
        dsimp only [hinv₂_fun]; rw [dif_pos hge]
        intro heq
        have hval : (P.1 (rightHalf n₁ n₂ e)).1.1 - n₁ = e.1.1 := congrArg Fin.val heq
        exact P.2.2 (rightHalf n₁ n₂ e) (Fin.ext (by change (P.1 (rightHalf n₁ n₂ e)).1.1 = n₁ + e.1.1; omega))⟩
    refine ⟨(D₁, D₂), Subtype.ext (Equiv.ext fun e => ?_)⟩
    change glueFun D₁ D₂ e = P.1 e
    by_cases h : e.1.1 < n₁
    · let e₁ : Fin n₁ × Fin 2 := (⟨e.1.1, h⟩, e.2)
      have he : e = leftHalf n₁ n₂ e₁ := Prod.ext (Fin.ext rfl) rfl
      rw [he]
      by_cases hm : e₁ ∈ Set.range D₁.emb
      · obtain ⟨j, hj⟩ := hm; rw [← hj, glueFun_left_emb]; exact hright_emb j
      · rw [glueFun_left_int D₁ D₂ hm]
        have hlt : (P.1 (leftHalf n₁ n₂ e₁)).1.1 < n₁ := by
          by_contra hge; push Not at hge; apply hm; rw [show D₁.emb = emb₁ from rfl, hrange₁]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
        change leftHalf n₁ n₂ (hinv₁_fun e₁) = P.1 (leftHalf n₁ n₂ e₁)
        dsimp only [hinv₁_fun]; rw [dif_pos hlt]; exact Prod.ext (Fin.ext rfl) rfl
    · let e₂ : Fin n₂ × Fin 2 := (⟨e.1.1 - n₁, by omega⟩, e.2)
      have he : e = rightHalf n₁ n₂ e₂ := Prod.ext (Fin.ext (by simp [rightHalf, e₂]; omega)) rfl
      rw [he]
      by_cases hm : e₂ ∈ Set.range D₂.emb
      · obtain ⟨j, hj⟩ := hm; rw [← hj, glueFun_right_emb, hright_emb j, P.2.1]
      · rw [glueFun_right_int D₁ D₂ hm]
        have hge : n₁ ≤ (P.1 (rightHalf n₁ n₂ e₂)).1.1 := by
          by_contra hlt; push Not at hlt; apply hm
          let e₁ : Fin n₁ × Fin 2 := (⟨(P.1 (rightHalf n₁ n₂ e₂)).1.1, hlt⟩, (P.1 (rightHalf n₁ n₂ e₂)).2)
          have hL : leftHalf n₁ n₂ e₁ = P.1 (rightHalf n₁ n₂ e₂) := Prod.ext (Fin.ext rfl) rfl
          have he1_S : e₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hL, P.2.1]; simp [rightHalf]⟩
          obtain ⟨j, hj⟩ := hrange₁.symm.subset he1_S
          refine ⟨j, ?_⟩
          have hR := hright_emb j; rw [hj, hL, P.2.1] at hR
          exact Prod.ext (Fin.ext (by have := congrArg (fun p => p.1.1) hR; simp [rightHalf] at this; omega))
            (by simpa [rightHalf] using congrArg Prod.snd hR)
        change rightHalf n₁ n₂ (hinv₂_fun e₂) = P.1 (rightHalf n₁ n₂ e₂)
        dsimp only [hinv₂_fun]; rw [dif_pos hge]
        exact Prod.ext (Fin.ext (by change n₁ + ((P.1 (rightHalf n₁ n₂ e₂)).1.1 - n₁) = _; omega)) rfl
  have hbij : Function.Bijective toFiber := by
    constructor
    · intro σ₁ σ₂ h
      have h1 := congrArg (fun x => x.1.1.emb) h
      ext j
      have hj := congrArg (fun emb : Fin r ↪ Fin n₁ × Fin 2 => emb j) h1
      exact congrArg Fin.val (eS.injective (Subtype.ext hj))
    · rintro ⟨⟨D₁, D₂⟩, hglue⟩
      have hrange : ∀ j : Fin r, D₁.emb j ∈ S := fun j => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hglue]; change n₁ ≤ (glueFun D₁ D₂ (leftHalf n₁ n₂ (D₁.emb j))).1.1
        rw [glueFun_left_emb]; simp [rightHalf]
      let f : Fin r → Fin r := fun j => eS.symm ⟨D₁.emb j, hrange j⟩
      have hf_inj : Function.Injective f := fun i j h =>
        D₁.emb.injective (congrArg Subtype.val (eS.symm.injective h))
      let σ : Equiv.Perm (Fin r) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      have hemb1 : (toFiber σ).1.1.emb = D₁.emb := by
        refine Function.Embedding.ext fun j => ?_
        change (eS (f j)).1 = D₁.emb j
        simp [f]
      refine ⟨σ, Subtype.ext (Prod.ext ?_ ?_)⟩
      · have hinv1 : (toFiber σ).1.1.inv = D₁.inv := by
          refine Equiv.ext fun e => ?_
          by_cases hm : e ∈ Set.range D₁.emb
          · obtain ⟨j, rfl⟩ := hm; rw [D₁.inv_fix_range, ← hemb1, (toFiber σ).1.1.inv_fix_range]
          · have h1 := glueFun_left_int (toFiber σ).1.1 (toFiber σ).1.2 (by rwa [hemb1])
            have h2 := glueFun_left_int D₁ D₂ hm
            have hgl : glueFun (toFiber σ).1.1 (toFiber σ).1.2 (leftHalf n₁ n₂ e) =
                glueFun D₁ D₂ (leftHalf n₁ n₂ e) := by
              change (glueDiagrams (toFiber σ).1.1 (toFiber σ).1.2).1 _ = (glueDiagrams D₁ D₂).1 _
              rw [(toFiber σ).2, hglue]
            rw [h1, h2] at hgl
            exact Prod.ext (Fin.ext (congrArg (fun p => p.1.1) hgl)) (congrArg (fun p : Fin (n₁ + n₂) × Fin 2 => p.2) hgl)
        exact PartialLFDiagram.ext hemb1 hinv1
      · have hemb2 : (toFiber σ).1.2.emb = D₂.emb := by
          refine Function.Embedding.ext fun j => ?_
          have hgl : glueFun (toFiber σ).1.1 (toFiber σ).1.2 (leftHalf n₁ n₂ (D₁.emb j)) =
              glueFun D₁ D₂ (leftHalf n₁ n₂ (D₁.emb j)) := by
            change (glueDiagrams (toFiber σ).1.1 (toFiber σ).1.2).1 _ = (glueDiagrams D₁ D₂).1 _
            rw [(toFiber σ).2, hglue]
          rw [← hemb1, glueFun_left_emb, hemb1, glueFun_left_emb] at hgl
          exact Prod.ext (Fin.ext (by have := congrArg (fun p => p.1.1) hgl; simp [rightHalf] at this; omega))
            (congrArg (fun p : Fin (n₁ + n₂) × Fin 2 => p.2) hgl)
        have hinv2 : (toFiber σ).1.2.inv = D₂.inv := by
          refine Equiv.ext fun e => ?_
          by_cases hm : e ∈ Set.range D₂.emb
          · obtain ⟨j, rfl⟩ := hm; rw [D₂.inv_fix_range, ← hemb2, (toFiber σ).1.2.inv_fix_range]
          · have h1 := glueFun_right_int (toFiber σ).1.1 (toFiber σ).1.2 (by rwa [hemb2])
            have h2 := glueFun_right_int D₁ D₂ hm
            have hgl : glueFun (toFiber σ).1.1 (toFiber σ).1.2 (rightHalf n₁ n₂ e) =
                glueFun D₁ D₂ (rightHalf n₁ n₂ e) := by
              change (glueDiagrams (toFiber σ).1.1 (toFiber σ).1.2).1 _ = (glueDiagrams D₁ D₂).1 _
              rw [(toFiber σ).2, hglue]
            rw [h1, h2] at hgl
            exact Prod.ext (Fin.ext (by have := congrArg (fun p => p.1.1) hgl; simp [rightHalf] at this; omega))
              (congrArg (fun p : Fin (n₁ + n₂) × Fin 2 => p.2) hgl)
        exact PartialLFDiagram.ext hemb2 hinv2
  have hcard_eq : Fintype.card { q : PartialLFDiagram n₁ r × PartialLFDiagram n₂ r // glueDiagrams q.1 q.2 = P } =
      Fintype.card (Equiv.Perm (Fin r)) := (Fintype.card_of_bijective hbij).symm
  rw [Fintype.card_subtype] at hcard_eq
  rw [hcard_eq, Fintype.card_perm, Fintype.card_fin]

/-- Exact `r!`-to-1 sum decomposition of `LoopFreePairing (n₁ + n₂)` over partial diagrams. -/
theorem sum_loopFreePairing_eq_sum_partial {n₁ n₂ : ℕ} (F : LoopFreePairing (n₁ + n₂) → ℂ) :
    (∑ P : LoopFreePairing (n₁ + n₂), F P) =
      ∑ r ∈ Finset.range (2 * min n₁ n₂ + 1),
        ((Nat.factorial r : ℝ) : ℂ)⁻¹ *
          ∑ D₁ : PartialLFDiagram n₁ r, ∑ D₂ : PartialLFDiagram n₂ r, F (glueDiagrams D₁ D₂) := by
  have hpart : (∑ P : LoopFreePairing (n₁ + n₂), F P) =
      ∑ r ∈ Finset.range (2 * min n₁ n₂ + 1),
        ∑ P ∈ Finset.univ.filter (fun P : LoopFreePairing (n₁ + n₂) => crossCount P = r), F P := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := crossCount) (fun P _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (crossCount_le_min P)))]
  rw [hpart]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hfib : (∑ D₁ : PartialLFDiagram n₁ r, ∑ D₂ : PartialLFDiagram n₂ r, F (glueDiagrams D₁ D₂)) =
      ∑ P ∈ Finset.univ.filter (fun P : LoopFreePairing (n₁ + n₂) => crossCount P = r),
        ((Nat.factorial r : ℝ) : ℂ) * F P := by
    rw [← Fintype.sum_prod_type']
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.filter (fun P : LoopFreePairing (n₁ + n₂) => crossCount P = r))
      (g := fun q : PartialLFDiagram n₁ r × PartialLFDiagram n₂ r => glueDiagrams q.1 q.2)
      (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, crossCount_glueDiagrams q.1 q.2⟩)]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hr : crossCount P = r := (Finset.mem_filter.mp hP).2
    have hcongr : ∑ q ∈ Finset.univ.filter (fun q : PartialLFDiagram n₁ r × PartialLFDiagram n₂ r =>
          glueDiagrams q.1 q.2 = P), F (glueDiagrams q.1 q.2) =
        ∑ _q ∈ Finset.univ.filter (fun q : PartialLFDiagram n₁ r × PartialLFDiagram n₂ r =>
          glueDiagrams q.1 q.2 = P), F P :=
      Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
    rw [hcongr, Finset.sum_const, card_fiber_glueDiagrams P hr, nsmul_eq_mul]
    simp
  rw [hfib, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos r).ne'), one_mul]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
