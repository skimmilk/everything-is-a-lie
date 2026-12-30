/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.TwoClusterDecay4D
import Mathlib.Order.Partition.Finpartition

/-!
# Ursell Cumulants, Partition Expansion, and Metric Bipartition

Defines `subsetWordExpect` and `truncatedExpect`, proves the standard textbook set-partition
cluster expansion `subsetWordExpect_eq_sum_finpartition`, the exact cluster-defect identity
`truncatedExpect_cluster_decomp`, and the 1D pigeonhole metric bipartition lemma
`exists_separated_bipartition`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Subset Vacuum Expectations and Recursive Truncated Functions -/

/-- Ordered list of indices in `S : Finset (Fin k)`, preserving `Fin k` order. -/
def subsetList {k : ℕ} (S : Finset (Fin k)) : List (Fin k) :=
  (List.finRange k).filter fun j => decide (j ∈ S)

/-- Vacuum expectation value of the subword indexed by `S : Finset (Fin k)`. -/
def subsetWordExpect {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h : Fin k → TestFn4D) (x : Fin k → Momentum) (S : Finset (Fin k)) : ℂ :=
  wordVacExpect F ((subsetList S).map fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (h j)))

lemma subsetWordExpect_empty {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h : Fin k → TestFn4D) (x : Fin k → Momentum) :
    subsetWordExpect F b α h x ∅ = 1 := by
  have hnil : subsetList (∅ : Finset (Fin k)) = [] := by
    unfold subsetList; rw [List.filter_eq_nil_iff]; intro j _; simp
  unfold subsetWordExpect wordVacExpect
  rw [hnil, List.map_nil]
  change ⟪F.Ω, F.Ω⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K, F.Ω_norm]; norm_num

lemma subsetWordExpect_univ {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h : Fin k → TestFn4D) (x : Fin k → Momentum) :
    subsetWordExpect F b α h x Finset.univ =
      wordVacExpect F (List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (h j))) := by
  unfold subsetWordExpect; congr 1
  have hfr : subsetList (Finset.univ : Finset (Fin k)) = List.finRange k := by
    unfold subsetList; exact List.filter_eq_self.mpr fun j _ => by simp
  rw [hfr]; refine List.ext_getElem (by simp) fun i h1 h2 => by simp

/-- Truncated (connected / Ursell) Wightman function `W^T(S)` defined recursively on `S.card`. -/
def truncatedExpect {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h : Fin k → TestFn4D) (x : Fin k → Momentum) (S : Finset (Fin k)) : ℂ :=
  if hS : S.Nonempty then
    let a := S.min' hS
    subsetWordExpect F b α h x S -
      ∑ I ∈ (S.powerset.filter fun I => a ∈ I ∧ I ≠ S).attach,
        truncatedExpect F b α h x I.1 * subsetWordExpect F b α h x (S \ I.1)
  else 0
termination_by S.card
decreasing_by
  have hmem := Finset.mem_filter.mp I.2
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hmem.1, hmem.2.2⟩)

lemma truncatedExpect_empty {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h : Fin k → TestFn4D) (x : Fin k → Momentum) :
    truncatedExpect F b α h x ∅ = 0 := by
  rw [truncatedExpect]; simp

lemma truncatedExpect_nonempty {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h : Fin k → TestFn4D) (x : Fin k → Momentum) {S : Finset (Fin k)} (hS : S.Nonempty) :
    truncatedExpect F b α h x S =
      subsetWordExpect F b α h x S -
        ∑ I ∈ S.powerset.filter (fun I => S.min' hS ∈ I ∧ I ≠ S),
          truncatedExpect F b α h x I * subsetWordExpect F b α h x (S \ I) := by
  conv_lhs => rw [truncatedExpect]
  rw [dif_pos hS]
  dsimp only
  congr 1
  exact Finset.sum_attach (S.powerset.filter fun I => S.min' hS ∈ I ∧ I ≠ S)
    (fun I => truncatedExpect F b α h x I * subsetWordExpect F b α h x (S \ I))

/-- Exact one-step Ursell recursion `W(S) = ∑_{I ⊆ S, min S ∈ I} W^T(I) * W(S \ I)`. -/
lemma subsetWordExpect_eq_sum_truncated {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h : Fin k → TestFn4D) (x : Fin k → Momentum) {S : Finset (Fin k)} (hS : S.Nonempty) :
    subsetWordExpect F b α h x S =
      ∑ I ∈ S.powerset.filter (fun I => S.min' hS ∈ I),
        truncatedExpect F b α h x I * subsetWordExpect F b α h x (S \ I) := by
  have hmemS : S ∈ S.powerset.filter (fun I => S.min' hS ∈ I) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, Finset.min'_mem S hS⟩
  have herase : (S.powerset.filter (fun I => S.min' hS ∈ I)).erase S =
      S.powerset.filter (fun I => S.min' hS ∈ I ∧ I ≠ S) := by
    ext I; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
  rw [← Finset.add_sum_erase _ _ hmemS, herase, Finset.sdiff_self, subsetWordExpect_empty, mul_one,
    truncatedExpect_nonempty F b α h x hS]
  ring

lemma truncatedExpect_singleton {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h : Fin k → TestFn4D) (x : Fin k → Momentum) (a : Fin k) :
    truncatedExpect F b α h x {a} = subsetWordExpect F b α h x {a} := by
  rw [truncatedExpect_nonempty F b α h x (Finset.singleton_nonempty a)]
  have hempty : ({a} : Finset (Fin k)).powerset.filter
      (fun I => ({a} : Finset (Fin k)).min' (Finset.singleton_nonempty a) ∈ I ∧ I ≠ {a}) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro I hI ⟨ha, hne⟩
    have hsub : I ⊆ {a} := Finset.mem_powerset.mp hI
    have ha' : a ∈ I := by simpa using ha
    exact hne (Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr ha'))
  rw [hempty, Finset.sum_empty, sub_zero]

/-! ### Section 2: Textbook Partition Expansion `W(S) = ∑ P : Finpartition S, ∏ B ∈ P.parts, W^T(B)` -/

/-- **Standard Cluster Expansion over Set Partitions:**
For every `S : Finset (Fin k)`, `W(S) = ∑ P : Finpartition S, ∏ B ∈ P.parts, W^T(B)`. -/
theorem subsetWordExpect_eq_sum_finpartition {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h : Fin k → TestFn4D) (x : Fin k → Momentum) (S : Finset (Fin k)) :
    subsetWordExpect F b α h x S =
      ∑ P : Finpartition S, ∏ B ∈ P.parts, truncatedExpect F b α h x B := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hS : S.Nonempty
    · let a := S.min' hS
      let T := S.powerset.filter fun I => a ∈ I
      -- Map each P : Finpartition S to (block containing a, induced partition of S \ block)
      let blockOf (P : Finpartition S) : Finset (Fin k) := P.part a
      have haS : a ∈ S := Finset.min'_mem S hS
      have hblock_mem (P : Finpartition S) : blockOf P ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (P.le ((P.part_mem).mpr haS)),
          (P.mem_part_self).mpr haS⟩
      let e : Finpartition S ≃ Σ I : T, Finpartition (S \ I.1) :=
        { toFun := fun P =>
            ⟨⟨blockOf P, hblock_mem P⟩,
             { parts := P.parts.erase (blockOf P)
               supIndep := P.supIndep.subset (Finset.erase_subset _ _)
               sup_parts := by
                 have hbm : blockOf P ∈ P.parts := (P.part_mem).mpr haS
                 have hdisj : Disjoint (blockOf P) ((P.parts.erase (blockOf P)).sup id) := by
                   rw [Finset.disjoint_sup_right]; intro B hB
                   exact P.supIndep.pairwiseDisjoint hbm (Finset.mem_of_mem_erase hB) (Finset.ne_of_mem_erase hB).symm
                 have hsup : blockOf P ∪ (P.parts.erase (blockOf P)).sup id = S := by
                   change id (blockOf P) ⊔ (P.parts.erase (blockOf P)).sup id = S
                   rw [← Finset.sup_insert, Finset.insert_erase hbm, P.sup_parts]
                 ext y; simp only [Finset.mem_sdiff]
                 constructor
                 · intro hy
                   have hyS : y ∈ S := by rw [← hsup]; exact Finset.mem_union_right _ hy
                   exact ⟨hyS, fun hyb => Finset.disjoint_left.mp hdisj hyb hy⟩
                 · rintro ⟨hyS, hyb⟩
                   rw [← hsup, Finset.mem_union] at hyS; exact hyS.resolve_left hyb
               bot_notMem := fun hbot => P.bot_notMem (Finset.mem_of_mem_erase hbot) }⟩
          invFun := fun ⟨⟨I, hI⟩, Q⟩ =>
            have hIsub : I ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
            have haI : a ∈ I := (Finset.mem_filter.mp hI).2
            have hInot : I ∉ Q.parts := fun hIQ =>
              (Finset.mem_sdiff.mp (Q.le hIQ haI)).2 haI
            { parts := insert I Q.parts
              supIndep := by
                rw [Finset.supIndep_iff_pairwiseDisjoint]
                intro B₁ hB₁ B₂ hB₂ hne
                rcases Finset.mem_insert.mp hB₁ with rfl | h1 <;> rcases Finset.mem_insert.mp hB₂ with rfl | h2
                · exact (hne rfl).elim
                · exact Disjoint.mono_right (Q.le h2) disjoint_sdiff_self_right
                · exact Disjoint.mono_left (Q.le h1) disjoint_sdiff_self_left
                · exact Q.supIndep.pairwiseDisjoint h1 h2 hne
              sup_parts := by
                rw [Finset.sup_insert, Q.sup_parts]; exact Finset.union_sdiff_of_subset hIsub
              bot_notMem := fun hbot => by
                rcases Finset.mem_insert.mp hbot with rfl | h2
                · exact Finset.notMem_empty a haI
                · exact Q.bot_notMem h2 }
          left_inv := fun P => by
            ext B; simp only [Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨_, hB⟩); exact (P.part_mem).mpr haS; exact hB
            · intro hB; by_cases h : B = blockOf P; exact Or.inl h; exact Or.inr ⟨h, hB⟩
          right_inv := fun ⟨⟨I, hI⟩, Q⟩ => by
            have haI : a ∈ I := (Finset.mem_filter.mp hI).2
            have hInot : I ∉ Q.parts := fun hIQ => (Finset.mem_sdiff.mp (Q.le hIQ haI)).2 haI
            let P0 : Finpartition S :=
              { parts := insert I Q.parts
                supIndep := by
                  rw [Finset.supIndep_iff_pairwiseDisjoint]
                  intro B₁ hB₁ B₂ hB₂ hne
                  rcases Finset.mem_insert.mp hB₁ with rfl | h1 <;> rcases Finset.mem_insert.mp hB₂ with rfl | h2
                  · exact (hne rfl).elim
                  · exact Disjoint.mono_right (Q.le h2) disjoint_sdiff_self_right
                  · exact Disjoint.mono_left (Q.le h1) disjoint_sdiff_self_left
                  · exact Q.supIndep.pairwiseDisjoint h1 h2 hne
                sup_parts := by
                  rw [Finset.sup_insert, Q.sup_parts]
                  exact Finset.union_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1)
                bot_notMem := fun hbot => by
                  rcases Finset.mem_insert.mp hbot with rfl | h2
                  · exact Finset.notMem_empty a haI
                  · exact Q.bot_notMem h2 }
            have hblock : P0.part a = I := by
              have h1 : a ∈ P0.part a := (P0.mem_part_self).mpr haS
              have h2 : P0.part a ∈ P0.parts := (P0.part_mem).mpr haS
              rcases Finset.mem_insert.mp h2 with heq | hQ
              · exact heq
              · exact ((Finset.mem_sdiff.mp (Q.le hQ h1)).2 haI).elim
            refine Sigma.ext (Subtype.ext hblock) ?_
            have hcast : ∀ {J : Finset (Fin k)} (hJ : J = I) (Q' : Finpartition (S \ J)),
                Q'.parts = Q.parts → HEq Q' Q := by
              rintro J rfl Q' hparts
              exact heq_of_eq (Finpartition.ext hparts)
            refine hcast hblock _ ?_
            ext B; simp only [P0, blockOf, Finset.mem_erase, Finset.mem_insert, hblock]
            exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne, fun h => ⟨fun heq => hInot (heq ▸ h), Or.inr h⟩⟩ }
      rw [subsetWordExpect_eq_sum_truncated F b α h x hS]
      calc ∑ I ∈ T, truncatedExpect F b α h x I * subsetWordExpect F b α h x (S \ I)
          = ∑ I : T, truncatedExpect F b α h x I.1 *
              ∑ Q : Finpartition (S \ I.1), ∏ B ∈ Q.parts, truncatedExpect F b α h x B := by
            rw [← Finset.sum_attach T]
            refine Finset.sum_congr rfl fun I _ => ?_
            have hIsub : I.1 ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp I.2).1
            have haI : a ∈ I.1 := (Finset.mem_filter.mp I.2).2
            have hlt : (S \ I.1).card < n := by
              rw [← hcard]; exact Finset.card_lt_card (Finset.sdiff_ssubset hIsub ⟨a, haI⟩)
            rw [ih _ hlt (S \ I.1) rfl]
        _ = ∑ x' : (Σ I : T, Finpartition (S \ I.1)),
              truncatedExpect F b α h x x'.1.1 * ∏ B ∈ x'.2.parts, truncatedExpect F b α h x B := by
            rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun I _ => Finset.mul_sum _ _ _
        _ = ∑ P : Finpartition S, ∏ B ∈ P.parts, truncatedExpect F b α h x B := by
            refine Fintype.sum_equiv e.symm _ _ fun ⟨⟨I, hI⟩, Q⟩ => ?_
            have haI : a ∈ I := (Finset.mem_filter.mp hI).2
            have hInot : I ∉ Q.parts := fun hIQ => (Finset.mem_sdiff.mp (Q.le hIQ haI)).2 haI
            change truncatedExpect F b α h x I * ∏ B ∈ Q.parts, truncatedExpect F b α h x B =
              ∏ B ∈ insert I Q.parts, truncatedExpect F b α h x B
            rw [Finset.prod_insert hInot]
    · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst hSe
      rw [subsetWordExpect_empty]
      have huniq : ∀ P : Finpartition (∅ : Finset (Fin k)), P = Finpartition.empty (Finset (Fin k)) := fun P =>
        Finpartition.ext (by
          ext B; simp only [Finpartition.empty_parts, Finset.notMem_empty, iff_false]
          intro hB
          have hsub := P.le hB
          rw [Finset.subset_empty] at hsub
          subst hsub; exact P.bot_notMem hB)
      symm
      exact (Finset.sum_eq_single_of_mem
        (Finpartition.empty (Finset (Fin k)) : Finpartition (∅ : Finset (Fin k)))
        (Finset.mem_univ _) fun P _ hP => (hP (huniq P)).elim).trans (by simp)

/-! ### Section 3: Exact Cluster-Defect Identity and Metric Pigeonhole Bipartition -/

/-- Exact algebraic cluster-defect identity for `W^T(S)` across any nontrivial bipartition
`S = S₁ ∪ S₂` with `S.min' hS ∈ S₁`. -/
lemma truncatedExpect_cluster_decomp {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h : Fin k → TestFn4D) (x : Fin k → Momentum)
    {S S₁ S₂ : Finset (Fin k)} (hS : S.Nonempty) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = S) (hmin : S.min' hS ∈ S₁) :
    let Δ (U : Finset (Fin k)) : ℂ :=
      subsetWordExpect F b α h x U -
        subsetWordExpect F b α h x (U ∩ S₁) * subsetWordExpect F b α h x (U ∩ S₂)
    truncatedExpect F b α h x S =
      Δ S -
      ∑ I ∈ S₁.powerset.filter (fun I => S.min' hS ∈ I),
        truncatedExpect F b α h x I * Δ (S \ I) -
      ∑ I ∈ S.powerset.filter (fun I => S.min' hS ∈ I ∧ I ≠ S ∧ (I ∩ S₂).Nonempty),
        truncatedExpect F b α h x I * subsetWordExpect F b α h x (S \ I) := by
  intro Δ
  have hS₁_sub : S₁ ⊆ S := hunion ▸ Finset.subset_union_left
  have hS₂_sub : S₂ ⊆ S := hunion ▸ Finset.subset_union_right
  have hmin_eq : S₁.min' hS₁ = S.min' hS :=
    le_antisymm (Finset.min'_le S₁ _ hmin) (Finset.min'_le S _ (hS₁_sub (Finset.min'_mem S₁ hS₁)))
  have hsplit_set : S.powerset.filter (fun I => S.min' hS ∈ I ∧ I ≠ S) =
      S₁.powerset.filter (fun I => S.min' hS ∈ I) ∪
      S.powerset.filter (fun I => S.min' hS ∈ I ∧ I ≠ S ∧ (I ∩ S₂).Nonempty) := by
    ext I; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union]
    constructor
    · rintro ⟨hIS, haI, hne⟩
      by_cases h2 : (I ∩ S₂).Nonempty
      · exact Or.inr ⟨hIS, haI, hne, h2⟩
      · left; refine ⟨fun y hy => ?_, haI⟩
        have hyS := hIS hy; rw [← hunion, Finset.mem_union] at hyS
        exact hyS.resolve_right fun hy2 => h2 ⟨y, Finset.mem_inter.mpr ⟨hy, hy2⟩⟩
    · rintro (⟨hI1, haI⟩ | ⟨hIS, haI, hne, _⟩)
      · refine ⟨hI1.trans hS₁_sub, haI, fun heq => ?_⟩
        obtain ⟨y, hy2⟩ := hS₂
        exact Finset.disjoint_left.mp hdisj (hI1 (heq ▸ hS₂_sub hy2)) hy2
      · exact ⟨hIS, haI, hne⟩
  have hdisj_set : Disjoint (S₁.powerset.filter (fun I => S.min' hS ∈ I))
      (S.powerset.filter (fun I => S.min' hS ∈ I ∧ I ≠ S ∧ (I ∩ S₂).Nonempty)) := by
    rw [Finset.disjoint_left]; intro I h1 h2
    have hI1 := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp h2).2.2.2
    exact Finset.disjoint_left.mp hdisj (hI1 (Finset.mem_inter.mp hy).1) (Finset.mem_inter.mp hy).2
  have hclassA : ∑ I ∈ S₁.powerset.filter (fun I => S.min' hS ∈ I),
        truncatedExpect F b α h x I * subsetWordExpect F b α h x (S \ I) =
      subsetWordExpect F b α h x S₁ * subsetWordExpect F b α h x S₂ +
      ∑ I ∈ S₁.powerset.filter (fun I => S.min' hS ∈ I), truncatedExpect F b α h x I * Δ (S \ I) := by
    have hterm : ∀ I ∈ S₁.powerset.filter (fun I => S.min' hS ∈ I),
        truncatedExpect F b α h x I * subsetWordExpect F b α h x (S \ I) =
        truncatedExpect F b α h x I * subsetWordExpect F b α h x (S₁ \ I) * subsetWordExpect F b α h x S₂ +
        truncatedExpect F b α h x I * Δ (S \ I) := by
      intro I hI
      have hI1 : I ⊆ S₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
      have hcap1 : (S \ I) ∩ S₁ = S₁ \ I := by
        ext y; simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨_, hny⟩, hy1⟩ => ⟨hy1, hny⟩, fun ⟨hy1, hny⟩ => ⟨⟨hS₁_sub hy1, hny⟩, hy1⟩⟩
      have hcap2 : (S \ I) ∩ S₂ = S₂ := by
        ext y; simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h => h.2, fun hy2 => ⟨⟨hS₂_sub hy2, fun hyI => Finset.disjoint_left.mp hdisj (hI1 hyI) hy2⟩, hy2⟩⟩
      dsimp only [Δ]; rw [hcap1, hcap2]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 2
    rw [← hmin_eq, ← subsetWordExpect_eq_sum_truncated F b α h x hS₁]
  have hΔS : Δ S = subsetWordExpect F b α h x S -
      subsetWordExpect F b α h x S₁ * subsetWordExpect F b α h x S₂ := by
    dsimp only [Δ]; rw [Finset.inter_eq_right.mpr hS₁_sub, Finset.inter_eq_right.mpr hS₂_sub]
  rw [truncatedExpect_nonempty F b α h x hS, hsplit_set, Finset.sum_union hdisj_set, hclassA, hΔS]
  ring

/-- Spatial diameter `max_{i,j ∈ S} ‖spatialVec (x i - x j)‖` of a configuration `x` on `S`. -/
def spatialDiam {k : ℕ} (S : Finset (Fin k)) (x : Fin k → Momentum) : ℝ :=
  if hS : S.Nonempty then S.sup' hS fun i => S.sup' hS fun j => ‖spatialVec (x i - x j)‖ else 0

lemma spatialDiam_nonneg {k : ℕ} (S : Finset (Fin k)) (x : Fin k → Momentum) :
    0 ≤ spatialDiam S x := by
  unfold spatialDiam; split_ifs with hS
  · rcases hS with ⟨i, hi⟩
    exact le_trans (norm_nonneg _) (le_trans (Finset.le_sup' (f := fun j => ‖spatialVec (x i - x j)‖) hi)
      (Finset.le_sup' (f := fun i' => S.sup' ⟨i, hi⟩ fun j => ‖spatialVec (x i' - x j)‖) hi))
  · exact le_rfl

lemma norm_spatialVec_sub_le_spatialDiam {k : ℕ} {S : Finset (Fin k)} (x : Fin k → Momentum)
    {i j : Fin k} (hi : i ∈ S) (hj : j ∈ S) :
    ‖spatialVec (x i - x j)‖ ≤ spatialDiam S x := by
  have hS : S.Nonempty := ⟨i, hi⟩
  unfold spatialDiam; rw [dif_pos hS]
  exact le_trans (Finset.le_sup' (f := fun j' => ‖spatialVec (x i - x j')‖) hj)
    (Finset.le_sup' (f := fun i' => S.sup' hS fun j' => ‖spatialVec (x i' - x j')‖) hi)

/-- **1D Pigeonhole Metric Bipartition Lemma:**
Every subset `S : Finset (Fin k)` with `2 ≤ S.card` admits a nontrivial disjoint bipartition
`S = S₁ ∪ S₂` with `S.min' hS ∈ S₁` such that every cross-pair `(i, j) ∈ S₁ × S₂` satisfies
`spatialDiam S x / S.card ≤ ‖spatialVec (x i - x j)‖`. -/
lemma exists_separated_bipartition {k : ℕ} {S : Finset (Fin k)} (hcard : 2 ≤ S.card)
    (x : Fin k → Momentum) :
    let hS : S.Nonempty := Finset.card_pos.mp (by omega)
    ∃ S₁ S₂ : Finset (Fin k), S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S ∧
      S.min' hS ∈ S₁ ∧ ∀ i ∈ S₁, ∀ j ∈ S₂, spatialDiam S x / (S.card : ℝ) ≤ ‖spatialVec (x i - x j)‖ := by
  intro hS
  set D := spatialDiam S x
  have hD_nn : 0 ≤ D := spatialDiam_nonneg S x
  have h_raw : ∃ A B : Finset (Fin k), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
      ∀ i ∈ A, ∀ j ∈ B, D / (S.card : ℝ) ≤ ‖spatialVec (x i - x j)‖ := by
    by_cases hD0 : D = 0
    · obtain ⟨a, ha⟩ := hS
      have hcard_er : 0 < (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
      refine ⟨{a}, S.erase a, Finset.singleton_nonempty a, Finset.card_pos.mp hcard_er,
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase a S), Finset.insert_erase ha, ?_⟩
      intro i _ j _; rw [hD0, zero_div]; exact norm_nonneg _
    have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
    -- Pick a, b ∈ S achieving D
    obtain ⟨a, ha, ha_max⟩ := Finset.exists_mem_eq_sup' hS (fun i => S.sup' hS fun j => ‖spatialVec (x i - x j)‖)
    obtain ⟨b, hb, hb_max⟩ := Finset.exists_mem_eq_sup' hS (fun j => ‖spatialVec (x a - x j)‖)
    have hD_ab : D = ‖spatialVec (x a - x b)‖ := by
      dsimp only [D, spatialDiam]; rw [dif_pos hS, ha_max, hb_max]
    let n := S.card
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let δ : ℝ := D / n
    have hδ_pos : 0 < δ := div_pos hD_pos hn_pos
    let distA (j : Fin k) : ℝ := ‖spatialVec (x a - x j)‖
    -- Map S.erase b into Finset.range n via floor(distA j / δ)
    let bucket (j : Fin k) : ℕ := min (n - 1) ⌊distA j / δ⌋₊
    have hnot_surj : ∃ m ∈ Finset.range n, ∀ j ∈ S.erase b, ¬ ((m : ℝ) * δ ≤ distA j ∧ distA j < ((m : ℝ) + 1) * δ) := by
      have hcard_img : ((S.erase b).image bucket).card < (Finset.range n).card := by
        calc ((S.erase b).image bucket).card ≤ (S.erase b).card := Finset.card_image_le
          _ = n - 1 := Finset.card_erase_of_mem hb
          _ < n := by omega
          _ = (Finset.range n).card := (Finset.card_range n).symm
      have hsub : (S.erase b).image bucket ⊆ Finset.range n := fun m hm => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
        rw [Finset.mem_range]; dsimp only [bucket]; omega
      obtain ⟨m, hm_rng, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_img
      refine ⟨m, hm_rng, fun j hj ⟨hlo, hhi⟩ => hm_not (Finset.mem_image.mpr ⟨j, hj, ?_⟩)⟩
      have hm_lt : m < n := Finset.mem_range.mp hm_rng
      have hfl : ⌊distA j / δ⌋₊ = m := by
        rw [Nat.floor_eq_iff (div_nonneg (norm_nonneg _) hδ_pos.le)]
        exact ⟨(le_div_iff₀ hδ_pos).mpr hlo, (div_lt_iff₀ hδ_pos).mpr hhi⟩
      dsimp only [bucket]; rw [hfl]; exact Nat.min_eq_right (by omega)
    obtain ⟨m, hm_rng, hm_gap⟩ := hnot_surj
    have hm_lt : m < n := Finset.mem_range.mp hm_rng
    have hsp0 : spatialVec (0 : Momentum) = 0 := funext fun _ => rfl
    have hm_pos : 0 < m := by
      by_contra hm0; have hm_eq : m = 0 := by omega
      have ha_ne_b : a ≠ b := fun heq => by
        subst heq; simp only [sub_self, hsp0, norm_zero] at hD_ab; exact hD_pos.ne' hD_ab
      exact hm_gap a (Finset.mem_erase.mpr ⟨ha_ne_b, ha⟩)
        ⟨by simp [distA, hm_eq, hsp0], by simp [distA, hm_eq, hsp0, hδ_pos]⟩
    let A := S.filter fun j => distA j < (m : ℝ) * δ
    let B := S.filter fun j => ¬ distA j < (m : ℝ) * δ
    have haA : a ∈ A := Finset.mem_filter.mpr ⟨ha, by
      have h0 : distA a = 0 := by simp [distA, hsp0]
      rw [h0]; exact mul_pos (Nat.cast_pos.mpr hm_pos) hδ_pos⟩
    have hbB : b ∈ B := Finset.mem_filter.mpr ⟨hb, by
      push Not; change (m : ℝ) * (D / n) ≤ ‖spatialVec (x a - x b)‖
      rw [← hD_ab, mul_div_assoc', div_le_iff₀ hn_pos]
      have hmn : (m : ℝ) ≤ n := Nat.cast_le.mpr hm_lt.le
      nlinarith⟩
    refine ⟨A, B, ⟨a, haA⟩, ⟨b, hbB⟩, Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1,
      Finset.filter_union_filter_not_eq _ S, fun i hi j hj => ?_⟩
    have hi_lt : distA i < (m : ℝ) * δ := (Finset.mem_filter.mp hi).2
    have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
    have hj_ge_m : (m : ℝ) * δ ≤ distA j := not_lt.mp (Finset.mem_filter.mp hj).2
    have hj_ge_m1 : ((m : ℝ) + 1) * δ ≤ distA j := by
      by_cases hjb : j = b
      · rw [hjb]; change ((m : ℝ) + 1) * (D / n) ≤ ‖spatialVec (x a - x b)‖
        rw [← hD_ab, mul_div_assoc', div_le_iff₀ hn_pos]
        have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : m + 1 ≤ n)
        nlinarith
      · by_contra hlt; push Not at hlt
        exact hm_gap j (Finset.mem_erase.mpr ⟨hjb, hjS⟩) ⟨hj_ge_m, hlt⟩
    have htri : distA j - distA i ≤ ‖spatialVec (x i - x j)‖ := by
      have hvec : spatialVec (x a - x j) = spatialVec (x a - x i) + spatialVec (x i - x j) := by
        ext μ; simp [spatialVec]
      have hle := norm_add_le (spatialVec (x a - x i)) (spatialVec (x i - x j))
      rw [← hvec] at hle; linarith
    change δ ≤ _; linarith
  obtain ⟨A, B, hA, hB, hdisj, hunion, hsep⟩ := h_raw
  have hmin_mem : S.min' hS ∈ A ∪ B := hunion ▸ Finset.min'_mem S hS
  rcases Finset.mem_union.mp hmin_mem with h1 | h2
  · exact ⟨A, B, hA, hB, hdisj, hunion, h1, hsep⟩
  · refine ⟨B, A, hB, hA, hdisj.symm, Finset.union_comm A B ▸ hunion, h2, fun i hi j hj => ?_⟩
    have hsym : ‖spatialVec (x i - x j)‖ = ‖spatialVec (x j - x i)‖ := by
      rw [← norm_neg]; congr 1; ext μ; simp [spatialVec]
    rw [hsym]; exact hsep j hj i hi


end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
