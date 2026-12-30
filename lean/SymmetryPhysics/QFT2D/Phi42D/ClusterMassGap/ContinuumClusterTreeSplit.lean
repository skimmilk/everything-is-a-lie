/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterReroot

/-!
# Child-Subtree Decomposition of Rooted Spanning Trees

Constructs the injective child-subtree decomposition `splitTreeEntry` on `TreeEntry Λ₀ (n + 1) Δ₀`
and proves exact edge-weight factorization `treeEntryWeight_split`, powering the inductive tree-sum
convergence bounds in `ContinuumClusterTreeSum.lean`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real BigOperators

noncomputable section

/-- Bundled rooted spanning tree on a subset `γ ⊆ Λ₀` containing `Δ₀` with `γ.card ≤ n`. -/
abbrev TreeEntry (Λ₀ : Finset (ℤ × ℤ)) (n : ℕ) (Δ₀ : ℤ × ℤ) : Type :=
  Σ γ : ↥(Λ₀.powerset.filter fun γ => Δ₀ ∈ γ ∧ γ.card ≤ n),
    ↥(rootedTrees (toSingletons γ.1) (Finset.mem_image_of_mem _ (Finset.mem_filter.mp γ.2).2.1))

theorem mem_rootedTrees_iff {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)}
    (hB₀ : B₀ ∈ V) (p : ↥V → ↥V) :
    p ∈ rootedTrees V hB₀ ↔ IsRootedTree V hB₀ p := by
  unfold rootedTrees; simp

/-- Weight of a bundled rooted tree entry `t : TreeEntry Λ₀ n Δ₀`. -/
def treeEntryWeight {Λ₀ : Finset (ℤ × ℤ)} {n : ℕ} {Δ₀ : ℤ × ℤ} (a c ε : ℝ)
    (t : TreeEntry Λ₀ n Δ₀) : ℝ :=
  ε ^ (t.1.1.card - 1) * Real.exp (a * (t.1.1.card : ℝ)) *
    ∏ e : ↥((toSingletons t.1.1).erase {Δ₀}),
      Real.exp (-c * (gridDist (singSq (t.2.1 ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
        (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))

theorem treeEntryWeight_nonneg {Λ₀ : Finset (ℤ × ℤ)} {n : ℕ} {Δ₀ : ℤ × ℤ} {a c ε : ℝ}
    (hε : 0 ≤ ε) (t : TreeEntry Λ₀ n Δ₀) : 0 ≤ treeEntryWeight a c ε t :=
  mul_nonneg (mul_nonneg (pow_nonneg hε _) (Real.exp_pos _).le)
    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

private theorem singSq_mk {γ : Finset (ℤ × ℤ)} {Δ : ℤ × ℤ} (hΔ : Δ ∈ γ) :
    singSq (⟨{Δ}, Finset.mem_image_of_mem _ hΔ⟩ : ↥(toSingletons γ)) = Δ :=
  (Finset.singleton_injective (singSq_eq_block ⟨{Δ}, Finset.mem_image_of_mem _ hΔ⟩)).symm

private def treeChildSet {γ : Finset (ℤ × ℤ)} {Δ₀ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ γ)
    (p : ↥(toSingletons γ) → ↥(toSingletons γ)) : Finset (ℤ × ℤ) :=
  (γ.erase Δ₀).filter fun Δ =>
    if h : Δ ∈ γ then p ⟨{Δ}, Finset.mem_image_of_mem _ h⟩ = ⟨{Δ₀}, Finset.mem_image_of_mem _ hΔ₀⟩
    else False

private def treeBranchRoot {γ : Finset (ℤ × ℤ)} {Δ₀ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ γ)
    {p : ↥(toSingletons γ) → ↥(toSingletons γ)}
    (hp : IsRootedTree (toSingletons γ) (Finset.mem_image_of_mem _ hΔ₀) p) (Δ' : ℤ × ℤ) : ℤ × ℤ :=
  if h : Δ' ∈ γ.erase Δ₀ then
    singSq (p^[treeDepth hp ⟨{Δ'}, Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase h)⟩ - 1]
      ⟨{Δ'}, Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase h)⟩)
  else Δ₀

private def treeSubSet {γ : Finset (ℤ × ℤ)} {Δ₀ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ γ)
    {p : ↥(toSingletons γ) → ↥(toSingletons γ)}
    (hp : IsRootedTree (toSingletons γ) (Finset.mem_image_of_mem _ hΔ₀) p) (Δ : ℤ × ℤ) :
    Finset (ℤ × ℤ) :=
  (γ.erase Δ₀).filter fun Δ' => treeBranchRoot hΔ₀ hp Δ' = Δ

private theorem mem_treeSubSet_self {γ : Finset (ℤ × ℤ)} {Δ₀ : ℤ × ℤ} {hΔ₀ : Δ₀ ∈ γ}
    {p : ↥(toSingletons γ) → ↥(toSingletons γ)}
    (hp : IsRootedTree (toSingletons γ) (Finset.mem_image_of_mem _ hΔ₀) p)
    {Δ : ℤ × ℤ} (hΔ : Δ ∈ treeChildSet hΔ₀ p) : Δ ∈ treeSubSet hΔ₀ hp Δ := by
  have hΔ_er : Δ ∈ γ.erase Δ₀ := (Finset.mem_filter.mp hΔ).1
  have hΔγ : Δ ∈ γ := Finset.mem_of_mem_erase hΔ_er
  have hpar : p ⟨{Δ}, Finset.mem_image_of_mem _ hΔγ⟩ = ⟨{Δ₀}, Finset.mem_image_of_mem _ hΔ₀⟩ := by
    have hf := (Finset.mem_filter.mp hΔ).2; rwa [dif_pos hΔγ] at hf
  have hne : (⟨{Δ}, Finset.mem_image_of_mem _ hΔγ⟩ : ↥(toSingletons γ)) ≠
      ⟨{Δ₀}, Finset.mem_image_of_mem _ hΔ₀⟩ := fun h =>
    (Finset.mem_erase.mp hΔ_er).1 (Finset.singleton_injective (congrArg Subtype.val h))
  have hdp : treeDepth hp ⟨{Δ}, Finset.mem_image_of_mem _ hΔγ⟩ = 1 := by
    have h0 := treeDepth_parent hp hne
    rw [hpar, (treeDepth_eq_zero_iff hp _).mpr rfl] at h0; omega
  refine Finset.mem_filter.mpr ⟨hΔ_er, ?_⟩
  unfold treeBranchRoot; rw [dif_pos hΔ_er, hdp]; simp [singSq_mk hΔγ]

private theorem parent_mem_treeSubSet {γ : Finset (ℤ × ℤ)} {Δ₀ : ℤ × ℤ} {hΔ₀ : Δ₀ ∈ γ}
    {p : ↥(toSingletons γ) → ↥(toSingletons γ)}
    (hp : IsRootedTree (toSingletons γ) (Finset.mem_image_of_mem _ hΔ₀) p)
    {Δ : ℤ × ℤ} {u : ↥(toSingletons (treeSubSet hΔ₀ hp Δ))} (hu : u.1 ≠ {Δ}) :
    (p ⟨u.1, Finset.image_subset_image ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)) u.2⟩).1 ∈
      toSingletons (treeSubSet hΔ₀ hp Δ) := by
  have hsub_er : treeSubSet hΔ₀ hp Δ ⊆ γ.erase Δ₀ := Finset.filter_subset _ _
  have hu_sub : singSq u ∈ treeSubSet hΔ₀ hp Δ := singSq_mem u
  have hu_er : singSq u ∈ γ.erase Δ₀ := hsub_er hu_sub
  have hbr : treeBranchRoot hΔ₀ hp (singSq u) = Δ := (Finset.mem_filter.mp hu_sub).2
  set u' : ↥(toSingletons γ) :=
    ⟨u.1, Finset.image_subset_image (hsub_er.trans (Finset.erase_subset _ _)) u.2⟩
  have hu'_eq : u' = ⟨{singSq u}, Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hu_er)⟩ :=
    Subtype.ext (singSq_eq_block u)
  have hu_ne : u' ≠ ⟨{Δ₀}, Finset.mem_image_of_mem _ hΔ₀⟩ := fun h =>
    (Finset.mem_erase.mp hu_er).1 (Finset.singleton_injective (congrArg Subtype.val (hu'_eq.symm.trans h)))
  have hdp := treeDepth_parent hp hu_ne
  have hbr' : singSq (p^[treeDepth hp u' - 1] u') = Δ := by
    unfold treeBranchRoot at hbr; rwa [dif_pos hu_er, ← hu'_eq] at hbr
  have hdp_ge2 : 2 ≤ treeDepth hp u' := by
    by_contra hlt; push Not at hlt
    have hd1 : treeDepth hp u' = 1 := by
      have hpos : 0 < treeDepth hp u' := Nat.pos_of_ne_zero fun h0 =>
        hu_ne ((treeDepth_eq_zero_iff hp u').mp h0)
      omega
    rw [hd1] at hbr'
    have hbr_eq : singSq u = Δ := by
      simpa [hu'_eq, singSq_mk (Finset.mem_of_mem_erase hu_er)] using hbr'
    exact hu (by rw [singSq_eq_block u, hbr_eq])
  have hpu_ne : p u' ≠ ⟨{Δ₀}, Finset.mem_image_of_mem _ hΔ₀⟩ := fun h => by
    rw [h, (treeDepth_eq_zero_iff hp _).mpr rfl] at hdp; omega
  have hpu_er : singSq (p u') ∈ γ.erase Δ₀ := Finset.mem_erase.mpr
    ⟨fun heq => hpu_ne (Subtype.ext (by rw [singSq_eq_block (p u'), heq])), singSq_mem (p u')⟩
  have hpu_br : treeBranchRoot hΔ₀ hp (singSq (p u')) = Δ := by
    unfold treeBranchRoot; rw [dif_pos hpu_er]
    have hpu_mk : (⟨{singSq (p u')}, Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hpu_er)⟩ :
        ↥(toSingletons γ)) = p u' := Subtype.ext (singSq_eq_block (p u')).symm
    rw [hpu_mk, ← hbr']
    congr 1
    rw [show treeDepth hp u' - 1 = (treeDepth hp (p u') - 1) + 1 by omega, Function.iterate_succ_apply]
  have hpu_in : singSq (p u') ∈ treeSubSet hΔ₀ hp Δ := Finset.mem_filter.mpr ⟨hpu_er, hpu_br⟩
  rw [singSq_eq_block (p u')]
  exact Finset.mem_image_of_mem _ hpu_in

private def treeSubParent {γ : Finset (ℤ × ℤ)} {Δ₀ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ γ)
    {p : ↥(toSingletons γ) → ↥(toSingletons γ)}
    (hp : IsRootedTree (toSingletons γ) (Finset.mem_image_of_mem _ hΔ₀) p)
    {Δ : ℤ × ℤ} (hΔ : Δ ∈ treeChildSet hΔ₀ p)
    (u : ↥(toSingletons (treeSubSet hΔ₀ hp Δ))) : ↥(toSingletons (treeSubSet hΔ₀ hp Δ)) :=
  if hu : u.1 = {Δ} then ⟨{Δ}, Finset.mem_image_of_mem _ (mem_treeSubSet_self hp hΔ)⟩
  else ⟨(p ⟨u.1, Finset.image_subset_image
      ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)) u.2⟩).1,
    parent_mem_treeSubSet hp hu⟩

private theorem treeSubParent_isRootedTree {γ : Finset (ℤ × ℤ)} {Δ₀ : ℤ × ℤ} {hΔ₀ : Δ₀ ∈ γ}
    {p : ↥(toSingletons γ) → ↥(toSingletons γ)}
    (hp : IsRootedTree (toSingletons γ) (Finset.mem_image_of_mem _ hΔ₀) p)
    {Δ : ℤ × ℤ} (hΔ : Δ ∈ treeChildSet hΔ₀ p) :
    IsRootedTree (toSingletons (treeSubSet hΔ₀ hp Δ))
      (Finset.mem_image_of_mem _ (mem_treeSubSet_self hp hΔ)) (treeSubParent hΔ₀ hp hΔ) := by
  have hsub_er : treeSubSet hΔ₀ hp Δ ⊆ γ.erase Δ₀ := Finset.filter_subset _ _
  have hsub_γ : treeSubSet hΔ₀ hp Δ ⊆ γ := hsub_er.trans (Finset.erase_subset _ _)
  have hΔγ : Δ ∈ γ := Finset.mem_of_mem_erase (Finset.mem_filter.mp hΔ).1
  have hΔ_par : p ⟨{Δ}, Finset.mem_image_of_mem _ hΔγ⟩ = ⟨{Δ₀}, Finset.mem_image_of_mem _ hΔ₀⟩ := by
    have hf := (Finset.mem_filter.mp hΔ).2; rwa [dif_pos hΔγ] at hf
  refine ⟨by simp [treeSubParent], fun u hu => ?_, fun u => ?_⟩
  · unfold treeSubParent; rw [dif_neg hu]
    intro heq
    have hu_er : singSq u ∈ γ.erase Δ₀ := hsub_er (singSq_mem u)
    have hne0 : u.1 ≠ {Δ₀} := fun h =>
      (Finset.mem_erase.mp hu_er).1 (Finset.singleton_injective ((singSq_eq_block u).symm.trans h))
    have hval : (p ⟨u.1, Finset.image_subset_image hsub_γ u.2⟩).1 = u.1 :=
      congrArg (fun x : ↥(toSingletons (treeSubSet hΔ₀ hp Δ)) => x.1) heq
    exact hp.2.1 ⟨u.1, Finset.image_subset_image hsub_γ u.2⟩ hne0 (Subtype.ext hval)
  · let u' : ↥(toSingletons γ) := ⟨u.1, Finset.image_subset_image hsub_γ u.2⟩
    have hu_er : singSq u ∈ γ.erase Δ₀ := hsub_er (singSq_mem u)
    have hu'_eq : u' = ⟨{singSq u}, Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hu_er)⟩ :=
      Subtype.ext (singSq_eq_block u)
    have hu_ne : u' ≠ ⟨{Δ₀}, Finset.mem_image_of_mem _ hΔ₀⟩ := fun h =>
      (Finset.mem_erase.mp hu_er).1 (Finset.singleton_injective (congrArg Subtype.val (hu'_eq.symm.trans h)))
    have hd_pos : 1 ≤ treeDepth hp u' :=
      Nat.pos_of_ne_zero fun h0 => hu_ne ((treeDepth_eq_zero_iff hp u').mp h0)
    set k₀ : ℕ := treeDepth hp u' - 1
    have hiter_eq : ∀ j : ℕ, j ≤ k₀ → ((treeSubParent hΔ₀ hp hΔ)^[j] u).1 = (p^[j] u').1 := fun j => by
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hneΔ : ((treeSubParent hΔ₀ hp hΔ)^[j] u).1 ≠ {Δ} := fun heq => by
          have hpj : p^[j] u' = ⟨{Δ}, Finset.mem_image_of_mem _ hΔγ⟩ := Subtype.ext (hprev.symm.trans heq)
          have hpar1 : p^[j + 1] u' = ⟨{Δ₀}, Finset.mem_image_of_mem _ hΔ₀⟩ := by
            rw [Function.iterate_succ_apply', hpj, hΔ_par]
          exact treeDepth_min hp u' (by omega) hpar1
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        set w := (treeSubParent hΔ₀ hp hΔ)^[j] u
        have hstep : (treeSubParent hΔ₀ hp hΔ w).1 =
            (p ⟨w.1, Finset.image_subset_image hsub_γ w.2⟩).1 := by
          unfold treeSubParent; rw [dif_neg hneΔ]
        rw [hstep]
        exact congrArg (fun x : ↥(toSingletons γ) => (p x).1) (Subtype.ext hprev)
    have hhit : (treeSubParent hΔ₀ hp hΔ)^[k₀] u = ⟨{Δ}, Finset.mem_image_of_mem _ (mem_treeSubSet_self hp hΔ)⟩ := by
      apply Subtype.ext
      rw [hiter_eq k₀ le_rfl]
      have hbr : treeBranchRoot hΔ₀ hp (singSq u) = Δ := (Finset.mem_filter.mp (singSq_mem u)).2
      unfold treeBranchRoot at hbr; rw [dif_pos hu_er, ← hu'_eq] at hbr
      rw [singSq_eq_block (p^[k₀] u'), hbr]
    have hk₀_lt : k₀ < (toSingletons (treeSubSet hΔ₀ hp Δ)).card := by
      have hinj : Function.Injective (fun j : Fin (k₀ + 1) => (treeSubParent hΔ₀ hp hΔ)^[j.1] u) := fun a b hab => by
        have hv : p^[a.1] u' = p^[b.1] u' := Subtype.ext (by
          rw [← hiter_eq a.1 (by omega), ← hiter_eq b.1 (by omega)]; exact congrArg Subtype.val hab)
        exact Fin.ext (tree_iter_inj_le_depth hp u' (by omega) (by omega) hv)
      have hc := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin, Fintype.card_coe] at hc; omega
    have hfix : ∀ m : ℕ, (treeSubParent hΔ₀ hp hΔ)^[k₀ + m] u =
        ⟨{Δ}, Finset.mem_image_of_mem _ (mem_treeSubSet_self hp hΔ)⟩ := fun m => by
      induction m with
      | zero => exact hhit
      | succ m ihm => rw [← add_assoc, Function.iterate_succ_apply', ihm]; simp [treeSubParent]
    rw [show (toSingletons (treeSubSet hΔ₀ hp Δ)).card = k₀ + ((toSingletons (treeSubSet hΔ₀ hp Δ)).card - k₀) by omega]
    exact hfix _

private theorem erase_eq_biUnion_treeSubSet {γ : Finset (ℤ × ℤ)} {Δ₀ : ℤ × ℤ} {hΔ₀ : Δ₀ ∈ γ}
    {p : ↥(toSingletons γ) → ↥(toSingletons γ)}
    (hp : IsRootedTree (toSingletons γ) (Finset.mem_image_of_mem _ hΔ₀) p) :
    γ.erase Δ₀ = (treeChildSet hΔ₀ p).biUnion (treeSubSet hΔ₀ hp) := by
  ext x; simp only [Finset.mem_biUnion]
  constructor
  · intro hxer
    have hx0 : x ≠ Δ₀ := (Finset.mem_erase.mp hxer).1
    have hx : x ∈ γ := Finset.mem_of_mem_erase hxer
    set u : ↥(toSingletons γ) := ⟨{x}, Finset.mem_image_of_mem _ hx⟩
    have hu_ne : u ≠ ⟨{Δ₀}, Finset.mem_image_of_mem _ hΔ₀⟩ := fun h =>
      hx0 (Finset.singleton_injective (congrArg Subtype.val h))
    have hd_pos : 1 ≤ treeDepth hp u :=
      Nat.pos_of_ne_zero fun h0 => hu_ne ((treeDepth_eq_zero_iff hp u).mp h0)
    set r := p^[treeDepth hp u - 1] u
    have hr_par : p r = ⟨{Δ₀}, Finset.mem_image_of_mem _ hΔ₀⟩ := by
      have hstep : p (p^[treeDepth hp u - 1] u) = p^[treeDepth hp u] u := by
        rw [← Function.iterate_succ_apply' p, show (treeDepth hp u - 1).succ = treeDepth hp u by omega]
      exact hstep.trans (treeDepth_spec hp u)
    have hr_ne : r ≠ ⟨{Δ₀}, Finset.mem_image_of_mem _ hΔ₀⟩ := treeDepth_min hp u (by omega)
    have hsr_mem : singSq r ∈ γ := singSq_mem r
    have hsr_er : singSq r ∈ γ.erase Δ₀ := Finset.mem_erase.mpr
      ⟨fun h => hr_ne (Subtype.ext (by rw [singSq_eq_block r, h])), hsr_mem⟩
    have hsr_S : singSq r ∈ treeChildSet hΔ₀ p := by
      refine Finset.mem_filter.mpr ⟨hsr_er, ?_⟩
      rw [dif_pos hsr_mem]
      have hreq : (⟨{singSq r}, Finset.mem_image_of_mem _ hsr_mem⟩ : ↥(toSingletons γ)) = r :=
        Subtype.ext (singSq_eq_block r).symm
      rw [hreq, hr_par]
    exact ⟨singSq r, hsr_S, Finset.mem_filter.mpr ⟨hxer, by unfold treeBranchRoot; rw [dif_pos hxer]⟩⟩
  · rintro ⟨_, _, hΔ⟩; exact (Finset.mem_filter.mp hΔ).1

private theorem pairwiseDisjoint_treeSubSet {γ : Finset (ℤ × ℤ)} {Δ₀ : ℤ × ℤ} {hΔ₀ : Δ₀ ∈ γ}
    {p : ↥(toSingletons γ) → ↥(toSingletons γ)}
    (hp : IsRootedTree (toSingletons γ) (Finset.mem_image_of_mem _ hΔ₀) p) :
    Set.PairwiseDisjoint (treeChildSet hΔ₀ p : Set (ℤ × ℤ)) (treeSubSet hΔ₀ hp) := fun _Δ₁ _ _Δ₂ _ hne =>
  Finset.disjoint_left.mpr fun _ h1 h2 =>
    hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Decomposes a rooted tree `t : TreeEntry Λ₀ (n + 1) Δ₀` into its set of children `S ⊆ Λ₀`
of root `Δ₀` together with the child subtrees `Δ ∈ S ↦ TreeEntry Λ₀ n Δ`. -/
def splitTreeEntry {Λ₀ : Finset (ℤ × ℤ)} {n : ℕ} {Δ₀ : ℤ × ℤ}
    (t : TreeEntry Λ₀ (n + 1) Δ₀) :
    Σ S : ↥(Λ₀.powerset), (Δ : ↥S.1) → TreeEntry Λ₀ n Δ.1 :=
  ⟨⟨treeChildSet (Finset.mem_filter.mp t.1.2).2.1 t.2.1,
      Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans
        ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp (Finset.mem_filter.mp t.1.2).1)))⟩,
    fun Δ =>
      let hΔ₀ := (Finset.mem_filter.mp t.1.2).2.1
      let hp := (mem_rootedTrees_iff _ _).mp t.2.2
      ⟨⟨treeSubSet hΔ₀ hp Δ.1, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans
            ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp (Finset.mem_filter.mp t.1.2).1))),
           mem_treeSubSet_self hp Δ.2,
           by
             have h1 : (treeSubSet hΔ₀ hp Δ.1).card ≤ (t.1.1.erase Δ₀).card :=
               Finset.card_le_card (Finset.filter_subset _ _)
             rw [Finset.card_erase_of_mem hΔ₀] at h1
             have h2 := (Finset.mem_filter.mp t.1.2).2.2; omega⟩⟩,
        ⟨treeSubParent hΔ₀ hp Δ.2, (mem_rootedTrees_iff _ _).mpr (treeSubParent_isRootedTree hp Δ.2)⟩⟩⟩

private def reconstructγ {Λ₀ : Finset (ℤ × ℤ)} {n : ℕ} (Δ₀ : ℤ × ℤ)
    (Sf : Σ S : ↥(Λ₀.powerset), (Δ : ↥S.1) → TreeEntry Λ₀ n Δ.1) : Finset (ℤ × ℤ) :=
  insert Δ₀ (Sf.1.1.attach.biUnion fun Δ => (Sf.2 Δ).1.1)

private def reconstructP {Λ₀ : Finset (ℤ × ℤ)} {n : ℕ} (Δ₀ : ℤ × ℤ)
    (Sf : Σ S : ↥(Λ₀.powerset), (Δ : ↥S.1) → TreeEntry Λ₀ n Δ.1) (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  if x = Δ₀ then {Δ₀}
  else if x ∈ Sf.1.1 then {Δ₀}
  else if h : ∃ Δ : ↥Sf.1.1, x ∈ (Sf.2 Δ).1.1 then
    ((Sf.2 (Classical.choose h)).2.1
      ⟨{x}, Finset.mem_image_of_mem _ (Classical.choose_spec h)⟩).1
  else {Δ₀}

theorem splitTreeEntry_injective {Λ₀ : Finset (ℤ × ℤ)} {n : ℕ} {Δ₀ : ℤ × ℤ} :
    Function.Injective (splitTreeEntry (Λ₀ := Λ₀) (n := n) (Δ₀ := Δ₀)) := by
  have hrec_γ : ∀ t : TreeEntry Λ₀ (n + 1) Δ₀, t.1.1 = reconstructγ Δ₀ (splitTreeEntry t) := fun t => by
    have hΔ₀ : Δ₀ ∈ t.1.1 := (Finset.mem_filter.mp t.1.2).2.1
    unfold reconstructγ
    rw [← Finset.insert_erase hΔ₀, erase_eq_biUnion_treeSubSet (hΔ₀ := hΔ₀) ((mem_rootedTrees_iff _ _).mp t.2.2)]
    congr 1; ext x; simp [splitTreeEntry]
  have hrec_p : ∀ (t : TreeEntry Λ₀ (n + 1) Δ₀) (x : ℤ × ℤ) (hx : x ∈ t.1.1),
      (t.2.1 ⟨{x}, Finset.mem_image_of_mem _ hx⟩).1 = reconstructP Δ₀ (splitTreeEntry t) x := fun t x hx => by
    unfold reconstructP
    by_cases hx0 : x = Δ₀
    · subst hx0; rw [if_pos rfl]; exact congrArg Subtype.val ((mem_rootedTrees_iff _ _).mp t.2.2).1
    · rw [if_neg hx0]
      by_cases hxS : x ∈ (splitTreeEntry t).1.1
      · rw [if_pos hxS]
        have hf := (Finset.mem_filter.mp hxS).2; rw [dif_pos hx] at hf
        exact congrArg Subtype.val hf
      · rw [if_neg hxS]
        have hex : ∃ Δ : ↥(splitTreeEntry t).1.1, x ∈ ((splitTreeEntry t).2 Δ).1.1 := by
          rcases Finset.mem_insert.mp (hrec_γ t ▸ hx) with rfl | hbi
          · exact absurd rfl hx0
          · obtain ⟨Δ, _, hΔ⟩ := Finset.mem_biUnion.mp hbi; exact ⟨Δ, hΔ⟩
        rw [dif_pos hex]
        set Δ := Classical.choose hex
        have hxne : ({x} : Finset (ℤ × ℤ)) ≠ {Δ.1} := fun h =>
          hxS (Finset.singleton_injective h ▸ Δ.2)
        change _ = (treeSubParent (Finset.mem_filter.mp t.1.2).2.1 ((mem_rootedTrees_iff _ _).mp t.2.2) Δ.2 _).1
        unfold treeSubParent; rw [dif_neg hxne]
  intro t₁ t₂ heq
  have h1_eq : t₁.1 = t₂.1 := Subtype.ext (by
    rw [hrec_γ t₁, hrec_γ t₂]; exact congrArg (reconstructγ Δ₀) heq)
  rcases t₁ with ⟨γ₁, p₁⟩; rcases t₂ with ⟨γ₂, p₂⟩
  dsimp only at h1_eq; subst h1_eq
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun u => Subtype.ext ?_)))
  have hu_eq : u = ⟨{singSq u}, Finset.mem_image_of_mem _ (singSq_mem u)⟩ := Subtype.ext (singSq_eq_block u)
  rw [hu_eq, hrec_p ⟨γ₁, p₁⟩ (singSq u) (singSq_mem u), hrec_p ⟨γ₁, p₂⟩ (singSq u) (singSq_mem u)]
  exact congrArg (fun Sf => reconstructP Δ₀ Sf (singSq u)) heq

theorem treeEntryWeight_split {Λ₀ : Finset (ℤ × ℤ)} {n : ℕ} {Δ₀ : ℤ × ℤ}
    (a c ε : ℝ) (t : TreeEntry Λ₀ (n + 1) Δ₀) :
    treeEntryWeight a c ε t =
      Real.exp a *
        ∏ Δ : ↥(splitTreeEntry t).1.1,
          (ε * Real.exp (-c * (gridDist Δ₀ Δ.1 : ℝ)) *
            treeEntryWeight a c ε ((splitTreeEntry t).2 Δ)) := by
  set γ := t.1.1
  have hΔ₀ : Δ₀ ∈ γ := (Finset.mem_filter.mp t.1.2).2.1
  set p := t.2.1
  have hp : IsRootedTree (toSingletons γ) (Finset.mem_image_of_mem _ hΔ₀) p := (mem_rootedTrees_iff _ _).mp t.2.2
  set S := treeChildSet hΔ₀ p
  have hpart : γ.erase Δ₀ = S.biUnion (treeSubSet hΔ₀ hp) := erase_eq_biUnion_treeSubSet (hΔ₀ := hΔ₀) hp
  have hdisj := pairwiseDisjoint_treeSubSet (hΔ₀ := hΔ₀) hp
  have hcard_er : (γ.erase Δ₀).card = ∑ Δ ∈ S, (treeSubSet hΔ₀ hp Δ).card := by
    rw [hpart, Finset.card_biUnion hdisj]
  have hcard_γ : γ.card = 1 + ∑ Δ ∈ S, (treeSubSet hΔ₀ hp Δ).card := by
    have := Finset.card_erase_add_one hΔ₀; omega
  have hcard_sub : γ.card - 1 = S.card + ∑ Δ ∈ S, ((treeSubSet hΔ₀ hp Δ).card - 1) := by
    have hsum : (∑ Δ ∈ S, (treeSubSet hΔ₀ hp Δ).card) = S.card + ∑ Δ ∈ S, ((treeSubSet hΔ₀ hp Δ).card - 1) := by
      have h1 : (∑ Δ ∈ S, (treeSubSet hΔ₀ hp Δ).card) = ∑ Δ ∈ S, (1 + ((treeSubSet hΔ₀ hp Δ).card - 1)) :=
        Finset.sum_congr rfl fun Δ hΔ => by
          have := Finset.card_pos.mpr ⟨Δ, mem_treeSubSet_self hp hΔ⟩; omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have hedge_prod :
      (∏ e : ↥((toSingletons γ).erase {Δ₀}),
        Real.exp (-c * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) =
      (∏ Δ : ↥S, Real.exp (-c * (gridDist Δ₀ Δ.1 : ℝ))) *
      (∏ Δ : ↥S, ∏ e : ↥((toSingletons (treeSubSet hΔ₀ hp Δ.1)).erase {Δ.1}),
        Real.exp (-c * (gridDist (singSq (treeSubParent hΔ₀ hp Δ.2 ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) := by
    have hto : ∀ (U : Finset (ℤ × ℤ)) (r : ℤ × ℤ), (toSingletons U).erase {r} = toSingletons (U.erase r) :=
      fun U r => by
        ext B; simp only [Finset.mem_erase, toSingletons, Finset.mem_image]
        exact ⟨fun ⟨hne, x, hx, h⟩ => ⟨x, ⟨fun he => hne (by rw [← h, he]), hx⟩, h⟩,
          fun ⟨x, ⟨hne, hx⟩, h⟩ => ⟨fun he => hne (Finset.singleton_injective (h.trans he)), x, hx, h⟩⟩
    let ew : ℤ × ℤ → ℝ := fun x =>
      if hx : x ∈ γ then Real.exp (-c * (gridDist (singSq (p ⟨{x}, Finset.mem_image_of_mem _ hx⟩)) x : ℝ))
      else 1
    have hL : (∏ e : ↥((toSingletons γ).erase {Δ₀}),
        Real.exp (-c * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) = ∏ x ∈ γ.erase Δ₀, ew x := by
      refine Finset.prod_bij (fun (e : ↥((toSingletons γ).erase {Δ₀})) _ =>
          singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩)
        (fun e _ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp e.2).1
          (by rw [singSq_eq_block ⟨e.1, Finset.mem_of_mem_erase e.2⟩, h]), singSq_mem _⟩)
        (fun _ _ _ _ heq => Subtype.ext (Subtype.mk.inj (singSq_injective heq)))
        (fun x hx => ⟨⟨{x}, hto γ Δ₀ ▸ Finset.mem_image_of_mem _ hx⟩, Finset.mem_univ _,
          singSq_mk (Finset.mem_of_mem_erase hx)⟩)
        (fun e _ => by
          have hm : singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩ ∈ γ := singSq_mem _
          dsimp only [ew]; rw [dif_pos hm]
          have : (⟨{singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩}, Finset.mem_image_of_mem _ hm⟩ :
              ↥(toSingletons γ)) = ⟨e.1, Finset.mem_of_mem_erase e.2⟩ :=
            Subtype.ext (singSq_eq_block _).symm
          rw [this])
    rw [hL, hpart, Finset.prod_biUnion hdisj, ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun Δ _ => ?_
    rw [← Finset.mul_prod_erase _ _ (mem_treeSubSet_self hp Δ.2)]
    congr 1
    · have hΔγ : Δ.1 ∈ γ := Finset.mem_of_mem_erase (Finset.mem_filter.mp Δ.2).1
      dsimp only [ew]; rw [dif_pos hΔγ]
      have hf := (Finset.mem_filter.mp Δ.2).2; rw [dif_pos hΔγ] at hf
      rw [hf, singSq_mk hΔ₀]
    · symm
      refine Finset.prod_bij (fun (e : ↥((toSingletons (treeSubSet hΔ₀ hp Δ.1)).erase {Δ.1})) _ =>
          singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩)
        (fun e _ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp e.2).1
          (by rw [singSq_eq_block ⟨e.1, Finset.mem_of_mem_erase e.2⟩, h]), singSq_mem _⟩)
        (fun _ _ _ _ heq => Subtype.ext (Subtype.mk.inj (singSq_injective heq)))
        (fun x hx => ⟨⟨{x}, hto _ Δ.1 ▸ Finset.mem_image_of_mem _ hx⟩, Finset.mem_univ _,
          singSq_mk (Finset.mem_of_mem_erase hx)⟩)
        (fun e _ => by
          set x := singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩
          have hx_γ : x ∈ γ := Finset.mem_of_mem_erase (Finset.mem_filter.mp (singSq_mem _)).1
          have he_ne : e.1 ≠ {Δ.1} := (Finset.mem_erase.mp e.2).1
          dsimp only [ew]; rw [dif_pos hx_γ]
          have he_eq : e.1 = {x} := singSq_eq_block ⟨e.1, Finset.mem_of_mem_erase e.2⟩
          have hpsub_val : (treeSubParent hΔ₀ hp Δ.2 ⟨e.1, Finset.mem_of_mem_erase e.2⟩).1 =
              (p ⟨{x}, Finset.mem_image_of_mem _ hx_γ⟩).1 := by
            unfold treeSubParent; rw [dif_neg he_ne]
            exact congrArg (fun u : ↥(toSingletons γ) => (p u).1) (Subtype.ext he_eq)
          have hsq_eq : singSq (treeSubParent hΔ₀ hp Δ.2 ⟨e.1, Finset.mem_of_mem_erase e.2⟩) =
              singSq (p ⟨{x}, Finset.mem_image_of_mem _ hx_γ⟩) :=
            Finset.singleton_injective ((singSq_eq_block _).symm.trans (hpsub_val.trans (singSq_eq_block _)))
          rw [hsq_eq])
  unfold treeEntryWeight
  change ε ^ (γ.card - 1) * Real.exp (a * (γ.card : ℝ)) * _ =
    Real.exp a * ∏ Δ : ↥S, (ε * Real.exp (-c * (gridDist Δ₀ Δ.1 : ℝ)) *
      (ε ^ ((treeSubSet hΔ₀ hp Δ.1).card - 1) * Real.exp (a * ((treeSubSet hΔ₀ hp Δ.1).card : ℝ)) *
        ∏ e : ↥((toSingletons (treeSubSet hΔ₀ hp Δ.1)).erase {Δ.1}),
          Real.exp (-c * (gridDist (singSq (treeSubParent hΔ₀ hp Δ.2 ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))))
  rw [hcard_sub, pow_add, hcard_γ, Nat.cast_add, Nat.cast_one, Nat.cast_sum, mul_add, mul_one,
    Real.exp_add, hedge_prod]
  simp_rw [Finset.prod_mul_distrib]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, prod_const_pow_eq_pow_sum,
    show (∏ x : ↥S, Real.exp (a * ((treeSubSet hΔ₀ hp x.1).card : ℝ))) =
        Real.exp (a * ∑ x ∈ S, ((treeSubSet hΔ₀ hp x).card : ℝ)) by
      rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_coe_sort S (fun Δ => ((treeSubSet hΔ₀ hp Δ).card : ℝ))],
    Finset.sum_coe_sort S (fun Δ => (treeSubSet hΔ₀ hp Δ).card - 1)]
  ring

end

end SymmetryPhysics.QFT2D.Phi42D
