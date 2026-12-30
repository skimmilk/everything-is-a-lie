/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterBulkAct

/-!
# Rooted-Tree Re-Rooting Invariance and Path-Distance Bound

Proves two fundamental graph-theoretic properties of rooted spanning trees `rootedTrees V hB₀`:

1. **Re-rooting invariance (`reroot`, `reroot_isRootedTree`, `reroot_involutive`,
   `prod_reroot_eq`, `sum_rootedTrees_reroot_eq`):**
   reversing parent pointers along the unique path between two roots `B₁, B₂ ∈ V` defines an
   involution between `rootedTrees V h₁` and `rootedTrees V h₂` that preserves every symmetric
   edge-weight product `∏ e, w (p e) e`.
2. **Tree-path distance bound (`gridDist_le_sum_tree_add_two`):**
   for any `Δ₁, Δ₂ ∈ γ` and `p ∈ rootedTrees (toSingletons γ) hB₀`,
   `gridDist Δ₁ Δ₂ ≤ ∑ e, (gridDist (singSq (p e)) (singSq e) + 2)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real BigOperators

noncomputable section

/-- Minimal number of parent steps from `u` to root `B₀` in a rooted tree `p`. -/
def treeDepth {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} {hB₀ : B₀ ∈ V}
    {p : ↥V → ↥V} (hp : IsRootedTree V hB₀ p) (u : ↥V) : ℕ :=
  Nat.find (⟨V.card, hp.2.2 u⟩ : ∃ k, p^[k] u = ⟨B₀, hB₀⟩)

theorem treeDepth_spec {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} {hB₀ : B₀ ∈ V}
    {p : ↥V → ↥V} (hp : IsRootedTree V hB₀ p) (u : ↥V) :
    p^[treeDepth hp u] u = ⟨B₀, hB₀⟩ :=
  Nat.find_spec (⟨V.card, hp.2.2 u⟩ : ∃ k, p^[k] u = ⟨B₀, hB₀⟩)

theorem treeDepth_min {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} {hB₀ : B₀ ∈ V}
    {p : ↥V → ↥V} (hp : IsRootedTree V hB₀ p) (u : ↥V) {k : ℕ} (hk : k < treeDepth hp u) :
    p^[k] u ≠ ⟨B₀, hB₀⟩ :=
  Nat.find_min (⟨V.card, hp.2.2 u⟩ : ∃ k, p^[k] u = ⟨B₀, hB₀⟩) hk

theorem treeDepth_eq_zero_iff {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} {hB₀ : B₀ ∈ V}
    {p : ↥V → ↥V} (hp : IsRootedTree V hB₀ p) (u : ↥V) :
    treeDepth hp u = 0 ↔ u = ⟨B₀, hB₀⟩ := by
  constructor
  · intro h; have := treeDepth_spec hp u; rwa [h] at this
  · intro h; subst h; exact Nat.eq_zero_of_le_zero (Nat.find_min' _ rfl)

theorem treeDepth_parent {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} {hB₀ : B₀ ∈ V}
    {p : ↥V → ↥V} (hp : IsRootedTree V hB₀ p) {u : ↥V} (hu : u ≠ ⟨B₀, hB₀⟩) :
    treeDepth hp (p u) + 1 = treeDepth hp u := by
  have hpos : 0 < treeDepth hp u := Nat.pos_of_ne_zero fun h => hu ((treeDepth_eq_zero_iff hp u).mp h)
  have hle1 : treeDepth hp (p u) ≤ treeDepth hp u - 1 := by
    refine Nat.find_min' _ ?_
    have := treeDepth_spec hp u
    rw [show treeDepth hp u = (treeDepth hp u - 1) + 1 by omega, Function.iterate_succ_apply] at this
    exact this
  have hle2 : treeDepth hp u ≤ treeDepth hp (p u) + 1 := by
    refine Nat.find_min' _ ?_
    rw [Function.iterate_succ_apply]; exact treeDepth_spec hp (p u)
  omega

theorem tree_iter_inj_le_depth {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} {hB₀ : B₀ ∈ V}
    {p : ↥V → ↥V} (hp : IsRootedTree V hB₀ p) (u : ↥V)
    {i j : ℕ} (hi : i ≤ treeDepth hp u) (hj : j ≤ treeDepth hp u)
    (heq : p^[i] u = p^[j] u) : i = j := by
  have hdepth : ∀ k ≤ treeDepth hp u, treeDepth hp (p^[k] u) + k = treeDepth hp u := fun k => by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hne : p^[k] u ≠ ⟨B₀, hB₀⟩ := treeDepth_min hp u (by omega)
      have hpar := treeDepth_parent hp hne
      rw [Function.iterate_succ_apply']
      have := ih (by omega)
      omega
  have h1 := hdepth i hi
  have h2 := hdepth j hj
  rw [heq] at h1
  omega

theorem treeDepth_lt_card {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} {hB₀ : B₀ ∈ V}
    {p : ↥V → ↥V} (hp : IsRootedTree V hB₀ p) (u : ↥V) : treeDepth hp u < V.card := by
  have hinj : Function.Injective (fun k : Fin (treeDepth hp u + 1) => p^[k.1] u) := fun a b h =>
    Fin.ext (tree_iter_inj_le_depth hp u (Nat.lt_succ_iff.mp a.2) (Nat.lt_succ_iff.mp b.2) h)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  omega

/-- Re-rooting of a rooted tree `p` (rooted at `B₁`) to a new root `B₂ ∈ V`. -/
def reroot {V : Finset (Finset (ℤ × ℤ))} {B₁ : Finset (ℤ × ℤ)} {h₁ : B₁ ∈ V}
    {p : ↥V → ↥V} (hp : IsRootedTree V h₁ p) {B₂ : Finset (ℤ × ℤ)} (h₂ : B₂ ∈ V) (u : ↥V) : ↥V :=
  let L := treeDepth hp ⟨B₂, h₂⟩
  if u = ⟨B₂, h₂⟩ then ⟨B₂, h₂⟩
  else if h : ∃ k : Fin L, p^[k.1 + 1] ⟨B₂, h₂⟩ = u then
    p^[(Classical.choose h).1] ⟨B₂, h₂⟩
  else p u

theorem reroot_isRootedTree {V : Finset (Finset (ℤ × ℤ))} {B₁ B₂ : Finset (ℤ × ℤ)}
    {h₁ : B₁ ∈ V} {h₂ : B₂ ∈ V} {p : ↥V → ↥V} (hp : IsRootedTree V h₁ p) :
    IsRootedTree V h₂ (reroot hp h₂) := by
  set L := treeDepth hp ⟨B₂, h₂⟩
  set q := reroot hp h₂
  have hq_root : q ⟨B₂, h₂⟩ = ⟨B₂, h₂⟩ := by simp [q, reroot]
  have hq_path : ∀ k : Fin L, q (p^[k.1 + 1] ⟨B₂, h₂⟩) = p^[k.1] ⟨B₂, h₂⟩ := fun k => by
    have hne : p^[k.1 + 1] ⟨B₂, h₂⟩ ≠ ⟨B₂, h₂⟩ := fun h => by
      have := tree_iter_inj_le_depth hp ⟨B₂, h₂⟩ (by omega) (Nat.zero_le _) h
      omega
    have hex : ∃ j : Fin L, p^[j.1 + 1] ⟨B₂, h₂⟩ = p^[k.1 + 1] ⟨B₂, h₂⟩ := ⟨k, rfl⟩
    have hq_eq : q (p^[k.1 + 1] ⟨B₂, h₂⟩) = p^[(Classical.choose hex).1] ⟨B₂, h₂⟩ := by
      unfold q reroot; rw [if_neg hne, dif_pos hex]
    rw [hq_eq]
    have hch := Classical.choose_spec hex
    have hkeq : (Classical.choose hex).1 = k.1 := by
      have := tree_iter_inj_le_depth hp ⟨B₂, h₂⟩ (by omega) (by omega) hch
      omega
    rw [hkeq]
  have hq_path_iter : ∀ k : ℕ, k ≤ L → q^[k] (p^[k] ⟨B₂, h₂⟩) = ⟨B₂, h₂⟩ := fun k => by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply, hq_path ⟨k, by omega⟩, ih (by omega)]
  have hq_nofix : ∀ u : ↥V, u.1 ≠ B₂ → q u ≠ u := fun u hu => by
    have hne : u ≠ ⟨B₂, h₂⟩ := fun h => hu (congrArg Subtype.val h)
    unfold q reroot
    rw [if_neg hne]
    split_ifs with hex
    · intro heq
      have hspec := Classical.choose_spec hex
      have := tree_iter_inj_le_depth hp ⟨B₂, h₂⟩ (by omega) (by omega) (heq.trans hspec.symm)
      omega
    · have hne1 : u ≠ ⟨B₁, h₁⟩ := fun hu1 => by
        subst hu1
        have hLpos : 0 < L := Nat.pos_of_ne_zero fun h0 =>
          hne ((treeDepth_eq_zero_iff hp ⟨B₂, h₂⟩).mp h0).symm
        exact hex ⟨⟨L - 1, by omega⟩, by
          rw [show L - 1 + 1 = L by omega]; exact treeDepth_spec hp ⟨B₂, h₂⟩⟩
      exact hp.2.1 u (fun h => hne1 (Subtype.ext h))
  have hreach : ∀ u : ↥V, ∃ m : ℕ, q^[m] u = ⟨B₂, h₂⟩ := fun u => by
    have hstep : ∀ d : ℕ, ∀ v : ↥V, treeDepth hp v = d → ∃ m : ℕ, q^[m] v = ⟨B₂, h₂⟩ := fun d => by
      induction d with
      | zero =>
        intro v hv
        have hv1 : v = ⟨B₁, h₁⟩ := (treeDepth_eq_zero_iff hp v).mp hv
        rw [hv1, ← treeDepth_spec hp ⟨B₂, h₂⟩]
        exact ⟨L, hq_path_iter L le_rfl⟩
      | succ d ih =>
        intro v hv
        by_cases h2 : v = ⟨B₂, h₂⟩
        · exact ⟨0, h2⟩
        · by_cases hex : ∃ k : Fin L, p^[k.1 + 1] ⟨B₂, h₂⟩ = v
          · obtain ⟨k, rfl⟩ := hex
            exact ⟨k.1 + 1, hq_path_iter (k.1 + 1) (by omega)⟩
          · have hqv : q v = p v := by unfold q reroot; rw [if_neg h2, dif_neg hex]
            have hne1 : v ≠ ⟨B₁, h₁⟩ := fun h => by
              have := (treeDepth_eq_zero_iff hp v).mpr h; omega
            have hdpar : treeDepth hp (p v) = d := by
              have := treeDepth_parent hp hne1; omega
            obtain ⟨m, hm⟩ := ih (p v) hdpar
            exact ⟨m + 1, by rw [Function.iterate_succ_apply, hqv, hm]⟩
    exact hstep (treeDepth hp u) u rfl
  have hiter_card : ∀ u : ↥V, q^[V.card] u = ⟨B₂, h₂⟩ := fun u => by
    let m₀ := Nat.find (hreach u)
    have hm₀_spec : q^[m₀] u = ⟨B₂, h₂⟩ := Nat.find_spec (hreach u)
    have hm₀_min : ∀ k < m₀, q^[k] u ≠ ⟨B₂, h₂⟩ := fun _ hk => Nat.find_min (hreach u) hk
    have hfix : ∀ k : ℕ, q^[m₀ + k] u = ⟨B₂, h₂⟩ := fun k => by
      induction k with
      | zero => exact hm₀_spec
      | succ k ih => rw [← add_assoc, Function.iterate_succ_apply', ih, hq_root]
    have hm₀_le : m₀ ≤ V.card := by
      by_contra hgt
      push Not at hgt
      have hcard_lt : Fintype.card ↥V < Fintype.card (Fin (m₀ + 1)) := by
        simp only [Fintype.card_coe, Fintype.card_fin]; omega
      obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (m₀ + 1) => q^[k.1] u) hcard_lt
      wlog hlt : a.1 < b.1 generalizing a b
      · exact this b a hab.symm heq.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) fun h => hab (Fin.ext h.symm))
      have hper : ∀ t : ℕ, q^[a.1 + t * (b.1 - a.1)] u = q^[a.1] u := fun t => by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [show a.1 + (t + 1) * (b.1 - a.1) = (b.1 - a.1) + (a.1 + t * (b.1 - a.1)) by ring,
            Function.iterate_add_apply, ih, ← Function.iterate_add_apply,
            show b.1 - a.1 + a.1 = b.1 by omega, ← heq]
      have hbd : m₀ ≤ a.1 + m₀ * (b.1 - a.1) := by
        have h1 : 1 ≤ b.1 - a.1 := by omega
        have := Nat.mul_le_mul_left m₀ h1
        omega
      have hroot_eq : q^[a.1] u = ⟨B₂, h₂⟩ := by
        rw [← hper m₀, show a.1 + m₀ * (b.1 - a.1) = m₀ + (a.1 + m₀ * (b.1 - a.1) - m₀) by omega]
        exact hfix _
      exact hm₀_min a.1 (by omega) hroot_eq
    rw [show V.card = m₀ + (V.card - m₀) by omega]
    exact hfix _
  exact ⟨hq_root, hq_nofix, hiter_card⟩

theorem reroot_involutive {V : Finset (Finset (ℤ × ℤ))} {B₁ B₂ : Finset (ℤ × ℤ)}
    {h₁ : B₁ ∈ V} {h₂ : B₂ ∈ V} {p : ↥V → ↥V} (hp : IsRootedTree V h₁ p) :
    reroot (reroot_isRootedTree hp (h₂ := h₂)) h₁ = p := by
  set L := treeDepth hp ⟨B₂, h₂⟩
  set q := reroot hp h₂
  have hq : IsRootedTree V h₂ q := reroot_isRootedTree hp
  have hq_path : ∀ k : Fin L, q (p^[k.1 + 1] ⟨B₂, h₂⟩) = p^[k.1] ⟨B₂, h₂⟩ := fun k => by
    have hne : p^[k.1 + 1] ⟨B₂, h₂⟩ ≠ ⟨B₂, h₂⟩ := fun h => by
      have := tree_iter_inj_le_depth hp ⟨B₂, h₂⟩ (by omega) (Nat.zero_le _) h; omega
    have hex : ∃ j : Fin L, p^[j.1 + 1] ⟨B₂, h₂⟩ = p^[k.1 + 1] ⟨B₂, h₂⟩ := ⟨k, rfl⟩
    unfold q reroot; rw [if_neg hne, dif_pos hex]
    have hkeq : (Classical.choose hex).1 = k.1 := by
      have := tree_iter_inj_le_depth hp ⟨B₂, h₂⟩ (by omega) (by omega) (Classical.choose_spec hex); omega
    rw [hkeq]
  have hq_rev : ∀ j : ℕ, j ≤ L → q^[j] ⟨B₁, h₁⟩ = p^[L - j] ⟨B₂, h₂⟩ := fun j => by
    induction j with
    | zero => intro _; simpa [L] using (treeDepth_spec hp ⟨B₂, h₂⟩).symm
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega),
        show L - j = (L - (j + 1)) + 1 by omega, hq_path ⟨L - (j + 1), by omega⟩]
  have hLq : treeDepth hq ⟨B₁, h₁⟩ = L := by
    apply le_antisymm
    · exact Nat.find_min' _ (by rw [hq_rev L le_rfl]; simp)
    · by_contra hlt; push Not at hlt
      have hspec := treeDepth_spec hq ⟨B₁, h₁⟩
      rw [hq_rev _ hlt.le] at hspec
      have := tree_iter_inj_le_depth hp ⟨B₂, h₂⟩ (by omega) (Nat.zero_le _) hspec
      omega
  funext u
  by_cases hu1 : u = ⟨B₁, h₁⟩
  · subst hu1; simp [reroot, hp.1]
  · by_cases hex : ∃ j : Fin L, p^[j.1] ⟨B₂, h₂⟩ = u
    · obtain ⟨j, rfl⟩ := hex
      have hex' : ∃ k : Fin (treeDepth hq ⟨B₁, h₁⟩), q^[k.1 + 1] ⟨B₁, h₁⟩ = p^[j.1] ⟨B₂, h₂⟩ :=
        ⟨⟨L - 1 - j.1, by omega⟩, by
          rw [hq_rev _ (by omega)]
          have : L - (L - 1 - j.1 + 1) = j.1 := by omega
          simpa using congrArg (fun n => p^[n] ⟨B₂, h₂⟩) this⟩
      have heval : reroot hq h₁ (p^[j.1] ⟨B₂, h₂⟩) = q^[(Classical.choose hex').1] ⟨B₁, h₁⟩ := by
        conv_lhs => unfold reroot
        rw [if_neg hu1, dif_pos hex']
      rw [heval]
      have hsp := Classical.choose_spec hex'
      rw [hq_rev _ (by omega)] at hsp
      have hkeq : L - ((Classical.choose hex').1 + 1) = j.1 :=
        tree_iter_inj_le_depth hp ⟨B₂, h₂⟩ (by omega) (by omega) hsp
      rw [hq_rev _ (by omega), show L - (Classical.choose hex').1 = j.1 + 1 by omega,
        Function.iterate_succ_apply']
    · have hex' : ¬ ∃ k : Fin (treeDepth hq ⟨B₁, h₁⟩), q^[k.1 + 1] ⟨B₁, h₁⟩ = u := by
        rintro ⟨k, hk⟩
        rw [hq_rev _ (by omega)] at hk
        exact hex ⟨⟨L - (k.1 + 1), by omega⟩, hk⟩
      have hne2 : u ≠ ⟨B₂, h₂⟩ := fun h2 => by
        subst h2
        have hLpos : 0 < L := Nat.pos_of_ne_zero fun h0 => hu1 ((treeDepth_eq_zero_iff hp ⟨B₂, h₂⟩).mp h0)
        exact hex ⟨⟨0, hLpos⟩, rfl⟩
      have hex_p : ¬ ∃ k : Fin L, p^[k.1 + 1] ⟨B₂, h₂⟩ = u := by
        rintro ⟨k, hk⟩
        by_cases hkL : k.1 + 1 = L
        · rw [hkL] at hk; exact hu1 (hk.symm.trans (treeDepth_spec hp ⟨B₂, h₂⟩))
        · exact hex ⟨⟨k.1 + 1, by omega⟩, hk⟩
      have hqu : q u = p u := by unfold q reroot; rw [if_neg hne2, dif_neg hex_p]
      have heval : reroot hq h₁ u = q u := by
        change (if u = ⟨B₁, h₁⟩ then ⟨B₁, h₁⟩
          else if h : ∃ k : Fin (treeDepth hq ⟨B₁, h₁⟩), q^[k.1 + 1] ⟨B₁, h₁⟩ = u then
            q^[(Classical.choose h).1] ⟨B₁, h₁⟩ else q u) = q u
        rw [if_neg hu1, dif_neg hex']
      exact heval.trans hqu

/-- For any symmetric edge weight `w`, the product of `w (p e) e` over all tree edges is
preserved by `reroot`. -/
theorem prod_reroot_eq {V : Finset (Finset (ℤ × ℤ))} {B₁ B₂ : Finset (ℤ × ℤ)}
    {h₁ : B₁ ∈ V} {h₂ : B₂ ∈ V} {p : ↥V → ↥V} (hp : IsRootedTree V h₁ p)
    (w : ↥V → ↥V → ℝ) (hw : ∀ u v, w u v = w v u) :
    (∏ e : ↥(V.erase B₂), w (reroot hp h₂ ⟨e.1, Finset.mem_of_mem_erase e.2⟩)
        ⟨e.1, Finset.mem_of_mem_erase e.2⟩) =
      ∏ e : ↥(V.erase B₁), w (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩)
        ⟨e.1, Finset.mem_of_mem_erase e.2⟩ := by
  set L := treeDepth hp ⟨B₂, h₂⟩
  set q := reroot hp h₂
  have hq_path : ∀ k : Fin L, q (p^[k.1 + 1] ⟨B₂, h₂⟩) = p^[k.1] ⟨B₂, h₂⟩ := fun k => by
    have hne : p^[k.1 + 1] ⟨B₂, h₂⟩ ≠ ⟨B₂, h₂⟩ := fun h => by
      have := tree_iter_inj_le_depth hp ⟨B₂, h₂⟩ (by omega) (Nat.zero_le _) h; omega
    have hex : ∃ j : Fin L, p^[j.1 + 1] ⟨B₂, h₂⟩ = p^[k.1 + 1] ⟨B₂, h₂⟩ := ⟨k, rfl⟩
    unfold q reroot; rw [if_neg hne, dif_pos hex]
    have hkeq : (Classical.choose hex).1 = k.1 := by
      have := tree_iter_inj_le_depth hp ⟨B₂, h₂⟩ (by omega) (by omega) (Classical.choose_spec hex); omega
    rw [hkeq]
  let f : ↥(V.erase B₁) → ↥(V.erase B₂) := fun e =>
    let u : ↥V := ⟨e.1, Finset.mem_of_mem_erase e.2⟩
    if h : ∃ k : Fin L, p^[k.1] ⟨B₂, h₂⟩ = u then
      ⟨(p u).1, Finset.mem_erase.mpr ⟨fun heq => by
        obtain ⟨k, hk⟩ := h
        have h1 : p^[k.1 + 1] ⟨B₂, h₂⟩ = ⟨B₂, h₂⟩ := by
          rw [Function.iterate_succ_apply', hk]; exact Subtype.ext heq
        have := tree_iter_inj_le_depth hp ⟨B₂, h₂⟩ (by omega) (Nat.zero_le _) h1; omega, (p u).2⟩⟩
    else
      ⟨u.1, Finset.mem_erase.mpr ⟨fun heq => by
        have hu2 : u = ⟨B₂, h₂⟩ := Subtype.ext heq
        have hLpos : 0 < L := Nat.pos_of_ne_zero fun h0 =>
          (Finset.mem_erase.mp e.2).1 (congrArg Subtype.val (hu2.trans ((treeDepth_eq_zero_iff hp ⟨B₂, h₂⟩).mp h0)))
        exact h ⟨⟨0, hLpos⟩, hu2.symm⟩, u.2⟩⟩
  symm
  refine Fintype.prod_bijective f ⟨?_, ?_⟩ _ _ fun e => ?_
  · intro e₁ e₂ heq
    set u₁ : ↥V := ⟨e₁.1, Finset.mem_of_mem_erase e₁.2⟩
    set u₂ : ↥V := ⟨e₂.1, Finset.mem_of_mem_erase e₂.2⟩
    have hval := congrArg Subtype.val heq
    dsimp only [f] at hval
    split_ifs at hval with h1 h2 h2
    · obtain ⟨k₁, hk₁⟩ := h1; obtain ⟨k₂, hk₂⟩ := h2
      have hiter : p^[k₁.1 + 1] ⟨B₂, h₂⟩ = p^[k₂.1 + 1] ⟨B₂, h₂⟩ := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hk₁, hk₂]; exact Subtype.ext hval
      have hk := tree_iter_inj_le_depth hp ⟨B₂, h₂⟩ (by omega) (by omega) hiter
      have hu_eq : u₁ = u₂ := hk₁.symm.trans (by rw [show k₁.1 = k₂.1 by omega]; exact hk₂)
      have hval' : e₁.1 = e₂.1 := congrArg (fun x : ↥V => x.1) hu_eq
      exact Subtype.ext hval'
    · exfalso
      obtain ⟨k₁, hk₁⟩ := h1
      have hu2 : u₂ = p^[k₁.1 + 1] ⟨B₂, h₂⟩ := by
        rw [Function.iterate_succ_apply', hk₁]; exact Subtype.ext hval.symm
      by_cases hkL : k₁.1 + 1 = L
      · rw [hkL] at hu2
        exact (Finset.mem_erase.mp e₂.2).1 (congrArg Subtype.val (hu2.trans (treeDepth_spec hp ⟨B₂, h₂⟩)))
      · exact h2 ⟨⟨k₁.1 + 1, by omega⟩, hu2.symm⟩
    · exfalso
      obtain ⟨k₂, hk₂⟩ := h2
      have hu1 : u₁ = p^[k₂.1 + 1] ⟨B₂, h₂⟩ := by
        rw [Function.iterate_succ_apply', hk₂]; exact Subtype.ext hval
      by_cases hkL : k₂.1 + 1 = L
      · rw [hkL] at hu1
        exact (Finset.mem_erase.mp e₁.2).1 (congrArg Subtype.val (hu1.trans (treeDepth_spec hp ⟨B₂, h₂⟩)))
      · exact h1 ⟨⟨k₂.1 + 1, by omega⟩, hu1.symm⟩
    · exact Subtype.ext hval
  · intro e'
    set v : ↥V := ⟨e'.1, Finset.mem_of_mem_erase e'.2⟩
    by_cases hex : ∃ k : Fin L, p^[k.1 + 1] ⟨B₂, h₂⟩ = v
    · obtain ⟨k, hk⟩ := hex
      have hne1 : (p^[k.1] ⟨B₂, h₂⟩).1 ≠ B₁ := fun h =>
        treeDepth_min hp ⟨B₂, h₂⟩ k.2 (Subtype.ext h)
      refine ⟨⟨(p^[k.1] ⟨B₂, h₂⟩).1, Finset.mem_erase.mpr ⟨hne1, (p^[k.1] ⟨B₂, h₂⟩).2⟩⟩, ?_⟩
      apply Subtype.ext
      dsimp only [f]
      rw [dif_pos ⟨k, rfl⟩]
      rw [Function.iterate_succ_apply'] at hk
      exact congrArg (fun x : ↥V => x.1) hk
    · have hne1 : v.1 ≠ B₁ := fun h => by
        have hv1 : v = ⟨B₁, h₁⟩ := Subtype.ext h
        have hLpos : 0 < L := Nat.pos_of_ne_zero fun h0 =>
          (Finset.mem_erase.mp e'.2).1 (congrArg Subtype.val (hv1.trans ((treeDepth_eq_zero_iff hp ⟨B₂, h₂⟩).mp h0).symm))
        exact hex ⟨⟨L - 1, by omega⟩, by rw [show L - 1 + 1 = L by omega, hv1]; exact treeDepth_spec hp ⟨B₂, h₂⟩⟩
      have hnot : ¬ ∃ k : Fin L, p^[k.1] ⟨B₂, h₂⟩ = v := by
        rintro ⟨k, hk⟩
        cases hkv : k.1 with
        | zero => rw [hkv] at hk; exact (Finset.mem_erase.mp e'.2).1 (congrArg Subtype.val hk.symm)
        | succ k' => exact hex ⟨⟨k', by omega⟩, by simpa [hkv] using hk⟩
      refine ⟨⟨v.1, Finset.mem_erase.mpr ⟨hne1, v.2⟩⟩, ?_⟩
      apply Subtype.ext; dsimp only [f]; rw [dif_neg hnot]
  · set u : ↥V := ⟨e.1, Finset.mem_of_mem_erase e.2⟩
    dsimp only [f]
    split_ifs with h
    · obtain ⟨k, hk⟩ := h
      have hpu : (⟨(p u).1, (p u).2⟩ : ↥V) = p^[k.1 + 1] ⟨B₂, h₂⟩ := by
        rw [Function.iterate_succ_apply', hk]
      rw [hpu, hq_path k, hk, hw]
      exact congrArg (w u) hpu
    · have hne2 : u ≠ ⟨B₂, h₂⟩ := fun hu2 => by
        have hLpos : 0 < L := Nat.pos_of_ne_zero fun h0 =>
          (Finset.mem_erase.mp e.2).1 (congrArg Subtype.val (hu2.trans ((treeDepth_eq_zero_iff hp ⟨B₂, h₂⟩).mp h0)))
        exact h ⟨⟨0, hLpos⟩, hu2.symm⟩
      have hnot2 : ¬ ∃ k : Fin L, p^[k.1 + 1] ⟨B₂, h₂⟩ = u := by
        rintro ⟨k, hk⟩
        by_cases hkL : k.1 + 1 = L
        · rw [hkL] at hk; exact (Finset.mem_erase.mp e.2).1 (congrArg Subtype.val (hk.symm.trans (treeDepth_spec hp ⟨B₂, h₂⟩)))
        · exact h ⟨⟨k.1 + 1, by omega⟩, hk⟩
      have hqu : q u = p u := by unfold q reroot; rw [if_neg hne2, dif_neg hnot2]
      exact (congrArg (fun x => w x u) hqu).symm

/-- **Root Independence of Rooted-Tree Sums (`sum_rootedTrees_reroot_eq`):**
for any symmetric edge weight `w`, summing `∏ e, w (p e) e` over `rootedTrees V h₁` equals the
sum over `rootedTrees V h₂`. -/
theorem sum_rootedTrees_reroot_eq {V : Finset (Finset (ℤ × ℤ))} {B₁ B₂ : Finset (ℤ × ℤ)}
    (h₁ : B₁ ∈ V) (h₂ : B₂ ∈ V) (w : ↥V → ↥V → ℝ) (hw : ∀ u v, w u v = w v u) :
    (∑ p ∈ rootedTrees V h₁, ∏ e : ↥(V.erase B₁),
        w (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩) ⟨e.1, Finset.mem_of_mem_erase e.2⟩) =
      ∑ p ∈ rootedTrees V h₂, ∏ e : ↥(V.erase B₂),
        w (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩) ⟨e.1, Finset.mem_of_mem_erase e.2⟩ := by
  refine Finset.sum_bij (fun p hp => reroot (Finset.mem_filter.mp hp).2 h₂) ?_ ?_ ?_ ?_
  · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, reroot_isRootedTree (Finset.mem_filter.mp hp).2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := reroot_involutive (Finset.mem_filter.mp hp₁).2 (h₂ := h₂)
    have h2 := reroot_involutive (Finset.mem_filter.mp hp₂).2 (h₂ := h₂)
    rw [← h1, ← h2]; congr 1
  · intro q hq
    refine ⟨reroot (Finset.mem_filter.mp hq).2 h₁,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, reroot_isRootedTree (Finset.mem_filter.mp hq).2⟩,
      reroot_involutive (Finset.mem_filter.mp hq).2 (h₂ := h₁)⟩
  · intro p hp
    exact (prod_reroot_eq (Finset.mem_filter.mp hp).2 w hw).symm

/-- Along any rooted spanning tree `p` on `toSingletons γ`, the `gridDist` between any two
squares `Δ₁, Δ₂ ∈ γ` is at most `∑ e, (gridDist (p e) e + 2)`. -/
theorem gridDist_le_sum_tree_add_two {γ : Finset (ℤ × ℤ)} {B₀ : Finset (ℤ × ℤ)}
    {hB₀ : B₀ ∈ toSingletons γ} {p : ↥(toSingletons γ) → ↥(toSingletons γ)}
    (hp : IsRootedTree (toSingletons γ) hB₀ p) {Δ₁ Δ₂ : ℤ × ℤ} (h₁ : Δ₁ ∈ γ) (h₂ : Δ₂ ∈ γ) :
    gridDist Δ₁ Δ₂ ≤
      ∑ e : ↥((toSingletons γ).erase B₀),
        (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) + 2) := by
  have hB₁ : ({Δ₁} : Finset (ℤ × ℤ)) ∈ toSingletons γ := Finset.mem_image_of_mem _ h₁
  set q := reroot hp hB₁
  have hq : IsRootedTree (toSingletons γ) hB₁ q := reroot_isRootedTree hp
  have hsum_eq : (∑ e : ↥((toSingletons γ).erase {Δ₁}),
      (gridDist (singSq (q ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
        (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) + 2 : ℝ)) =
      ∑ e : ↥((toSingletons γ).erase B₀),
        (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) + 2 : ℝ) := by
    have hprod := prod_reroot_eq hp (h₂ := hB₁)
      (fun u v => Real.exp (gridDist (singSq u) (singSq v) + 2 : ℝ))
      (fun u v => by rw [gridDist_symm])
    rw [← Real.exp_sum, ← Real.exp_sum] at hprod
    exact Real.exp_injective hprod
  have hsum_nat : (∑ e : ↥((toSingletons γ).erase {Δ₁}),
      (gridDist (singSq (q ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
        (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) + 2)) =
      ∑ e : ↥((toSingletons γ).erase B₀),
        (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) + 2) := by
    exact_mod_cast hsum_eq
  rw [← hsum_nat]
  set u₂ : ↥(toSingletons γ) := ⟨{Δ₂}, Finset.mem_image_of_mem _ h₂⟩
  set L := treeDepth hq u₂
  have hwalk : ∀ k : ℕ, k ≤ L →
      gridDist (singSq (q^[k] u₂)) (singSq u₂) ≤
        ∑ j : Fin k, (gridDist (singSq (q (q^[j.1] u₂))) (singSq (q^[j.1] u₂)) + 2) := fun k => by
    induction k with
    | zero => intro _; simp [gridDist_self]
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc, Function.iterate_succ_apply']
      simp only [Fin.val_castSucc, Fin.val_last]
      have htri := gridDist_triangle_add_two (singSq (q (q^[k] u₂))) (singSq (q^[k] u₂)) (singSq u₂)
      have hih := ih (by omega)
      omega
  have hsing1 : singSq (⟨{Δ₁}, hB₁⟩ : ↥(toSingletons γ)) = Δ₁ := by
    have := singSq_eq_block (⟨{Δ₁}, hB₁⟩ : ↥(toSingletons γ))
    exact (Finset.singleton_injective this).symm
  have hsing2 : singSq u₂ = Δ₂ := by
    have := singSq_eq_block u₂
    exact (Finset.singleton_injective this).symm
  have hwalkL := hwalk L le_rfl
  rw [treeDepth_spec hq u₂, hsing1, hsing2] at hwalkL
  refine hwalkL.trans ?_
  let emb : Fin L → ↥((toSingletons γ).erase {Δ₁}) := fun j =>
    ⟨(q^[j.1] u₂).1, Finset.mem_erase.mpr
      ⟨fun heq => treeDepth_min hq u₂ j.2 (Subtype.ext heq), (q^[j.1] u₂).2⟩⟩
  have hemb_inj : Function.Injective emb := fun a b h => by
    have hval : (q^[a.1] u₂).1 = (q^[b.1] u₂).1 :=
      congrArg (fun x : ↥((toSingletons γ).erase {Δ₁}) => x.1) h
    exact Fin.ext (tree_iter_inj_le_depth hq u₂ (by omega) (by omega) (Subtype.ext hval))
  have hsum_img : (∑ j : Fin L, (gridDist (singSq (q (q^[j.1] u₂))) (singSq (q^[j.1] u₂)) + 2)) =
      ∑ e ∈ Finset.univ.image emb,
        (gridDist (singSq (q ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) + 2) := by
    rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
  rw [hsum_img]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end

end SymmetryPhysics.QFT2D.Phi42D
