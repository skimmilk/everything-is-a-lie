/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.General.TorusWeylBase
import EverythingIsALie.CompactLie.E6.TorusOrthogonality
import EverythingIsALie.CompactLie.E7.WeylGroup

/-!
# Concrete Compact `E₇` Maximal-Torus Weyl Character Orthogonality Engine

Instantiates the unified `CompactWeylData` engine from `CompactTorusWeylBase` for the rank-7
exceptional Lie algebra `E₇` using `CompactE7WeylGroup`:
1. The `126` roots (`63` positive + `63` negative, decomposing under `E₆ × U(1)` as
   `72_0 ⊕ 27_{+2} ⊕ 27̄_{-2}`), with `W(E₇)` invariance and `ℤ₂` center charge `0`.
2. Strict Weyl chamber disjointness for `W(E₇)` (`|W(E₇)| = 2903040`), the `CompactWeylData 7`
   instantiation `e7CompactWeylData`, and all-dominant-weight 7D maximal-torus Weyl alternator
   orthonormality on `T⁷ = [0, 2π]⁷` with Weyl density `|Δ_{E₇}|² / 2903040`.
3. Concrete `E₇` characters `1, 56, 133`, exact Weyl dimensions (`1, 56, 133, 912, 1463, 1539`),
   exact self-duality / reality `star (e7Char56 θ) = e7Char56 θ` (from `-1 ∈ W(E₇)`), Weyl
   alternator identities and tensor decomposition `56 ⊗ 56 = 1 ⊕ 133 ⊕ 1463 ⊕ 1539`, and 7D
   maximal-torus orthonormality with Parseval norm `4` for `56 ⊗ 56`.
-/

namespace EverythingIsALie.CompactLie.E7
open EverythingIsALie.Lie EverythingIsALie.CompactLie.E6
open scoped Matrix BigOperators
noncomputable section

/-! ### 1. Explicit `126` Roots (`63` Positive + `63` Negative) and `W(E₇)` Invariance -/

def e7Roots0List : List (Fin 7 → ℤ) := e6RootsList.map fun a => e7FromE6Q a 0
def e7RootsP2List : List (Fin 7 → ℤ) := e6Weights27List.map fun x => e7FromE6Q x 2
def e7RootsM2List : List (Fin 7 → ℤ) := e6Weights27List.map fun x => e7FromE6Q (-x) (-2)
def e7RootsList : List (Fin 7 → ℤ) := e7Roots0List ++ e7RootsP2List ++ e7RootsM2List
def e7PosRootsList : List (Fin 7 → ℤ) := (e6PosRootsList.map fun a => e7FromE6Q a 0) ++ e7RootsP2List
def e7NegRootsList : List (Fin 7 → ℤ) := (e6NegRootsList.map fun a => e7FromE6Q a 0) ++ e7RootsM2List
def e7Roots : Finset (Fin 7 → ℤ) := e7RootsList.toFinset
def e7PosRoots : Finset (Fin 7 → ℤ) := e7PosRootsList.toFinset
def e7NegRoots : Finset (Fin 7 → ℤ) := e7NegRootsList.toFinset

private lemma e7FromE6Q_inj_left (q : ℤ) : Function.Injective (fun x : Fin 6 → ℤ => e7FromE6Q x q) :=
  fun a b h => by simpa [e7Proj6_e7FromE6Q] using congrArg e7Proj6 h
private lemma e7ChargeQ_roots0 {α : Fin 7 → ℤ} (h : α ∈ e7Roots0List) : e7ChargeQ α = 0 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  exact e7ChargeQ_e7FromE6Q (by rw [(e6_root_and_weight_cards.2.2.2.2.2.2.2.1 a (List.mem_toFinset.mpr ha)).2]; simp)
private lemma e7ChargeQ_rootsP2 {α : Fin 7 → ℤ} (h : α ∈ e7RootsP2List) : e7ChargeQ α = 2 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact e7ChargeQ_e7FromE6Q (by rw [(e6Weights27_props x (List.mem_toFinset.mpr hx)).2]; decide)
private lemma e7ChargeQ_rootsM2 {α : Fin 7 → ℤ} (h : α ∈ e7RootsM2List) : e7ChargeQ α = -2 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact e7ChargeQ_e7FromE6Q (by rw [map_neg, (e6Weights27_props x (List.mem_toFinset.mpr hx)).2]; decide)

lemma e7RootsList_nodup : e7RootsList.Nodup := by
  have h0 : e7Roots0List.Nodup := e6RootsList_nodup.map (e7FromE6Q_inj_left 0)
  have hp : e7RootsP2List.Nodup := e6Weights27List_nodup.map (e7FromE6Q_inj_left 2)
  have hm : e7RootsM2List.Nodup := e6Weights27List_nodup.map fun a b h => neg_inj.mp (e7FromE6Q_inj_left (-2) h)
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h0, hp, fun α hα0 β hβp h => by
    subst h; have := (e7ChargeQ_roots0 hα0).symm.trans (e7ChargeQ_rootsP2 hβp); norm_num at this⟩, hm, fun α hα0p β hβm h => ?_⟩
  subst h
  rcases List.mem_append.mp hα0p with hα0 | hαp
  · have := (e7ChargeQ_roots0 hα0).symm.trans (e7ChargeQ_rootsM2 hβm); norm_num at this
  · have := (e7ChargeQ_rootsP2 hαp).symm.trans (e7ChargeQ_rootsM2 hβm); norm_num at this

lemma e7PosRootsList_nodup : e7PosRootsList.Nodup :=
  List.nodup_append.mpr ⟨(e6RootsList_nodup.filter _).map (e7FromE6Q_inj_left 0),
    e6Weights27List_nodup.map (e7FromE6Q_inj_left 2), fun α h1 β h2 h => by
      subst h; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
      have h0 := e7ChargeQ_roots0 (List.mem_map_of_mem (List.mem_filter.mp ha).1)
      have := h0.symm.trans (e7ChargeQ_rootsP2 h2); norm_num at this⟩

lemma e7NegRootsList_nodup : e7NegRootsList.Nodup :=
  List.nodup_append.mpr ⟨(e6RootsList_nodup.filter _).map (e7FromE6Q_inj_left 0),
    e6Weights27List_nodup.map fun a b h => neg_inj.mp (e7FromE6Q_inj_left (-2) h), fun α h1 β h2 h => by
      subst h; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
      have h0 := e7ChargeQ_roots0 (List.mem_map_of_mem (List.mem_filter.mp ha).1)
      have := h0.symm.trans (e7ChargeQ_rootsM2 h2); norm_num at this⟩

theorem e7_root_and_weight_cards :
    e7Roots.card = 126 ∧ e7PosRoots.card = 63 ∧ e7NegRoots.card = 63 ∧
    Disjoint e7PosRoots e7NegRoots ∧ e7PosRoots ∪ e7NegRoots = e7Roots ∧
    e7Weights56.card = 56 ∧
    (∀ α ∈ e7Roots, α ⬝ᵥ (e7Gram *ᵥ α) = 4 ∧ e7CenterCharge α = 0) ∧
    (∀ μ ∈ e7Weights56, μ ⬝ᵥ (e7Gram *ᵥ μ) = 3 ∧ e7CenterCharge μ = 1) ∧
    (∀ α ∈ e7PosRoots, ∀ i : Fin 7, 0 ≤ (e7Gram *ᵥ α) i) ∧
    (∀ α ∈ e7NegRoots, ∀ i : Fin 7, (e7Gram *ᵥ α) i ≤ 0) := by
  have hlR6 : e6RootsList.length = 72 := by rw [← List.toFinset_card_of_nodup e6RootsList_nodup]; exact e6_root_and_weight_cards.1
  have hlP6 : e6PosRootsList.length = 36 := by rw [e6PosRootsList, ← List.toFinset_card_of_nodup (e6RootsList_nodup.filter _)]; exact e6_root_and_weight_cards.2.1
  have hlN6 : e6NegRootsList.length = 36 := by rw [e6NegRootsList, ← List.toFinset_card_of_nodup (e6RootsList_nodup.filter _)]; exact e6_root_and_weight_cards.2.2.1
  have hl27 : e6Weights27List.length = 27 := by rw [← List.toFinset_card_of_nodup e6Weights27List_nodup]; exact card_e6Weights27
  have hR : e7Roots.card = 126 := by
    rw [e7Roots, List.toFinset_card_of_nodup e7RootsList_nodup, e7RootsList, e7Roots0List, e7RootsP2List, e7RootsM2List]
    simp [hlR6, hl27]
  have hP : e7PosRoots.card = 63 := by
    rw [e7PosRoots, List.toFinset_card_of_nodup e7PosRootsList_nodup, e7PosRootsList, e7RootsP2List]
    simp [hlP6, hl27]
  have hN : e7NegRoots.card = 63 := by
    rw [e7NegRoots, List.toFinset_card_of_nodup e7NegRootsList_nodup, e7NegRootsList, e7RootsM2List]
    simp [hlN6, hl27]
  have hRp : ∀ α ∈ e7Roots, α ⬝ᵥ (e7Gram *ᵥ α) = 4 ∧ e7CenterCharge α = 0 := fun α hα => by
    have hnorm : α ⬝ᵥ (e7Gram *ᵥ α) = 4 := by
      have hsc := e7Gram_schur α α
      rw [e7Roots, List.mem_toFinset, e7RootsList] at hα
      rcases List.mem_append.mp hα with h0p | hm
      · rcases List.mem_append.mp h0p with h0 | hp
        · have hq := e7ChargeQ_roots0 h0
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h0
          have ha6 := (e6_root_and_weight_cards.2.2.2.2.2.2.2.1 a (List.mem_toFinset.mpr ha)).1
          rw [hq, e7Proj6_e7FromE6Q, ha6] at hsc; linarith
        · have hq := e7ChargeQ_rootsP2 hp
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
          have hx4 := (e6Weights27_props x (List.mem_toFinset.mpr hx)).1
          rw [hq, e7Proj6_e7FromE6Q, hx4] at hsc; linarith
      · have hq := e7ChargeQ_rootsM2 hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        have hx4 := (e6Weights27_props x (List.mem_toFinset.mpr hx)).1
        rw [hq, e7Proj6_e7FromE6Q, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hx4] at hsc; linarith
    exact ⟨hnorm, by rw [e7CenterCharge_eq_gram, hnorm]; decide⟩
  have hdisj : Disjoint e7PosRoots e7NegRoots := Finset.disjoint_left.mpr fun α hPa hNa => by
    rw [e7PosRoots, List.mem_toFinset, e7PosRootsList] at hPa
    rw [e7NegRoots, List.mem_toFinset, e7NegRootsList] at hNa
    rcases List.mem_append.mp hPa with hp0 | hp2 <;> rcases List.mem_append.mp hNa with hn0 | hn2
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp0; obtain ⟨b, hb, hab⟩ := List.mem_map.mp hn0
      have rfl_ab : b = a := e7FromE6Q_inj_left 0 hab; subst rfl_ab
      exact Finset.disjoint_left.mp e6_root_and_weight_cards.2.2.2.1 (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp0
      have := (e7ChargeQ_roots0 (List.mem_map_of_mem (List.mem_filter.mp ha).1)).symm.trans (e7ChargeQ_rootsM2 hn2); norm_num at this
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn0
      have := (e7ChargeQ_rootsP2 hp2).symm.trans (e7ChargeQ_roots0 (List.mem_map_of_mem (List.mem_filter.mp hb).1)); norm_num at this
    · have := (e7ChargeQ_rootsP2 hp2).symm.trans (e7ChargeQ_rootsM2 hn2); norm_num at this
  have hunion : e7PosRoots ∪ e7NegRoots = e7Roots := by
    ext α; simp only [Finset.mem_union, e7PosRoots, e7NegRoots, e7Roots, List.mem_toFinset, e7PosRootsList, e7NegRootsList, e7RootsList, e7Roots0List, List.mem_append, List.mem_map]
    constructor
    · rintro ((⟨a, ha, rfl⟩ | h) | (⟨a, ha, rfl⟩ | h))
      · exact Or.inl (Or.inl ⟨a, (List.mem_filter.mp ha).1, rfl⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl ⟨a, (List.mem_filter.mp ha).1, rfl⟩)
      · exact Or.inr h
    · rintro ((⟨a, ha, rfl⟩ | h) | h)
      · have hmem : a ∈ e6PosRoots ∪ e6NegRoots := by rw [e6_root_and_weight_cards.2.2.2.2.1]; exact List.mem_toFinset.mpr ha
        rcases Finset.mem_union.mp hmem with hp | hn
        · exact Or.inl (Or.inl ⟨a, List.mem_toFinset.mp hp, rfl⟩)
        · exact Or.inr (Or.inl ⟨a, List.mem_toFinset.mp hn, rfl⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  have hpos_ge : ∀ α ∈ e7PosRoots, ∀ i : Fin 7, 0 ≤ (e7Gram *ᵥ α) i := fun α hα => by
    rw [e7PosRoots, List.mem_toFinset, e7PosRootsList] at hα
    rcases List.mem_append.mp hα with h0 | hp
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h0
      exact (show ∀ x ∈ e6PosRootsList, ∀ i : Fin 7, 0 ≤ (e7Gram *ᵥ e7FromE6Q x 0) i by decide) a ha
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      exact (show ∀ y ∈ e6Weights27List, ∀ i : Fin 7, 0 ≤ (e7Gram *ᵥ e7FromE6Q y 2) i by decide) x hx
  have hneg_le : ∀ α ∈ e7NegRoots, ∀ i : Fin 7, (e7Gram *ᵥ α) i ≤ 0 := fun α hα => by
    rw [e7NegRoots, List.mem_toFinset, e7NegRootsList] at hα
    rcases List.mem_append.mp hα with h0 | hm
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h0
      exact (show ∀ x ∈ e6NegRootsList, ∀ i : Fin 7, (e7Gram *ᵥ e7FromE6Q x 0) i ≤ 0 by decide) a ha
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact (show ∀ y ∈ e6Weights27List, ∀ i : Fin 7, (e7Gram *ᵥ e7FromE6Q (-y) (-2)) i ≤ 0 by decide) x hx
  exact ⟨hR, hP, hN, hdisj, hunion, card_e7Weights56, hRp, e7Weights56_props, hpos_ge, hneg_le⟩

private lemma e6Key_inj : Function.Injective e6Key := fun a b h => by
  simp only [e6Key, Prod.mk.injEq] at h; ext i; fin_cases i <;> simp [h]

private def e7D5RootU (i j : Fin 5) (bi bj : Bool) : Fin 6 → ℤ :=
  Fin.lastCases 0 (fun k => if k = i then (if bi then -2 else 2) else if k = j then (if bj then -2 else 2) else 0)

private lemma e6_mem_roots_of_norm6_z0 {c : Fin 6 → ℤ} (hn : c ⬝ᵥ (e6Gram *ᵥ c) = 6) (hz : e6CenterCharge c = 0) :
    c ∈ e6Roots := by
  have hu := isE6U_e6ToU c; have hzu : ((e6ToU c 5 : ℤ) : ZMod 3) = 0 := (e6CenterCharge_eq_u5 c).symm.trans hz
  have h24 : e6UDot (e6ToU c) (e6ToU c) = 24 := by rw [e6UDot_e6ToU, hn]; norm_num
  have hu5 : e6ToU c 5 = -3 ∨ e6ToU c 5 = 0 ∨ e6ToU c 5 = 3 := by
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hzu
    have hle : e6ToU c 5 * e6ToU c 5 ≤ 24 := by
      unfold e6UDot at h24; nlinarith [mul_self_nonneg (e6ToU c 0), mul_self_nonneg (e6ToU c 1), mul_self_nonneg (e6ToU c 2), mul_self_nonneg (e6ToU c 3), mul_self_nonneg (e6ToU c 4)]
    have hb : -4 ≤ e6ToU c 5 ∧ e6ToU c 5 ≤ 4 := ⟨by by_contra; nlinarith, by by_contra; nlinarith⟩; omega
  rw [(e6ToC_e6ToU c).symm, e6Roots, List.mem_toFinset, ← List.mem_map_of_injective e6Key_inj]
  rcases hu5 with h5 | h5 | h5
  · obtain ⟨ε, hε, heq⟩ := e6_odd_spinor_mem hu (-3) h5 (by unfold e6UDot at h24; rw [h5] at h24; linarith) true false (by decide)
    have heq' : e6ToU c = ![if ε 0 then 1 else -1, if ε 1 then 1 else -1, if ε 2 then 1 else -1, if ε 3 then 1 else -1, if ε 4 then 1 else -1, -3] := by
      rw [heq]; ext i; refine Fin.lastCases rfl (fun k => ?_) i; simp only [Fin.lastCases_castSucc]; fin_cases k <;> simp
    rw [heq']
    exact (show ∀ δ ∈ e6EvenBools5, e6Key (e6ToC ![if δ 0 then 1 else -1, if δ 1 then 1 else -1, if δ 2 then 1 else -1, if δ 3 then 1 else -1, if δ 4 then 1 else -1, -3]) ∈ e6RootsList.map e6Key by decide) ε hε
  · obtain ⟨hev, hSc⟩ := e6_even_support hu 2 (Or.inr rfl) (by unfold e6UDot at h24; rw [h5] at h24; push_cast; linarith)
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hSc
    obtain ⟨p, q, hpq, hSpq⟩ : ∃ p q : Fin 5, p.1 < q.1 ∧ (Finset.univ.filter fun k : Fin 5 => e6ToU c k.castSucc ≠ 0) = {p, q} := by
      rcases lt_or_gt_of_ne hab with h | h; exact ⟨a, b, h, hSab⟩; exact ⟨b, a, h, by rw [hSab, Finset.pair_comm]⟩
    have hu_eq : e6ToU c = e7D5RootU p q (decide (e6ToU c p.castSucc = -2)) (decide (e6ToU c q.castSucc = -2)) := by
      ext i; refine Fin.lastCases h5 (fun k => ?_) i; simp only [e7D5RootU, Fin.lastCases_castSucc]
      by_cases hkp : k = p
      · subst hkp; have hkS : k ∈ Finset.univ.filter (fun m : Fin 5 => e6ToU c m.castSucc ≠ 0) := by rw [hSpq]; exact Finset.mem_insert_self k {q}
        have hne := (Finset.mem_filter.mp hkS).2; rcases hev k with h | h | h; simp [h]; exact absurd h hne; simp [h]
      · by_cases hkq : k = q
        · subst hkq; have hkS : k ∈ Finset.univ.filter (fun m : Fin 5 => e6ToU c m.castSucc ≠ 0) := by rw [hSpq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
          have hne := (Finset.mem_filter.mp hkS).2; rcases hev k with h | h | h; simp [hkp, h]; exact absurd h hne; simp [hkp, h]
        · have hk0 : e6ToU c k.castSucc = 0 := by by_contra hne; have : k ∈ Finset.univ.filter (fun m : Fin 5 => e6ToU c m.castSucc ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩; rw [hSpq] at this; simp [hkp, hkq] at this
          simp [hkp, hkq, hk0]
    rw [hu_eq]
    exact (show ∀ i j : Fin 5, i.1 < j.1 → ∀ bi bj : Bool, e6Key (e6ToC (e7D5RootU i j bi bj)) ∈ e6RootsList.map e6Key by decide) p q hpq _ _
  · obtain ⟨ε, hε, heq⟩ := e6_odd_spinor_mem hu 3 h5 (by unfold e6UDot at h24; rw [h5] at h24; linarith) false false (by decide)
    have heq' : e6ToU c = ![if ε 0 then -1 else 1, if ε 1 then -1 else 1, if ε 2 then -1 else 1, if ε 3 then -1 else 1, if ε 4 then -1 else 1, 3] := by
      rw [heq]; ext i; refine Fin.lastCases rfl (fun k => ?_) i; simp only [Fin.lastCases_castSucc]; fin_cases k <;> simp
    rw [heq']
    exact (show ∀ δ ∈ e6EvenBools5, e6Key (e6ToC ![if δ 0 then -1 else 1, if δ 1 then -1 else 1, if δ 2 then -1 else 1, if δ 3 then -1 else 1, if δ 4 then -1 else 1, 3]) ∈ e6RootsList.map e6Key by decide) ε hε

/-- Every vector `c ∈ P(E₇)` of Gram norm `4` lies in `e7Roots`. -/
lemma e7_mem_roots_of_norm4 {c : Fin 7 → ℤ} (hn : c ⬝ᵥ (e7Gram *ᵥ c) = 4) : c ∈ e7Roots := by
  have hsc := e7Gram_schur c c; rw [hn] at hsc
  have hnn := (e6Gram_pos_def (e7Proj6 c)).1
  have hq : e7ChargeQ c = -2 ∨ e7ChargeQ c = 0 ∨ e7ChargeQ c = 2 := by
    have hle : e7ChargeQ c * e7ChargeQ c ≤ 12 := by linarith
    have hb : -3 ≤ e7ChargeQ c ∧ e7ChargeQ c ≤ 3 := ⟨by by_contra; nlinarith, by by_contra; nlinarith⟩
    have hev : e7ChargeQ c * e7ChargeQ c % 2 = 0 := by omega
    rcases (show e7ChargeQ c = -3 ∨ e7ChargeQ c = -2 ∨ e7ChargeQ c = -1 ∨ e7ChargeQ c = 0 ∨ e7ChargeQ c = 1 ∨ e7ChargeQ c = 2 ∨ e7ChargeQ c = 3 by omega) with h | h | h | h | h | h | h <;> simp [h] at hev ⊢
  rw [← e7FromE6Q_proj_charge c, e7Roots, List.mem_toFinset, e7RootsList]
  rcases hq with hq | hq | hq
  · have hx4 : (-e7Proj6 c) ⬝ᵥ (e6Gram *ᵥ (-e7Proj6 c)) = 4 := by
      rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]; rw [hq] at hsc; linarith
    have hz1 : e6CenterCharge (-e7Proj6 c) = 1 := by
      rw [map_neg]; have hm := e7ChargeQ_mod3 c; rw [hq] at hm; exact hm.symm.trans (by decide)
    have hmem := List.mem_toFinset.mp (e6_mem_weights27_of_norm4_z1 hx4 hz1)
    rw [hq, show e7FromE6Q (e7Proj6 c) (-2) = e7FromE6Q (-(-e7Proj6 c)) (-2) by simp]
    exact List.mem_append_right _ (List.mem_map_of_mem hmem)
  · have hx6 : e7Proj6 c ⬝ᵥ (e6Gram *ᵥ e7Proj6 c) = 6 := by rw [hq] at hsc; linarith
    have hz0 : e6CenterCharge (e7Proj6 c) = 0 := by
      have hm := e7ChargeQ_mod3 c; rw [hq] at hm; exact neg_inj.mp (hm.symm.trans (by decide))
    have hmem := List.mem_toFinset.mp (e6_mem_roots_of_norm6_z0 hx6 hz0)
    rw [hq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hmem))
  · have hx4 : e7Proj6 c ⬝ᵥ (e6Gram *ᵥ e7Proj6 c) = 4 := by rw [hq] at hsc; linarith
    have hz1 : e6CenterCharge (e7Proj6 c) = 1 := by
      have hm := e7ChargeQ_mod3 c; rw [hq] at hm; exact neg_inj.mp (hm.symm.trans (by decide))
    have hmem := List.mem_toFinset.mp (e6_mem_weights27_of_norm4_z1 hx4 hz1)
    rw [hq]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hmem))

lemma e7Weyl_mem_roots (M : E7Weyl) {α : Fin 7 → ℤ} (hα : α ∈ e7Roots) : M • α ∈ e7Roots :=
  e7_mem_roots_of_norm4 (by rw [e7Gram_smul_dot, (e7_root_and_weight_cards.2.2.2.2.2.2.1 α hα).1])

/-! ### 2. Strict Weyl Chamber Disjointness and `CompactWeylData 7` Instantiation for `E₇` -/

/-- **Chamber Disjointness for `W(E₇)` (`|W(E₇)| = 2903040`):** strictly dominant weights lie in
pairwise disjoint `W(E₇)`-orbits with trivial stabilizer (reduced cleanly to `e6_chamber_disjoint`). -/
theorem e7_chamber_disjoint (c₁ c₂ : Fin 7 → ℤ)
    (hc₁ : ∀ i : Fin 7, 0 < e7SimpleCoroots i ⬝ᵥ c₁) (hc₂ : ∀ i : Fin 7, 0 < e7SimpleCoroots i ⬝ᵥ c₂)
    (M : E7Weyl) (hM : M.val *ᵥ c₁ = c₂) : c₁ = c₂ ∧ M = 1 := by
  have hp₁ (i : Fin 7) : 0 < c₁ i := by simpa [e7SimpleCoroots] using hc₁ i
  have hp₂ (i : Fin 7) : 0 < c₂ i := by simpa [e7SimpleCoroots] using hc₂ i
  have hle (x y : Fin 7 → ℤ) (N : E7Weyl) (hx : ∀ i : Fin 7, 0 < x i) (hN : N • x = y) :
      y ⬝ᵥ (e7Gram *ᵥ e7Omega6) ≤ x ⬝ᵥ (e7Gram *ᵥ e7Omega6) ∧
        (y ⬝ᵥ (e7Gram *ᵥ e7Omega6) = x ⬝ᵥ (e7Gram *ᵥ e7Omega6) → N⁻¹ • e7Omega6 = e7Omega6) := by
    have hdot : y ⬝ᵥ (e7Gram *ᵥ e7Omega6) = x ⬝ᵥ (e7Gram *ᵥ (N⁻¹ • e7Omega6)) := by
      rw [← hN, ← smul_inv_smul N e7Omega6, e7Gram_smul_dot]; rw [smul_inv_smul]
    have hmem : N⁻¹ • e7Omega6 ∈ e7Weights56 := e7Weyl_mem_weights56 N⁻¹ (List.mem_toFinset.mpr (by decide))
    have hcone : ∀ r ∈ e7Weights56List, r = e7Omega6 ∨
        ((∀ i : Fin 7, 0 ≤ (e7Gram *ᵥ (e7Omega6 - r)) i) ∧ ∃ j : Fin 7, 0 < (e7Gram *ᵥ (e7Omega6 - r)) j) := by decide
    rcases hcone _ (List.mem_toFinset.mp hmem) with heq | ⟨hnn, j, hj⟩
    · rw [heq] at hdot; exact ⟨le_of_eq hdot, fun _ => heq⟩
    · have hdiff : x ⬝ᵥ (e7Gram *ᵥ e7Omega6) - y ⬝ᵥ (e7Gram *ᵥ e7Omega6) = x ⬝ᵥ (e7Gram *ᵥ (e7Omega6 - N⁻¹ • e7Omega6)) := by
        rw [hdot, Matrix.mulVec_sub, dotProduct_sub]
      have hpos : 0 < x ⬝ᵥ (e7Gram *ᵥ (e7Omega6 - N⁻¹ • e7Omega6)) :=
        Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hx i)) (hnn i)) ⟨j, Finset.mem_univ j, mul_pos (hx j) hj⟩
      exact ⟨by linarith, fun he => absurd he (by linarith)⟩
  have h12 := hle c₁ c₂ M hp₁ hM; have h21 := hle c₂ c₁ M⁻¹ hp₂ (by rw [← hM]; exact inv_smul_smul M c₁)
  have hfix : M • e7Omega6 = e7Omega6 := by simpa [smul_inv_smul] using (congrArg (M • ·) (h12.2 (le_antisymm h12.1 h21.1))).symm
  obtain ⟨A, rfl⟩ := e7Weyl_eq_stab_of_fix_omega6 hfix
  have hA6 : A.val *ᵥ e7Proj6 c₁ = e7Proj6 c₂ := by
    have h := congrArg e7Proj6 hM; change e7Proj6 ((e7Stab A) • c₁) = e7Proj6 c₂ at h
    rwa [e7Stab_smul, e7Proj6_stabAct] at h
  have hA1 : A = 1 := (e6_chamber_disjoint (e7Proj6 c₁) (e7Proj6 c₂)
    (fun i => by simpa [e6SimpleCoroots, e7Proj6] using hp₁ i.castSucc)
    (fun i => by simpa [e6SimpleCoroots, e7Proj6] using hp₂ i.castSucc) A hA6).2
  subst hA1
  have hM1 : e7Stab (1 : E6Weyl) = 1 := E7Weyl.ext <| by
    ext i j
    have hcol : (e7Stab (1 : E6Weyl)) • (Pi.single j (1 : ℤ) : Fin 7 → ℤ) = Pi.single j 1 :=
      e7Proj6_chargeQ_injective (by rw [e7Stab_smul, e7Proj6_stabAct, one_smul]) (by rw [e7Stab_smul, e7ChargeQ_stabAct])
    have hi : ((e7Stab (1 : E6Weyl)).val *ᵥ Pi.single j (1 : ℤ)) i = (Pi.single j (1 : ℤ) : Fin 7 → ℤ) i := congrFun hcol i
    change (e7Stab (1 : E6Weyl)).val i j = (1 : Matrix (Fin 7) (Fin 7) ℤ) i j
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hi
  rw [hM1] at hM; exact ⟨by simpa [show (1 : E7Weyl).val = 1 from rfl] using hM, hM1⟩

/-- **Concrete Rank-7 Exceptional Compact `E₇` Weyl Data (`|W(E₇)| = 2903040`).** -/
def e7CompactWeylData : CompactWeylData 7 where
  W := E7Weyl; action := e7MulAction; smul_add := fun M a b => Matrix.mulVec_add M.val a b
  sign := e7WeylSign; simpleCoroots := e7SimpleCoroots; chamber_disjoint := e7_chamber_disjoint

/-- **All-Dominant-Weight 7D `E₇` Maximal-Torus Weyl Alternator Orthonormality (`|W(E₇)| = 2903040`).** -/
theorem e7_all_dominant_torus_orthogonality (lam mu : Fin 7 → ℕ) :
    ((1 : ℂ) / ((2903040 : ℂ) * (2 * Real.pi : ℂ) ^ 7)) *
      torusIntegral 7 (fun θ => weylAlt e7CompactWeylData (fun i => (lam i : ℤ) + 1) θ *
        star (weylAlt e7CompactWeylData (fun i => (mu i : ℤ) + 1) θ)) = if lam = mu then 1 else 0 := by
  have hs (ν : Fin 7 → ℕ) : e7CompactWeylData.IsStrictDom (fun i => (ν i : ℤ) + 1) := fun i => by
    simp only [e7CompactWeylData, e7SimpleCoroots, single_dotProduct, one_mul]; omega
  have h := compact_weylAlt_orthogonality e7CompactWeylData (hs lam) (hs mu)
  rw [show Fintype.card e7CompactWeylData.W = 2903040 from card_e7Weyl] at h
  have hiff : (fun i : Fin 7 => (lam i : ℤ) + 1) = (fun i : Fin 7 => (mu i : ℤ) + 1) ↔ lam = mu :=
    ⟨fun heq => funext fun i => by have := congrFun heq i; omega, fun heq => by rw [heq]⟩
  simpa [hiff] using h

/-! ### 3. Concrete `E₇` Characters (`1, 56, 133`), Weyl Dimensions, Reality, and `56 ⊗ 56` Decomposition -/

def e7Rho : Fin 7 → ℤ := ![1, 1, 1, 1, 1, 1, 1]
def e7Shift56 : Fin 7 → ℤ := ![1, 1, 1, 1, 1, 1, 2]
def e7Shift133 : Fin 7 → ℤ := ![2, 1, 1, 1, 1, 1, 1]
def e7Shift912 : Fin 7 → ℤ := ![1, 2, 1, 1, 1, 1, 1]
def e7Shift1463 : Fin 7 → ℤ := ![1, 1, 1, 1, 1, 1, 3]
def e7Shift1539 : Fin 7 → ℤ := ![1, 1, 1, 1, 1, 2, 1]

def e7WeylDenom (θ : Fin 7 → ℝ) : ℂ := weylAlt e7CompactWeylData e7Rho θ
def e7CharTriv (_ : Fin 7 → ℝ) : ℂ := 1
def e7Char56 (θ : Fin 7 → ℝ) : ℂ := ∑ μ ∈ e7Weights56, torusChar 7 μ θ
def e7Char133 (θ : Fin 7 → ℝ) : ℂ := 7 + ∑ α ∈ e7Roots, torusChar 7 α θ

/-- Exact Weyl dimension formula `∏_{α ∈ Φ⁺} ⟨λ + ρ, α⟩ / ⟨ρ, α⟩` for `E₇`. -/
def e7WeylDim (lam : Fin 7 → ℕ) : ℕ :=
  ((e7PosRootsList.map fun α => ((fun i => (lam i : ℤ) + 1) ⬝ᵥ (e7Gram *ᵥ α)) / 2).prod /
   (e7PosRootsList.map fun α => (e7Rho ⬝ᵥ (e7Gram *ᵥ α)) / 2).prod).toNat

theorem e7_char_dims_and_weylDims :
    (e7CharTriv 0 = 1 ∧ e7Char56 0 = 56 ∧ e7Char133 0 = 133) ∧
    (e7WeylDim ![0, 0, 0, 0, 0, 0, 0] = 1 ∧ e7WeylDim ![0, 0, 0, 0, 0, 0, 1] = 56 ∧
     e7WeylDim ![1, 0, 0, 0, 0, 0, 0] = 133 ∧ e7WeylDim ![0, 1, 0, 0, 0, 0, 0] = 912 ∧
     e7WeylDim ![0, 0, 0, 0, 0, 0, 2] = 1463 ∧ e7WeylDim ![0, 0, 0, 0, 0, 1, 0] = 1539) ∧
    (∑ α ∈ e7PosRoots, α = (2 : ℤ) • e7Rho) := by
  have h56 : ∑ μ ∈ e7Weights56, torusChar 7 μ 0 = 56 := by simp [torusChar_zero_angle, card_e7Weights56]
  have hr : ∑ α ∈ e7Roots, torusChar 7 α 0 = 126 := by simp [torusChar_zero_angle, e7_root_and_weight_cards.1]
  have hsum : ∑ α ∈ e7PosRoots, α = (2 : ℤ) • e7Rho := by
    rw [e7PosRoots, List.sum_toFinset _ e7PosRootsList_nodup, List.map_id', e7PosRootsList, List.sum_append,
      show (e6PosRootsList.map fun a => e7FromE6Q a 0).sum = ![2, 2, 2, 2, 2, 2, -16] by decide,
      show e7RootsP2List.sum = ![0, 0, 0, 0, 0, 0, 18] by decide]; decide
  have hdim (lam : Fin 7 → ℕ) : e7WeylDim lam =
      (((e6PosRootsList.map fun a => ((fun i => (lam i : ℤ) + 1) ⬝ᵥ (e7Gram *ᵥ e7FromE6Q a 0)) / 2).prod *
        (e6Weights27List.map fun x => ((fun i => (lam i : ℤ) + 1) ⬝ᵥ (e7Gram *ᵥ e7FromE6Q x 2)) / 2).prod) /
       ((e6PosRootsList.map fun a => (e7Rho ⬝ᵥ (e7Gram *ᵥ e7FromE6Q a 0)) / 2).prod *
        (e6Weights27List.map fun x => (e7Rho ⬝ᵥ (e7Gram *ᵥ e7FromE6Q x 2)) / 2).prod)).toNat := by
    simp only [e7WeylDim, e7PosRootsList, e7RootsP2List, List.map_append, List.prod_append, List.map_map]; rfl
  exact ⟨⟨rfl, h56, by simp [e7Char133, hr]; norm_num⟩,
    ⟨by rw [hdim]; decide, by rw [hdim]; decide, by rw [hdim]; decide,
     by rw [hdim]; decide, by rw [hdim]; decide, by rw [hdim]; decide⟩, hsum⟩

/-- **Self-Duality / Reality of `E₇` Characters:** because `-1 ∈ W(E₇)`, both `e7Weights56` and
`e7Roots` are closed under negation, so `e7Char56` and `e7Char133` are strictly real on `T⁷`. -/
theorem e7_char_self_dual :
    e7Weights56.image (-·) = e7Weights56 ∧ e7Roots.image (-·) = e7Roots ∧
    ∀ θ : Fin 7 → ℝ, star (e7Char56 θ) = e7Char56 θ ∧ star (e7Char133 θ) = e7Char133 θ := by
  have himg (S : Finset (Fin 7 → ℤ)) (hneg : ∀ μ ∈ S, -μ ∈ S) : S.image (-·) = S := by
    ext y; simp only [Finset.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hneg x hx, fun hy => ⟨-y, hneg y hy, neg_neg y⟩⟩
  have h56_img : e7Weights56.image (-·) = e7Weights56 :=
    himg e7Weights56 fun μ hμ => by simpa [e7NegOne_smul] using e7Weyl_mem_weights56 e7NegOne hμ
  have hR_img : e7Roots.image (-·) = e7Roots :=
    himg e7Roots fun α hα => by simpa [e7NegOne_smul] using e7Weyl_mem_roots e7NegOne hα
  refine ⟨h56_img, hR_img, fun θ => ⟨?_, ?_⟩⟩
  · unfold e7Char56; rw [star_sum]; simp_rw [star_torusChar]
    rw [← Finset.sum_image (f := fun μ => torusChar 7 μ θ) (fun _ _ _ _ h => neg_injective h), h56_img]
  · unfold e7Char133; rw [star_add, star_sum]; simp_rw [star_torusChar]
    rw [← Finset.sum_image (f := fun α => torusChar 7 α θ) (fun _ _ _ _ h => neg_injective h), hR_img]; simp

private def e7OnWall (c : Fin 7 → ℤ) : Bool := decide (∃ i : Fin 7, c i = 0)
private lemma e7Alt_zero_of_wall (c : Fin 7 → ℤ) (h : e7OnWall c = true) (θ : Fin 7 → ℝ) : weylAlt e7CompactWeylData c θ = 0 := by
  obtain ⟨k, hk⟩ := of_decide_eq_true h
  refine weylAlt_eq_zero_of_odd_fix e7CompactWeylData (w := e7Refl k) ?_ (e7Refl_sign k) θ
  change (e7Refl k) • c = c; rw [e7Refl_mulVec, hk, zero_smul, sub_zero]
private lemma e7Alt_neg_of_refl (k : Fin 7) {c d : Fin 7 → ℤ} (h : (e7Refl k) • c = d) (θ : Fin 7 → ℝ) :
    weylAlt e7CompactWeylData d θ = -weylAlt e7CompactWeylData c θ := by
  have hs := weylAlt_smul e7CompactWeylData (e7Refl k) c θ
  change weylAlt e7CompactWeylData ((e7Refl k) • c) θ = ((e7WeylSign (e7Refl k) : ℤ) : ℂ) * weylAlt e7CompactWeylData c θ at hs
  rw [h, e7Refl_sign k] at hs; simpa using hs
private lemma e7_list_sum_filter (L : List (Fin 7 → ℤ)) (s : Fin 7 → ℤ) (θ : Fin 7 → ℝ) :
    (L.map fun c => weylAlt e7CompactWeylData (s + c) θ).sum =
      ((L.filter fun c => !e7OnWall (s + c)).map fun c => weylAlt e7CompactWeylData (s + c) θ).sum := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]; cases hw : e7OnWall (s + a); simp; simp [e7Alt_zero_of_wall (s + a) hw θ]

/-- **Exact `E₇` Weyl Alternator Identities (`1, 56, 133`, and `56 ⊗ 56 = 1 ⊕ 133 ⊕ 1463 ⊕ 1539`).** -/
theorem e7_weylAlt_identities (θ : Fin 7 → ℝ) :
    e7WeylDenom θ * e7CharTriv θ = weylAlt e7CompactWeylData e7Rho θ ∧
    e7WeylDenom θ * e7Char56 θ = weylAlt e7CompactWeylData e7Shift56 θ ∧
    e7WeylDenom θ * e7Char133 θ = weylAlt e7CompactWeylData e7Shift133 θ ∧
    e7WeylDenom θ * (e7Char56 θ * e7Char56 θ) =
      weylAlt e7CompactWeylData e7Rho θ + weylAlt e7CompactWeylData e7Shift133 θ +
      weylAlt e7CompactWeylData e7Shift1463 θ + weylAlt e7CompactWeylData e7Shift1539 θ := by
  have hmul (L : List (Fin 7 → ℤ)) (hnd : L.Nodup) (hinv : ∀ w : E7Weyl, ∀ μ ∈ L.toFinset, w • μ ∈ L.toFinset) (s : Fin 7 → ℤ) :
      weylAlt e7CompactWeylData s θ * (∑ c ∈ L.toFinset, torusChar 7 c θ) =
        ((L.filter fun c => !e7OnWall (s + c)).map fun c => weylAlt e7CompactWeylData (s + c) θ).sum := by
    rw [show weylAlt e7CompactWeylData s θ * (∑ c ∈ L.toFinset, torusChar 7 c θ) = ∑ c ∈ L.toFinset, weylAlt e7CompactWeylData (s + c) θ by
      simpa using weylAlt_mul_invariant_char e7CompactWeylData s L.toFinset (fun _ => 1) hinv (fun _ _ _ => rfl) θ,
      List.sum_toFinset _ hnd, e7_list_sum_filter]
  have hmul56 (s : Fin 7 → ℤ) := hmul e7Weights56List e7Weights56List_nodup (fun w _ h => e7Weyl_mem_weights56 w h) s
  have hmulR (s : Fin 7 → ℤ) := hmul e7RootsList e7RootsList_nodup (fun w _ h => e7Weyl_mem_roots w h) s
  have h56 : e7WeylDenom θ * e7Char56 θ = weylAlt e7CompactWeylData e7Shift56 θ := by
    rw [e7WeylDenom, e7Char56, e7Weights56, hmul56, show e7Weights56List.filter (fun c => !e7OnWall (e7Rho + c)) = [![0, 0, 0, 0, 0, 0, 1]] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show e7Rho + ![0, 0, 0, 0, 0, 0, 1] = e7Shift56 by decide]
  have h133 : e7WeylDenom θ * e7Char133 θ = weylAlt e7CompactWeylData e7Shift133 θ := by
    rw [e7WeylDenom, e7Char133, mul_add, e7Roots, hmulR,
      show e7RootsList.filter (fun c => !e7OnWall (e7Rho + c)) =
        [![1, 0, -2, 1, 0, 0, 0], ![0, -2, 0, 1, 0, 0, 0], ![0, 1, 1, -2, 1, 0, 0],
         ![0, 0, 0, 1, -2, 1, 0], ![0, 0, 0, 0, 1, -2, 1], ![-2, 0, 1, 0, 0, 0, 0],
         ![1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, -2]] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show e7Rho + ![1, 0, 0, 0, 0, 0, 0] = e7Shift133 by decide,
      e7Alt_neg_of_refl 2 (c := e7Rho) (d := e7Rho + ![1, 0, -2, 1, 0, 0, 0]) (by rw [e7Refl_mulVec]; decide) θ,
      e7Alt_neg_of_refl 1 (c := e7Rho) (d := e7Rho + ![0, -2, 0, 1, 0, 0, 0]) (by rw [e7Refl_mulVec]; decide) θ,
      e7Alt_neg_of_refl 3 (c := e7Rho) (d := e7Rho + ![0, 1, 1, -2, 1, 0, 0]) (by rw [e7Refl_mulVec]; decide) θ,
      e7Alt_neg_of_refl 4 (c := e7Rho) (d := e7Rho + ![0, 0, 0, 1, -2, 1, 0]) (by rw [e7Refl_mulVec]; decide) θ,
      e7Alt_neg_of_refl 5 (c := e7Rho) (d := e7Rho + ![0, 0, 0, 0, 1, -2, 1]) (by rw [e7Refl_mulVec]; decide) θ,
      e7Alt_neg_of_refl 0 (c := e7Rho) (d := e7Rho + ![-2, 0, 1, 0, 0, 0, 0]) (by rw [e7Refl_mulVec]; decide) θ,
      e7Alt_neg_of_refl 6 (c := e7Rho) (d := e7Rho + ![0, 0, 0, 0, 0, 1, -2]) (by rw [e7Refl_mulVec]; decide) θ]; ring
  have h56_56 : e7WeylDenom θ * (e7Char56 θ * e7Char56 θ) =
      weylAlt e7CompactWeylData e7Rho θ + weylAlt e7CompactWeylData e7Shift133 θ +
      weylAlt e7CompactWeylData e7Shift1463 θ + weylAlt e7CompactWeylData e7Shift1539 θ := by
    rw [← mul_assoc, h56, e7Char56, e7Weights56, hmul56,
      show e7Weights56List.filter (fun c => !e7OnWall (e7Shift56 + c)) =
        [![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 1, -1], ![1, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, -1]] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show e7Shift56 + ![0, 0, 0, 0, 0, 0, 1] = e7Shift1463 by decide,
      show e7Shift56 + ![0, 0, 0, 0, 0, 1, -1] = e7Shift1539 by decide,
      show e7Shift56 + ![1, 0, 0, 0, 0, 0, -1] = e7Shift133 by decide,
      show e7Shift56 + ![0, 0, 0, 0, 0, 0, -1] = e7Rho by decide]; ring
  exact ⟨by simp [e7CharTriv, e7WeylDenom], h56, h133, h56_56⟩

/-- **7D `E₇` Maximal-Torus Character Orthonormality with Weyl Density `|Δ_{E₇}|² / 2903040`.** -/
theorem e7_weylInner_orthonormal :
    let D := e7CompactWeylData; let Δ := e7WeylDenom
    weylInner D Δ e7CharTriv e7CharTriv = 1 ∧ weylInner D Δ e7Char56 e7Char56 = 1 ∧
    weylInner D Δ e7Char133 e7Char133 = 1 ∧
    weylInner D Δ e7CharTriv e7Char56 = 0 ∧ weylInner D Δ e7CharTriv e7Char133 = 0 ∧
    weylInner D Δ e7Char56 e7Char133 = 0 ∧
    weylInner D Δ (fun θ => e7Char56 θ * e7Char56 θ) e7CharTriv = 1 ∧
    weylInner D Δ (fun θ => e7Char56 θ * e7Char56 θ) e7Char133 = 1 ∧
    weylInner D Δ (fun θ => e7Char56 θ * e7Char56 θ) (fun θ => e7Char56 θ * e7Char56 θ) = 4 := by
  have hdom : ∀ s ∈ ([e7Rho, e7Shift56, e7Shift133, e7Shift1463, e7Shift1539] : List (Fin 7 → ℤ)),
      e7CompactWeylData.IsStrictDom s := fun s hs i => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> decide
  have hR := hdom e7Rho (by simp); have h56 := hdom e7Shift56 (by simp); have h133 := hdom e7Shift133 (by simp)
  let sA : Fin 4 → (Fin 7 → ℤ) := ![e7Rho, e7Shift133, e7Shift1463, e7Shift1539]
  have hsA : ∀ k ∈ (Finset.univ : Finset (Fin 4)), e7CompactWeylData.IsStrictDom (sA k) := fun k _ => by fin_cases k <;> exact hdom _ (by simp [sA])
  have hAinj : ∀ k₁ ∈ (Finset.univ : Finset (Fin 4)), ∀ k₂ ∈ (Finset.univ : Finset (Fin 4)), sA k₁ = sA k₂ → k₁ = k₂ :=
    fun k₁ _ k₂ _ h => by fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact absurd h (by decide)
  have hdecA (θ : Fin 7 → ℝ) : e7WeylDenom θ * (e7Char56 θ * e7Char56 θ) = ∑ k ∈ (Finset.univ : Finset (Fin 4)), (1 : ℂ) * weylAlt e7CompactWeylData (sA k) θ := by
    rw [(e7_weylAlt_identities θ).2.2.2]; simp [Fin.sum_univ_four, sA]
  refine ⟨by simpa using compact_weylInner_orthogonality e7CompactWeylData hR hR (fun θ => (e7_weylAlt_identities θ).1) (fun θ => (e7_weylAlt_identities θ).1),
    by simpa using compact_weylInner_orthogonality e7CompactWeylData h56 h56 (fun θ => (e7_weylAlt_identities θ).2.1) (fun θ => (e7_weylAlt_identities θ).2.1),
    by simpa using compact_weylInner_orthogonality e7CompactWeylData h133 h133 (fun θ => (e7_weylAlt_identities θ).2.2.1) (fun θ => (e7_weylAlt_identities θ).2.2.1),
    by simpa [show e7Rho ≠ e7Shift56 by decide] using compact_weylInner_orthogonality e7CompactWeylData hR h56 (fun θ => (e7_weylAlt_identities θ).1) (fun θ => (e7_weylAlt_identities θ).2.1),
    by simpa [show e7Rho ≠ e7Shift133 by decide] using compact_weylInner_orthogonality e7CompactWeylData hR h133 (fun θ => (e7_weylAlt_identities θ).1) (fun θ => (e7_weylAlt_identities θ).2.2.1),
    by simpa [show e7Shift56 ≠ e7Shift133 by decide] using compact_weylInner_orthogonality e7CompactWeylData h56 h133 (fun θ => (e7_weylAlt_identities θ).2.1) (fun θ => (e7_weylAlt_identities θ).2.2.1),
    by rw [compact_weylInner_decomp_multiplicity e7CompactWeylData Finset.univ (fun _ => 1) sA hsA hR hdecA (fun θ => (e7_weylAlt_identities θ).1), Fin.sum_univ_four]
       simp [sA, show e7Shift133 ≠ e7Rho by decide, show e7Shift1463 ≠ e7Rho by decide, show e7Shift1539 ≠ e7Rho by decide],
    by rw [compact_weylInner_decomp_multiplicity e7CompactWeylData Finset.univ (fun _ => 1) sA hsA h133 hdecA (fun θ => (e7_weylAlt_identities θ).2.2.1), Fin.sum_univ_four]
       simp [sA, show e7Rho ≠ e7Shift133 by decide, show e7Shift1463 ≠ e7Shift133 by decide, show e7Shift1539 ≠ e7Shift133 by decide],
    by rw [compact_weylInner_decomp_norm_sq e7CompactWeylData Finset.univ (fun _ => 1) sA hsA hAinj hdecA]; norm_num⟩

/-- Master summary theorem for rank-7 exceptional compact `E₇` maximal-torus Weyl character orthogonality. -/
theorem compact_e7_torus_orthogonality_master :
    Fintype.card e7CompactWeylData.W = 2903040 ∧ e7Cartan = CartanMatrix.E₇ ∧
    Nonempty (((Fin 7 → ℤ) ⧸ e7RootLattice) ≃+ ZMod 2) ∧
    (∃ M : E7Weyl, M.val = -1) ∧
    (e7Roots.card = 126 ∧ e7PosRoots.card = 63 ∧ e7Weights56.card = 56) ∧
    (∀ lam mu : Fin 7 → ℕ,
      ((1 : ℂ) / ((2903040 : ℂ) * (2 * Real.pi : ℂ) ^ 7)) *
        torusIntegral 7 (fun θ => weylAlt e7CompactWeylData (fun i => (lam i : ℤ) + 1) θ *
          star (weylAlt e7CompactWeylData (fun i => (mu i : ℤ) + 1) θ)) = if lam = mu then 1 else 0) ∧
    (e7CharTriv 0 = 1 ∧ e7Char56 0 = 56 ∧ e7Char133 0 = 133) ∧
    (∀ θ : Fin 7 → ℝ, star (e7Char56 θ) = e7Char56 θ) ∧
    (weylInner e7CompactWeylData e7WeylDenom e7CharTriv e7CharTriv = 1 ∧
     weylInner e7CompactWeylData e7WeylDenom e7Char56 e7Char56 = 1 ∧
     weylInner e7CompactWeylData e7WeylDenom e7Char133 e7Char133 = 1 ∧
     weylInner e7CompactWeylData e7WeylDenom e7Char56 e7Char133 = 0 ∧
     weylInner e7CompactWeylData e7WeylDenom (fun θ => e7Char56 θ * e7Char56 θ) e7CharTriv = 1 ∧
     weylInner e7CompactWeylData e7WeylDenom (fun θ => e7Char56 θ * e7Char56 θ) e7Char133 = 1 ∧
     weylInner e7CompactWeylData e7WeylDenom (fun θ => e7Char56 θ * e7Char56 θ) (fun θ => e7Char56 θ * e7Char56 θ) = 4) :=
  ⟨card_e7Weyl, e7Cartan_eq_mathlib, ⟨e7CenterEquiv⟩, e7_neg_one_mem_weyl,
    ⟨e7_root_and_weight_cards.1, e7_root_and_weight_cards.2.1, card_e7Weights56⟩,
    e7_all_dominant_torus_orthogonality, e7_char_dims_and_weylDims.1,
    fun θ => (e7_char_self_dual.2.2 θ).1,
    ⟨e7_weylInner_orthonormal.1, e7_weylInner_orthonormal.2.1, e7_weylInner_orthonormal.2.2.1,
     e7_weylInner_orthonormal.2.2.2.2.2.1, e7_weylInner_orthonormal.2.2.2.2.2.2.1,
     e7_weylInner_orthonormal.2.2.2.2.2.2.2.1, e7_weylInner_orthonormal.2.2.2.2.2.2.2.2⟩⟩

end
end EverythingIsALie.CompactLie.E7
