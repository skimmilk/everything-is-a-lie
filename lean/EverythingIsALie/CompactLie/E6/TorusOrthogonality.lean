/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.General.TorusWeylBase
import EverythingIsALie.CompactLie.E6.WeylGroup

/-!
# Concrete Compact `E₆` Maximal-Torus Weyl Character Orthogonality Engine

Instantiates the unified `CompactWeylData` engine from `CompactTorusWeylBase` for the rank-6
exceptional Lie algebra `E₆` using `CompactE6WeylGroup`:
1. The `72` roots (`36` positive + `36` negative) and `27̄` antifundamental weight system, with
   `W(E₆)` invariance and `ℤ₃` center charges.
2. Strict Weyl chamber disjointness for `W(E₆)` (`|W(E₆)| = 51840`), the `CompactWeylData 6`
   instantiation `e6CompactWeylData`, and all-dominant-weight 6D maximal-torus Weyl alternator
   orthonormality on `T⁶ = [0, 2π]⁶` with Weyl density `|Δ_{E₆}|² / 51840`.
3. Concrete `E₆` characters `1, 27, 27̄, 78`, exact Weyl dimensions (`1, 27, 27, 78, 351, 351',
   650`), Weyl alternator identities and tensor decompositions `27 ⊗ 27̄ = 1 ⊕ 78 ⊕ 650` and
   `27 ⊗ 27 = 27̄ ⊕ 351 ⊕ 351'`, 6D maximal-torus orthonormality, and the charge-conjugation
   outer automorphism swapping `27 ↔ 27̄` and negating `e6CenterCharge`.
-/

namespace EverythingIsALie.CompactLie.E6
open EverythingIsALie.Lie
open scoped Matrix BigOperators
noncomputable section

private lemma strictMono_perm_eq_one_e6 {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : StrictMono π) : π = 1 := by
  have hge (e : Equiv.Perm (Fin n)) (he : StrictMono e) : ∀ (m : ℕ) (hm : m < n), m ≤ (e ⟨m, hm⟩).1 := fun m => by
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk; have := ih (by omega)
      have : (e ⟨k, by omega⟩).1 < (e ⟨k + 1, hk⟩).1 := he (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k); omega
  have hsym : StrictMono π.symm := fun _ _ hab => by by_contra h; exact not_lt.mpr (hπ.monotone (not_lt.mp h)) (by simpa using hab)
  exact Equiv.ext fun i => Fin.ext (Nat.le_antisymm (by simpa using hge π.symm hsym (π i).1 (π i).2) (hge π hπ i.1 i.2))

/-! ### 1. Explicit `72` Roots (`36` Positive + `36` Negative), `27̄` Weights, and `W(E₆)` Invariance -/

private def e6D5RootU (i j : Fin 5) (bi bj : Bool) : Fin 6 → ℤ :=
  Fin.lastCases 0 (fun k => if k = i then (if bi then -2 else 2) else if k = j then (if bj then -2 else 2) else 0)
private def e6RootsUList : List (Fin 6 → ℤ) :=
  ((List.finRange 5).flatMap fun i => (List.finRange 5).flatMap fun j =>
    if i.1 < j.1 then ([false, true] : List Bool).flatMap fun bi => ([false, true] : List Bool).map fun bj => e6D5RootU i j bi bj else []) ++
  (e6EvenBools5.flatMap fun ε =>
    [Fin.lastCases 3 (fun k => if ε k then -1 else 1), Fin.lastCases (-3) (fun k => if ε k then 1 else -1)])
def e6RootsList : List (Fin 6 → ℤ) := e6RootsUList.map e6ToC
def e6PosRootsList : List (Fin 6 → ℤ) := e6RootsList.filter fun c => decide (∀ i : Fin 6, 0 ≤ (e6Gram *ᵥ c) i)
def e6NegRootsList : List (Fin 6 → ℤ) := e6RootsList.filter fun c => decide (∀ i : Fin 6, (e6Gram *ᵥ c) i ≤ 0)
def e6Weights27BarList : List (Fin 6 → ℤ) := e6Weights27List.map (-·)
def e6Roots : Finset (Fin 6 → ℤ) := e6RootsList.toFinset
def e6PosRoots : Finset (Fin 6 → ℤ) := e6PosRootsList.toFinset
def e6NegRoots : Finset (Fin 6 → ℤ) := e6NegRootsList.toFinset
def e6Weights27Bar : Finset (Fin 6 → ℤ) := e6Weights27BarList.toFinset

lemma e6Weights27BarList_nodup : e6Weights27BarList.Nodup := List.Nodup.of_map e6Key (by decide : (e6Weights27BarList.map e6Key).Nodup)
lemma e6RootsList_nodup : e6RootsList.Nodup := List.Nodup.of_map e6Key (by decide : (e6RootsList.map e6Key).Nodup)

theorem e6_root_and_weight_cards :
    e6Roots.card = 72 ∧ e6PosRoots.card = 36 ∧ e6NegRoots.card = 36 ∧
    Disjoint e6PosRoots e6NegRoots ∧ e6PosRoots ∪ e6NegRoots = e6Roots ∧
    e6Weights27.card = 27 ∧ e6Weights27Bar.card = 27 ∧
    (∀ α ∈ e6Roots, α ⬝ᵥ (e6Gram *ᵥ α) = 6 ∧ e6CenterCharge α = 0) ∧
    (∀ μ ∈ e6Weights27, μ ⬝ᵥ (e6Gram *ᵥ μ) = 4 ∧ e6CenterCharge μ = 1) ∧
    (∀ μ ∈ e6Weights27Bar, μ ⬝ᵥ (e6Gram *ᵥ μ) = 4 ∧ e6CenterCharge μ = 2) := by
  have hR : e6Roots.card = 72 := by rw [e6Roots, List.toFinset_card_of_nodup e6RootsList_nodup]; decide
  have hP : e6PosRoots.card = 36 := by rw [e6PosRoots, e6PosRootsList, List.toFinset_card_of_nodup (e6RootsList_nodup.filter _)]; decide
  have hN : e6NegRoots.card = 36 := by rw [e6NegRoots, e6NegRootsList, List.toFinset_card_of_nodup (e6RootsList_nodup.filter _)]; decide
  have h27b : e6Weights27Bar.card = 27 := by rw [e6Weights27Bar, List.toFinset_card_of_nodup e6Weights27BarList_nodup]; decide
  have hRp : ∀ α ∈ e6RootsList, α ⬝ᵥ (e6Gram *ᵥ α) = 6 ∧ e6CenterCharge α = 0 := by decide
  have h27bp : ∀ μ ∈ e6Weights27BarList, μ ⬝ᵥ (e6Gram *ᵥ μ) = 4 ∧ e6CenterCharge μ = 2 := by decide
  have hdisj : Disjoint e6PosRoots e6NegRoots := Finset.disjoint_left.mpr fun α hPa hNa => by
    have hPm := List.mem_filter.mp (List.mem_toFinset.mp hPa); have hNm := List.mem_filter.mp (List.mem_toFinset.mp hNa)
    have h0 : e6Gram *ᵥ α = 0 := funext fun i => le_antisymm (of_decide_eq_true hNm.2 i) (of_decide_eq_true hPm.2 i)
    have h6 := (hRp α hPm.1).1; rw [h0, dotProduct_zero] at h6; norm_num at h6
  have hunion : e6PosRoots ∪ e6NegRoots = e6Roots := by
    ext α; simp only [Finset.mem_union, e6PosRoots, e6NegRoots, e6Roots, List.mem_toFinset, e6PosRootsList, e6NegRootsList, List.mem_filter, decide_eq_true_eq]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h => ?_⟩
    rcases (show ∀ x ∈ e6RootsList, (∀ i : Fin 6, 0 ≤ (e6Gram *ᵥ x) i) ∨ (∀ i : Fin 6, (e6Gram *ᵥ x) i ≤ 0) by decide) α h with hp | hn
    exacts [Or.inl ⟨h, hp⟩, Or.inr ⟨h, hn⟩]
  exact ⟨hR, hP, hN, hdisj, hunion, card_e6Weights27, h27b, fun α h => hRp α (List.mem_toFinset.mp h),
    e6Weights27_props, fun μ h => h27bp μ (List.mem_toFinset.mp h)⟩

private lemma e6_mem_roots_of_norm24_z0 {c : Fin 6 → ℤ} (hn : e6UDot (e6ToU c) (e6ToU c) = 24) (hz : e6CenterCharge c = 0) :
    c ∈ e6Roots := by
  have hu := isE6U_e6ToU c; have hzu : ((e6ToU c 5 : ℤ) : ZMod 3) = 0 := (e6CenterCharge_eq_u5 c).symm.trans hz
  have hu5 : e6ToU c 5 = -3 ∨ e6ToU c 5 = 0 ∨ e6ToU c 5 = 3 := by
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hzu
    have hle : e6ToU c 5 * e6ToU c 5 ≤ 24 := by unfold e6UDot at hn; nlinarith [mul_self_nonneg (e6ToU c 0), mul_self_nonneg (e6ToU c 1), mul_self_nonneg (e6ToU c 2), mul_self_nonneg (e6ToU c 3), mul_self_nonneg (e6ToU c 4)]
    have hb : -4 ≤ e6ToU c 5 ∧ e6ToU c 5 ≤ 4 := ⟨by by_contra; nlinarith, by by_contra; nlinarith⟩; omega
  rw [(e6ToC_e6ToU c).symm, e6Roots, List.mem_toFinset, e6RootsList]; refine List.mem_map_of_mem (f := e6ToC) ?_
  rcases hu5 with h5 | h5 | h5
  · obtain ⟨ε, hε, heq⟩ := e6_odd_spinor_mem hu (-3) h5 (by unfold e6UDot at hn; rw [h5] at hn; linarith) true false (by decide)
    rw [heq]; refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨ε, hε, List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl ?_))⟩)
    ext i; refine Fin.lastCases rfl (fun k => by simp) i
  · obtain ⟨hev, hSc⟩ := e6_even_support hu 2 (Or.inr rfl) (by unfold e6UDot at hn; rw [h5] at hn; push_cast; linarith)
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hSc
    obtain ⟨p, q, hpq, hSpq⟩ : ∃ p q : Fin 5, p.1 < q.1 ∧ (Finset.univ.filter fun k : Fin 5 => e6ToU c k.castSucc ≠ 0) = {p, q} := by
      rcases lt_or_gt_of_ne hab with h | h; exact ⟨a, b, h, hSab⟩; exact ⟨b, a, h, by rw [hSab, Finset.pair_comm]⟩
    have hu_eq : e6ToU c = e6D5RootU p q (decide (e6ToU c p.castSucc = -2)) (decide (e6ToU c q.castSucc = -2)) := by
      ext i; refine Fin.lastCases h5 (fun k => ?_) i; simp only [e6D5RootU, Fin.lastCases_castSucc]
      by_cases hkp : k = p
      · subst hkp; have hkS : k ∈ Finset.univ.filter (fun m : Fin 5 => e6ToU c m.castSucc ≠ 0) := by rw [hSpq]; exact Finset.mem_insert_self k {q}
        have hne := (Finset.mem_filter.mp hkS).2; rcases hev k with h | h | h; simp [h]; exact absurd h hne; simp [h]
      · by_cases hkq : k = q
        · subst hkq; have hkS : k ∈ Finset.univ.filter (fun m : Fin 5 => e6ToU c m.castSucc ≠ 0) := by rw [hSpq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
          have hne := (Finset.mem_filter.mp hkS).2; rcases hev k with h | h | h; simp [hkp, h]; exact absurd h hne; simp [hkp, h]
        · have hk0 : e6ToU c k.castSucc = 0 := by by_contra hne; have : k ∈ Finset.univ.filter (fun m : Fin 5 => e6ToU c m.castSucc ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩; rw [hSpq] at this; simp [hkp, hkq] at this
          simp [hkp, hkq, hk0]
    rw [hu_eq]; refine List.mem_append_left _ ?_; simp only [List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨p, q, by rw [if_pos hpq]; simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]; exact ⟨_, by cases decide (e6ToU c p.castSucc = -2) <;> simp, _, by cases decide (e6ToU c q.castSucc = -2) <;> simp, rfl⟩⟩
  · obtain ⟨ε, hε, heq⟩ := e6_odd_spinor_mem hu 3 h5 (by unfold e6UDot at hn; rw [h5] at hn; linarith) false false (by decide)
    rw [heq]; refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨ε, hε, List.mem_cons.mpr (Or.inl ?_)⟩)
    ext i; refine Fin.lastCases rfl (fun k => by simp) i

lemma e6Weyl_mem_weights27Bar (M : E6Weyl) {μ : Fin 6 → ℤ} (hμ : μ ∈ e6Weights27Bar) : M • μ ∈ e6Weights27Bar := by
  have h1 : M • (-μ) ∈ e6Weights27 := e6Weyl_mem_weights27 M (List.mem_toFinset.mpr ((show ∀ x ∈ e6Weights27BarList, -x ∈ e6Weights27List by decide) μ (List.mem_toFinset.mp hμ)))
  rw [show M • μ = -(M • (-μ)) from by change M.val *ᵥ μ = -(M.val *ᵥ (-μ)); rw [Matrix.mulVec_neg, neg_neg]]
  exact List.mem_toFinset.mpr ((show ∀ x ∈ e6Weights27List, -x ∈ e6Weights27BarList by decide) _ (List.mem_toFinset.mp h1))
lemma e6Weyl_mem_roots (M : E6Weyl) {α : Fin 6 → ℤ} (hα : α ∈ e6Roots) : M • α ∈ e6Roots :=
  e6_mem_roots_of_norm24_z0 (by rw [e6UDot_smul, e6UDot_e6ToU, (e6_root_and_weight_cards.2.2.2.2.2.2.2.1 α hα).1]; norm_num)
    ((e6Weyl_center_mulVec M α).trans (e6_root_and_weight_cards.2.2.2.2.2.2.2.1 α hα).2)

/-! ### 2. Strict Weyl Chamber Disjointness and `CompactWeylData 6` Instantiation for `E₆` -/

/-- **Chamber Disjointness for `W(E₆)` (`|W(E₆)| = 51840`):** strictly dominant weights lie in pairwise
disjoint `W(E₆)`-orbits with trivial stabilizer. -/
theorem e6_chamber_disjoint (c₁ c₂ : Fin 6 → ℤ)
    (hc₁ : ∀ i : Fin 6, 0 < e6SimpleCoroots i ⬝ᵥ c₁) (hc₂ : ∀ i : Fin 6, 0 < e6SimpleCoroots i ⬝ᵥ c₂)
    (M : E6Weyl) (hM : M.val *ᵥ c₁ = c₂) : c₁ = c₂ ∧ M = 1 := by
  have hp₁ (i : Fin 6) : 0 < c₁ i := by simpa [e6SimpleCoroots] using hc₁ i
  have hp₂ (i : Fin 6) : 0 < c₂ i := by simpa [e6SimpleCoroots] using hc₂ i
  have hle (x y : Fin 6 → ℤ) (N : E6Weyl) (hx : ∀ i : Fin 6, 0 < x i) (hN : N • x = y) :
      y ⬝ᵥ (e6Gram *ᵥ e6Omega0) ≤ x ⬝ᵥ (e6Gram *ᵥ e6Omega0) ∧
        (y ⬝ᵥ (e6Gram *ᵥ e6Omega0) = x ⬝ᵥ (e6Gram *ᵥ e6Omega0) → N⁻¹ • e6Omega0 = e6Omega0) := by
    have hdot : y ⬝ᵥ (e6Gram *ᵥ e6Omega0) = x ⬝ᵥ (e6Gram *ᵥ (N⁻¹ • e6Omega0)) := by
      rw [← hN, ← smul_inv_smul N e6Omega0, e6Gram_smul_dot]; rw [smul_inv_smul]
    have hmem : N⁻¹ • e6Omega0 ∈ e6Weights27 := e6Weyl_mem_weights27 N⁻¹ (List.mem_toFinset.mpr (by decide))
    have hcone : ∀ r ∈ e6Weights27List, r = e6Omega0 ∨
        ((∀ i : Fin 6, 0 ≤ (e6Gram *ᵥ (e6Omega0 - r)) i) ∧ ∃ j : Fin 6, 0 < (e6Gram *ᵥ (e6Omega0 - r)) j) := by decide
    rcases hcone _ (List.mem_toFinset.mp hmem) with heq | ⟨hnn, j, hj⟩
    · rw [heq] at hdot; exact ⟨le_of_eq hdot, fun _ => heq⟩
    · have hdiff : x ⬝ᵥ (e6Gram *ᵥ e6Omega0) - y ⬝ᵥ (e6Gram *ᵥ e6Omega0) = x ⬝ᵥ (e6Gram *ᵥ (e6Omega0 - N⁻¹ • e6Omega0)) := by
        rw [hdot, Matrix.mulVec_sub, dotProduct_sub]
      have hpos : 0 < x ⬝ᵥ (e6Gram *ᵥ (e6Omega0 - N⁻¹ • e6Omega0)) :=
        Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hx i)) (hnn i)) ⟨j, Finset.mem_univ j, mul_pos (hx j) hj⟩
      exact ⟨by linarith, fun he => absurd he (by linarith)⟩
  have h12 := hle c₁ c₂ M hp₁ hM; have h21 := hle c₂ c₁ M⁻¹ hp₂ (by rw [← hM]; exact inv_smul_smul M c₁)
  have hfix : M • e6Omega0 = e6Omega0 := by simpa [smul_inv_smul] using (congrArg (M • ·) (h12.2 (le_antisymm h12.1 h21.1))).symm
  obtain ⟨w, rfl⟩ := e6Weyl_eq_stab_of_fix_omega0 hfix
  rcases w with ⟨⟨σ, ε⟩, hε⟩
  have hrel (k : Fin 5) : (if ε k then (-1 : ℤ) else 1) * e6ToU c₁ (σ.symm k).castSucc = e6ToU c₂ k.castSucc := by
    have h := congrFun (congrArg e6ToU hM) k.castSucc
    change e6ToU (e6StabMat ⟨(σ, ε), hε⟩ *ᵥ c₁) k.castSucc = e6ToU c₂ k.castSucc at h
    rw [e6ToU_stabMat] at h; simpa [e6UStabAct] using h
  have habs_mono (c : Fin 6 → ℤ) (hc : ∀ i, 0 < c i) : StrictMono (fun k : Fin 5 => |e6ToU c k.castSucc|) := fun a b hab => by
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3; have h4 := hc 4; have h5 := hc 5
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | (simp [e6ToU]; conv_rhs => rw [abs_of_pos (by omega)]
         rw [abs_lt]; constructor <;> omega)
  have hσ : σ = 1 := Equiv.symm_bijective.injective <| strictMono_perm_eq_one_e6 fun a b hab =>
    (habs_mono c₁ hp₁).lt_iff_lt.mp <| by
      have ha := congrArg abs (hrel a); have hb := congrArg abs (hrel b)
      have h1a : |e6ToU c₁ (σ.symm a).castSucc| = |e6ToU c₂ a.castSucc| := by cases h : ε a <;> simp [h] at ha <;> exact ha
      have h1b : |e6ToU c₁ (σ.symm b).castSucc| = |e6ToU c₂ b.castSucc| := by cases h : ε b <;> simp [h] at hb <;> exact hb
      rw [h1a, h1b]; exact habs_mono c₂ hp₂ hab
  subst hσ
  have hpos_succ (c : Fin 6 → ℤ) (hc : ∀ i, 0 < c i) (j : Fin 4) : 0 < e6ToU c j.succ.castSucc := by
    have h1 := hc 1; have h2 := hc 2; have h3 := hc 3; have h4 := hc 4; have h5 := hc 5
    fin_cases j <;> simp [e6ToU] <;> omega
  have hε_succ (j : Fin 4) : ε j.succ = false := by
    have h := hrel j.succ; rw [show (1 : Equiv.Perm (Fin 5)).symm j.succ = j.succ from rfl] at h
    have hp1 : 0 < e6ToU c₁ j.succ.castSucc := hpos_succ c₁ hp₁ j
    have hp2 : 0 < e6ToU c₂ j.succ.castSucc := hpos_succ c₂ hp₂ j
    cases hεj : ε j.succ
    · rfl
    · rw [hεj, if_pos rfl] at h; omega
  have hε0 : ε 0 = false := by
    cases h0 : ε 0; rfl
    exfalso
    have hfilt : (Finset.univ.filter fun k : Fin 5 => ε k = true) = {0} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Fin.cases (by simp [h0]) (fun j => by simp [hε_succ j]) k
    rw [hfilt, Finset.card_singleton] at hε; exact Nat.not_even_one hε
  have hε_all : ε = fun _ => false := funext fun k => Fin.cases hε0 hε_succ k
  have hM1 : e6Stab ⟨(1, ε), hε⟩ = 1 := by
    subst hε_all; apply E6Weyl.ext; ext i j
    change e6StabMat ⟨(1, fun _ => false), _⟩ i j = (1 : Matrix (Fin 6) (Fin 6) ℤ) i j
    have hcol : e6StabMat ⟨(1, fun _ => false), hε⟩ *ᵥ Pi.single j 1 = Pi.single j 1 := e6ToU_injective <| by
      rw [e6ToU_stabMat]; ext k; refine Fin.lastCases rfl (fun m => by simp [e6UStabAct, show (1 : Equiv.Perm (Fin 5)).symm m = m from rfl]) k
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using congrFun hcol i
  rw [hM1] at hM; exact ⟨by simpa [show (1 : E6Weyl).val = 1 from rfl] using hM, hM1⟩

/-- **Concrete Rank-6 Exceptional Compact `E₆` Weyl Data (`|W(E₆)| = 51840`).** -/
def e6CompactWeylData : CompactWeylData 6 where
  W := E6Weyl; action := e6MulAction; smul_add := fun M a b => Matrix.mulVec_add M.val a b
  sign := e6WeylSign; simpleCoroots := e6SimpleCoroots; chamber_disjoint := e6_chamber_disjoint

/-- **All-Dominant-Weight 6D `E₆` Maximal-Torus Weyl Alternator Orthonormality (`|W(E₆)| = 51840`).** -/
theorem e6_all_dominant_torus_orthogonality (lam mu : Fin 6 → ℕ) :
    ((1 : ℂ) / ((51840 : ℂ) * (2 * Real.pi : ℂ) ^ 6)) *
      torusIntegral 6 (fun θ => weylAlt e6CompactWeylData (fun i => (lam i : ℤ) + 1) θ *
        star (weylAlt e6CompactWeylData (fun i => (mu i : ℤ) + 1) θ)) = if lam = mu then 1 else 0 := by
  have hs (ν : Fin 6 → ℕ) : e6CompactWeylData.IsStrictDom (fun i => (ν i : ℤ) + 1) := fun i => by
    simp only [e6CompactWeylData, e6SimpleCoroots, single_dotProduct, one_mul]; omega
  have h := compact_weylAlt_orthogonality e6CompactWeylData (hs lam) (hs mu)
  rw [show Fintype.card e6CompactWeylData.W = 51840 from card_e6Weyl] at h
  have hiff : (fun i : Fin 6 => (lam i : ℤ) + 1) = (fun i : Fin 6 => (mu i : ℤ) + 1) ↔ lam = mu :=
    ⟨fun heq => funext fun i => by have := congrFun heq i; omega, fun heq => by rw [heq]⟩
  simpa [hiff] using h

/-! ### 3. Concrete `E₆` Characters (`1, 27, 27̄, 78`), Weyl Dimensions, Tensor Rules, & Charge Conjugation -/

def e6Rho : Fin 6 → ℤ := ![1, 1, 1, 1, 1, 1]
def e6Shift27 : Fin 6 → ℤ := ![2, 1, 1, 1, 1, 1]
def e6Shift27Bar : Fin 6 → ℤ := ![1, 1, 1, 1, 1, 2]
def e6Shift78 : Fin 6 → ℤ := ![1, 2, 1, 1, 1, 1]
def e6Shift351 : Fin 6 → ℤ := ![1, 1, 2, 1, 1, 1]
def e6Shift351' : Fin 6 → ℤ := ![3, 1, 1, 1, 1, 1]
def e6Shift650 : Fin 6 → ℤ := ![2, 1, 1, 1, 1, 2]

def e6WeylDenom (θ : Fin 6 → ℝ) : ℂ := weylAlt e6CompactWeylData e6Rho θ
def e6CharTriv (_ : Fin 6 → ℝ) : ℂ := 1
def e6Char27 (θ : Fin 6 → ℝ) : ℂ := ∑ μ ∈ e6Weights27, torusChar 6 μ θ
def e6Char27Bar (θ : Fin 6 → ℝ) : ℂ := ∑ μ ∈ e6Weights27Bar, torusChar 6 μ θ
def e6Char78 (θ : Fin 6 → ℝ) : ℂ := 6 + ∑ α ∈ e6Roots, torusChar 6 α θ

/-- Exact Weyl dimension formula `∏_{α ∈ Φ⁺} ⟨λ + ρ, α⟩ / ⟨ρ, α⟩` for `E₆`. -/
def e6WeylDim (lam : Fin 6 → ℕ) : ℕ :=
  ((e6PosRootsList.map fun α => ((fun i => (lam i : ℤ) + 1) ⬝ᵥ (e6Gram *ᵥ α)) / 3).prod /
   (e6PosRootsList.map fun α => (e6Rho ⬝ᵥ (e6Gram *ᵥ α)) / 3).prod).toNat

theorem e6_char_dims_and_weylDims :
    (e6CharTriv 0 = 1 ∧ e6Char27 0 = 27 ∧ e6Char27Bar 0 = 27 ∧ e6Char78 0 = 78) ∧
    (e6WeylDim ![0, 0, 0, 0, 0, 0] = 1 ∧ e6WeylDim ![1, 0, 0, 0, 0, 0] = 27 ∧
     e6WeylDim ![0, 0, 0, 0, 0, 1] = 27 ∧ e6WeylDim ![0, 1, 0, 0, 0, 0] = 78 ∧
     e6WeylDim ![0, 0, 1, 0, 0, 0] = 351 ∧ e6WeylDim ![2, 0, 0, 0, 0, 0] = 351 ∧
     e6WeylDim ![1, 0, 0, 0, 0, 1] = 650) ∧
    (∑ α ∈ e6PosRoots, α = (2 : ℤ) • e6Rho) := by
  have h27 : ∑ μ ∈ e6Weights27, torusChar 6 μ 0 = 27 := by simp [torusChar_zero_angle, card_e6Weights27]
  have h27b : ∑ μ ∈ e6Weights27Bar, torusChar 6 μ 0 = 27 := by simp [torusChar_zero_angle, e6_root_and_weight_cards.2.2.2.2.2.2.1]
  have hr : ∑ α ∈ e6Roots, torusChar 6 α 0 = 72 := by simp [torusChar_zero_angle, e6_root_and_weight_cards.1]
  have hsum : ∑ α ∈ e6PosRoots, α = (2 : ℤ) • e6Rho := by
    rw [e6PosRoots, e6PosRootsList, List.sum_toFinset _ (e6RootsList_nodup.filter _)]; decide
  exact ⟨⟨rfl, h27, h27b, by simp [e6Char78, hr]; norm_num⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, hsum⟩

private def e6OnWall (c : Fin 6 → ℤ) : Bool := decide (∃ i : Fin 6, c i = 0)
private lemma e6Alt_zero_of_wall (c : Fin 6 → ℤ) (h : e6OnWall c = true) (θ : Fin 6 → ℝ) : weylAlt e6CompactWeylData c θ = 0 := by
  obtain ⟨k, hk⟩ := of_decide_eq_true h
  refine weylAlt_eq_zero_of_odd_fix e6CompactWeylData (w := e6Refl k) ?_ (e6Refl_sign k) θ
  change (e6Refl k) • c = c; rw [e6Refl_mulVec, hk, zero_smul, sub_zero]
private lemma e6Alt_neg_of_refl (k : Fin 6) {c d : Fin 6 → ℤ} (h : (e6Refl k) • c = d) (θ : Fin 6 → ℝ) :
    weylAlt e6CompactWeylData d θ = -weylAlt e6CompactWeylData c θ := by
  have hs := weylAlt_smul e6CompactWeylData (e6Refl k) c θ
  change weylAlt e6CompactWeylData ((e6Refl k) • c) θ = ((e6WeylSign (e6Refl k) : ℤ) : ℂ) * weylAlt e6CompactWeylData c θ at hs
  rw [h, e6Refl_sign k] at hs; simpa using hs
private lemma e6_list_sum_filter (L : List (Fin 6 → ℤ)) (s : Fin 6 → ℤ) (θ : Fin 6 → ℝ) :
    (L.map fun c => weylAlt e6CompactWeylData (s + c) θ).sum =
      ((L.filter fun c => !e6OnWall (s + c)).map fun c => weylAlt e6CompactWeylData (s + c) θ).sum := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]; cases hw : e6OnWall (s + a); simp; simp [e6Alt_zero_of_wall (s + a) hw θ]

/-- **Exact `E₆` Weyl Alternator Identities (`1, 27, 27̄, 78`, `27 ⊗ 27̄ = 1 ⊕ 78 ⊕ 650`, and `27 ⊗ 27 = 27̄ ⊕ 351 ⊕ 351'`).** -/
theorem e6_weylAlt_identities (θ : Fin 6 → ℝ) :
    e6WeylDenom θ * e6CharTriv θ = weylAlt e6CompactWeylData e6Rho θ ∧
    e6WeylDenom θ * e6Char27 θ = weylAlt e6CompactWeylData e6Shift27 θ ∧
    e6WeylDenom θ * e6Char27Bar θ = weylAlt e6CompactWeylData e6Shift27Bar θ ∧
    e6WeylDenom θ * e6Char78 θ = weylAlt e6CompactWeylData e6Shift78 θ ∧
    e6WeylDenom θ * (e6Char27 θ * e6Char27Bar θ) =
      weylAlt e6CompactWeylData e6Rho θ + weylAlt e6CompactWeylData e6Shift78 θ + weylAlt e6CompactWeylData e6Shift650 θ ∧
    e6WeylDenom θ * (e6Char27 θ * e6Char27 θ) =
      weylAlt e6CompactWeylData e6Shift27Bar θ + weylAlt e6CompactWeylData e6Shift351 θ + weylAlt e6CompactWeylData e6Shift351' θ := by
  have hmul (L : List (Fin 6 → ℤ)) (hnd : L.Nodup) (hinv : ∀ w : E6Weyl, ∀ μ ∈ L.toFinset, w • μ ∈ L.toFinset) (s : Fin 6 → ℤ) :
      weylAlt e6CompactWeylData s θ * (∑ c ∈ L.toFinset, torusChar 6 c θ) =
        ((L.filter fun c => !e6OnWall (s + c)).map fun c => weylAlt e6CompactWeylData (s + c) θ).sum := by
    rw [show weylAlt e6CompactWeylData s θ * (∑ c ∈ L.toFinset, torusChar 6 c θ) = ∑ c ∈ L.toFinset, weylAlt e6CompactWeylData (s + c) θ by
      simpa using weylAlt_mul_invariant_char e6CompactWeylData s L.toFinset (fun _ => 1) hinv (fun _ _ _ => rfl) θ,
      List.sum_toFinset _ hnd, e6_list_sum_filter]
  have hmul27 (s : Fin 6 → ℤ) := hmul e6Weights27List e6Weights27List_nodup (fun w _ h => e6Weyl_mem_weights27 w h) s
  have hmul27b (s : Fin 6 → ℤ) := hmul e6Weights27BarList e6Weights27BarList_nodup (fun w _ h => e6Weyl_mem_weights27Bar w h) s
  have hmulR (s : Fin 6 → ℤ) := hmul e6RootsList e6RootsList_nodup (fun w _ h => e6Weyl_mem_roots w h) s
  have h27 : e6WeylDenom θ * e6Char27 θ = weylAlt e6CompactWeylData e6Shift27 θ := by
    rw [e6WeylDenom, e6Char27, e6Weights27, hmul27, show e6Weights27List.filter (fun c => !e6OnWall (e6Rho + c)) = [![1, 0, 0, 0, 0, 0]] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show e6Rho + ![1, 0, 0, 0, 0, 0] = e6Shift27 by decide]
  have h27b : e6WeylDenom θ * e6Char27Bar θ = weylAlt e6CompactWeylData e6Shift27Bar θ := by
    rw [e6WeylDenom, e6Char27Bar, e6Weights27Bar, hmul27b, show e6Weights27BarList.filter (fun c => !e6OnWall (e6Rho + c)) = [![0, 0, 0, 0, 0, 1]] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show e6Rho + ![0, 0, 0, 0, 0, 1] = e6Shift27Bar by decide]
  have h78 : e6WeylDenom θ * e6Char78 θ = weylAlt e6CompactWeylData e6Shift78 θ := by
    rw [e6WeylDenom, e6Char78, mul_add, e6Roots, hmulR,
      show e6RootsList.filter (fun c => !e6OnWall (e6Rho + c)) =
        [![1, 0, -2, 1, 0, 0], ![0, -2, 0, 1, 0, 0], ![0, 1, 1, -2, 1, 0], ![0, 0, 0, 1, -2, 1],
         ![0, 0, 0, 0, 1, -2], ![0, 1, 0, 0, 0, 0], ![-2, 0, 1, 0, 0, 0]] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show e6Rho + ![0, 1, 0, 0, 0, 0] = e6Shift78 by decide,
      e6Alt_neg_of_refl 2 (c := e6Rho) (d := e6Rho + ![1, 0, -2, 1, 0, 0]) (by decide) θ,
      e6Alt_neg_of_refl 1 (c := e6Rho) (d := e6Rho + ![0, -2, 0, 1, 0, 0]) (by decide) θ,
      e6Alt_neg_of_refl 3 (c := e6Rho) (d := e6Rho + ![0, 1, 1, -2, 1, 0]) (by decide) θ,
      e6Alt_neg_of_refl 4 (c := e6Rho) (d := e6Rho + ![0, 0, 0, 1, -2, 1]) (by decide) θ,
      e6Alt_neg_of_refl 5 (c := e6Rho) (d := e6Rho + ![0, 0, 0, 0, 1, -2]) (by decide) θ,
      e6Alt_neg_of_refl 0 (c := e6Rho) (d := e6Rho + ![-2, 0, 1, 0, 0, 0]) (by decide) θ]; ring
  have h27_27b : e6WeylDenom θ * (e6Char27 θ * e6Char27Bar θ) =
      weylAlt e6CompactWeylData e6Rho θ + weylAlt e6CompactWeylData e6Shift78 θ + weylAlt e6CompactWeylData e6Shift650 θ := by
    rw [← mul_assoc, h27, e6Char27Bar, e6Weights27Bar, hmul27b,
      show e6Weights27BarList.filter (fun c => !e6OnWall (e6Shift27 + c)) =
        [![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![-1, 1, 0, 0, 0, 0]] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show e6Shift27 + ![-1, 0, 0, 0, 0, 0] = e6Rho by decide,
      show e6Shift27 + ![0, 0, 0, 0, 0, 1] = e6Shift650 by decide,
      show e6Shift27 + ![-1, 1, 0, 0, 0, 0] = e6Shift78 by decide]; ring
  have h27_27 : e6WeylDenom θ * (e6Char27 θ * e6Char27 θ) =
      weylAlt e6CompactWeylData e6Shift27Bar θ + weylAlt e6CompactWeylData e6Shift351 θ + weylAlt e6CompactWeylData e6Shift351' θ := by
    rw [← mul_assoc, h27, e6Char27, e6Weights27, hmul27,
      show e6Weights27List.filter (fun c => !e6OnWall (e6Shift27 + c)) =
        [![1, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 1], ![-1, 0, 1, 0, 0, 0]] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show e6Shift27 + ![1, 0, 0, 0, 0, 0] = e6Shift351' by decide,
      show e6Shift27 + ![-1, 0, 0, 0, 0, 1] = e6Shift27Bar by decide,
      show e6Shift27 + ![-1, 0, 1, 0, 0, 0] = e6Shift351 by decide]; ring
  exact ⟨by simp [e6CharTriv, e6WeylDenom], h27, h27b, h78, h27_27b, h27_27⟩

/-- **6D `E₆` Maximal-Torus Character Orthonormality with Weyl Density `|Δ_{E₆}|² / 51840`.** -/
theorem e6_weylInner_orthonormal :
    let D := e6CompactWeylData; let Δ := e6WeylDenom
    weylInner D Δ e6CharTriv e6CharTriv = 1 ∧ weylInner D Δ e6Char27 e6Char27 = 1 ∧
    weylInner D Δ e6Char27Bar e6Char27Bar = 1 ∧ weylInner D Δ e6Char78 e6Char78 = 1 ∧
    weylInner D Δ e6CharTriv e6Char27 = 0 ∧ weylInner D Δ e6CharTriv e6Char27Bar = 0 ∧
    weylInner D Δ e6CharTriv e6Char78 = 0 ∧ weylInner D Δ e6Char27 e6Char27Bar = 0 ∧
    weylInner D Δ e6Char27 e6Char78 = 0 ∧ weylInner D Δ e6Char27Bar e6Char78 = 0 ∧
    weylInner D Δ (fun θ => e6Char27 θ * e6Char27Bar θ) e6CharTriv = 1 ∧
    weylInner D Δ (fun θ => e6Char27 θ * e6Char27Bar θ) e6Char78 = 1 ∧
    weylInner D Δ (fun θ => e6Char27 θ * e6Char27Bar θ) (fun θ => e6Char27 θ * e6Char27Bar θ) = 3 ∧
    weylInner D Δ (fun θ => e6Char27 θ * e6Char27 θ) e6Char27Bar = 1 ∧
    weylInner D Δ (fun θ => e6Char27 θ * e6Char27 θ) (fun θ => e6Char27 θ * e6Char27 θ) = 3 := by
  have hdom : ∀ s ∈ ([e6Rho, e6Shift27, e6Shift27Bar, e6Shift78, e6Shift351, e6Shift351', e6Shift650] : List (Fin 6 → ℤ)),
      e6CompactWeylData.IsStrictDom s := fun s hs i => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> decide
  have hR := hdom e6Rho (by simp); have h27 := hdom e6Shift27 (by simp); have h27b := hdom e6Shift27Bar (by simp); have h78 := hdom e6Shift78 (by simp)
  let sA : Fin 3 → (Fin 6 → ℤ) := ![e6Rho, e6Shift78, e6Shift650]
  let sB : Fin 3 → (Fin 6 → ℤ) := ![e6Shift27Bar, e6Shift351, e6Shift351']
  have hsA : ∀ k ∈ (Finset.univ : Finset (Fin 3)), e6CompactWeylData.IsStrictDom (sA k) := fun k _ => by fin_cases k <;> exact hdom _ (by simp [sA])
  have hsB : ∀ k ∈ (Finset.univ : Finset (Fin 3)), e6CompactWeylData.IsStrictDom (sB k) := fun k _ => by fin_cases k <;> exact hdom _ (by simp [sB])
  have hAinj : ∀ k₁ ∈ (Finset.univ : Finset (Fin 3)), ∀ k₂ ∈ (Finset.univ : Finset (Fin 3)), sA k₁ = sA k₂ → k₁ = k₂ :=
    fun k₁ _ k₂ _ h => by fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact absurd h (by decide)
  have hBinj : ∀ k₁ ∈ (Finset.univ : Finset (Fin 3)), ∀ k₂ ∈ (Finset.univ : Finset (Fin 3)), sB k₁ = sB k₂ → k₁ = k₂ :=
    fun k₁ _ k₂ _ h => by fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact absurd h (by decide)
  have hdecA (θ : Fin 6 → ℝ) : e6WeylDenom θ * (e6Char27 θ * e6Char27Bar θ) = ∑ k ∈ (Finset.univ : Finset (Fin 3)), (1 : ℂ) * weylAlt e6CompactWeylData (sA k) θ := by
    rw [(e6_weylAlt_identities θ).2.2.2.2.1]; simp [Fin.sum_univ_three, sA]
  have hdecB (θ : Fin 6 → ℝ) : e6WeylDenom θ * (e6Char27 θ * e6Char27 θ) = ∑ k ∈ (Finset.univ : Finset (Fin 3)), (1 : ℂ) * weylAlt e6CompactWeylData (sB k) θ := by
    rw [(e6_weylAlt_identities θ).2.2.2.2.2]; simp [Fin.sum_univ_three, sB]
  refine ⟨by simpa using compact_weylInner_orthogonality e6CompactWeylData hR hR (fun θ => (e6_weylAlt_identities θ).1) (fun θ => (e6_weylAlt_identities θ).1),
    by simpa using compact_weylInner_orthogonality e6CompactWeylData h27 h27 (fun θ => (e6_weylAlt_identities θ).2.1) (fun θ => (e6_weylAlt_identities θ).2.1),
    by simpa using compact_weylInner_orthogonality e6CompactWeylData h27b h27b (fun θ => (e6_weylAlt_identities θ).2.2.1) (fun θ => (e6_weylAlt_identities θ).2.2.1),
    by simpa using compact_weylInner_orthogonality e6CompactWeylData h78 h78 (fun θ => (e6_weylAlt_identities θ).2.2.2.1) (fun θ => (e6_weylAlt_identities θ).2.2.2.1),
    by simpa [show e6Rho ≠ e6Shift27 by decide] using compact_weylInner_orthogonality e6CompactWeylData hR h27 (fun θ => (e6_weylAlt_identities θ).1) (fun θ => (e6_weylAlt_identities θ).2.1),
    by simpa [show e6Rho ≠ e6Shift27Bar by decide] using compact_weylInner_orthogonality e6CompactWeylData hR h27b (fun θ => (e6_weylAlt_identities θ).1) (fun θ => (e6_weylAlt_identities θ).2.2.1),
    by simpa [show e6Rho ≠ e6Shift78 by decide] using compact_weylInner_orthogonality e6CompactWeylData hR h78 (fun θ => (e6_weylAlt_identities θ).1) (fun θ => (e6_weylAlt_identities θ).2.2.2.1),
    by simpa [show e6Shift27 ≠ e6Shift27Bar by decide] using compact_weylInner_orthogonality e6CompactWeylData h27 h27b (fun θ => (e6_weylAlt_identities θ).2.1) (fun θ => (e6_weylAlt_identities θ).2.2.1),
    by simpa [show e6Shift27 ≠ e6Shift78 by decide] using compact_weylInner_orthogonality e6CompactWeylData h27 h78 (fun θ => (e6_weylAlt_identities θ).2.1) (fun θ => (e6_weylAlt_identities θ).2.2.2.1),
    by simpa [show e6Shift27Bar ≠ e6Shift78 by decide] using compact_weylInner_orthogonality e6CompactWeylData h27b h78 (fun θ => (e6_weylAlt_identities θ).2.2.1) (fun θ => (e6_weylAlt_identities θ).2.2.2.1),
    by rw [compact_weylInner_decomp_multiplicity e6CompactWeylData Finset.univ (fun _ => 1) sA hsA hR hdecA (fun θ => (e6_weylAlt_identities θ).1), Fin.sum_univ_three]
       simp [sA, show e6Shift78 ≠ e6Rho by decide, show e6Shift650 ≠ e6Rho by decide],
    by rw [compact_weylInner_decomp_multiplicity e6CompactWeylData Finset.univ (fun _ => 1) sA hsA h78 hdecA (fun θ => (e6_weylAlt_identities θ).2.2.2.1), Fin.sum_univ_three]
       simp [sA, show e6Rho ≠ e6Shift78 by decide, show e6Shift650 ≠ e6Shift78 by decide],
    by rw [compact_weylInner_decomp_norm_sq e6CompactWeylData Finset.univ (fun _ => 1) sA hsA hAinj hdecA]; norm_num,
    by rw [compact_weylInner_decomp_multiplicity e6CompactWeylData Finset.univ (fun _ => 1) sB hsB h27b hdecB (fun θ => (e6_weylAlt_identities θ).2.2.1), Fin.sum_univ_three]
       simp [sB, show e6Shift351 ≠ e6Shift27Bar by decide, show e6Shift351' ≠ e6Shift27Bar by decide],
    by rw [compact_weylInner_decomp_norm_sq e6CompactWeylData Finset.univ (fun _ => 1) sB hsB hBinj hdecB]; norm_num⟩

/-- **Charge-Conjugation Outer Automorphism of `E₆`:** involutive Dynkin diagram flip swapping
`ω₀ ↔ ω₅` (`27 ↔ 27̄`), preserving `e6Gram`, negating `e6CenterCharge`, and lying outside `W(E₆)` (as does `-1`). -/
def e6ChargeConjMat : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 0]]
def e6ChargeConj (c : Fin 6 → ℤ) : Fin 6 → ℤ := e6ChargeConjMat *ᵥ c
def e6ChargeConjAngle (θ : Fin 6 → ℝ) : Fin 6 → ℝ := ![θ 5, θ 1, θ 4, θ 3, θ 2, θ 0]

theorem e6_chargeConj_outer_aut :
    e6ChargeConjMatᵀ * e6Gram * e6ChargeConjMat = e6Gram ∧
    e6ChargeConjMat * e6ChargeConjMat = 1 ∧
    (∀ c : Fin 6 → ℤ, e6CenterCharge (e6ChargeConj c) = -e6CenterCharge c) ∧
    (¬ ∃ M : E6Weyl, M.val = e6ChargeConjMat) ∧
    (¬ ∃ M : E6Weyl, M.val = -1) ∧
    (e6Weights27.image e6ChargeConj = e6Weights27Bar ∧ e6Weights27Bar.image e6ChargeConj = e6Weights27 ∧ e6Roots.image e6ChargeConj = e6Roots) ∧
    (∀ θ : Fin 6 → ℝ, e6Char27 (e6ChargeConjAngle θ) = e6Char27Bar θ ∧ star (e6Char27 θ) = e6Char27Bar θ ∧ e6Char78 (e6ChargeConjAngle θ) = e6Char78 θ) := by
  have hneg : ∀ c : Fin 6 → ℤ, e6CenterCharge (e6ChargeConj c) = -e6CenterCharge c := fun c => by
    simp only [e6CenterCharge, e6ChargeConj, e6ChargeConjMat, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    push_cast; ring
  have hnotW : ¬ ∃ M : E6Weyl, M.val = e6ChargeConjMat := by
    rintro ⟨M, hM⟩; have h1 := e6Weyl_center_mulVec M e6Omega0; rw [hM] at h1; exact absurd h1 (by decide)
  have hnotNeg : ¬ ∃ M : E6Weyl, M.val = -1 := by
    rintro ⟨M, hM⟩; have h1 := e6Weyl_center_mulVec M e6Omega0; rw [hM] at h1; exact absurd h1 (by decide)
  have hinv : ∀ x : Fin 6 → ℤ, e6ChargeConj (e6ChargeConj x) = x := fun x => by
    simp [e6ChargeConj, Matrix.mulVec_mulVec, show e6ChargeConjMat * e6ChargeConjMat = 1 by decide]
  have himg_invol (L₁ L₂ : List (Fin 6 → ℤ)) (f : (Fin 6 → ℤ) → (Fin 6 → ℤ)) (hf : ∀ x, f (f x) = x)
      (h12 : ∀ x ∈ L₁, f x ∈ L₂) (h21 : ∀ y ∈ L₂, f y ∈ L₁) : L₁.toFinset.image f = L₂.toFinset := by
    ext y; simp only [Finset.mem_image, List.mem_toFinset]
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ h12 x hx, fun hy => ⟨f y, h21 y hy, hf y⟩⟩
  have h12_27 : ∀ x ∈ e6Weights27List, e6ChargeConj x ∈ e6Weights27BarList := by decide
  have h21_27 : ∀ y ∈ e6Weights27BarList, e6ChargeConj y ∈ e6Weights27List := by decide
  have hR_cc : ∀ x ∈ e6RootsList, e6ChargeConj x ∈ e6RootsList := by decide
  have himg : e6Weights27.image e6ChargeConj = e6Weights27Bar ∧ e6Weights27Bar.image e6ChargeConj = e6Weights27 ∧ e6Roots.image e6ChargeConj = e6Roots :=
    ⟨himg_invol _ _ _ hinv h12_27 h21_27, himg_invol _ _ _ hinv h21_27 h12_27, himg_invol _ _ _ hinv hR_cc hR_cc⟩
  have hconj_inj : Function.Injective e6ChargeConj := Function.LeftInverse.injective hinv
  have htc (c : Fin 6 → ℤ) (θ : Fin 6 → ℝ) : torusChar 6 c (e6ChargeConjAngle θ) = torusChar 6 (e6ChargeConj c) θ := by
    have hcc (i : Fin 6) : e6ChargeConj c i = ![c 5, c 1, c 4, c 3, c 2, c 0] i := by
      fin_cases i <;> simp [e6ChargeConj, e6ChargeConjMat, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    simp only [torusChar, e6ChargeConjAngle, Fin.prod_univ_six, hcc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  refine ⟨by decide, by decide, hneg, hnotW, hnotNeg, himg, fun θ => ⟨?_, ?_, ?_⟩⟩
  · unfold e6Char27 e6Char27Bar; simp_rw [htc]
    rw [← Finset.sum_image (f := fun μ => torusChar 6 μ θ) (fun _ _ _ _ h => hconj_inj h), himg.1]
  · unfold e6Char27 e6Char27Bar; rw [star_sum]; simp_rw [star_torusChar]
    rw [← Finset.sum_image (f := fun μ => torusChar 6 μ θ) (fun _ _ _ _ h => neg_injective h),
      e6Weights27, e6Weights27Bar, himg_invol e6Weights27List e6Weights27BarList (-·) neg_neg (by decide) (by decide)]
  · unfold e6Char78; simp_rw [htc]
    rw [← Finset.sum_image (f := fun μ => torusChar 6 μ θ) (fun _ _ _ _ h => hconj_inj h), himg.2.2]

/-- Master summary theorem for rank-6 exceptional compact `E₆` maximal-torus Weyl character orthogonality. -/
theorem compact_e6_torus_orthogonality_master :
    Fintype.card e6CompactWeylData.W = 51840 ∧ e6Cartan = CartanMatrix.E₆ ∧
    Nonempty (((Fin 6 → ℤ) ⧸ e6RootLattice) ≃+ ZMod 3) ∧
    (e6Roots.card = 72 ∧ e6PosRoots.card = 36 ∧ e6Weights27.card = 27 ∧ e6Weights27Bar.card = 27) ∧
    (∀ lam mu : Fin 6 → ℕ,
      ((1 : ℂ) / ((51840 : ℂ) * (2 * Real.pi : ℂ) ^ 6)) *
        torusIntegral 6 (fun θ => weylAlt e6CompactWeylData (fun i => (lam i : ℤ) + 1) θ *
          star (weylAlt e6CompactWeylData (fun i => (mu i : ℤ) + 1) θ)) = if lam = mu then 1 else 0) ∧
    (e6CharTriv 0 = 1 ∧ e6Char27 0 = 27 ∧ e6Char27Bar 0 = 27 ∧ e6Char78 0 = 78) ∧
    (weylInner e6CompactWeylData e6WeylDenom e6CharTriv e6CharTriv = 1 ∧
     weylInner e6CompactWeylData e6WeylDenom e6Char27 e6Char27 = 1 ∧
     weylInner e6CompactWeylData e6WeylDenom e6Char27Bar e6Char27Bar = 1 ∧
     weylInner e6CompactWeylData e6WeylDenom e6Char78 e6Char78 = 1 ∧
     weylInner e6CompactWeylData e6WeylDenom e6Char27 e6Char27Bar = 0 ∧
     weylInner e6CompactWeylData e6WeylDenom (fun θ => e6Char27 θ * e6Char27Bar θ) (fun θ => e6Char27 θ * e6Char27Bar θ) = 3 ∧
     weylInner e6CompactWeylData e6WeylDenom (fun θ => e6Char27 θ * e6Char27 θ) (fun θ => e6Char27 θ * e6Char27 θ) = 3) ∧
    (¬ ∃ M : E6Weyl, M.val = e6ChargeConjMat) ∧ (¬ ∃ M : E6Weyl, M.val = -1) :=
  ⟨card_e6Weyl, e6Cartan_eq_mathlib, ⟨e6CenterEquiv⟩,
    ⟨e6_root_and_weight_cards.1, e6_root_and_weight_cards.2.1, card_e6Weights27, e6_root_and_weight_cards.2.2.2.2.2.2.1⟩,
    e6_all_dominant_torus_orthogonality, e6_char_dims_and_weylDims.1,
    ⟨e6_weylInner_orthonormal.1, e6_weylInner_orthonormal.2.1, e6_weylInner_orthonormal.2.2.1,
     e6_weylInner_orthonormal.2.2.2.1, e6_weylInner_orthonormal.2.2.2.2.2.2.2.1,
     e6_weylInner_orthonormal.2.2.2.2.2.2.2.2.2.2.2.2.1, e6_weylInner_orthonormal.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    e6_chargeConj_outer_aut.2.2.2.1, e6_chargeConj_outer_aut.2.2.2.2.1⟩

end
end EverythingIsALie.CompactLie.E6
