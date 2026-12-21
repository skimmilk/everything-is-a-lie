/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.General.TorusWeylBase
import EverythingIsALie.CompactLie.E8.WeylGroup

/-!
# Concrete Compact `E₈` Maximal-Torus Weyl Character Orthogonality Engine

Instantiates the unified `CompactWeylData` engine from `CompactTorusWeylBase` for the rank-8
exceptional Lie algebra `E₈` using `CompactE8WeylGroup`:
1. Root partition `e8PosRoots ∪ e8NegRoots = e8Roots` (`120 + 120 = 240`), positivity of
   `(e8Gram *ᵥ α)` on `e8PosRoots`, and the highest-root dominance cone lemma.
2. Strict Weyl chamber disjointness for `W(E₈)` (`|W(E₈)| = 696729600`), the `CompactWeylData 8`
   instantiation `e8CompactWeylData`, and all-dominant-weight 8D maximal-torus Weyl alternator
   orthonormality on `T⁸ = [0, 2π]⁸` with Weyl density `|Δ_{E₈}|² / 696729600`.
3. Concrete `E₈` characters `1` and `248` (fundamental/adjoint), exact Weyl dimensions
   (`1, 248, 3875, 27000, 30380, 147250`), sum of positive roots `∑_{α ∈ Φ⁺} α = 2 ρ`,
   exact reality `star (e8Char248 θ) = e8Char248 θ` (from `-1 ∈ W(E₈)`), Weyl alternator
   identities and tensor decomposition `248 ⊗ 248 = 1 ⊕ 248 ⊕ 3875 ⊕ 27000 ⊕ 30380`, and
   8D maximal-torus orthonormality with Parseval norm `5` for `248 ⊗ 248`.
-/

namespace EverythingIsALie.CompactLie.E8
open EverythingIsALie.Lie EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E7
open scoped Matrix BigOperators
noncomputable section

/-! ### 1. Root Partition (`120 + 120 = 240`) and Positivity -/

theorem e8_root_partition_and_positivity :
    e8Roots.card = 240 ∧ e8PosRoots.card = 120 ∧ e8NegRoots.card = 120 ∧
    Disjoint e8PosRoots e8NegRoots ∧ e8PosRoots ∪ e8NegRoots = e8Roots ∧
    (∀ α ∈ e8Roots, α ⬝ᵥ (e8Gram *ᵥ α) = 2) ∧
    (∀ α ∈ e8PosRoots, ∀ i : Fin 8, 0 ≤ (e8Gram *ᵥ α) i) ∧
    (∀ α ∈ e8NegRoots, ∀ i : Fin 8, (e8Gram *ᵥ α) i ≤ 0) := by
  have hdisj : Disjoint e8PosRoots e8NegRoots := Finset.disjoint_left.mpr fun α hPa hNa => by
    rw [e8PosRoots, List.mem_toFinset, e8PosRootsList] at hPa; rw [e8NegRoots, List.mem_toFinset, e8NegRootsList] at hNa
    rcases List.mem_append.mp hPa with hp | hp0 <;> rcases List.mem_append.mp hNa with hn | hn0
    · rcases List.mem_append.mp hp with hp | hp <;> rcases List.mem_append.mp hn with hn | hn
      · simp only [List.mem_singleton] at hp hn; subst hp; have := (congrArg e8ChargeQ hn).trans e8ChargeQ_neg_omega7; rw [e8ChargeQ_omega7] at this; norm_num at this
      · simp only [List.mem_singleton] at hp; subst hp; have := e8ChargeQ_omega7.symm.trans (e8ChargeQ_rootsM1 hn); norm_num at this
      · simp only [List.mem_singleton] at hn; subst hn; have := (e8ChargeQ_rootsP1 hp).symm.trans e8ChargeQ_neg_omega7; norm_num at this
      · have := (e8ChargeQ_rootsP1 hp).symm.trans (e8ChargeQ_rootsM1 hn); norm_num at this
    · rcases List.mem_append.mp hp with hp | hp
      · simp only [List.mem_singleton] at hp; subst hp; have := e8ChargeQ_omega7.symm.trans (e8ChargeQ_neg0 hn0); norm_num at this
      · have := (e8ChargeQ_rootsP1 hp).symm.trans (e8ChargeQ_neg0 hn0); norm_num at this
    · rcases List.mem_append.mp hn with hn | hn
      · simp only [List.mem_singleton] at hn; subst hn; have := (e8ChargeQ_pos0 hp0).symm.trans e8ChargeQ_neg_omega7; norm_num at this
      · have := (e8ChargeQ_pos0 hp0).symm.trans (e8ChargeQ_rootsM1 hn); norm_num at this
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp0; obtain ⟨b, hb, hab⟩ := List.mem_map.mp hn0
      have rfl_ab : b = a := e8FromE7Q_inj_left 0 hab; subst rfl_ab
      exact Finset.disjoint_left.mp e7_root_and_weight_cards.2.2.2.1 (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  have hunion : e8PosRoots ∪ e8NegRoots = e8Roots := by
    ext α; simp only [Finset.mem_union, e8PosRoots, e8NegRoots, e8Roots, List.mem_toFinset,
      e8PosRootsList, e8NegRootsList, e8RootsList, e8Roots0List, List.mem_append, List.mem_map]
    constructor
    · rintro (((h | h) | ⟨a, ha, rfl⟩) | ((h | h) | ⟨a, ha, rfl⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr ⟨a, List.mem_toFinset.mp (show a ∈ e7Roots by rw [← e7_root_and_weight_cards.2.2.2.2.1]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr ha)), rfl⟩))
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (Or.inr ⟨a, List.mem_toFinset.mp (show a ∈ e7Roots by rw [← e7_root_and_weight_cards.2.2.2.2.1]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr ha)), rfl⟩))
    · rintro ((((h | h) | ⟨a, ha, rfl⟩) | h) | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · rcases Finset.mem_union.mp (show a ∈ e7PosRoots ∪ e7NegRoots by rw [e7_root_and_weight_cards.2.2.2.2.1]; exact List.mem_toFinset.mpr ha) with hp | hn
        · exact Or.inl (Or.inr ⟨a, List.mem_toFinset.mp hp, rfl⟩)
        · exact Or.inr (Or.inr ⟨a, List.mem_toFinset.mp hn, rfl⟩)
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inl (Or.inl h))
  have hpos_ge : ∀ α ∈ e8PosRoots, ∀ i : Fin 8, 0 ≤ (e8Gram *ᵥ α) i := fun α hα => by
    rw [e8PosRoots, List.mem_toFinset, e8PosRootsList] at hα
    rcases List.mem_append.mp hα with hp | hp0
    · rcases List.mem_append.mp hp with h7 | hp1
      · rw [List.mem_singleton.mp h7]; decide
      · obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hp1
        exact (show ∀ y ∈ e7Weights56List, ∀ i : Fin 8, 0 ≤ (e8Gram *ᵥ e8FromE7Q y 1) i by decide) μ hμ
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp0
      rw [e7PosRootsList] at ha; rcases List.mem_append.mp ha with h6 | h27
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h6
        exact (show ∀ y ∈ e6PosRootsList, ∀ i : Fin 8, 0 ≤ (e8Gram *ᵥ e8FromE7Q (e7FromE6Q y 0) 0) i by decide) x hx
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h27
        exact (show ∀ y ∈ e6Weights27List, ∀ i : Fin 8, 0 ≤ (e8Gram *ᵥ e8FromE7Q (e7FromE6Q y 2) 0) i by decide) x hx
  have hneg_le : ∀ α ∈ e8NegRoots, ∀ i : Fin 8, (e8Gram *ᵥ α) i ≤ 0 := fun α hα => by
    rw [e8NegRoots, List.mem_toFinset, e8NegRootsList] at hα
    rcases List.mem_append.mp hα with hn | hn0
    · rcases List.mem_append.mp hn with h7 | hm1
      · rw [List.mem_singleton.mp h7]; decide
      · obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hm1
        exact (show ∀ y ∈ e7Weights56List, ∀ i : Fin 8, (e8Gram *ᵥ e8FromE7Q y (-1)) i ≤ 0 by decide) μ hμ
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn0
      rw [e7NegRootsList] at ha; rcases List.mem_append.mp ha with h6 | h27
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h6
        exact (show ∀ y ∈ e6NegRootsList, ∀ i : Fin 8, (e8Gram *ᵥ e8FromE7Q (e7FromE6Q y 0) 0) i ≤ 0 by decide) x hx
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h27
        exact (show ∀ y ∈ e6Weights27List, ∀ i : Fin 8, (e8Gram *ᵥ e8FromE7Q (e7FromE6Q (-y) (-2)) 0) i ≤ 0 by decide) x hx
  exact ⟨card_e8Roots, card_e8PosRoots, card_e8NegRoots, hdisj, hunion, fun α hα => (e8_mem_roots_of_norm2 α).mpr hα, hpos_ge, hneg_le⟩

/-! ### 2. Strict Weyl Chamber Disjointness and `CompactWeylData 8` Instantiation for `E₈` -/

/-- **Chamber Disjointness for `W(E₈)` (`|W(E₈)| = 696729600`):** strictly dominant weights lie in
pairwise disjoint `W(E₈)`-orbits with trivial stabilizer (reduced cleanly to `e7_chamber_disjoint`). -/
theorem e8_chamber_disjoint (c₁ c₂ : Fin 8 → ℤ)
    (hc₁ : ∀ i : Fin 8, 0 < e8SimpleCoroots i ⬝ᵥ c₁) (hc₂ : ∀ i : Fin 8, 0 < e8SimpleCoroots i ⬝ᵥ c₂)
    (M : E8Weyl) (hM : M.val *ᵥ c₁ = c₂) : c₁ = c₂ ∧ M = 1 := by
  have hp₁ (i : Fin 8) : 0 < c₁ i := by simpa [e8SimpleCoroots] using hc₁ i
  have hp₂ (i : Fin 8) : 0 < c₂ i := by simpa [e8SimpleCoroots] using hc₂ i
  have hcone : ∀ r ∈ e8Roots, r = e8Omega7 ∨
      ((∀ i : Fin 8, 0 ≤ (e8Gram *ᵥ (e8Omega7 - r)) i) ∧ ∃ j : Fin 8, 0 < (e8Gram *ᵥ (e8Omega7 - r)) j) := fun r hr => by
    rw [← e8_root_partition_and_positivity.2.2.2.2.1] at hr
    rcases Finset.mem_union.mp hr with hp | hn
    · rw [e8PosRoots, List.mem_toFinset, e8PosRootsList] at hp
      rcases List.mem_append.mp hp with hp | hp0
      · rcases List.mem_append.mp hp with h7 | hp1
        · exact Or.inl (List.mem_singleton.mp h7)
        · obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hp1
          exact Or.inr ((show ∀ y ∈ e7Weights56List, (∀ i : Fin 8, 0 ≤ (e8Gram *ᵥ (e8Omega7 - e8FromE7Q y 1)) i) ∧
            ∃ j : Fin 8, 0 < (e8Gram *ᵥ (e8Omega7 - e8FromE7Q y 1)) j by decide) μ hμ)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp0
        rw [e7PosRootsList] at ha; rcases List.mem_append.mp ha with h6 | h27
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h6
          exact Or.inr ((show ∀ y ∈ e6PosRootsList, (∀ i : Fin 8, 0 ≤ (e8Gram *ᵥ (e8Omega7 - e8FromE7Q (e7FromE6Q y 0) 0)) i) ∧
            ∃ j : Fin 8, 0 < (e8Gram *ᵥ (e8Omega7 - e8FromE7Q (e7FromE6Q y 0) 0)) j by decide) x hx)
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h27
          exact Or.inr ((show ∀ y ∈ e6Weights27List, (∀ i : Fin 8, 0 ≤ (e8Gram *ᵥ (e8Omega7 - e8FromE7Q (e7FromE6Q y 2) 0)) i) ∧
            ∃ j : Fin 8, 0 < (e8Gram *ᵥ (e8Omega7 - e8FromE7Q (e7FromE6Q y 2) 0)) j by decide) x hx)
    · have hle := e8_root_partition_and_positivity.2.2.2.2.2.2.2 r hn
      have hpos_om : ∀ i : Fin 8, 0 < (e8Gram *ᵥ e8Omega7) i := by decide
      refine Or.inr ⟨fun i => ?_, 0, ?_⟩
      · rw [Matrix.mulVec_sub, Pi.sub_apply]; linarith [hpos_om i, hle i]
      · rw [Matrix.mulVec_sub, Pi.sub_apply]; linarith [hpos_om 0, hle 0]
  have hle (x y : Fin 8 → ℤ) (N : E8Weyl) (hx : ∀ i : Fin 8, 0 < x i) (hN : N • x = y) :
      y ⬝ᵥ (e8Gram *ᵥ e8Omega7) ≤ x ⬝ᵥ (e8Gram *ᵥ e8Omega7) ∧
        (y ⬝ᵥ (e8Gram *ᵥ e8Omega7) = x ⬝ᵥ (e8Gram *ᵥ e8Omega7) → N⁻¹ • e8Omega7 = e8Omega7) := by
    have hdot : y ⬝ᵥ (e8Gram *ᵥ e8Omega7) = x ⬝ᵥ (e8Gram *ᵥ (N⁻¹ • e8Omega7)) := by
      rw [← hN, ← smul_inv_smul N e8Omega7, e8Gram_smul_dot]; rw [smul_inv_smul]
    have hmem : N⁻¹ • e8Omega7 ∈ e8Roots := e8Weyl_mem_roots N⁻¹ ((e8_mem_roots_of_norm2 e8Omega7).mp (by decide))
    rcases hcone _ hmem with heq | ⟨hnn, j, hj⟩
    · rw [heq] at hdot; exact ⟨le_of_eq hdot, fun _ => heq⟩
    · have hdiff : x ⬝ᵥ (e8Gram *ᵥ e8Omega7) - y ⬝ᵥ (e8Gram *ᵥ e8Omega7) = x ⬝ᵥ (e8Gram *ᵥ (e8Omega7 - N⁻¹ • e8Omega7)) := by
        rw [hdot, Matrix.mulVec_sub, dotProduct_sub]
      have hpos : 0 < x ⬝ᵥ (e8Gram *ᵥ (e8Omega7 - N⁻¹ • e8Omega7)) :=
        Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hx i)) (hnn i)) ⟨j, Finset.mem_univ j, mul_pos (hx j) hj⟩
      exact ⟨by linarith, fun he => absurd he (by linarith)⟩
  have h12 := hle c₁ c₂ M hp₁ hM; have h21 := hle c₂ c₁ M⁻¹ hp₂ (by rw [← hM]; exact inv_smul_smul M c₁)
  have hfix : M • e8Omega7 = e8Omega7 := by simpa [smul_inv_smul] using (congrArg (M • ·) (h12.2 (le_antisymm h12.1 h21.1))).symm
  obtain ⟨A, rfl⟩ := e8Weyl_eq_stab_of_fix_omega7 hfix
  have hA7 : A.val *ᵥ e8Proj7 c₁ = e8Proj7 c₂ := by
    have h := congrArg e8Proj7 hM; change e8Proj7 ((e8Stab A) • c₁) = e8Proj7 c₂ at h
    rwa [e8Stab_smul, e8Proj7_stabAct] at h
  have hA1 : A = 1 := (e7_chamber_disjoint (e8Proj7 c₁) (e8Proj7 c₂)
    (fun i => by simpa [e7SimpleCoroots, e8Proj7] using hp₁ i.castSucc)
    (fun i => by simpa [e7SimpleCoroots, e8Proj7] using hp₂ i.castSucc) A hA7).2
  subst hA1
  have hM1 : e8Stab (1 : E7Weyl) = 1 := E8Weyl.ext <| by
    ext i j
    have hcol : (e8Stab (1 : E7Weyl)) • (Pi.single j (1 : ℤ) : Fin 8 → ℤ) = Pi.single j 1 :=
      e8Proj7_chargeQ_injective (by rw [e8Stab_smul, e8Proj7_stabAct, one_smul]) (by rw [e8Stab_smul, e8ChargeQ_stabAct])
    have hi : ((e8Stab (1 : E7Weyl)).val *ᵥ Pi.single j (1 : ℤ)) i = (Pi.single j (1 : ℤ) : Fin 8 → ℤ) i := congrFun hcol i
    change (e8Stab (1 : E7Weyl)).val i j = (1 : Matrix (Fin 8) (Fin 8) ℤ) i j
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hi
  rw [hM1] at hM; exact ⟨by simpa [show (1 : E8Weyl).val = 1 from rfl] using hM, hM1⟩

/-- **Concrete Rank-8 Exceptional Compact `E₈` Weyl Data (`|W(E₈)| = 696729600`).** -/
def e8CompactWeylData : CompactWeylData 8 where
  W := E8Weyl; action := e8MulAction; smul_add := fun M a b => Matrix.mulVec_add M.val a b
  sign := e8WeylSign; simpleCoroots := e8SimpleCoroots; chamber_disjoint := e8_chamber_disjoint

/-- **All-Dominant-Weight 8D `E₈` Maximal-Torus Weyl Alternator Orthonormality (`|W(E₈)| = 696729600`).** -/
theorem e8_all_dominant_torus_orthogonality (lam mu : Fin 8 → ℕ) :
    ((1 : ℂ) / ((696729600 : ℂ) * (2 * Real.pi : ℂ) ^ 8)) *
      torusIntegral 8 (fun θ => weylAlt e8CompactWeylData (fun i => (lam i : ℤ) + 1) θ *
        star (weylAlt e8CompactWeylData (fun i => (mu i : ℤ) + 1) θ)) = if lam = mu then 1 else 0 := by
  have hs (ν : Fin 8 → ℕ) : e8CompactWeylData.IsStrictDom (fun i => (ν i : ℤ) + 1) := fun i => by
    simp only [e8CompactWeylData, e8SimpleCoroots, single_dotProduct, one_mul]; omega
  have h := compact_weylAlt_orthogonality e8CompactWeylData (hs lam) (hs mu)
  rw [show Fintype.card e8CompactWeylData.W = 696729600 from card_e8Weyl] at h
  have hiff : (fun i : Fin 8 => (lam i : ℤ) + 1) = (fun i : Fin 8 => (mu i : ℤ) + 1) ↔ lam = mu :=
    ⟨fun heq => funext fun i => by have := congrFun heq i; omega, fun heq => by rw [heq]⟩
  simpa [hiff] using h

/-! ### 3. Concrete `E₈` Characters (`1, 248`), Weyl Dimensions, Reality, and `248 ⊗ 248` Decomposition -/

def e8Rho : Fin 8 → ℤ := ![1, 1, 1, 1, 1, 1, 1, 1]
def e8Shift248 : Fin 8 → ℤ := ![1, 1, 1, 1, 1, 1, 1, 2]
def e8Shift3875 : Fin 8 → ℤ := ![2, 1, 1, 1, 1, 1, 1, 1]
def e8Shift27000 : Fin 8 → ℤ := ![1, 1, 1, 1, 1, 1, 1, 3]
def e8Shift30380 : Fin 8 → ℤ := ![1, 1, 1, 1, 1, 1, 2, 1]
def e8Shift147250 : Fin 8 → ℤ := ![1, 2, 1, 1, 1, 1, 1, 1]

def e8WeylDenom (θ : Fin 8 → ℝ) : ℂ := weylAlt e8CompactWeylData e8Rho θ
def e8CharTriv (_ : Fin 8 → ℝ) : ℂ := 1
def e8Char248 (θ : Fin 8 → ℝ) : ℂ := 8 + ∑ α ∈ e8Roots, torusChar 8 α θ

/-- Exact Weyl dimension formula `∏_{α ∈ Φ⁺} ⟨λ + ρ, α⟩ / ⟨ρ, α⟩` for `E₈`. -/
def e8WeylDim (lam : Fin 8 → ℕ) : ℕ :=
  ((e8PosRootsList.map fun α => (fun i => (lam i : ℤ) + 1) ⬝ᵥ (e8Gram *ᵥ α)).prod /
   (e8PosRootsList.map fun α => e8Rho ⬝ᵥ (e8Gram *ᵥ α)).prod).toNat

theorem e8_char_dims_and_weylDims :
    (e8CharTriv 0 = 1 ∧ e8Char248 0 = 248) ∧
    (e8WeylDim ![0, 0, 0, 0, 0, 0, 0, 0] = 1 ∧ e8WeylDim ![0, 0, 0, 0, 0, 0, 0, 1] = 248 ∧
     e8WeylDim ![1, 0, 0, 0, 0, 0, 0, 0] = 3875 ∧ e8WeylDim ![0, 0, 0, 0, 0, 0, 0, 2] = 27000 ∧
     e8WeylDim ![0, 0, 0, 0, 0, 0, 1, 0] = 30380 ∧ e8WeylDim ![0, 1, 0, 0, 0, 0, 0, 0] = 147250) ∧
    (∑ α ∈ e8PosRoots, α = (2 : ℤ) • e8Rho) := by
  have hr : ∑ α ∈ e8Roots, torusChar 8 α 0 = 240 := by simp [torusChar_zero_angle, card_e8Roots]
  have hsum : ∑ α ∈ e8PosRoots, α = (2 : ℤ) • e8Rho := by
    have hproj_sum (L : List (Fin 8 → ℤ)) : e8Proj7 L.sum = (L.map e8Proj7).sum := by
      induction L with | nil => rfl | cons a t ih => simp [e8Proj7_add, ih]
    have hq_sum (L : List (Fin 8 → ℤ)) : e8ChargeQ L.sum = (L.map e8ChargeQ).sum := by
      induction L with | nil => decide | cons a t ih => simp [e8ChargeQ_add, ih]
    have h56_zero : e7Weights56List.sum = 0 := by
      have hS : ∑ μ ∈ e7Weights56, μ = ∑ μ ∈ e7Weights56, (-μ) := by
        conv_lhs => rw [← e7_char_self_dual.1]
        rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
      have h0 : ∑ μ ∈ e7Weights56, μ = 0 := by
        ext i; have hi := congrFun hS i; simp only [Finset.sum_apply, Pi.neg_apply, Finset.sum_neg_distrib, Pi.zero_apply] at hi ⊢; omega
      simpa [e7Weights56, List.sum_toFinset _ e7Weights56List_nodup] using h0
    have hP7_sum : e7PosRootsList.sum = (2 : ℤ) • e7Rho := by
      simpa [e7PosRoots, List.sum_toFinset _ e7PosRootsList_nodup] using e7_char_dims_and_weylDims.2.2
    rw [e8PosRoots, List.sum_toFinset _ e8PosRootsList_nodup, List.map_id']
    refine e8Proj7_chargeQ_injective ?_ ?_
    · rw [hproj_sum, e8PosRootsList, List.map_append, List.map_append, List.sum_append, List.sum_append,
        e8RootsP1List, List.map_map, List.map_map]
      simp only [Function.comp_def, e8Proj7_e8FromE7Q, List.map_id', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h56_zero, hP7_sum]
      decide
    · rw [hq_sum, e8PosRootsList, List.map_append, List.map_append, List.sum_append, List.sum_append]
      have hqP1 : (e8RootsP1List.map e8ChargeQ).sum = 56 := by
        rw [List.map_congr_left (fun a ha => e8ChargeQ_rootsP1 ha), List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one,
          e8RootsP1List, List.length_map, show e7Weights56List.length = 56 by rw [← List.toFinset_card_of_nodup e7Weights56List_nodup]; exact card_e7Weights56]; norm_num
      have hqP0 : ((e7PosRootsList.map fun a => e8FromE7Q a 0).map e8ChargeQ).sum = 0 := by
        rw [List.map_congr_left (fun a ha => e8ChargeQ_pos0 ha), List.map_const', List.sum_replicate, smul_zero]
      rw [hqP1, hqP0]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, e8ChargeQ_omega7]; decide
  have hdim (lam : Fin 8 → ℕ) : e8WeylDim lam =
      ((((fun i => (lam i : ℤ) + 1) ⬝ᵥ (e8Gram *ᵥ e8Omega7)) *
        (e7Weights56List.map fun μ => (fun i => (lam i : ℤ) + 1) ⬝ᵥ (e8Gram *ᵥ e8FromE7Q μ 1)).prod *
        ((e6PosRootsList.map fun a => (fun i => (lam i : ℤ) + 1) ⬝ᵥ (e8Gram *ᵥ e8FromE7Q (e7FromE6Q a 0) 0)).prod *
         (e6Weights27List.map fun x => (fun i => (lam i : ℤ) + 1) ⬝ᵥ (e8Gram *ᵥ e8FromE7Q (e7FromE6Q x 2) 0)).prod)) /
       ((e8Rho ⬝ᵥ (e8Gram *ᵥ e8Omega7)) *
        (e7Weights56List.map fun μ => e8Rho ⬝ᵥ (e8Gram *ᵥ e8FromE7Q μ 1)).prod *
        ((e6PosRootsList.map fun a => e8Rho ⬝ᵥ (e8Gram *ᵥ e8FromE7Q (e7FromE6Q a 0) 0)).prod *
         (e6Weights27List.map fun x => e8Rho ⬝ᵥ (e8Gram *ᵥ e8FromE7Q (e7FromE6Q x 2) 0)).prod))).toNat := by
    simp only [e8WeylDim, e8PosRootsList, e8RootsP1List, e7PosRootsList, e7RootsP2List,
      List.map_append, List.prod_append, List.map_map, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; rfl
  exact ⟨⟨rfl, by simp [e8Char248, hr]; norm_num⟩,
    ⟨by rw [hdim]; decide, by rw [hdim]; decide, by rw [hdim]; decide,
     by rw [hdim]; decide, by rw [hdim]; decide, by rw [hdim]; decide⟩, hsum⟩

/-- **Self-Duality / Reality of `E₈` Characters:** because `-1 ∈ W(E₈)`, `e8Roots` is closed under
negation, so `e8Char248` is strictly real on `T⁸`. -/
theorem e8_char_self_dual :
    e8Roots.image (-·) = e8Roots ∧ ∀ θ : Fin 8 → ℝ, star (e8Char248 θ) = e8Char248 θ := by
  have hR_img : e8Roots.image (-·) = e8Roots := by
    ext y; simp only [Finset.mem_image]
    have hneg : ∀ α ∈ e8Roots, -α ∈ e8Roots := fun α hα => by simpa [e8NegOne_smul] using e8Weyl_mem_roots e8NegOne hα
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hneg x hx, fun hy => ⟨-y, hneg y hy, neg_neg y⟩⟩
  refine ⟨hR_img, fun θ => ?_⟩
  unfold e8Char248; rw [star_add, star_sum]; simp_rw [star_torusChar]
  rw [← Finset.sum_image (f := fun α => torusChar 8 α θ) (fun _ _ _ _ h => neg_injective h), hR_img]; simp

private def e8OnWall (c : Fin 8 → ℤ) : Bool := decide (∃ i : Fin 8, c i = 0)
private lemma e8Alt_zero_of_wall (c : Fin 8 → ℤ) (h : e8OnWall c = true) (θ : Fin 8 → ℝ) : weylAlt e8CompactWeylData c θ = 0 := by
  obtain ⟨k, hk⟩ := of_decide_eq_true h
  refine weylAlt_eq_zero_of_odd_fix e8CompactWeylData (w := e8Refl k) ?_ (e8Refl_sign k) θ
  change (e8Refl k) • c = c; rw [e8Refl_mulVec, hk, zero_smul, sub_zero]
private lemma e8Alt_neg_of_refl (k : Fin 8) {c d : Fin 8 → ℤ} (h : (e8Refl k) • c = d) (θ : Fin 8 → ℝ) :
    weylAlt e8CompactWeylData d θ = -weylAlt e8CompactWeylData c θ := by
  have hs := weylAlt_smul e8CompactWeylData (e8Refl k) c θ
  change weylAlt e8CompactWeylData ((e8Refl k) • c) θ = ((e8WeylSign (e8Refl k) : ℤ) : ℂ) * weylAlt e8CompactWeylData c θ at hs
  rw [h, e8Refl_sign k] at hs; simpa using hs
private lemma e8_list_sum_filter (L : List (Fin 8 → ℤ)) (s : Fin 8 → ℤ) (θ : Fin 8 → ℝ) :
    (L.map fun c => weylAlt e8CompactWeylData (s + c) θ).sum =
      ((L.filter fun c => !e8OnWall (s + c)).map fun c => weylAlt e8CompactWeylData (s + c) θ).sum := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]; cases hw : e8OnWall (s + a); simp; simp [e8Alt_zero_of_wall (s + a) hw θ]

/-- **Exact `E₈` Weyl Alternator Identities (`1, 248`, and `248 ⊗ 248 = 1 ⊕ 248 ⊕ 3875 ⊕ 27000 ⊕ 30380`).** -/
theorem e8_weylAlt_identities (θ : Fin 8 → ℝ) :
    e8WeylDenom θ * e8CharTriv θ = weylAlt e8CompactWeylData e8Rho θ ∧
    e8WeylDenom θ * e8Char248 θ = weylAlt e8CompactWeylData e8Shift248 θ ∧
    e8WeylDenom θ * (e8Char248 θ * e8Char248 θ) =
      weylAlt e8CompactWeylData e8Rho θ + weylAlt e8CompactWeylData e8Shift248 θ +
      weylAlt e8CompactWeylData e8Shift3875 θ + weylAlt e8CompactWeylData e8Shift27000 θ +
      weylAlt e8CompactWeylData e8Shift30380 θ := by
  have hmulR (s : Fin 8 → ℤ) : weylAlt e8CompactWeylData s θ * (∑ c ∈ e8Roots, torusChar 8 c θ) =
      ((e8RootsList.filter fun c => !e8OnWall (s + c)).map fun c => weylAlt e8CompactWeylData (s + c) θ).sum := by
    rw [show weylAlt e8CompactWeylData s θ * (∑ c ∈ e8Roots, torusChar 8 c θ) = ∑ c ∈ e8Roots, weylAlt e8CompactWeylData (s + c) θ by
      simpa using weylAlt_mul_invariant_char e8CompactWeylData s e8Roots (fun _ => 1) (fun w _ h => e8Weyl_mem_roots w h) (fun _ _ _ => rfl) θ,
      e8Roots, List.sum_toFinset _ e8RootsList_nodup, e8_list_sum_filter]
  have hfilt_split (s : Fin 8 → ℤ) : e8RootsList.filter (fun c => !e8OnWall (s + c)) =
      ([e8Omega7].filter fun c => !e8OnWall (s + c)) ++
      (e8RootsP1List.filter fun c => !e8OnWall (s + c)) ++
      ((e7Roots0List.map fun a => e8FromE7Q a 0).filter fun c => !e8OnWall (s + c)) ++
      ((e7RootsP2List.map fun a => e8FromE7Q a 0).filter fun c => !e8OnWall (s + c)) ++
      ((e7RootsM2List.map fun a => e8FromE7Q a 0).filter fun c => !e8OnWall (s + c)) ++
      (e8RootsM1List.filter fun c => !e8OnWall (s + c)) ++
      ([-e8Omega7].filter fun c => !e8OnWall (s + c)) := by
    simp only [e8RootsList, e8Roots0List, e7RootsList, List.map_append, List.filter_append, List.append_assoc]
  have h248 : e8WeylDenom θ * e8Char248 θ = weylAlt e8CompactWeylData e8Shift248 θ := by
    rw [e8WeylDenom, e8Char248, mul_add, hmulR, hfilt_split,
      show [e8Omega7].filter (fun c => !e8OnWall (e8Rho + c)) = [e8Omega7] by decide,
      show e8RootsP1List.filter (fun c => !e8OnWall (e8Rho + c)) = [] by decide,
      show (e7Roots0List.map fun a => e8FromE7Q a 0).filter (fun c => !e8OnWall (e8Rho + c)) =
        [![1, 0, -2, 1, 0, 0, 0, 0], ![0, -2, 0, 1, 0, 0, 0, 0], ![0, 1, 1, -2, 1, 0, 0, 0],
         ![0, 0, 0, 1, -2, 1, 0, 0], ![0, 0, 0, 0, 1, -2, 1, 0], ![-2, 0, 1, 0, 0, 0, 0, 0]] by decide,
      show (e7RootsP2List.map fun a => e8FromE7Q a 0).filter (fun c => !e8OnWall (e8Rho + c)) = [] by decide,
      show (e7RootsM2List.map fun a => e8FromE7Q a 0).filter (fun c => !e8OnWall (e8Rho + c)) = [![0, 0, 0, 0, 0, 1, -2, 1]] by decide,
      show e8RootsM1List.filter (fun c => !e8OnWall (e8Rho + c)) = [![0, 0, 0, 0, 0, 0, 1, -2]] by decide,
      show [-e8Omega7].filter (fun c => !e8OnWall (e8Rho + c)) = [] by decide]
    simp only [List.append_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show e8Rho + e8Omega7 = e8Shift248 by decide,
      e8Alt_neg_of_refl 2 (c := e8Rho) (d := e8Rho + ![1, 0, -2, 1, 0, 0, 0, 0]) (by rw [e8Refl_mulVec]; decide) θ,
      e8Alt_neg_of_refl 1 (c := e8Rho) (d := e8Rho + ![0, -2, 0, 1, 0, 0, 0, 0]) (by rw [e8Refl_mulVec]; decide) θ,
      e8Alt_neg_of_refl 3 (c := e8Rho) (d := e8Rho + ![0, 1, 1, -2, 1, 0, 0, 0]) (by rw [e8Refl_mulVec]; decide) θ,
      e8Alt_neg_of_refl 4 (c := e8Rho) (d := e8Rho + ![0, 0, 0, 1, -2, 1, 0, 0]) (by rw [e8Refl_mulVec]; decide) θ,
      e8Alt_neg_of_refl 5 (c := e8Rho) (d := e8Rho + ![0, 0, 0, 0, 1, -2, 1, 0]) (by rw [e8Refl_mulVec]; decide) θ,
      e8Alt_neg_of_refl 0 (c := e8Rho) (d := e8Rho + ![-2, 0, 1, 0, 0, 0, 0, 0]) (by rw [e8Refl_mulVec]; decide) θ,
      e8Alt_neg_of_refl 6 (c := e8Rho) (d := e8Rho + ![0, 0, 0, 0, 0, 1, -2, 1]) (by rw [e8Refl_mulVec]; decide) θ,
      e8Alt_neg_of_refl 7 (c := e8Rho) (d := e8Rho + ![0, 0, 0, 0, 0, 0, 1, -2]) (by rw [e8Refl_mulVec]; decide) θ]; ring
  have h248_248 : e8WeylDenom θ * (e8Char248 θ * e8Char248 θ) =
      weylAlt e8CompactWeylData e8Rho θ + weylAlt e8CompactWeylData e8Shift248 θ +
      weylAlt e8CompactWeylData e8Shift3875 θ + weylAlt e8CompactWeylData e8Shift27000 θ +
      weylAlt e8CompactWeylData e8Shift30380 θ := by
    rw [← mul_assoc, h248, e8Char248, mul_add, hmulR, hfilt_split,
      show [e8Omega7].filter (fun c => !e8OnWall (e8Shift248 + c)) = [e8Omega7] by decide,
      show e8RootsP1List.filter (fun c => !e8OnWall (e8Shift248 + c)) = [![0, 0, 0, 0, 0, 0, 1, -1]] by decide,
      show (e7Roots0List.map fun a => e8FromE7Q a 0).filter (fun c => !e8OnWall (e8Shift248 + c)) =
        [![1, 0, -2, 1, 0, 0, 0, 0], ![0, -2, 0, 1, 0, 0, 0, 0], ![0, 1, 1, -2, 1, 0, 0, 0],
         ![0, 0, 0, 1, -2, 1, 0, 0], ![0, 0, 0, 0, 1, -2, 1, 0], ![-2, 0, 1, 0, 0, 0, 0, 0]] by decide,
      show (e7RootsP2List.map fun a => e8FromE7Q a 0).filter (fun c => !e8OnWall (e8Shift248 + c)) = [![1, 0, 0, 0, 0, 0, 0, -1]] by decide,
      show (e7RootsM2List.map fun a => e8FromE7Q a 0).filter (fun c => !e8OnWall (e8Shift248 + c)) = [![0, 0, 0, 0, 0, 1, -2, 1]] by decide,
      show e8RootsM1List.filter (fun c => !e8OnWall (e8Shift248 + c)) = [] by decide,
      show [-e8Omega7].filter (fun c => !e8OnWall (e8Shift248 + c)) = [-e8Omega7] by decide]
    simp only [List.append_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show e8Shift248 + e8Omega7 = e8Shift27000 by decide,
      show e8Shift248 + ![0, 0, 0, 0, 0, 0, 1, -1] = e8Shift30380 by decide,
      show e8Shift248 + ![1, 0, 0, 0, 0, 0, 0, -1] = e8Shift3875 by decide,
      show e8Shift248 + (-e8Omega7) = e8Rho by decide,
      e8Alt_neg_of_refl 2 (c := e8Shift248) (d := e8Shift248 + ![1, 0, -2, 1, 0, 0, 0, 0]) (by rw [e8Refl_mulVec]; decide) θ,
      e8Alt_neg_of_refl 1 (c := e8Shift248) (d := e8Shift248 + ![0, -2, 0, 1, 0, 0, 0, 0]) (by rw [e8Refl_mulVec]; decide) θ,
      e8Alt_neg_of_refl 3 (c := e8Shift248) (d := e8Shift248 + ![0, 1, 1, -2, 1, 0, 0, 0]) (by rw [e8Refl_mulVec]; decide) θ,
      e8Alt_neg_of_refl 4 (c := e8Shift248) (d := e8Shift248 + ![0, 0, 0, 1, -2, 1, 0, 0]) (by rw [e8Refl_mulVec]; decide) θ,
      e8Alt_neg_of_refl 5 (c := e8Shift248) (d := e8Shift248 + ![0, 0, 0, 0, 1, -2, 1, 0]) (by rw [e8Refl_mulVec]; decide) θ,
      e8Alt_neg_of_refl 0 (c := e8Shift248) (d := e8Shift248 + ![-2, 0, 1, 0, 0, 0, 0, 0]) (by rw [e8Refl_mulVec]; decide) θ,
      e8Alt_neg_of_refl 6 (c := e8Shift248) (d := e8Shift248 + ![0, 0, 0, 0, 0, 1, -2, 1]) (by rw [e8Refl_mulVec]; decide) θ]; ring
  exact ⟨by simp [e8CharTriv, e8WeylDenom], h248, h248_248⟩

/-- **8D `E₈` Maximal-Torus Character Orthonormality with Weyl Density `|Δ_{E₈}|² / 696729600`.** -/
theorem e8_weylInner_orthonormal :
    let D := e8CompactWeylData; let Δ := e8WeylDenom
    weylInner D Δ e8CharTriv e8CharTriv = 1 ∧ weylInner D Δ e8Char248 e8Char248 = 1 ∧
    weylInner D Δ e8CharTriv e8Char248 = 0 ∧
    weylInner D Δ (fun θ => e8Char248 θ * e8Char248 θ) e8CharTriv = 1 ∧
    weylInner D Δ (fun θ => e8Char248 θ * e8Char248 θ) e8Char248 = 1 ∧
    weylInner D Δ (fun θ => e8Char248 θ * e8Char248 θ) (fun θ => e8Char248 θ * e8Char248 θ) = 5 := by
  have hdom : ∀ s ∈ ([e8Rho, e8Shift248, e8Shift3875, e8Shift27000, e8Shift30380] : List (Fin 8 → ℤ)),
      e8CompactWeylData.IsStrictDom s := fun s hs i => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> decide
  have hR := hdom e8Rho (by simp); have h248 := hdom e8Shift248 (by simp)
  let sA : Fin 5 → (Fin 8 → ℤ) := ![e8Rho, e8Shift248, e8Shift3875, e8Shift27000, e8Shift30380]
  have hsA : ∀ k ∈ (Finset.univ : Finset (Fin 5)), e8CompactWeylData.IsStrictDom (sA k) := fun k _ => by
    fin_cases k <;> exact hdom _ (by simp [sA])
  have hAinj : ∀ k₁ ∈ (Finset.univ : Finset (Fin 5)), ∀ k₂ ∈ (Finset.univ : Finset (Fin 5)), sA k₁ = sA k₂ → k₁ = k₂ :=
    fun k₁ _ k₂ _ h => by fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact absurd h (by decide)
  have hdecA (θ : Fin 8 → ℝ) : e8WeylDenom θ * (e8Char248 θ * e8Char248 θ) =
      ∑ k ∈ (Finset.univ : Finset (Fin 5)), (1 : ℂ) * weylAlt e8CompactWeylData (sA k) θ := by
    rw [(e8_weylAlt_identities θ).2.2]; simp [Fin.sum_univ_five, sA]
  refine ⟨by simpa using compact_weylInner_orthogonality e8CompactWeylData hR hR (fun θ => (e8_weylAlt_identities θ).1) (fun θ => (e8_weylAlt_identities θ).1),
    by simpa using compact_weylInner_orthogonality e8CompactWeylData h248 h248 (fun θ => (e8_weylAlt_identities θ).2.1) (fun θ => (e8_weylAlt_identities θ).2.1),
    by simpa [show e8Rho ≠ e8Shift248 by decide] using compact_weylInner_orthogonality e8CompactWeylData hR h248 (fun θ => (e8_weylAlt_identities θ).1) (fun θ => (e8_weylAlt_identities θ).2.1),
    by rw [compact_weylInner_decomp_multiplicity e8CompactWeylData Finset.univ (fun _ => 1) sA hsA hR hdecA (fun θ => (e8_weylAlt_identities θ).1), Fin.sum_univ_five]
       simp [sA, show e8Shift248 ≠ e8Rho by decide, show e8Shift3875 ≠ e8Rho by decide, show e8Shift27000 ≠ e8Rho by decide, show e8Shift30380 ≠ e8Rho by decide],
    by rw [compact_weylInner_decomp_multiplicity e8CompactWeylData Finset.univ (fun _ => 1) sA hsA h248 hdecA (fun θ => (e8_weylAlt_identities θ).2.1), Fin.sum_univ_five]
       simp [sA, show e8Rho ≠ e8Shift248 by decide, show e8Shift3875 ≠ e8Shift248 by decide, show e8Shift27000 ≠ e8Shift248 by decide, show e8Shift30380 ≠ e8Shift248 by decide],
    by rw [compact_weylInner_decomp_norm_sq e8CompactWeylData Finset.univ (fun _ => 1) sA hsA hAinj hdecA]; norm_num⟩

/-- Master summary theorem for rank-8 exceptional compact `E₈` maximal-torus Weyl character orthogonality. -/
theorem compact_e8_torus_orthogonality_master :
    Fintype.card e8CompactWeylData.W = 696729600 ∧ e8Cartan = CartanMatrix.E₈ ∧
    e8RootLattice = ⊤ ∧ (∃ M : E8Weyl, M.val = -1) ∧
    (e8Roots.card = 240 ∧ e8PosRoots.card = 120 ∧ e8NegRoots.card = 120) ∧
    (∀ lam mu : Fin 8 → ℕ,
      ((1 : ℂ) / ((696729600 : ℂ) * (2 * Real.pi : ℂ) ^ 8)) *
        torusIntegral 8 (fun θ => weylAlt e8CompactWeylData (fun i => (lam i : ℤ) + 1) θ *
          star (weylAlt e8CompactWeylData (fun i => (mu i : ℤ) + 1) θ)) = if lam = mu then 1 else 0) ∧
    (e8CharTriv 0 = 1 ∧ e8Char248 0 = 248) ∧
    (∀ θ : Fin 8 → ℝ, star (e8Char248 θ) = e8Char248 θ) ∧
    (weylInner e8CompactWeylData e8WeylDenom e8CharTriv e8CharTriv = 1 ∧
     weylInner e8CompactWeylData e8WeylDenom e8Char248 e8Char248 = 1 ∧
     weylInner e8CompactWeylData e8WeylDenom e8CharTriv e8Char248 = 0 ∧
     weylInner e8CompactWeylData e8WeylDenom (fun θ => e8Char248 θ * e8Char248 θ) e8CharTriv = 1 ∧
     weylInner e8CompactWeylData e8WeylDenom (fun θ => e8Char248 θ * e8Char248 θ) e8Char248 = 1 ∧
     weylInner e8CompactWeylData e8WeylDenom (fun θ => e8Char248 θ * e8Char248 θ) (fun θ => e8Char248 θ * e8Char248 θ) = 5) :=
  ⟨card_e8Weyl, e8Cartan_eq_mathlib, e8RootLattice_eq_top, e8_neg_one_mem_weyl,
    ⟨card_e8Roots, card_e8PosRoots, card_e8NegRoots⟩,
    e8_all_dominant_torus_orthogonality, e8_char_dims_and_weylDims.1,
    e8_char_self_dual.2, e8_weylInner_orthonormal⟩

end
end EverythingIsALie.CompactLie.E8
