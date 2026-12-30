/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterReroot
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterConnected

/-!
# Spatial Kotecký–Preiss Ratio Bound and Block Grid Geometry

Provides two building blocks for cluster-expansion decay bounds:

1. **Sharp spatial-weighted polymer ratio difference (`polymerRatio_diff_le_weight`):**
   under the half-budget Kotecký–Preiss criterion `∑_{N(γ)} ‖z‖ e^a ≤ a γ / 2` and a
   nonnegative contraction weight `w` (`∑_{N(γ)} ‖z‖ e^a w ≤ w γ`, `1 ≤ w` on `B \ A`),
   proves the volume-independent constant-`1` difference bound
   `‖Z(B \ T)/Z(B) - Z(A \ T)/Z(A)‖ ≤ (∑_{γ ∈ T} ‖z γ‖ e^{a γ} w γ) * exp (∑_{γ ∈ T} ‖z γ‖ e^{a γ})`.
2. **Polymer diameter and block distance (`polyDiam`, `gridDistBlock`):**
   diameter bounds along rooted trees (`polyDiam_le_sum_tree_add_two`) and triangle
   inequalities for `gridDistBlock` (`gridDistBlock_triangle_of_mem`, `gridDistBlock_symm`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.PolymerCluster

noncomputable section

/-! ### 1. Sharp Spatial-Weighted Kotecký–Preiss Ratio Difference -/

/-- **Sharp Spatial-Weighted Polymer Ratio Difference (`polymerRatio_diff_le_weight`):**
under the half-budget Kotecký–Preiss criterion `∑_{N(γ)} ‖z‖ e^a ≤ a γ / 2` and a nonnegative
weight `w` contracting under `closedNbhd` (`∑_{N(γ)} ‖z‖ e^a w ≤ w γ`) with `1 ≤ w` on `B \ A`,
bounds `‖Z(B \ T) / Z(B) - Z(A \ T) / Z(A)‖` uniformly in volume with constant `1`. -/
theorem polymerRatio_diff_le_weight {P : Type*} [DecidableEq P]
    {incompat : P → P → Prop} [DecidableRel incompat]
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {z : P → ℂ} {a w : P → ℝ} {Λ : Finset P}
    (ha0 : ∀ γ ∈ Λ, 0 ≤ a γ) (hw0 : ∀ γ ∈ Λ, 0 ≤ w γ)
    (hKP_half : ∀ γ ∈ Λ, ∑ γ' ∈ closedNbhd incompat Λ γ, ‖z γ'‖ * Real.exp (a γ') ≤ a γ / 2)
    (hw_step : ∀ γ ∈ Λ, ∑ γ' ∈ closedNbhd incompat Λ γ, ‖z γ'‖ * Real.exp (a γ') * w γ' ≤ w γ) :
    ∀ n : ℕ, ∀ {A B T : Finset P}, B.card = n → A ⊆ B → B ⊆ Λ → T ⊆ B →
      (∀ γ ∈ B \ A, 1 ≤ w γ) →
      ‖polymerZ incompat z (B \ T) / polymerZ incompat z B -
        polymerZ incompat z (A \ T) / polymerZ incompat z A‖ ≤
        (∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ) * w γ) *
          Real.exp (∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ)) := by
  have hKP : KoteckyPreissCond incompat z a Λ :=
    ⟨ha0, fun γ hγ => (hKP_half γ hγ).trans (by linarith [ha0 γ hγ])⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B T hcard hAB hBΛ hTB hwBA
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.sdiff_empty, Finset.sdiff_empty,
        div_self (polymerZ_ne_zero hRefl hSymm (hKP.mono hBΛ)),
        div_self (polymerZ_ne_zero hRefl hSymm (hKP.mono (hAB.trans hBΛ))),
        sub_self, norm_zero, Finset.sum_empty, zero_mul]
    | insert γ₀ T hγ₀T ihT =>
      have hTsubB : T ⊆ B := fun x hx => hTB (Finset.mem_insert_of_mem hx)
      have hγ₀B : γ₀ ∈ B := hTB (Finset.mem_insert_self γ₀ T)
      set CB := B \ T
      set CA := A \ T
      have hCACB : CA ⊆ CB := Finset.sdiff_subset_sdiff hAB Finset.Subset.rfl
      have hCBΛ : CB ⊆ Λ := Finset.sdiff_subset.trans hBΛ
      have hCAΛ : CA ⊆ Λ := hCACB.trans hCBΛ
      have hKPCB := hKP.mono hCBΛ
      have hKPCA := hKP.mono hCAΛ
      have hneCB := polymerZ_ne_zero hRefl hSymm hKPCB
      have hneCA := polymerZ_ne_zero hRefl hSymm hKPCA
      have hγ₀CB : γ₀ ∈ CB := Finset.mem_sdiff.mpr ⟨hγ₀B, hγ₀T⟩
      set pB : ℂ := polymerZ incompat z CB / polymerZ incompat z B
      set pA : ℂ := polymerZ incompat z CA / polymerZ incompat z A
      set qB : ℂ := polymerZ incompat z (CB.erase γ₀) / polymerZ incompat z CB
      set qA : ℂ := polymerZ incompat z (CA.erase γ₀) / polymerZ incompat z CA
      set x₀ : ℝ := ‖z γ₀‖ * Real.exp (a γ₀)
      set S : ℝ := ∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ)
      set W : ℝ := ∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ) * w γ
      have hx₀_nn : 0 ≤ x₀ := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      have hW_nn : 0 ≤ W := Finset.sum_nonneg fun γ hγ =>
        mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (hw0 γ (hBΛ (hTsubB hγ)))
      have hqB_le : ‖qB‖ ≤ Real.exp x₀ :=
        (polymerZ_ne_zero_and_ratio_bound hRefl hSymm hKPCB CB Finset.Subset.rfl).2.1 γ₀ hγ₀CB
      have hpA_le : ‖pA‖ ≤ Real.exp (x₀ + S) := by
        have hTA_eq : CA = A \ (T ∩ A) := by
          ext x; simp only [CA, Finset.mem_sdiff, Finset.mem_inter]; tauto
        have h1 : ‖pA‖ ≤ Real.exp (∑ γ ∈ T ∩ A, ‖z γ‖ * Real.exp (a γ)) := by
          dsimp only [pA]; rw [hTA_eq]
          exact polymerZ_sdiff_ratio_le hRefl hSymm (hKP.mono (hAB.trans hBΛ)) Finset.inter_subset_right
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        have hsub : (∑ γ ∈ T ∩ A, ‖z γ‖ * Real.exp (a γ)) ≤ S :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ =>
            mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
        linarith
      have hqDiff : ‖qB - qA‖ ≤ x₀ * w γ₀ := by
        by_cases hγ₀A : γ₀ ∈ A
        · have hγ₀CA : γ₀ ∈ CA := Finset.mem_sdiff.mpr ⟨hγ₀A, hγ₀T⟩
          set CB' := CB.erase γ₀
          set CA' := CA.erase γ₀
          set NB := closedNbhd incompat CB γ₀
          set NA := closedNbhd incompat CA γ₀
          set N' := NB.erase γ₀
          have hCA'CB' : CA' ⊆ CB' := Finset.erase_subset_erase γ₀ hCACB
          have hCB'Λ : CB' ⊆ Λ := (Finset.erase_subset _ _).trans hCBΛ
          have hN'sub : N' ⊆ CB' := Finset.erase_subset_erase γ₀ (closedNbhd_subset CB γ₀)
          have hlt : CB'.card < n := by
            have h1 : CB'.card < CB.card := Finset.card_erase_lt_of_mem hγ₀CB
            have h2 : CB.card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
            omega
          have hw_sub : ∀ γ ∈ CB' \ CA', 1 ≤ w γ := fun γ hγ => by
            have h1 := Finset.mem_sdiff.mp hγ
            have h2 := Finset.mem_erase.mp h1.1
            have h3 := Finset.mem_sdiff.mp h2.2
            refine hwBA γ (Finset.mem_sdiff.mpr ⟨h3.1, fun hA => h1.2 ?_⟩)
            exact Finset.mem_erase.mpr ⟨h2.1, Finset.mem_sdiff.mpr ⟨hA, h3.2⟩⟩
          have hrec_diff := ih CB'.card hlt rfl hCA'CB' hCB'Λ hN'sub hw_sub
          have hCB_sdiff : CB \ NB = CB' \ N' := by
            ext x; simp only [CB', N', NB, Finset.mem_sdiff, Finset.mem_erase]
            exact ⟨fun ⟨hx, hnot⟩ => ⟨⟨fun h => hnot (h.symm ▸ mem_closedNbhd_self hRefl hγ₀CB), hx⟩, fun h => hnot h.2⟩,
              fun ⟨⟨hne, hx⟩, hnot⟩ => ⟨hx, fun h => hnot ⟨hne, h⟩⟩⟩
          have hCA_sdiff : CA \ NA = CA' \ N' := by
            ext x; simp only [CA', N', NB, NA, closedNbhd, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter]
            constructor
            · rintro ⟨hxA, hnot⟩
              exact ⟨⟨fun h => hnot ⟨hxA, h.symm ▸ hRefl γ₀⟩, hxA⟩, fun ⟨_, hxB, hinc⟩ => hnot ⟨hxA, hinc⟩⟩
            · rintro ⟨⟨hne, hxA⟩, hnot⟩
              exact ⟨hxA, fun ⟨_, hinc⟩ => hnot ⟨hne, hCACB hxA, hinc⟩⟩
          set rB : ℂ := polymerZ incompat z (CB' \ N') / polymerZ incompat z CB'
          set rA : ℂ := polymerZ incompat z (CA' \ N') / polymerZ incompat z CA'
          have hneCB' := polymerZ_ne_zero hRefl hSymm (hKP.mono hCB'Λ)
          have hneCA' := polymerZ_ne_zero hRefl hSymm (hKP.mono (hCA'CB'.trans hCB'Λ))
          have hq_id : qB - qA = -z γ₀ * (rB - rA) * qB * qA := by
            have hZB := polymerZ_eq_erase_add_mul_sdiff_closedNbhd hRefl hSymm z hγ₀CB
            have hZA := polymerZ_eq_erase_add_mul_sdiff_closedNbhd hRefl hSymm z hγ₀CA
            rw [show closedNbhd incompat CB γ₀ = NB from rfl, hCB_sdiff] at hZB
            rw [show closedNbhd incompat CA γ₀ = NA from rfl, hCA_sdiff] at hZA
            change polymerZ incompat z CB = polymerZ incompat z CB' + z γ₀ * polymerZ incompat z (CB' \ N') at hZB
            change polymerZ incompat z CA = polymerZ incompat z CA' + z γ₀ * polymerZ incompat z (CA' \ N') at hZA
            change polymerZ incompat z CB' / polymerZ incompat z CB -
                polymerZ incompat z CA' / polymerZ incompat z CA =
              -z γ₀ * (polymerZ incompat z (CB' \ N') / polymerZ incompat z CB' -
                polymerZ incompat z (CA' \ N') / polymerZ incompat z CA') *
              (polymerZ incompat z CB' / polymerZ incompat z CB) *
              (polymerZ incompat z CA' / polymerZ incompat z CA)
            field_simp [hneCB, hneCA, hneCB', hneCA']
            linear_combination polymerZ incompat z CB' * hZA - polymerZ incompat z CA' * hZB
          have hqA_le : ‖qA‖ ≤ Real.exp x₀ :=
            (polymerZ_ne_zero_and_ratio_bound hRefl hSymm hKPCA CA Finset.Subset.rfl).2.1 γ₀ hγ₀CA
          have hN'_sub_Λ : N' ⊆ closedNbhd incompat Λ γ₀ :=
            (Finset.erase_subset _ _).trans (closedNbhd_mono hCBΛ γ₀)
          have hw_N' : (∑ γ ∈ N', ‖z γ‖ * Real.exp (a γ) * w γ) ≤ w γ₀ :=
            (Finset.sum_le_sum_of_subset_of_nonneg hN'_sub_Λ fun γ hγ _ =>
              mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
                (hw0 γ (closedNbhd_subset Λ γ₀ hγ))).trans (hw_step γ₀ (hBΛ hγ₀B))
          have hsum_N' : 2 * x₀ + ∑ γ ∈ N', ‖z γ‖ * Real.exp (a γ) ≤ a γ₀ := by
            have hfull : x₀ + ∑ γ ∈ N', ‖z γ‖ * Real.exp (a γ) ≤ a γ₀ / 2 := by
              have hadd := Finset.add_sum_erase NB (fun γ => ‖z γ‖ * Real.exp (a γ))
                (mem_closedNbhd_self hRefl hγ₀CB)
              dsimp only [x₀, N']; rw [hadd]
              exact (Finset.sum_le_sum_of_subset_of_nonneg (closedNbhd_mono hCBΛ γ₀) fun _ _ _ =>
                mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans (hKP_half γ₀ (hBΛ hγ₀B))
            have hnn : 0 ≤ ∑ γ ∈ N', ‖z γ‖ * Real.exp (a γ) :=
              Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
            linarith
          rw [hq_id, norm_mul, norm_mul, norm_mul, norm_neg]
          have h1 : ‖rB - rA‖ ≤ w γ₀ * Real.exp (∑ γ ∈ N', ‖z γ‖ * Real.exp (a γ)) :=
            hrec_diff.trans (mul_le_mul_of_nonneg_right hw_N' (Real.exp_nonneg _))
          have h2 : ‖z γ₀‖ * ‖rB - rA‖ * ‖qB‖ * ‖qA‖ ≤
              ‖z γ₀‖ * (w γ₀ * Real.exp (∑ γ ∈ N', ‖z γ‖ * Real.exp (a γ))) *
                Real.exp x₀ * Real.exp x₀ := by
            have ha := mul_le_mul_of_nonneg_left h1 (norm_nonneg (z γ₀))
            have hb := mul_le_mul ha hqB_le (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (mul_nonneg (hw0 γ₀ (hBΛ hγ₀B)) (Real.exp_nonneg _)))
            exact mul_le_mul hb hqA_le (norm_nonneg _)
              (mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (hw0 γ₀ (hBΛ hγ₀B)) (Real.exp_nonneg _)))
                (Real.exp_nonneg _))
          refine h2.trans ?_
          have hexp_eq : Real.exp (∑ γ ∈ N', ‖z γ‖ * Real.exp (a γ)) * Real.exp x₀ * Real.exp x₀ =
              Real.exp (2 * x₀ + ∑ γ ∈ N', ‖z γ‖ * Real.exp (a γ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc ‖z γ₀‖ * (w γ₀ * Real.exp (∑ γ ∈ N', ‖z γ‖ * Real.exp (a γ))) * Real.exp x₀ * Real.exp x₀
              = ‖z γ₀‖ * w γ₀ * (Real.exp (∑ γ ∈ N', ‖z γ‖ * Real.exp (a γ)) * Real.exp x₀ * Real.exp x₀) := by ring
            _ = ‖z γ₀‖ * w γ₀ * Real.exp (2 * x₀ + ∑ γ ∈ N', ‖z γ‖ * Real.exp (a γ)) := by rw [hexp_eq]
            _ ≤ ‖z γ₀‖ * w γ₀ * Real.exp (a γ₀) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_N')
                  (mul_nonneg (norm_nonneg _) (hw0 γ₀ (hBΛ hγ₀B)))
            _ = x₀ * w γ₀ := by dsimp only [x₀]; ring
        · have hnotCA : γ₀ ∉ CA := fun h => hγ₀A (Finset.mem_sdiff.mp h).1
          have hqA1 : qA = 1 := by
            dsimp only [qA]; rw [Finset.erase_eq_of_notMem hnotCA, div_self hneCA]
          rw [hqA1]; dsimp only [qB]
          rw [polymerZ_erase_ratio_eq_one_sub_pinnedCorr hRefl hSymm hKPCB hγ₀CB]
          have hsub : 1 - pinnedCorr incompat z CB γ₀ - 1 = -pinnedCorr incompat z CB γ₀ := by ring
          rw [hsub, norm_neg]
          have hpin := pinnedActivity_bound hRefl hSymm hKPCB hγ₀CB
          have hw1 : 1 ≤ w γ₀ := hwBA γ₀ (Finset.mem_sdiff.mpr ⟨hγ₀B, hγ₀A⟩)
          calc ‖pinnedCorr incompat z CB γ₀‖ ≤ x₀ := hpin
            _ = x₀ * 1 := (mul_one x₀).symm
            _ ≤ x₀ * w γ₀ := mul_le_mul_of_nonneg_left hw1 hx₀_nn
      have ht1 : ‖(pB - pA) * qB‖ ≤ W * Real.exp (x₀ + S) := by
        rw [norm_mul, Real.exp_add, mul_comm (Real.exp x₀)]
        exact (mul_le_mul (ihT hTsubB) hqB_le (norm_nonneg _) (mul_nonneg hW_nn (Real.exp_nonneg _))).trans_eq (by ring)
      have ht2 : ‖pA * (qB - qA)‖ ≤ (x₀ * w γ₀) * Real.exp (x₀ + S) := by
        rw [norm_mul]
        exact (mul_le_mul hpA_le hqDiff (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
      have hsplit : polymerZ incompat z (B \ insert γ₀ T) / polymerZ incompat z B -
          polymerZ incompat z (A \ insert γ₀ T) / polymerZ incompat z A =
          (pB - pA) * qB + pA * (qB - qA) := by
        have hB' : B \ insert γ₀ T = CB.erase γ₀ := by
          ext x; simp only [CB, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        have hA' : A \ insert γ₀ T = CA.erase γ₀ := by
          ext x; simp only [CA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hB', hA']; simp only [pB, pA, qB, qA]; field_simp [hneCB, hneCA]; ring
      rw [hsplit, Finset.sum_insert hγ₀T, Finset.sum_insert hγ₀T]
      exact ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)

/-! ### 2. Polymer Diameter and Block Grid Distance -/

/-- Diameter of a finite set of unit squares `γ` in `gridDist`. -/
def polyDiam (γ : Finset (ℤ × ℤ)) : ℕ :=
  (γ ×ˢ γ).sup fun p => gridDist p.1 p.2

theorem gridDist_le_polyDiam {γ : Finset (ℤ × ℤ)} {Δ₁ Δ₂ : ℤ × ℤ} (h1 : Δ₁ ∈ γ) (h2 : Δ₂ ∈ γ) :
    gridDist Δ₁ Δ₂ ≤ polyDiam γ :=
  Finset.le_sup (f := fun p : (ℤ × ℤ) × (ℤ × ℤ) => gridDist p.1 p.2) (b := (Δ₁, Δ₂))
    (Finset.mem_product.mpr ⟨h1, h2⟩)

theorem polyDiam_le_sum_tree_add_two {γ : Finset (ℤ × ℤ)} {B₀ : Finset (ℤ × ℤ)}
    {hB₀ : B₀ ∈ toSingletons γ} {p : ↥(toSingletons γ) → ↥(toSingletons γ)}
    (hp : IsRootedTree (toSingletons γ) hB₀ p) :
    polyDiam γ ≤ ∑ e : ↥((toSingletons γ).erase B₀),
      (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
        (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) + 2) := by
  unfold polyDiam
  refine Finset.sup_le fun q hq => ?_
  have ⟨h1, h2⟩ := Finset.mem_product.mp hq
  exact gridDist_le_sum_tree_add_two hp h1 h2

/-- Minimum `gridDist` between two finite sets of unit squares `U_A, U_B` (`0` if either empty). -/
def gridDistBlock (U_A U_B : Finset (ℤ × ℤ)) : ℕ :=
  if h : (U_A ×ˢ U_B).Nonempty then ((U_A ×ˢ U_B).image fun p => gridDist p.1 p.2).min' (h.image _) else 0

theorem gridDistBlock_le {U_A U_B : Finset (ℤ × ℤ)} {Δ₁ Δ₂ : ℤ × ℤ}
    (h1 : Δ₁ ∈ U_A) (h2 : Δ₂ ∈ U_B) : gridDistBlock U_A U_B ≤ gridDist Δ₁ Δ₂ := by
  unfold gridDistBlock
  have hne : (U_A ×ˢ U_B).Nonempty := ⟨(Δ₁, Δ₂), Finset.mem_product.mpr ⟨h1, h2⟩⟩
  rw [dif_pos hne]
  have hmem : gridDist Δ₁ Δ₂ ∈ (U_A ×ˢ U_B).image (fun p : (ℤ × ℤ) × (ℤ × ℤ) => gridDist p.1 p.2) :=
    Finset.mem_image.mpr ⟨(Δ₁, Δ₂), Finset.mem_product.mpr ⟨h1, h2⟩, rfl⟩
  exact Finset.min'_le _ _ hmem

theorem exists_mem_gridDistBlock_eq {U_A U_B : Finset (ℤ × ℤ)} (hA : U_A.Nonempty) (hB : U_B.Nonempty) :
    ∃ Δ₁ ∈ U_A, ∃ Δ₂ ∈ U_B, gridDistBlock U_A U_B = gridDist Δ₁ Δ₂ := by
  have hne : (U_A ×ˢ U_B).Nonempty := hA.product hB
  unfold gridDistBlock; rw [dif_pos hne]
  obtain ⟨⟨Δ₁, Δ₂⟩, hp, hEq⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((U_A ×ˢ U_B).image fun p : (ℤ × ℤ) × (ℤ × ℤ) => gridDist p.1 p.2) (hne.image _))
  exact ⟨Δ₁, (Finset.mem_product.mp hp).1, Δ₂, (Finset.mem_product.mp hp).2, hEq.symm⟩

theorem gridDistBlock_symm (U_A U_B : Finset (ℤ × ℤ)) :
    gridDistBlock U_A U_B = gridDistBlock U_B U_A := by
  by_cases hA : U_A.Nonempty
  · by_cases hB : U_B.Nonempty
    · obtain ⟨Δ₁, h1, Δ₂, h2, hAB⟩ := exists_mem_gridDistBlock_eq hA hB
      obtain ⟨Δ₃, h3, Δ₄, h4, hBA⟩ := exists_mem_gridDistBlock_eq hB hA
      have hle1 : gridDistBlock U_A U_B ≤ gridDistBlock U_B U_A := by
        rw [hBA, gridDist_symm]; exact gridDistBlock_le h4 h3
      have hle2 : gridDistBlock U_B U_A ≤ gridDistBlock U_A U_B := by
        rw [hAB, gridDist_symm]; exact gridDistBlock_le h2 h1
      omega
    · have hB0 : U_B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      subst hB0; simp [gridDistBlock]
  · have hA0 : U_A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst hA0; simp [gridDistBlock]

theorem gridDistBlock_singleton (Δ₁ Δ₂ : ℤ × ℤ) :
    gridDistBlock {Δ₁} {Δ₂} = gridDist Δ₁ Δ₂ := by
  obtain ⟨a, ha, b, hb, heq⟩ := exists_mem_gridDistBlock_eq (Finset.singleton_nonempty Δ₁) (Finset.singleton_nonempty Δ₂)
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at heq; exact heq

theorem gridDistBlock_eq_zero_of_not_disjoint {U_A U_B : Finset (ℤ × ℤ)}
    (h : ¬ Disjoint U_A U_B) : gridDistBlock U_A U_B = 0 := by
  obtain ⟨Δ, h1, h2⟩ := Finset.not_disjoint_iff.mp h
  exact Nat.eq_zero_of_le_zero ((gridDistBlock_le h1 h2).trans (by simp [gridDist_self]))

theorem gridDistBlock_triangle_of_mem {U_A γ₁ γ₂ : Finset (ℤ × ℤ)} (hA : U_A.Nonempty)
    {Δ : ℤ × ℤ} (h1 : Δ ∈ γ₁) (h2 : Δ ∈ γ₂) :
    gridDistBlock U_A γ₁ ≤ gridDistBlock U_A γ₂ + polyDiam γ₂ + 2 := by
  obtain ⟨Δ_A, hΔA, Δ₂, hΔ2, heq⟩ := exists_mem_gridDistBlock_eq hA ⟨Δ, h2⟩
  calc gridDistBlock U_A γ₁ ≤ gridDist Δ_A Δ := gridDistBlock_le hΔA h1
    _ ≤ gridDist Δ_A Δ₂ + gridDist Δ₂ Δ + 2 := gridDist_triangle_add_two Δ_A Δ₂ Δ
    _ ≤ gridDistBlock U_A γ₂ + polyDiam γ₂ + 2 := by
        rw [heq]; have := gridDist_le_polyDiam hΔ2 h2; omega

theorem gridDistBlock_triangle_via_block {U_A U_B C : Finset (ℤ × ℤ)}
    (hA : U_A.Nonempty) (hB : U_B.Nonempty) (hC : C.Nonempty) :
    gridDistBlock U_A U_B ≤ gridDistBlock U_A C + gridDistBlock C U_B + polyDiam C + 4 := by
  obtain ⟨Δ_A, hΔA, Δ_1, hΔ1, heq1⟩ := exists_mem_gridDistBlock_eq hA hC
  obtain ⟨Δ_2, hΔ2, Δ_B, hΔB, heq2⟩ := exists_mem_gridDistBlock_eq hC hB
  calc gridDistBlock U_A U_B ≤ gridDist Δ_A Δ_B := gridDistBlock_le hΔA hΔB
    _ ≤ gridDist Δ_A Δ_1 + gridDist Δ_1 Δ_B + 2 := gridDist_triangle_add_two Δ_A Δ_1 Δ_B
    _ ≤ gridDist Δ_A Δ_1 + (gridDist Δ_1 Δ_2 + gridDist Δ_2 Δ_B + 2) + 2 := by
        have := gridDist_triangle_add_two Δ_1 Δ_2 Δ_B; omega
    _ ≤ gridDistBlock U_A C + gridDistBlock C U_B + polyDiam C + 4 := by
        rw [heq1, heq2]; have := gridDist_le_polyDiam hΔ1 hΔ2; omega

end

end SymmetryPhysics.QFT2D.Phi42D
