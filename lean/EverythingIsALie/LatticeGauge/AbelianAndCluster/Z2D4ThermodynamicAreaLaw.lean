/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D4Polymer

/-!
# Coupled 4D `ℤ₂` Lattice Gauge Theory: Uniform Polymer Area Law & Orthant-Boundary Limit

Instantiates the Kotecký–Preiss cluster expansion (`PolymerClusterExpansion.lean`) on the closed
2-surface polymer representation of coupled 4D `ℤ₂` lattice gauge theory (`LatticeZ2D4Polymer.lean`):
- Size-weighted metric boundary-sensitivity decay (`polymerRatio_diff_le_metric`) for unbounded
  connected polymers under `KoteckyPreissDecayCond`.
- Exact Wilson-loop polymer identity (`wilsonRectExpectation4D_eq_polymer_sum`) factoring every
  spanning surface into its boundary-connected core times the `PolymerCluster` ratio.
- Volume-uniform coupled 4D Wilson-loop area law (`wilsonRectExpectation4D_polymer_area_law`) via
  `polymerZ_sdiff_ratio_le` and the exact discrete minimal-surface lower bound `R * T ≤ γ₀.card`,
  holding for every box and every allowed loop position.
- Cauchy property and existence of the strictly positive limit (`tendsto_wilsonRectExpectation4D`,
  `tendsto_singlePlaqExpect4D`) on the half-space orthant `ℕ⁴` with free boundary conditions,
  for a loop on its boundary faces, along cubes `[0, n]⁴`, obeying the same area-law sandwich.
- Non-vacuity witness, positivity/exact sanity checks, and master summary theorem.
-/

namespace EverythingIsALie.LatticeGauge.Z2D4Thermo
open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.Z2D4 EverythingIsALie.LatticeGauge.PolymerCluster Filter Topology
open scoped BigOperators

/-! ### 1. Size-Weighted Metric Boundary-Sensitivity Decay for Unbounded Polymers -/

section MetricDecay
variable {P : Type*} [DecidableEq P] {incompat : P → P → Prop} [DecidableRel incompat]

private lemma exp_sub_one_le_mul_exp' (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
private lemma sdiff_insert_eq_sdiff_erase' (A S : Finset P) (x : P) : A \ insert x S = (A \ S).erase x := by
  ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto

private lemma polymerRatio_diff_le_metric_fuel
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {z : P → ℂ} {a b : P → ℝ} {size dist : P → ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ k : ℕ, ∀ {A B T : Finset P}, A ⊆ B → T ⊆ A → KoteckyPreissDecayCond incompat z a b B →
      (∀ γ ∈ B, 1 ≤ size γ) → (∀ γ ∈ B, a γ + δ * (size γ : ℝ) ≤ b γ) →
      (∀ γ ∈ B \ A, dist γ = 0) → (∀ γ ∈ B, ∀ γ' ∈ B, incompat γ γ' → dist γ ≤ dist γ' + size γ') →
      ‖polymerZ incompat z (B \ T) / polymerZ incompat z B - polymerZ incompat z (A \ T) / polymerZ incompat z A‖ ≤
        2 * (∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ) * (1 + a γ) * Real.exp (-δ * ((min k (dist γ) : ℕ) : ℝ))) *
          Real.exp (∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ)) := by
  intro k; induction k with
  | zero =>
    intro A B T hAB hTA hDecay _ _ _ _
    have hTB := hTA.trans hAB; set S : ℝ := ∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ)
    have hB1 := polymerZ_sdiff_ratio_sub_one_le hRefl hSymm hDecay.toKoteckyPreissCond hTB
    have hA1 := polymerZ_sdiff_ratio_sub_one_le hRefl hSymm (hDecay.mono hAB).toKoteckyPreissCond hTA
    have hSw : S ≤ ∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ) * (1 + a γ) * Real.exp (-δ * ((min 0 (dist γ) : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun γ hγ => by
        rw [Nat.zero_min, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
        have := mul_nonneg (norm_nonneg (z γ)) (Real.exp_nonneg (a γ)); nlinarith [hDecay.1 γ (hTB hγ)]
    have htri := norm_sub_le (polymerZ incompat z (B \ T) / polymerZ incompat z B - 1) (polymerZ incompat z (A \ T) / polymerZ incompat z A - 1)
    rw [sub_sub_sub_cancel_right] at htri; have hexp := exp_sub_one_le_mul_exp' S; nlinarith [Real.exp_pos S]
  | succ k ih =>
    intro A B T hAB hTA hDecay hSize hMargin hZero hTri
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.sdiff_empty, Finset.sdiff_empty, div_self (polymerZ_ne_zero hRefl hSymm hDecay.toKoteckyPreissCond),
        div_self (polymerZ_ne_zero hRefl hSymm (hDecay.mono hAB).toKoteckyPreissCond), sub_self, norm_zero, Finset.sum_empty, mul_zero, zero_mul]
    | insert γ₀ T hγ₀T ihT =>
      have hTsubA : T ⊆ A := fun x hx => hTA (Finset.mem_insert_of_mem hx)
      set CB := B \ T; set CA := A \ T; set NB := closedNbhd incompat CB γ₀; set NA := closedNbhd incompat CA γ₀; set Nfar := NB \ NA
      have hCBsubB : CB ⊆ B := Finset.sdiff_subset; have hCACB : CA ⊆ CB := Finset.sdiff_subset_sdiff hAB Finset.Subset.rfl
      have hγ₀CA : γ₀ ∈ CA := Finset.mem_sdiff.mpr ⟨hTA (Finset.mem_insert_self γ₀ T), hγ₀T⟩; have hγ₀CB := hCACB hγ₀CA
      have hDecCB := hDecay.mono hCBsubB; have hDecCA := hDecCB.mono hCACB
      have hKPCB := hDecCB.toKoteckyPreissCond; have hKPCA := hDecCA.toKoteckyPreissCond
      have hneCB := polymerZ_ne_zero hRefl hSymm hKPCB; have hneCA := polymerZ_ne_zero hRefl hSymm hKPCA
      have hNANB : NA ⊆ NB := closedNbhd_mono hCACB γ₀; have hUnion : NA ∪ Nfar = NB := Finset.union_sdiff_of_subset hNANB
      have hDisjN : Disjoint NA Nfar := disjoint_sdiff_self_right
      have hDiffSdiff : CB \ CA = B \ A := by
        ext u; simp only [CB, CA, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨huB, huT⟩, hnot⟩ => ⟨huB, fun huA => hnot ⟨huA, huT⟩⟩, fun ⟨huB, huA⟩ => ⟨⟨huB, fun huT => huA (hTsubA huT)⟩, fun h => huA h.1⟩⟩
      have hNfarBA : Nfar ⊆ B \ A := fun u hu => by
        rcases Finset.mem_sdiff.mp hu with ⟨huNB, huNotNA⟩; rcases Finset.mem_filter.mp huNB with ⟨huCB, hinc⟩
        rw [← hDiffSdiff]; exact Finset.mem_sdiff.mpr ⟨huCB, fun huCA => huNotNA (Finset.mem_filter.mpr ⟨huCA, hinc⟩)⟩
      have hNfarSub : Nfar ⊆ CB \ NA := fun u hu => Finset.mem_sdiff.mpr ⟨closedNbhd_subset (incompat := incompat) CB γ₀ (Finset.mem_sdiff.mp hu).1, (Finset.mem_sdiff.mp hu).2⟩
      set x : P → ℝ := fun γ => ‖z γ‖ * Real.exp (a γ); have hx_nn : ∀ γ, 0 ≤ x γ := fun γ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      set d₀ : ℝ := Real.exp (-δ * ((min (k + 1) (dist γ₀) : ℕ) : ℝ))
      have hTerm1 : ‖polymerZ incompat z (CB \ NB) / polymerZ incompat z CB - polymerZ incompat z (CB \ NA) / polymerZ incompat z CB‖ ≤
          2 * d₀ * (∑ γ' ∈ Nfar, x γ' * (1 + a γ') * Real.exp (δ * (size γ' : ℝ))) * Real.exp (∑ γ' ∈ NB, x γ') := by
        have hSdiffEq : CB \ NB = (CB \ NA) \ Nfar := by ext u; simp only [Nfar, Finset.mem_sdiff]; tauto
        have hneCBNA := polymerZ_ne_zero hRefl hSymm (hKPCB.mono (A := CB \ NA) Finset.sdiff_subset)
        rw [show polymerZ incompat z (CB \ NB) / polymerZ incompat z CB - polymerZ incompat z (CB \ NA) / polymerZ incompat z CB =
            (polymerZ incompat z (CB \ NA) / polymerZ incompat z CB) *
              (polymerZ incompat z ((CB \ NA) \ Nfar) / polymerZ incompat z (CB \ NA) - 1) by rw [hSdiffEq]; field_simp [hneCBNA], norm_mul]
        have hR1 := polymerZ_sdiff_ratio_le hRefl hSymm hKPCB ((closedNbhd_subset (incompat := incompat) CA γ₀).trans hCACB)
        have hR2 := (polymerZ_sdiff_ratio_sub_one_le hRefl hSymm (hKPCB.mono (A := CB \ NA) Finset.sdiff_subset) hNfarSub).trans (exp_sub_one_le_mul_exp' (∑ γ' ∈ Nfar, x γ'))
        have hSumN : (∑ γ' ∈ NA, x γ') + (∑ γ' ∈ Nfar, x γ') = ∑ γ' ∈ NB, x γ' := by rw [← Finset.sum_union hDisjN, hUnion]
        have hFarBound : ∑ γ' ∈ Nfar, x γ' ≤ d₀ * ∑ γ' ∈ Nfar, x γ' * (1 + a γ') * Real.exp (δ * (size γ' : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ' hγ' => ?_
          have hγ'NB := (Finset.mem_sdiff.mp hγ').1; have hγ'B := hCBsubB (closedNbhd_subset (incompat := incompat) CB γ₀ hγ'NB)
          have hMinLe : min (k + 1) (dist γ₀) ≤ size γ' := by have := hZero γ' (hNfarBA hγ'); have := hTri γ₀ (hCBsubB hγ₀CB) γ' hγ'B (Finset.mem_filter.mp hγ'NB).2; omega
          have hExp1 : 1 ≤ d₀ * Real.exp (δ * (size γ' : ℝ)) := by
            rw [← Real.exp_add]; refine Real.one_le_exp ?_
            have : ((min (k + 1) (dist γ₀) : ℕ) : ℝ) ≤ (size γ' : ℝ) := by exact_mod_cast hMinLe
            nlinarith
          have ha1 : 1 ≤ 1 + a γ' := by linarith [hDecay.1 γ' hγ'B]
          have h1 : x γ' ≤ x γ' * (1 + a γ') := by nlinarith [hx_nn γ']
          calc x γ' ≤ (x γ' * (1 + a γ')) * (d₀ * Real.exp (δ * (size γ' : ℝ))) := by nlinarith [hx_nn γ']
            _ = d₀ * (x γ' * (1 + a γ') * Real.exp (δ * (size γ' : ℝ))) := by ring
        have hProd := mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)
        have hSnn : 0 ≤ d₀ * (∑ γ' ∈ Nfar, x γ' * (1 + a γ') * Real.exp (δ * (size γ' : ℝ))) :=
          mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun γ' hγ' => mul_nonneg (mul_nonneg (hx_nn γ') (by linarith [hDecay.1 γ' (hCBsubB (closedNbhd_subset (incompat := incompat) CB γ₀ (Finset.mem_sdiff.mp hγ').1))])) (Real.exp_nonneg _))
        calc _ ≤ (∑ γ' ∈ Nfar, x γ') * (Real.exp (∑ γ' ∈ NA, x γ') * Real.exp (∑ γ' ∈ Nfar, x γ')) := by linarith [hProd]
          _ = (∑ γ' ∈ Nfar, x γ') * Real.exp (∑ γ' ∈ NB, x γ') := by rw [← Real.exp_add, hSumN]
          _ ≤ (d₀ * ∑ γ' ∈ Nfar, x γ' * (1 + a γ') * Real.exp (δ * (size γ' : ℝ))) * Real.exp (∑ γ' ∈ NB, x γ') := mul_le_mul_of_nonneg_right hFarBound (Real.exp_nonneg _)
          _ ≤ 2 * d₀ * (∑ γ' ∈ Nfar, x γ' * (1 + a γ') * Real.exp (δ * (size γ' : ℝ))) * Real.exp (∑ γ' ∈ NB, x γ') := by nlinarith [Real.exp_pos (∑ γ' ∈ NB, x γ')]
      have hTerm2 : ‖polymerZ incompat z (CB \ NA) / polymerZ incompat z CB - polymerZ incompat z (CA \ NA) / polymerZ incompat z CA‖ ≤
          2 * d₀ * (∑ γ' ∈ NA, x γ' * (1 + a γ') * Real.exp (δ * (size γ' : ℝ))) * Real.exp (∑ γ' ∈ NB, x γ') := by
        have hIH := ih hCACB (closedNbhd_subset (incompat := incompat) CA γ₀) hDecCB (fun γ hγ => hSize γ (hCBsubB hγ)) (fun γ hγ => hMargin γ (hCBsubB hγ))
          (fun γ hγ => hZero γ (hDiffSdiff ▸ hγ)) (fun γ hγ γ' hγ' => hTri γ (hCBsubB hγ) γ' (hCBsubB hγ'))
        have hSumLe : ∑ γ' ∈ NA, x γ' * (1 + a γ') * Real.exp (-δ * ((min k (dist γ') : ℕ) : ℝ)) ≤ d₀ * ∑ γ' ∈ NA, x γ' * (1 + a γ') * Real.exp (δ * (size γ' : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ' hγ' => ?_
          have hγ'B := hCBsubB (hCACB (closedNbhd_subset (incompat := incompat) CA γ₀ hγ'))
          have hMinLe : min (k + 1) (dist γ₀) ≤ min k (dist γ') + size γ' := by have := hSize γ' hγ'B; have := hTri γ₀ (hCBsubB hγ₀CB) γ' hγ'B (Finset.mem_filter.mp hγ').2; omega
          have hExp : Real.exp (-δ * ((min k (dist γ') : ℕ) : ℝ)) ≤ d₀ * Real.exp (δ * (size γ' : ℝ)) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have : ((min (k + 1) (dist γ₀) : ℕ) : ℝ) ≤ ((min k (dist γ') : ℕ) : ℝ) + (size γ' : ℝ) := by exact_mod_cast hMinLe
            nlinarith
          exact (mul_le_mul_of_nonneg_left hExp (mul_nonneg (hx_nn γ') (by linarith [hDecay.1 γ' hγ'B]))).trans_eq (by ring)
        have hExpN : Real.exp (∑ γ' ∈ NA, x γ') ≤ Real.exp (∑ γ' ∈ NB, x γ') := Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hNANB fun γ _ _ => hx_nn γ)
        have hNN : 0 ≤ 2 * (d₀ * ∑ γ' ∈ NA, x γ' * (1 + a γ') * Real.exp (δ * (size γ' : ℝ))) :=
          mul_nonneg (by norm_num) (mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun γ' hγ' => mul_nonneg (mul_nonneg (hx_nn γ') (by linarith [hDecay.1 γ' (hCBsubB (hCACB (closedNbhd_subset (incompat := incompat) CA γ₀ hγ')))])) (Real.exp_nonneg _)))
        exact (hIH.trans (mul_le_mul (mul_le_mul_of_nonneg_left hSumLe (by norm_num)) hExpN (Real.exp_nonneg _) hNN)).trans_eq (by ring)
      set pB : ℂ := polymerZ incompat z CB / polymerZ incompat z B; set pA : ℂ := polymerZ incompat z CA / polymerZ incompat z A
      set qB : ℂ := polymerZ incompat z (CB.erase γ₀) / polymerZ incompat z CB; set qA : ℂ := polymerZ incompat z (CA.erase γ₀) / polymerZ incompat z CA
      have hqDiff : ‖qB - qA‖ ≤ 2 * (x γ₀ * (1 + a γ₀) * d₀) := by
        rw [show qB - qA = -z γ₀ * ((polymerZ incompat z (CB \ NB) / polymerZ incompat z CB - polymerZ incompat z (CB \ NA) / polymerZ incompat z CB) +
            (polymerZ incompat z (CB \ NA) / polymerZ incompat z CB - polymerZ incompat z (CA \ NA) / polymerZ incompat z CA)) by
          simp only [qB, qA, polymerZ_erase_ratio_eq_one_sub_pinnedCorr hRefl hSymm hKPCB hγ₀CB,
            polymerZ_erase_ratio_eq_one_sub_pinnedCorr hRefl hSymm hKPCA hγ₀CA]; unfold pinnedCorr; ring, norm_mul, norm_neg]
        have hSumNB : (∑ γ' ∈ NB, x γ' * (1 + a γ') * Real.exp (δ * (size γ' : ℝ))) ≤ 1 + a γ₀ := by
          have h1 : ∑ γ' ∈ NB, x γ' * (1 + a γ') * Real.exp (δ * (size γ' : ℝ)) ≤ ∑ γ' ∈ NB, ‖z γ'‖ * Real.exp (a γ' + b γ') := Finset.sum_le_sum fun γ' hγ' => by
            have hγ'B := hCBsubB (closedNbhd_subset (incompat := incompat) CB γ₀ hγ')
            have hle : (1 + a γ') * Real.exp (δ * (size γ' : ℝ)) ≤ Real.exp (b γ') :=
              ((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (a γ')] : 1 + a γ' ≤ Real.exp (a γ')) (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm).trans (Real.exp_le_exp.mpr (hMargin γ' hγ'B))
            calc _ = x γ' * ((1 + a γ') * Real.exp (δ * (size γ' : ℝ))) := by ring
              _ ≤ x γ' * Real.exp (b γ') := mul_le_mul_of_nonneg_left hle (hx_nn γ')
              _ = ‖z γ'‖ * Real.exp (a γ' + b γ') := by simp only [x]; rw [mul_assoc, ← Real.exp_add]
          linarith [h1.trans (hDecCB.2.2 γ₀ hγ₀CB)]
        have hSplitS : (∑ γ' ∈ Nfar, x γ' * (1 + a γ') * Real.exp (δ * (size γ' : ℝ))) + (∑ γ' ∈ NA, x γ' * (1 + a γ') * Real.exp (δ * (size γ' : ℝ))) =
            ∑ γ' ∈ NB, x γ' * (1 + a γ') * Real.exp (δ * (size γ' : ℝ)) := by rw [add_comm, ← Finset.sum_union hDisjN, hUnion]
        have hComb : ‖(polymerZ incompat z (CB \ NB) / polymerZ incompat z CB - polymerZ incompat z (CB \ NA) / polymerZ incompat z CB) +
            (polymerZ incompat z (CB \ NA) / polymerZ incompat z CB - polymerZ incompat z (CA \ NA) / polymerZ incompat z CA)‖ ≤ 2 * d₀ * (1 + a γ₀) * Real.exp (a γ₀) := by
          have h1 := ((norm_add_le _ _).trans (add_le_add hTerm1 hTerm2)).trans_eq (by rw [← add_mul, ← mul_add, hSplitS])
          have h2 := mul_le_mul hSumNB (Real.exp_le_exp.mpr (hKPCB.2 γ₀ hγ₀CB)) (Real.exp_nonneg _) (by linarith [hDecay.1 γ₀ (hCBsubB hγ₀CB)])
          have hdnn : 0 ≤ 2 * d₀ := by positivity
          calc _ ≤ 2 * d₀ * ((∑ γ' ∈ NB, x γ' * (1 + a γ') * Real.exp (δ * (size γ' : ℝ))) * Real.exp (∑ γ' ∈ NB, x γ')) := by linarith
            _ ≤ 2 * d₀ * ((1 + a γ₀) * Real.exp (a γ₀)) := mul_le_mul_of_nonneg_left h2 hdnn
            _ = _ := by ring
        calc _ ≤ ‖z γ₀‖ * (2 * d₀ * (1 + a γ₀) * Real.exp (a γ₀)) := mul_le_mul_of_nonneg_left hComb (norm_nonneg _)
          _ = 2 * (x γ₀ * (1 + a γ₀) * d₀) := by simp only [x]; ring
      set S : ℝ := ∑ γ ∈ T, x γ; set W : ℝ := ∑ γ ∈ T, x γ * (1 + a γ) * Real.exp (-δ * ((min (k + 1) (dist γ) : ℕ) : ℝ))
      have hW_nn : 0 ≤ W := Finset.sum_nonneg fun γ hγ => mul_nonneg (mul_nonneg (hx_nn γ) (by linarith [hDecay.1 γ (hAB (hTsubA hγ))])) (Real.exp_nonneg _)
      have ht1 : ‖(pB - pA) * qB‖ ≤ 2 * W * Real.exp (x γ₀ + S) := by
        rw [norm_mul, Real.exp_add, mul_comm (Real.exp (x γ₀))]
        exact (mul_le_mul (ihT hTsubA) ((polymerZ_ne_zero_and_ratio_bound hRefl hSymm hKPCB CB Finset.Subset.rfl).2.1 γ₀ hγ₀CB)
          (norm_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hW_nn) (Real.exp_nonneg _))).trans_eq (by ring)
      have ht2 : ‖pA * (qB - qA)‖ ≤ 2 * (x γ₀ * (1 + a γ₀) * d₀) * Real.exp (x γ₀ + S) := by
        rw [norm_mul]
        exact (mul_le_mul ((polymerZ_sdiff_ratio_le hRefl hSymm (hDecay.mono hAB).toKoteckyPreissCond hTsubA).trans
          (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hx_nn γ₀)))) hqDiff (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)
      rw [show polymerZ incompat z (B \ insert γ₀ T) / polymerZ incompat z B - polymerZ incompat z (A \ insert γ₀ T) / polymerZ incompat z A = (pB - pA) * qB + pA * (qB - qA) by
            rw [sdiff_insert_eq_sdiff_erase', sdiff_insert_eq_sdiff_erase']
            change polymerZ incompat z (CB.erase γ₀) / polymerZ incompat z B - polymerZ incompat z (CA.erase γ₀) / polymerZ incompat z A = _
            simp only [pB, pA, qB, qA]; field_simp [hneCB, hneCA]; ring, Finset.sum_insert hγ₀T, Finset.sum_insert hγ₀T]
      exact ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)

/-- **Size-Weighted Dobrushin–Kotecký–Preiss Metric Decay Theorem:** Uniform boundary-sensitivity
bound for polymer systems with unbounded polymer sizes under `KoteckyPreissDecayCond`. -/
theorem polymerRatio_diff_le_metric (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {z : P → ℂ} {a b : P → ℝ} {size dist : P → ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {A B T : Finset P} (hAB : A ⊆ B) (hTA : T ⊆ A) (hDecay : KoteckyPreissDecayCond incompat z a b B)
    (hSize : ∀ γ ∈ B, 1 ≤ size γ) (hMargin : ∀ γ ∈ B, a γ + δ * (size γ : ℝ) ≤ b γ)
    (hZero : ∀ γ ∈ B \ A, dist γ = 0) (hTri : ∀ γ ∈ B, ∀ γ' ∈ B, incompat γ γ' → dist γ ≤ dist γ' + size γ') :
    ‖polymerZ incompat z (B \ T) / polymerZ incompat z B - polymerZ incompat z (A \ T) / polymerZ incompat z A‖ ≤
      2 * (∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ) * (1 + a γ) * Real.exp (-δ * (dist γ : ℝ))) * Real.exp (∑ γ ∈ T, ‖z γ‖ * Real.exp (a γ)) := by
  have h := polymerRatio_diff_le_metric_fuel hRefl hSymm hδ (T.sup dist) hAB hTA hDecay hSize hMargin hZero hTri
  refine h.trans_eq ?_; congr 2; exact Finset.sum_congr rfl fun γ hγ => by rw [Nat.min_eq_right (Finset.le_sup (f := dist) hγ)]
end MetricDecay

/-! ### 2. Connected Diameter Bound & Exact Wilson-Loop Polymer Representation -/

private lemma plaqMaxZ4_le_of_reach_in : ∀ (n : ℕ) (S : Finset PlaqZ4) {p q : PlaqZ4},
    S.card = n → p ∈ S → Relation.ReflTransGen (adjInZ4 S) p q → plaqMaxZ4 q ≤ plaqMaxZ4 p + (n - 1 : ℕ) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S p q hCard hp hPath; by_cases hqp : q = p; (subst hqp; omega)
    have hLift : ∀ {b}, Relation.ReflTransGen (adjInZ4 S) p b → b ≠ p →
        ∃ r ∈ S.erase p, sharesLinkZ4 p r ∧ Relation.ReflTransGen (adjInZ4 (S.erase p)) r b := by
      intro b hP; induction hP with
      | refl => intro hne; exact absurd rfl hne
      | @tail a c _ hac ihP =>
        intro hcp; by_cases hap : a = p
        · subst hap; exact ⟨c, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2, .refl⟩
        · rcases ihP hap with ⟨r, hr, hpr, hra⟩; exact ⟨r, hr, hpr, hra.tail ⟨Finset.mem_erase.mpr ⟨hap, hac.1⟩, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2⟩⟩
    rcases hLift hPath hqp with ⟨r, hr, hpr, hrq⟩
    have hErCard : (S.erase p).card = n - 1 := by rw [Finset.card_erase_of_mem hp, hCard]
    have hn2 : 2 ≤ n := by have : 1 ≤ (S.erase p).card := Finset.card_pos.mpr ⟨r, hr⟩; have := Finset.card_erase_lt_of_mem hp; omega
    have := ih (n - 1) (by omega) (S.erase p) hErCard hr hrq; have := plaqMaxZ4_le_add_one_of_sharesLink hpr; omega

def polyMaxZ4 (γ : Polymer4D) : ℤ := γ.plaqs.sup' γ.nonempty plaqMaxZ4
lemma polyMaxZ4_le_of_incompat {γ γ' : Polymer4D} (h : incompat4D γ γ') : polyMaxZ4 γ' ≤ polyMaxZ4 γ + (γ'.plaqs.card : ℤ) := by
  rcases h with ⟨p, hp, p', hp', hSh⟩; rw [polyMaxZ4, Finset.sup'_le_iff]; intro q' hq'
  have := plaqMaxZ4_le_of_reach_in γ'.plaqs.card γ'.plaqs rfl hp' (γ'.connected p' hp' q' hq')
  have := plaqMaxZ4_le_add_one_of_sharesLink hSh; have : plaqMaxZ4 p ≤ polyMaxZ4 γ := Finset.le_sup' plaqMaxZ4 hp
  have : 1 ≤ γ'.plaqs.card := Finset.card_pos.mpr γ'.nonempty; omega

def distToBoxBdry (n : ℕ) (γ : Polymer4D) : ℕ := (n + 1) - (polyMaxZ4 γ).toNat
lemma polyMaxZ4_nonneg_of_mem_box {L : Fin 4 → ℕ} {γ : Polymer4D} (hγ : γ ∈ boxPolymers L) : 0 ≤ polyMaxZ4 γ := by
  rcases γ.nonempty with ⟨p, hp⟩
  have h0 : 0 ≤ p.2 p.1.1.1 := (mem_boxPlaqs_iff.mp (mem_boxPolymers_iff.mp hγ hp)).1 _
  have h1 : p.2 p.1.1.1 + 1 ≤ plaqMaxZ4 p := by
    have hL := Finset.le_sup' (f := fun ρ : Fin 4 => p.2 ρ + if ρ = p.1.1.1 ∨ ρ = p.1.1.2 then 1 else 0) (Finset.mem_univ p.1.1.1)
    simp only [true_or, ↓reduceIte] at hL; exact hL
  have h2 : plaqMaxZ4 p ≤ polyMaxZ4 γ := Finset.le_sup' plaqMaxZ4 hp; omega
lemma distToBoxBdry_eq_zero_of_sdiff {n m : ℕ} {γ : Polymer4D} (hγ : γ ∈ boxPolymers (isoBox m) \ boxPolymers (isoBox n)) : distToBoxBdry n γ = 0 := by
  rcases Finset.mem_sdiff.mp hγ with ⟨hm, hnotn⟩; rw [mem_boxPolymers_iff] at hm hnotn; rw [Finset.not_subset] at hnotn
  rcases hnotn with ⟨p, hpγ, hpNot⟩; have hp0 := (mem_boxPlaqs_isoBox_iff.mp (hm hpγ)).1
  have hGt : (n : ℤ) < plaqMaxZ4 p := by by_contra hLe; push Not at hLe; exact hpNot (mem_boxPlaqs_isoBox_iff.mpr ⟨hp0, hLe⟩)
  have hMax : (n : ℤ) < polyMaxZ4 γ := lt_of_lt_of_le hGt (Finset.le_sup' plaqMaxZ4 hpγ); unfold distToBoxBdry; omega
lemma distToBoxBdry_tri {n m : ℕ} {γ γ' : Polymer4D} (hγ : γ ∈ boxPolymers (isoBox m)) (hγ' : γ' ∈ boxPolymers (isoBox m)) (hInc : incompat4D γ γ') :
    distToBoxBdry n γ ≤ distToBoxBdry n γ' + γ'.plaqs.card := by
  have := polyMaxZ4_nonneg_of_mem_box hγ; have := polyMaxZ4_nonneg_of_mem_box hγ'; have := polyMaxZ4_le_of_incompat hInc; unfold distToBoxBdry; omega

/-- Ambient `R × T` rectangular Wilson loop in the `(0, 1)` plane at `(z₀, t₀)`. -/
def rectPlaqZ4 (R T z₀ t₀ : ℕ) : Finset PlaqZ4 :=
  (Finset.univ : Finset (Fin R × Fin T)).image fun xy =>
    (⟨(0, 1), by decide⟩, fun | ⟨0, _⟩ => (xy.1.1 : ℤ) | ⟨1, _⟩ => (xy.2.1 : ℤ) | ⟨2, _⟩ => (z₀ : ℤ) | ⟨3, _⟩ => (t₀ : ℤ))
lemma rectPlaq4D_map_eq_rectPlaqZ4 {L : Fin 4 → ℕ} (R T z₀ t₀ : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (hz : z₀ ≤ L 2) (ht : t₀ ≤ L 3) :
    (rectPlaq4D (L := L) R T hR hT ⟨z₀, Nat.lt_succ_of_le hz⟩ ⟨t₀, Nat.lt_succ_of_le ht⟩).map embedPlaq4D = rectPlaqZ4 R T z₀ t₀ := by
  ext p; simp only [rectPlaq4D, rectPlaqZ4, Finset.map_map, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
  have hPt : ∀ xy : Fin R × Fin T, ((rectPlaqEmb4D R T hR hT ⟨z₀, Nat.lt_succ_of_le hz⟩ ⟨t₀, Nat.lt_succ_of_le ht⟩).trans embedPlaq4D) xy =
      (⟨(0, 1), by decide⟩, fun | ⟨0, _⟩ => (xy.1.1 : ℤ) | ⟨1, _⟩ => (xy.2.1 : ℤ) | ⟨2, _⟩ => (z₀ : ℤ) | ⟨3, _⟩ => (t₀ : ℤ)) := fun xy => by
    apply Prod.ext; exact Subtype.ext rfl; funext ρ; fin_cases ρ <;> rfl
  exact ⟨fun ⟨xy, h⟩ => ⟨xy, (hPt xy).symm.trans h⟩, fun ⟨xy, h⟩ => ⟨xy, (hPt xy).trans h⟩⟩

noncomputable def boundaryLinksZ4 (rect : Finset PlaqZ4) : Finset LinkZ4 := by classical exact (rect.biUnion plaqEdgesZ4).filter (fun e => boundaryZ4 rect e = 1)
lemma mem_boundaryLinksZ4_iff {rect : Finset PlaqZ4} {e : LinkZ4} : e ∈ boundaryLinksZ4 rect ↔ boundaryZ4 rect e = 1 := by
  classical simp only [boundaryLinksZ4, Finset.mem_filter, Finset.mem_biUnion, and_iff_right_iff_imp]
  intro h1; by_contra hNone; push Not at hNone; exact one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun p hp => by simp [hNone p hp]))

def reachInZ4 (B : Finset LinkZ4) (S : Finset PlaqZ4) (q : PlaqZ4) : Prop :=
  ∃ p ∈ S, (∃ e ∈ B, e ∈ plaqEdgesZ4 p) ∧ Relation.ReflTransGen (adjInZ4 S) p q
noncomputable def bdryComponentZ4 (B : Finset LinkZ4) (S : Finset PlaqZ4) : Finset PlaqZ4 := by classical exact S.filter (fun q => reachInZ4 B S q)
noncomputable def spanningSurfacesIn (U rect : Finset PlaqZ4) : Finset (Finset PlaqZ4) := by classical exact U.powerset.filter (fun S => ∀ e : LinkZ4, boundaryZ4 S e = boundaryZ4 rect e)
noncomputable def boundaryConnectedSpansZ4 (L : Fin 4 → ℕ) (rect : Finset PlaqZ4) : Finset (Finset PlaqZ4) := by
  classical exact (spanningSurfacesIn (boxPlaqs L) rect).filter (fun S₀ => ∀ q ∈ S₀, reachInZ4 (boundaryLinksZ4 rect) S₀ q)
def surfNbhd (Λ : Finset Polymer4D) (γ₀ : Finset PlaqZ4) : Finset Polymer4D := Λ.filter (fun γ => ∃ p ∈ γ₀, ∃ q ∈ γ.plaqs, sharesLinkZ4 p q)
lemma surfNbhd_subset (Λ : Finset Polymer4D) (γ₀ : Finset PlaqZ4) : surfNbhd Λ γ₀ ⊆ Λ := fun _ h => (Finset.mem_filter.mp h).1

private lemma bdryComponentZ4_decomp {U rect S : Finset PlaqZ4} (hS : S ∈ spanningSurfacesIn U rect) :
    let B := boundaryLinksZ4 rect; let S₀ := bdryComponentZ4 B S; let C := S \ S₀
    S₀ ∈ spanningSurfacesIn U rect ∧ (∀ q ∈ S₀, reachInZ4 B S₀ q) ∧
    C ∈ closedSurfacesIn (U.filter (fun q => ∀ p ∈ S₀, ¬ sharesLinkZ4 p q)) ∧ S₀ ∪ C = S ∧ S.card = S₀.card + C.card := by
  classical
  set B := boundaryLinksZ4 rect; set S₀ := bdryComponentZ4 B S; set C := S \ S₀
  rcases Finset.mem_filter.mp hS with ⟨hSU, hBdryS⟩; rw [Finset.mem_powerset] at hSU
  have hS₀Sub : S₀ ⊆ S := Finset.filter_subset _ S
  have hUnion : S₀ ∪ C = S := Finset.union_sdiff_of_subset hS₀Sub; have hDisj : Disjoint S₀ C := disjoint_sdiff_self_right
  have hNoSh : ∀ p ∈ S₀, ∀ q ∈ C, ¬ sharesLinkZ4 p q := fun p hp q hq hSh => by
    rcases (Finset.mem_filter.mp hp).2 with ⟨r, hrS, hrB, hrp⟩
    exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1, r, hrS, hrB, hrp.tail ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_sdiff.mp hq).1, hSh⟩⟩)
  have hCCl : IsClosedSurfaceZ4 C := fun e => by
    by_cases hHit : ∃ q ∈ C, e ∈ plaqEdgesZ4 q
    · rcases hHit with ⟨q, hqC, heq⟩
      have heNotB : e ∉ B := fun heB => (Finset.mem_sdiff.mp hqC).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hqC).1, q, (Finset.mem_sdiff.mp hqC).1, ⟨e, heB, heq⟩, .refl⟩)
      have hRect0 : boundaryZ4 rect e = 0 := Or.elim (z2_cases (boundaryZ4 rect e)) id fun h1 => absurd (mem_boundaryLinksZ4_iff.mpr h1) heNotB
      have hS0z : boundaryZ4 S₀ e = 0 := Finset.sum_eq_zero fun p hp => by simp [show e ∉ plaqEdgesZ4 p from fun hep => hNoSh p hp q hqC ⟨e, hep, heq⟩]
      have hSe := hBdryS e; rw [← hUnion, boundaryZ4_disjoint_union hDisj, hS0z, zero_add, hRect0] at hSe; exact hSe
    · exact Finset.sum_eq_zero fun q hq => by simp [show e ∉ plaqEdgesZ4 q from fun heq => hHit ⟨q, hq, heq⟩]
  have hS₀Bdry : ∀ e, boundaryZ4 S₀ e = boundaryZ4 rect e := fun e => by have := hBdryS e; rw [← hUnion, boundaryZ4_disjoint_union hDisj, hCCl e, add_zero] at this; exact this
  have hS₀Conn : ∀ q ∈ S₀, reachInZ4 B S₀ q := fun q hq => by
    rcases (Finset.mem_filter.mp hq).2 with ⟨r, hrS, hrB, hrq⟩; clear hq; refine ⟨r, Finset.mem_filter.mpr ⟨hrS, r, hrS, hrB, .refl⟩, hrB, ?_⟩
    induction hrq with | refl => exact .refl | @tail a b hra hab ih => exact ih.tail ⟨Finset.mem_filter.mpr ⟨hab.1, r, hrS, hrB, hra⟩, Finset.mem_filter.mpr ⟨hab.2.1, r, hrS, hrB, hra.tail hab⟩, hab.2.2⟩
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hS₀Sub.trans hSU), hS₀Bdry⟩, hS₀Conn,
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun q hq => Finset.mem_filter.mpr ⟨hSU (Finset.mem_sdiff.mp hq).1, fun p hp => hNoSh p hp q hq⟩, hCCl⟩,
    hUnion, by conv_lhs => rw [← hUnion]; exact Finset.card_union_of_disjoint hDisj⟩

private lemma bdryComponentZ4_union_eq {rect γ₀ C : Finset PlaqZ4} (hBdry : ∀ e, boundaryZ4 γ₀ e = boundaryZ4 rect e)
    (hConn : ∀ q ∈ γ₀, reachInZ4 (boundaryLinksZ4 rect) γ₀ q) (hNoSh : ∀ p ∈ γ₀, ∀ q ∈ C, ¬ sharesLinkZ4 p q) :
    bdryComponentZ4 (boundaryLinksZ4 rect) (γ₀ ∪ C) = γ₀ := by
  classical set B := boundaryLinksZ4 rect
  have hNoHitB : ∀ q ∈ C, ∀ e ∈ B, e ∉ plaqEdgesZ4 q := fun q hq e heB heq => by
    have h1 : boundaryZ4 γ₀ e = 1 := (hBdry e).trans (mem_boundaryLinksZ4_iff.mp heB)
    have hEx : ∃ p ∈ γ₀, e ∈ plaqEdgesZ4 p := by by_contra hNone; push Not at hNone; exact one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun p hp => by simp [hNone p hp]))
    rcases hEx with ⟨p, hp, hep⟩; exact hNoSh p hp q hq ⟨e, hep, heq⟩
  ext x; simp only [bdryComponentZ4, Finset.mem_filter, Finset.mem_union]; constructor
  · rintro ⟨hxU, r, hrU, ⟨e, heB, her⟩, hPath⟩; clear hxU
    have hrγ₀ : r ∈ γ₀ := by rcases Finset.mem_union.mp hrU with h | h; exact h; exact absurd her (hNoHitB r h e heB)
    induction hPath with | refl => exact hrγ₀ | @tail a b _ hab ih => rcases Finset.mem_union.mp hab.2.1 with h | h; exact h; exact absurd hab.2.2 (hNoSh a ih b h)
  · intro hx; refine ⟨Or.inl hx, ?_⟩; rcases hConn x hx with ⟨r, hr, hrB, hrPath⟩; clear hx
    refine ⟨r, Finset.mem_union_left _ hr, hrB, ?_⟩
    induction hrPath with | refl => exact .refl | @tail a b _ hab ih => exact ih.tail ⟨Finset.mem_union_left _ hab.1, Finset.mem_union_left _ hab.2.1, hab.2.2⟩

private lemma spanning_sum_decomp (L : Fin 4 → ℕ) (R T z₀ t₀ : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (hz : z₀ ≤ L 2) (ht : t₀ ≤ L 3) (β : ℝ) :
    (∑ S ∈ spanningSurfaces4D (rectPlaq4D (L := L) R T hR hT ⟨z₀, Nat.lt_succ_of_le hz⟩ ⟨t₀, Nat.lt_succ_of_le ht⟩), (Real.tanh β) ^ S.card) =
      ∑ γ₀ ∈ boundaryConnectedSpansZ4 L (rectPlaqZ4 R T z₀ t₀), (Real.tanh β) ^ γ₀.card *
        ∑ C ∈ closedSurfacesIn ((boxPlaqs L).filter (fun q => ∀ p ∈ γ₀, ¬ sharesLinkZ4 p q)), (Real.tanh β) ^ C.card := by
  classical
  set rect4 := rectPlaq4D (L := L) R T hR hT ⟨z₀, Nat.lt_succ_of_le hz⟩ ⟨t₀, Nat.lt_succ_of_le ht⟩; set rect := rectPlaqZ4 R T z₀ t₀
  have hRectMap : rect4.map embedPlaq4D = rect := rectPlaq4D_map_eq_rectPlaqZ4 R T z₀ t₀ hR hT hz ht
  have hSpanEq : (∑ S ∈ spanningSurfaces4D rect4, (Real.tanh β) ^ S.card) = ∑ S ∈ spanningSurfacesIn (boxPlaqs L) rect, (Real.tanh β) ^ S.card := by
    refine Finset.sum_bij (fun S _ => S.map embedPlaq4D) ?_ ?_ ?_ (fun S _ => by rw [Finset.card_map])
    · intro S hS; refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ S)), fun e => ?_⟩
      by_cases hr : ∃ e' : Link4D L, embedLink4D e' = e
      · rcases hr with ⟨e', rfl⟩; rw [← hRectMap, boundaryZ4_map_embedLink4D, boundaryZ4_map_embedLink4D]; exact (Finset.mem_filter.mp hS).2 e'
      · rw [← hRectMap, boundaryZ4_map_eq_zero_of_not_range S (fun e' h => hr ⟨e', h⟩), boundaryZ4_map_eq_zero_of_not_range rect4 (fun e' h => hr ⟨e', h⟩)]
    · intro S₁ _ S₂ _ hEq; ext p; simpa [Finset.mem_map] using congrArg (fun A : Finset PlaqZ4 => embedPlaq4D p ∈ A) hEq
    · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hSub, hBdry⟩
      let A : Finset (Plaq4D L) := Finset.univ.filter (fun p => embedPlaq4D p ∈ S)
      have hMap : A.map embedPlaq4D = S := by
        ext q; simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨p, hp, hEq⟩ => hEq ▸ hp, fun hq => by rcases Finset.mem_map.mp (Finset.mem_powerset.mp hSub hq) with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩
      exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => by rw [← boundaryZ4_map_embedLink4D, ← boundaryZ4_map_embedLink4D, hMap, hRectMap]; exact hBdry _⟩, hMap⟩
  rw [hSpanEq]; simp_rw [Finset.mul_sum]
  let allowed (γ₀ : Finset PlaqZ4) : Finset PlaqZ4 := (boxPlaqs L).filter (fun q => ∀ p ∈ γ₀, ¬ sharesLinkZ4 p q)
  rw [show (∑ γ₀ ∈ boundaryConnectedSpansZ4 L rect, ∑ C ∈ closedSurfacesIn (allowed γ₀), (Real.tanh β) ^ γ₀.card * (Real.tanh β) ^ C.card) =
      ∑ x ∈ (boundaryConnectedSpansZ4 L rect).sigma (fun γ₀ => closedSurfacesIn (allowed γ₀)), (Real.tanh β) ^ x.1.card * (Real.tanh β) ^ x.2.card from
    (Finset.sum_sigma (boundaryConnectedSpansZ4 L rect) (fun γ₀ => closedSurfacesIn (allowed γ₀)) (fun x => (Real.tanh β) ^ x.1.card * (Real.tanh β) ^ x.2.card)).symm]
  refine Finset.sum_bij (fun S _ => ⟨bdryComponentZ4 (boundaryLinksZ4 rect) S, S \ bdryComponentZ4 (boundaryLinksZ4 rect) S⟩) ?_ ?_ ?_ ?_
  · intro S hS; rcases bdryComponentZ4_decomp hS with ⟨h1, h2, h3, _, _⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨h1, h2⟩, h3⟩
  · intro S₁ hS₁ S₂ hS₂ hEq
    have h1 : bdryComponentZ4 (boundaryLinksZ4 rect) S₁ = bdryComponentZ4 (boundaryLinksZ4 rect) S₂ := congrArg Sigma.fst hEq
    have h2 : S₁ \ bdryComponentZ4 (boundaryLinksZ4 rect) S₁ = S₂ \ bdryComponentZ4 (boundaryLinksZ4 rect) S₂ := eq_of_heq (Sigma.ext_iff.mp hEq).2
    rcases bdryComponentZ4_decomp hS₁ with ⟨_, _, _, hU1, _⟩; rcases bdryComponentZ4_decomp hS₂ with ⟨_, _, _, hU2, _⟩; rw [← hU1, ← hU2, h2, h1]
  · intro ⟨γ₀, C⟩ hMem; rcases Finset.mem_sigma.mp hMem with ⟨hγ₀, hC⟩
    rcases Finset.mem_filter.mp hγ₀ with ⟨hγ₀Span, hγ₀Conn⟩; rcases Finset.mem_filter.mp hγ₀Span with ⟨hγ₀Sub, hγ₀Bdry⟩
    rcases Finset.mem_filter.mp hC with ⟨hCSub, hCCl⟩
    have hNoSh : ∀ p ∈ γ₀, ∀ q ∈ C, ¬ sharesLinkZ4 p q := fun p hp q hq => (Finset.mem_filter.mp (Finset.mem_powerset.mp hCSub hq)).2 p hp
    have hDisj : Disjoint γ₀ C := Finset.disjoint_left.mpr fun p hp1 hp2 => hNoSh p hp1 p hp2 (sharesLinkZ4_refl p)
    have hSpan : γ₀ ∪ C ∈ spanningSurfacesIn (boxPlaqs L) rect := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hγ₀Sub) ((Finset.mem_powerset.mp hCSub).trans (Finset.filter_subset _ _))),
      fun e => by rw [boundaryZ4_disjoint_union hDisj, hγ₀Bdry e, hCCl e, add_zero]⟩
    have hCompEq : bdryComponentZ4 (boundaryLinksZ4 rect) (γ₀ ∪ C) = γ₀ := bdryComponentZ4_union_eq hγ₀Bdry hγ₀Conn hNoSh
    exact ⟨γ₀ ∪ C, hSpan, Sigma.ext hCompEq (heq_of_eq (by rw [hCompEq]; exact Finset.union_sdiff_cancel_left hDisj))⟩
  · intro S hS; rcases bdryComponentZ4_decomp hS with ⟨_, _, _, _, hCard⟩; dsimp only; rw [← pow_add, hCard]

/-- **Exact Coupled 4D Wilson-Loop Polymer Representation:** Expresses `⟨W(R × T)⟩_{L, β}` as the
sum over boundary-connected spanning cores `γ₀` weighted by `(tanh β)^|γ₀|` times the exact
`PolymerCluster.polymerZ` ratio `Z(Λ_L \ surfNbhd(γ₀)) / Z(Λ_L)`. -/
theorem wilsonRectExpectation4D_eq_polymer_sum (L : Fin 4 → ℕ) (R T z₀ t₀ : ℕ)
    (hR : R ≤ L 0) (hT : T ≤ L 1) (hz : z₀ ≤ L 2) (ht : t₀ ≤ L 3) (β : ℝ) :
    (wilsonRectExpectation4D L R T hR hT ⟨z₀, Nat.lt_succ_of_le hz⟩ ⟨t₀, Nat.lt_succ_of_le ht⟩ β : ℂ) =
      ∑ γ₀ ∈ boundaryConnectedSpansZ4 L (rectPlaqZ4 R T z₀ t₀),
        ((Real.tanh β : ℂ) ^ γ₀.card) *
          (polymerZ incompat4D (z4D β) (boxPolymers L \ surfNbhd (boxPolymers L) γ₀) / polymerZ incompat4D (z4D β) (boxPolymers L)) := by
  have hPolEq : ∀ γ₀ : Finset PlaqZ4, polymersIn ((boxPlaqs L).filter (fun q => ∀ p ∈ γ₀, ¬ sharesLinkZ4 p q)) =
      boxPolymers L \ surfNbhd (boxPolymers L) γ₀ := fun γ₀ => by
    ext γ; simp only [mem_polymersIn_iff, Finset.mem_sdiff, mem_boxPolymers_iff, surfNbhd, Finset.mem_filter]
    exact ⟨fun h => ⟨fun q hq => (Finset.mem_filter.mp (h hq)).1, fun ⟨_, p, hp, q, hq, hs⟩ => (Finset.mem_filter.mp (h hq)).2 p hp hs⟩,
      fun ⟨hBox, hNot⟩ q hq => Finset.mem_filter.mpr ⟨hBox hq, fun p hp hs => hNot ⟨hBox, p, hp, q, hq, hs⟩⟩⟩
  rw [wilsonRectExpectation4D_eq_ratio, Complex.ofReal_div, spanning_sum_decomp L R T z₀ t₀ hR hT hz ht β, closedSurfaces4D_sum_eq_closedSurfacesIn,
    closedSurfacesIn_sum_eq_polymerZ, ← boxPolymers, Complex.ofReal_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun γ₀ _ => by rw [Complex.ofReal_mul, Complex.ofReal_pow, closedSurfacesIn_sum_eq_polymerZ, hPolEq γ₀, mul_div_assoc]

/-! ### 3. Minimal-Surface Area Lower Bound & Volume-Uniform Coupled 4D Area Law -/

private lemma pullback_span_mem {L : Fin 4 → ℕ} {R T z₀ t₀ : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 1) (hz : z₀ ≤ L 2) (ht : t₀ ≤ L 3)
    {γ₀ : Finset PlaqZ4} (hγ₀ : γ₀ ∈ boundaryConnectedSpansZ4 L (rectPlaqZ4 R T z₀ t₀)) :
    let S : Finset (Plaq4D L) := Finset.univ.filter (fun p => embedPlaq4D p ∈ γ₀)
    S.map embedPlaq4D = γ₀ ∧ S.card = γ₀.card ∧
      S ∈ boundaryConnectedSpans4D (rectPlaq4D (L := L) R T hR hT ⟨z₀, Nat.lt_succ_of_le hz⟩ ⟨t₀, Nat.lt_succ_of_le ht⟩) := by
  classical
  set rect4 := rectPlaq4D (L := L) R T hR hT ⟨z₀, Nat.lt_succ_of_le hz⟩ ⟨t₀, Nat.lt_succ_of_le ht⟩
  have hRectMap := rectPlaq4D_map_eq_rectPlaqZ4 (L := L) R T z₀ t₀ hR hT hz ht
  rcases Finset.mem_filter.mp hγ₀ with ⟨hSpan, hConn⟩; rcases Finset.mem_filter.mp hSpan with ⟨hSub, hBdry⟩
  let S : Finset (Plaq4D L) := Finset.univ.filter (fun p => embedPlaq4D p ∈ γ₀)
  have hMap : S.map embedPlaq4D = γ₀ := by
    ext q; simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, hp, hEq⟩ => hEq ▸ hp, fun hq => by rcases Finset.mem_map.mp (Finset.mem_powerset.mp hSub hq) with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩
  have hCard : S.card = γ₀.card := by rw [← hMap, Finset.card_map]
  have hSspan : S ∈ spanningSurfaces4D rect4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => by
    rw [← boundaryZ4_map_embedLink4D, ← boundaryZ4_map_embedLink4D, hMap, hRectMap]; exact hBdry _⟩
  have hSconn : ∀ q ∈ S, reachIn4D (boundaryLinks4D rect4) S q := fun q hq => by
    rcases hConn _ (Finset.mem_filter.mp hq).2 with ⟨rZ, hrZ, ⟨eZ, heB, herZ⟩, hPath⟩
    rcases Finset.mem_map.mp (hMap.symm ▸ hrZ) with ⟨r, hrS, rfl⟩
    rw [embedPlaq4D_edges, Finset.mem_map] at herZ; rcases herZ with ⟨e, her, rfl⟩
    have heB4 : e ∈ boundaryLinks4D rect4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← boundaryZ4_map_embedLink4D, hRectMap]; exact mem_boundaryLinksZ4_iff.mp heB⟩
    refine ⟨r, hrS, ⟨e, heB4, her⟩, ?_⟩
    have hLift : ∀ {bZ}, Relation.ReflTransGen (adjInZ4 γ₀) (embedPlaq4D r) bZ → ∀ {b : Plaq4D L}, embedPlaq4D b = bZ → Relation.ReflTransGen (adjIn4D S) r b := by
      intro bZ hP; induction hP with
      | refl => intro b hb; rw [embedPlaq4D.injective hb]
      | @tail aZ cZ _ hac ih =>
        intro c hc; rcases Finset.mem_map.mp (hMap.symm ▸ hac.1) with ⟨a, haS, rfl⟩
        have hSh4 : plaqSharesEdge4D a c := by
          rcases hac.2.2 with ⟨e', hea', hec'⟩; rw [embedPlaq4D_edges, Finset.mem_map] at hea'; rcases hea' with ⟨e4, he4a, rfl⟩
          rw [← hc, embedPlaq4D_edges, Finset.mem_map'] at hec'; exact ⟨e4, he4a, hec'⟩
        exact (ih rfl).tail ⟨haS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.symm ▸ hac.2.1⟩, hSh4⟩
    exact hLift hPath rfl
  exact ⟨hMap, hCard, Finset.mem_filter.mpr ⟨hSspan, hSconn⟩⟩

/-- **Exact Discrete Minimal-Surface Lower Bound:** Every spanning surface of `W(R × T)` has area `≥ R * T`. -/
theorem card_ge_rect_area_of_mem_spansZ4 {L : Fin 4 → ℕ} {R T z₀ t₀ : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 1) (hz : z₀ ≤ L 2) (ht : t₀ ≤ L 3)
    {γ₀ : Finset PlaqZ4} (hγ₀ : γ₀ ∈ boundaryConnectedSpansZ4 L (rectPlaqZ4 R T z₀ t₀)) : R * T ≤ γ₀.card := by
  classical
  rcases pullback_span_mem hR hT hz ht hγ₀ with ⟨_, hCard, hMem⟩
  rw [← hCard]; exact minimal_surface_area_4d_ge_rect_area R T hR hT ⟨z₀, Nat.lt_succ_of_le hz⟩ ⟨t₀, Nat.lt_succ_of_le ht⟩ (Finset.mem_filter.mp hMem).1

lemma card_boundaryConnectedSpansZ4_le (L : Fin 4 → ℕ) (R T z₀ t₀ : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (hz : z₀ ≤ L 2) (ht : t₀ ≤ L 3) (m : ℕ) :
    ((boundaryConnectedSpansZ4 L (rectPlaqZ4 R T z₀ t₀)).filter (fun S => S.card = m)).card ≤ 2 ^ (12 * (R + T)) * (2 ^ 20) ^ m := by
  classical
  set rect4 := rectPlaq4D (L := L) R T hR hT ⟨z₀, Nat.lt_succ_of_le hz⟩ ⟨t₀, Nat.lt_succ_of_le ht⟩
  let pull : Finset PlaqZ4 → Finset (Plaq4D L) := fun γ₀ => Finset.univ.filter (fun p => embedPlaq4D p ∈ γ₀)
  have hMaps : ∀ γ₀ ∈ (boundaryConnectedSpansZ4 L (rectPlaqZ4 R T z₀ t₀)).filter (fun S => S.card = m), pull γ₀ ∈ (boundaryConnectedSpans4D rect4).filter (fun S => S.card = m) :=
    fun γ₀ hγ₀ => by rcases Finset.mem_filter.mp hγ₀ with ⟨hB, hC⟩; rcases pullback_span_mem hR hT hz ht hB with ⟨_, hCard, hMem⟩; exact Finset.mem_filter.mpr ⟨hMem, hCard.trans hC⟩
  have hInj : Set.InjOn pull ((boundaryConnectedSpansZ4 L (rectPlaqZ4 R T z₀ t₀)).filter (fun S => S.card = m)) := fun γ₁ h1 γ₂ h2 hEq => by
    have m1 := (pullback_span_mem hR hT hz ht (Finset.mem_filter.mp h1).1).1; have m2 := (pullback_span_mem hR hT hz ht (Finset.mem_filter.mp h2).1).1
    rw [← m1, ← m2]; exact congrArg (Finset.map embedPlaq4D) hEq
  exact (Finset.card_le_card_of_injOn pull hMaps hInj).trans (card_boundaryConnectedSpans4D_of_card_le R T hR hT _ _ m)

lemma sum_surfNbhd_le_card (L : Fin 4 → ℕ) (γ₀ : Finset PlaqZ4) {β : ℝ} (hβ : 0 ≤ β) (hHighT : (2 : ℝ) ^ 28 * Real.tanh β < 1) :
    ∑ γ ∈ surfNbhd (boxPolymers L) γ₀, ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) ≤ (γ₀.card : ℝ) := by
  have hSub : surfNbhd (boxPolymers L) γ₀ ⊆ γ₀.biUnion (fun p => plaqTouchingPolymers (boxPolymers L) p) := fun γ hγ => by
    rcases Finset.mem_filter.mp hγ with ⟨hB, p, hp, q, hq, hs⟩; exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hB, q, hq, hs⟩⟩
  calc _ ≤ ∑ γ ∈ γ₀.biUnion (fun p => plaqTouchingPolymers (boxPolymers L) p), ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ₀, ∑ γ ∈ plaqTouchingPolymers (boxPolymers L) p, ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) := sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ _p ∈ γ₀, (1 : ℝ) := Finset.sum_le_sum fun p _ => sum_plaqTouchingPolymers_le_one (boxPlaqs L) p hβ hHighT
    _ = (γ₀.card : ℝ) := by simp

/-- Volume-uniform polymer ratio bound via `PolymerCluster.polymerZ_sdiff_ratio_le`: `≤ exp |γ₀|`. -/
theorem polymerZ_surfNbhd_ratio_le (L : Fin 4 → ℕ) (γ₀ : Finset PlaqZ4) {β : ℝ} (hβ : 0 ≤ β) (hHighT : (2 : ℝ) ^ 28 * Real.tanh β < 1) :
    ‖polymerZ incompat4D (z4D β) (boxPolymers L \ surfNbhd (boxPolymers L) γ₀) / polymerZ incompat4D (z4D β) (boxPolymers L)‖ ≤ Real.exp (γ₀.card : ℝ) := by
  have h1 := polymerZ_sdiff_ratio_le incompat4D_refl incompat4D_symm (koteckyPreissDecayCond_4d L hβ hHighT).toKoteckyPreissCond (surfNbhd_subset (boxPolymers L) γ₀)
  exact h1.trans (Real.exp_le_exp.mpr ((Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by unfold b4D; linarith [Nat.cast_nonneg (α := ℝ) γ.plaqs.card])) (norm_nonneg _)).trans (sum_surfNbhd_le_card L γ₀ hβ hHighT)))

noncomputable def thermoStringTension (β : ℝ) : ℝ := -Real.log ((2 : ℝ) ^ 44 * Real.exp 1 * Real.tanh β)
noncomputable def thermoAreaPrefactor (β : ℝ) : ℝ := 1 / (1 - (2 : ℝ) ^ 20 * Real.exp 1 * Real.tanh β)
lemma thermo_window_bounds {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 46 * Real.tanh β < 1) :
    (2 : ℝ) ^ 28 * Real.tanh β < 1 ∧ (2 : ℝ) ^ 20 * Real.exp 1 * Real.tanh β < 1 ∧ (2 : ℝ) ^ 44 * Real.exp 1 * Real.tanh β < 1 := by
  have := tanh_pos_of_pos hβ; have := exp_one_le_four; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem thermoStringTension_pos {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 46 * Real.tanh β < 1) : 0 < thermoStringTension β := by
  unfold thermoStringTension; linarith [Real.log_neg (mul_pos (mul_pos (by positivity) (Real.exp_pos 1)) (tanh_pos_of_pos hβ)) (thermo_window_bounds hβ hHighT).2.2]
theorem thermoAreaPrefactor_pos {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 46 * Real.tanh β < 1) : 0 < thermoAreaPrefactor β :=
  div_pos one_pos (by linarith [(thermo_window_bounds hβ hHighT).2.1])

private lemma spans_tail_sum_le (L : Fin 4 → ℕ) (R T z₀ t₀ d : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (hz : z₀ ≤ L 2) (ht : t₀ ≤ L 3)
    {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 46 * Real.tanh β < 1) :
    ∑ γ₀ ∈ (boundaryConnectedSpansZ4 L (rectPlaqZ4 R T z₀ t₀)).filter (fun S => d ≤ S.card),
      ‖((Real.tanh β : ℂ) ^ γ₀.card) * (polymerZ incompat4D (z4D β) (boxPolymers L \ surfNbhd (boxPolymers L) γ₀) / polymerZ incompat4D (z4D β) (boxPolymers L))‖ ≤
      (2 : ℝ) ^ (12 * (R + T)) / (1 - (2 : ℝ) ^ 20 * Real.exp 1 * Real.tanh β) * ((2 : ℝ) ^ 20 * Real.exp 1 * Real.tanh β) ^ d := by
  have ⟨h28, hq1, _⟩ := thermo_window_bounds hβ hHighT; set t := Real.tanh β; set q := (2 : ℝ) ^ 20 * Real.exp 1 * t; set N := (boxPlaqs L).card
  have ht0 : 0 < t := tanh_pos_of_pos hβ; have hq0 : 0 ≤ q := by positivity
  set ℬ := (boundaryConnectedSpansZ4 L (rectPlaqZ4 R T z₀ t₀)).filter (fun S => d ≤ S.card)
  have hEach : ∀ γ₀ ∈ ℬ, ‖((t : ℂ) ^ γ₀.card) * (polymerZ incompat4D (z4D β) (boxPolymers L \ surfNbhd (boxPolymers L) γ₀) / polymerZ incompat4D (z4D β) (boxPolymers L))‖ ≤ (Real.exp 1 * t) ^ γ₀.card := fun γ₀ _ => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, mul_pow, ← Real.exp_nat_mul, mul_one, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (polymerZ_surfNbhd_ratio_le L γ₀ hβ.le h28) (pow_nonneg ht0.le _)
  have hGroup : (∑ γ₀ ∈ ℬ, (Real.exp 1 * t) ^ γ₀.card) = ∑ m ∈ Finset.Icc d N, ((ℬ.filter (fun S => S.card = m)).card : ℝ) * (Real.exp 1 * t) ^ m := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc d N)]
    · exact Finset.sum_congr rfl fun m _ => by rw [Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2], Finset.sum_const, nsmul_eq_mul]
    · intro S hS; classical exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hS).2, Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1).1)⟩
  calc _ ≤ ∑ γ₀ ∈ ℬ, (Real.exp 1 * t) ^ γ₀.card := Finset.sum_le_sum hEach
    _ = ∑ m ∈ Finset.Icc d N, ((ℬ.filter (fun S => S.card = m)).card : ℝ) * (Real.exp 1 * t) ^ m := hGroup
    _ ≤ ∑ m ∈ Finset.Icc d N, (2 : ℝ) ^ (12 * (R + T)) * q ^ m := Finset.sum_le_sum fun m _ => by
        have hSub : ℬ.filter (fun S => S.card = m) ⊆ (boundaryConnectedSpansZ4 L (rectPlaqZ4 R T z₀ t₀)).filter (fun S => S.card = m) :=
          fun S hS => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1, (Finset.mem_filter.mp hS).2⟩
        have hC : ((ℬ.filter (fun S => S.card = m)).card : ℝ) ≤ (2 : ℝ) ^ (12 * (R + T)) * ((2 : ℝ) ^ 20) ^ m := by
          exact_mod_cast (Finset.card_le_card hSub).trans (card_boundaryConnectedSpansZ4_le L R T z₀ t₀ hR hT hz ht m)
        calc _ ≤ ((2 : ℝ) ^ (12 * (R + T)) * ((2 : ℝ) ^ 20) ^ m) * (Real.exp 1 * t) ^ m := mul_le_mul_of_nonneg_right hC (pow_nonneg (by positivity) m)
          _ = (2 : ℝ) ^ (12 * (R + T)) * q ^ m := by rw [mul_assoc, ← mul_pow]; simp only [q, mul_assoc]
    _ = (2 : ℝ) ^ (12 * (R + T)) * ∑ m ∈ Finset.Icc d N, q ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ (12 * (R + T)) * (q ^ d / (1 - q)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le hq0 hq1 d N) (by positivity)
    _ = (2 : ℝ) ^ (12 * (R + T)) / (1 - q) * q ^ d := by ring

/-- **Volume-Uniform Coupled 4D `ℤ₂` Wilson-Loop Area Law (from the Polymer Expansion):**
Holds for ALL 4D box sizes `L : Fin 4 → ℕ`, ALL `R, T ≥ 1`, with explicit `σ(β) > 0`. -/
theorem wilsonRectExpectation4D_polymer_area_law (L : Fin 4 → ℕ) (R T z₀ t₀ : ℕ)
    (hR1 : 1 ≤ R) (hT1 : 1 ≤ T) (hR : R ≤ L 0) (hT : T ≤ L 1) (hz : z₀ ≤ L 2) (ht : t₀ ≤ L 3)
    {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 46 * Real.tanh β < 1) :
    (Real.tanh β) ^ (R * T) ≤ wilsonRectExpectation4D L R T hR hT ⟨z₀, Nat.lt_succ_of_le hz⟩ ⟨t₀, Nat.lt_succ_of_le ht⟩ β ∧
      wilsonRectExpectation4D L R T hR hT ⟨z₀, Nat.lt_succ_of_le hz⟩ ⟨t₀, Nat.lt_succ_of_le ht⟩ β ≤
        thermoAreaPrefactor β * Real.exp (-thermoStringTension β * (R * T : ℝ)) := by
  have ht0 := tanh_pos_of_pos hβ; have hLow := wilsonRectExpectation4D_ge_tanh_pow_area L R T hR hT ⟨z₀, Nat.lt_succ_of_le hz⟩ ⟨t₀, Nat.lt_succ_of_le ht⟩ hβ.le
  refine ⟨hLow, ?_⟩
  have hPos : 0 ≤ wilsonRectExpectation4D L R T hR hT ⟨z₀, Nat.lt_succ_of_le hz⟩ ⟨t₀, Nat.lt_succ_of_le ht⟩ β := le_trans (pow_nonneg ht0.le _) hLow
  have hAll : (boundaryConnectedSpansZ4 L (rectPlaqZ4 R T z₀ t₀)).filter (fun S => R * T ≤ S.card) = boundaryConnectedSpansZ4 L (rectPlaqZ4 R T z₀ t₀) :=
    Finset.filter_true_of_mem fun S hS => card_ge_rect_area_of_mem_spansZ4 hR hT hz ht hS
  have hBound : wilsonRectExpectation4D L R T hR hT ⟨z₀, Nat.lt_succ_of_le hz⟩ ⟨t₀, Nat.lt_succ_of_le ht⟩ β ≤
      (2 : ℝ) ^ (12 * (R + T)) / (1 - (2 : ℝ) ^ 20 * Real.exp 1 * Real.tanh β) * ((2 : ℝ) ^ 20 * Real.exp 1 * Real.tanh β) ^ (R * T) := by
    rw [← Real.norm_of_nonneg hPos, ← Complex.norm_real, wilsonRectExpectation4D_eq_polymer_sum L R T z₀ t₀ hR hT hz ht β]
    exact (norm_sum_le _ _).trans (hAll ▸ spans_tail_sum_le L R T z₀ t₀ (R * T) hR hT hz ht hβ hHighT)
  have hUpperExp : Real.exp (-thermoStringTension β * (R * T : ℝ)) = ((2 : ℝ) ^ 44 * Real.exp 1 * Real.tanh β) ^ (R * T) := by
    rw [show -thermoStringTension β * (R * T : ℝ) = ((R * T : ℕ) : ℝ) * Real.log ((2 : ℝ) ^ 44 * Real.exp 1 * Real.tanh β) by unfold thermoStringTension; push_cast; ring,
      ← Real.log_pow, Real.exp_log (pow_pos (mul_pos (mul_pos (by positivity) (Real.exp_pos 1)) ht0) _)]
  have hPowPerim : (2 : ℝ) ^ (12 * (R + T)) ≤ ((2 : ℝ) ^ 24) ^ (R * T) := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  rw [hUpperExp, thermoAreaPrefactor]
  calc _ ≤ ((2 : ℝ) ^ 24) ^ (R * T) / (1 - (2 : ℝ) ^ 20 * Real.exp 1 * Real.tanh β) * ((2 : ℝ) ^ 20 * Real.exp 1 * Real.tanh β) ^ (R * T) :=
          hBound.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hPowPerim (by linarith [(thermo_window_bounds hβ hHighT).2.1])) (pow_nonneg (by positivity) _))
    _ = 1 / (1 - (2 : ℝ) ^ 20 * Real.exp 1 * Real.tanh β) * ((2 : ℝ) ^ 44 * Real.exp 1 * Real.tanh β) ^ (R * T) := by
          rw [div_eq_mul_one_div, mul_right_comm, ← mul_pow]; norm_num; ring

/-! ### 4. Infinite-Volume Thermodynamic Limit (`Tendsto` as `L → ∞`) -/

/-- Sequence of coupled 4D `ℤ₂` rectangular Wilson-loop expectations on growing boxes `[0, n]^4`. -/
noncomputable def wilsonRectSeq (R T z₀ t₀ : ℕ) (β : ℝ) (n : ℕ) : ℝ :=
  if h : R ≤ n ∧ T ≤ n ∧ z₀ ≤ n ∧ t₀ ≤ n then
    wilsonRectExpectation4D (isoBox n) R T h.1 h.2.1 ⟨z₀, Nat.lt_succ_of_le h.2.2.1⟩ ⟨t₀, Nat.lt_succ_of_le h.2.2.2⟩ β
  else 0

private lemma surfNbhd_ratio_diff_le {n m n₀ : ℕ} (hnm : n ≤ m) (hn0 : n₀ ≤ n) {γ₀ : Finset PlaqZ4}
    (hγ₀Box : γ₀ ⊆ boxPlaqs (isoBox n₀)) {β : ℝ} (hβ : 0 ≤ β) (hHighT : (2 : ℝ) ^ 28 * Real.tanh β < 1) :
    ‖polymerZ incompat4D (z4D β) (boxPolymers (isoBox m) \ surfNbhd (boxPolymers (isoBox m)) γ₀) / polymerZ incompat4D (z4D β) (boxPolymers (isoBox m)) -
     polymerZ incompat4D (z4D β) (boxPolymers (isoBox n) \ surfNbhd (boxPolymers (isoBox n)) γ₀) / polymerZ incompat4D (z4D β) (boxPolymers (isoBox n))‖ ≤
      3 * (γ₀.card : ℝ) * Real.exp (γ₀.card : ℝ) * Real.exp (-((n - n₀ : ℕ) : ℝ)) := by
  set B := boxPolymers (isoBox m); set A := boxPolymers (isoBox n); set TB := surfNbhd B γ₀; set TA := surfNbhd A γ₀; set E := TB \ A
  have hAB : A ⊆ B := boxPolymers_mono (fun _ => hnm)
  have hTATB : TA ⊆ TB := fun γ hγ => Finset.mem_filter.mpr ⟨hAB (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩
  have hTAsubA : TA ⊆ A := surfNbhd_subset A γ₀
  have hUnionT : TA ∪ E = TB := by
    ext γ; simp only [Finset.mem_union, E, Finset.mem_sdiff, TA, TB, surfNbhd, Finset.mem_filter]
    exact ⟨fun h => h.elim (fun ⟨hA, hT⟩ => ⟨hAB hA, hT⟩) (fun ⟨hB, _⟩ => hB),
      fun ⟨hB, hT⟩ => by by_cases hA : γ ∈ A; exact Or.inl ⟨hA, hT⟩; exact Or.inr ⟨⟨hB, hT⟩, hA⟩⟩
  have hDisjT : Disjoint TA E := Finset.disjoint_left.mpr fun γ h1 h2 => (Finset.mem_sdiff.mp h2).2 (hTAsubA h1)
  have hEsub : E ⊆ B \ TA := fun γ hγ => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).1, fun hTA => (Finset.mem_sdiff.mp hγ).2 (hTAsubA hTA)⟩
  have hDecB := koteckyPreissDecayCond_4d (isoBox m) hβ hHighT; have hKPB := hDecB.toKoteckyPreissCond
  have hSumTB : ∑ γ ∈ TB, ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) ≤ (γ₀.card : ℝ) := sum_surfNbhd_le_card (isoBox m) γ₀ hβ hHighT
  have hSumTAx : ∑ γ ∈ TA, ‖z4D β γ‖ * Real.exp (a4D γ) ≤ (γ₀.card : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans
      ((Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold b4D; linarith [Nat.cast_nonneg (α := ℝ) γ.plaqs.card])) (norm_nonneg _)).trans hSumTB)
  have hPolyMaxTouch : ∀ γ ∈ TB, polyMaxZ4 γ ≤ (n₀ : ℤ) + (γ.plaqs.card : ℤ) := fun γ hγ => by
    rcases (Finset.mem_filter.mp hγ).2 with ⟨p, hpγ₀, p', hp'γ, hSh⟩; rw [polyMaxZ4, Finset.sup'_le_iff]; intro q hq
    have := plaqMaxZ4_le_of_reach_in γ.plaqs.card γ.plaqs rfl hp'γ (γ.connected p' hp'γ q hq)
    have := plaqMaxZ4_le_add_one_of_sharesLink hSh; have := (mem_boxPlaqs_isoBox_iff.mp (hγ₀Box hpγ₀)).2
    have : 1 ≤ γ.plaqs.card := Finset.card_pos.mpr γ.nonempty; omega
  have hPiece1 : ‖polymerZ incompat4D (z4D β) (B \ TB) / polymerZ incompat4D (z4D β) B - polymerZ incompat4D (z4D β) (B \ TA) / polymerZ incompat4D (z4D β) B‖ ≤
      (γ₀.card : ℝ) * Real.exp (γ₀.card : ℝ) * Real.exp (-((n - n₀ : ℕ) : ℝ)) := by
    have hEq : B \ TB = (B \ TA) \ E := by
      rw [← hUnionT]; ext γ; simp only [Finset.mem_sdiff, Finset.mem_union]; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h2 h3⟩⟩
    have hneBTA := polymerZ_ne_zero incompat4D_refl incompat4D_symm (hKPB.mono (A := B \ TA) Finset.sdiff_subset)
    set zBTB := polymerZ incompat4D (z4D β) (B \ TB); set zBTA := polymerZ incompat4D (z4D β) (B \ TA); set zB := polymerZ incompat4D (z4D β) B
    have hFac : zBTB / zB - zBTA / zB = (zBTA / zB) * (zBTB / zBTA - 1) := by field_simp [hneBTA]
    rw [hFac, norm_mul, show zBTB = polymerZ incompat4D (z4D β) ((B \ TA) \ E) by simp only [zBTB, hEq]]
    have hR1 := polymerZ_sdiff_ratio_le incompat4D_refl incompat4D_symm hKPB (hTAsubA.trans hAB)
    have hR2 := (polymerZ_sdiff_ratio_sub_one_le incompat4D_refl incompat4D_symm (hKPB.mono (A := B \ TA) Finset.sdiff_subset) hEsub).trans (exp_sub_one_le_mul_exp' (∑ γ ∈ E, ‖z4D β γ‖ * Real.exp (a4D γ)))
    have hSumE : ∑ γ ∈ E, ‖z4D β γ‖ * Real.exp (a4D γ) ≤ (γ₀.card : ℝ) * Real.exp (-((n - n₀ : ℕ) : ℝ)) := by
      calc _ ≤ Real.exp (-((n - n₀ : ℕ) : ℝ)) * ∑ γ ∈ E, ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
            have hγTB := (Finset.mem_sdiff.mp hγ).1
            have hZero := distToBoxBdry_eq_zero_of_sdiff (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hγTB).1, (Finset.mem_sdiff.mp hγ).2⟩)
            have hMax := hPolyMaxTouch γ hγTB; have h0 := polyMaxZ4_nonneg_of_mem_box (Finset.mem_filter.mp hγTB).1
            have hCardGe : n - n₀ ≤ γ.plaqs.card := by unfold distToBoxBdry at hZero; omega
            have hExpLe : Real.exp (a4D γ) ≤ Real.exp (-((n - n₀ : ℕ) : ℝ)) * Real.exp (a4D γ + b4D γ) := by
              rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; unfold b4D
              have : ((n - n₀ : ℕ) : ℝ) ≤ (γ.plaqs.card : ℝ) := by exact_mod_cast hCardGe
              linarith
            exact (mul_le_mul_of_nonneg_left hExpLe (norm_nonneg _)).trans_eq (by ring)
        _ ≤ Real.exp (-((n - n₀ : ℕ) : ℝ)) * ∑ γ ∈ TB, ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ ≤ (γ₀.card : ℝ) * Real.exp (-((n - n₀ : ℕ) : ℝ)) := by nlinarith [Real.exp_pos (-((n - n₀ : ℕ) : ℝ))]
    have hExpTB : Real.exp (∑ γ ∈ TA, ‖z4D β γ‖ * Real.exp (a4D γ)) * Real.exp (∑ γ ∈ E, ‖z4D β γ‖ * Real.exp (a4D γ)) ≤ Real.exp (γ₀.card : ℝ) := by
      rw [← Real.exp_add, ← Finset.sum_union hDisjT, hUnionT]
      exact Real.exp_le_exp.mpr ((Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold b4D; linarith [Nat.cast_nonneg (α := ℝ) γ.plaqs.card])) (norm_nonneg _)).trans hSumTB)
    have hProd := mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)
    calc _ ≤ (∑ γ ∈ E, ‖z4D β γ‖ * Real.exp (a4D γ)) * (Real.exp (∑ γ ∈ TA, ‖z4D β γ‖ * Real.exp (a4D γ)) * Real.exp (∑ γ ∈ E, ‖z4D β γ‖ * Real.exp (a4D γ))) := by linarith [hProd]
      _ ≤ ((γ₀.card : ℝ) * Real.exp (-((n - n₀ : ℕ) : ℝ))) * Real.exp (γ₀.card : ℝ) :=
          mul_le_mul hSumE hExpTB (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))
      _ = (γ₀.card : ℝ) * Real.exp (γ₀.card : ℝ) * Real.exp (-((n - n₀ : ℕ) : ℝ)) := by ring
  have hPiece2 : ‖polymerZ incompat4D (z4D β) (B \ TA) / polymerZ incompat4D (z4D β) B - polymerZ incompat4D (z4D β) (A \ TA) / polymerZ incompat4D (z4D β) A‖ ≤
      2 * (γ₀.card : ℝ) * Real.exp (γ₀.card : ℝ) * Real.exp (-((n - n₀ : ℕ) : ℝ)) := by
    have hM := polymerRatio_diff_le_metric incompat4D_refl incompat4D_symm (size := fun γ => γ.plaqs.card) (dist := distToBoxBdry n) (δ := 1) (by norm_num)
      hAB hTAsubA hDecB (fun γ _ => le_trans (by omega : 1 ≤ 6) (card_polymer4D_ge_six γ)) (fun γ _ => by unfold a4D b4D; linarith)
      (fun γ hγ => distToBoxBdry_eq_zero_of_sdiff hγ) (fun γ hγ γ' hγ' hInc => distToBoxBdry_tri hγ hγ' hInc)
    have hSumW : ∑ γ ∈ TA, ‖z4D β γ‖ * Real.exp (a4D γ) * (1 + a4D γ) * Real.exp (-(1 : ℝ) * (distToBoxBdry n γ : ℝ)) ≤ (γ₀.card : ℝ) * Real.exp (-((n - n₀ : ℕ) : ℝ)) := by
      calc _ ≤ Real.exp (-((n - n₀ : ℕ) : ℝ)) * ∑ γ ∈ TA, ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
            have hMax := hPolyMaxTouch γ (hTATB hγ); have h0 := polyMaxZ4_nonneg_of_mem_box (hAB (hTAsubA hγ))
            have hD : n - n₀ ≤ distToBoxBdry n γ + γ.plaqs.card := by unfold distToBoxBdry; omega
            have h1 : (1 + a4D γ) * Real.exp (-(1 : ℝ) * (distToBoxBdry n γ : ℝ)) ≤ Real.exp (-((n - n₀ : ℕ) : ℝ)) * Real.exp (b4D γ) := by
              have hle : a4D γ + -(1 : ℝ) * (distToBoxBdry n γ : ℝ) ≤ -((n - n₀ : ℕ) : ℝ) + b4D γ := by
                unfold a4D b4D; have : ((n - n₀ : ℕ) : ℝ) ≤ (distToBoxBdry n γ : ℝ) + (γ.plaqs.card : ℝ) := by exact_mod_cast hD
                linarith
              exact (((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (a4D γ)] : 1 + a4D γ ≤ Real.exp (a4D γ)) (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm).trans
                (Real.exp_le_exp.mpr hle)).trans_eq (Real.exp_add _ _)
            calc _ = ‖z4D β γ‖ * Real.exp (a4D γ) * ((1 + a4D γ) * Real.exp (-(1 : ℝ) * (distToBoxBdry n γ : ℝ))) := by ring
              _ ≤ ‖z4D β γ‖ * Real.exp (a4D γ) * (Real.exp (-((n - n₀ : ℕ) : ℝ)) * Real.exp (b4D γ)) := mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
              _ = Real.exp (-((n - n₀ : ℕ) : ℝ)) * (‖z4D β γ‖ * Real.exp (a4D γ + b4D γ)) := by rw [Real.exp_add]; ring
        _ ≤ Real.exp (-((n - n₀ : ℕ) : ℝ)) * ∑ γ ∈ TB, ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ ≤ (γ₀.card : ℝ) * Real.exp (-((n - n₀ : ℕ) : ℝ)) := by nlinarith [Real.exp_pos (-((n - n₀ : ℕ) : ℝ))]
    calc _ ≤ 2 * ((γ₀.card : ℝ) * Real.exp (-((n - n₀ : ℕ) : ℝ))) * Real.exp (γ₀.card : ℝ) :=
          hM.trans (mul_le_mul (mul_le_mul_of_nonneg_left hSumW (by norm_num)) (Real.exp_le_exp.mpr hSumTAx) (Real.exp_nonneg _) (by positivity))
      _ = 2 * (γ₀.card : ℝ) * Real.exp (γ₀.card : ℝ) * Real.exp (-((n - n₀ : ℕ) : ℝ)) := by ring
  have hTri : ‖polymerZ incompat4D (z4D β) (B \ TB) / polymerZ incompat4D (z4D β) B - polymerZ incompat4D (z4D β) (A \ TA) / polymerZ incompat4D (z4D β) A‖ ≤
      ‖polymerZ incompat4D (z4D β) (B \ TB) / polymerZ incompat4D (z4D β) B - polymerZ incompat4D (z4D β) (B \ TA) / polymerZ incompat4D (z4D β) B‖ +
      ‖polymerZ incompat4D (z4D β) (B \ TA) / polymerZ incompat4D (z4D β) B - polymerZ incompat4D (z4D β) (A \ TA) / polymerZ incompat4D (z4D β) A‖ := by
    set x := polymerZ incompat4D (z4D β) (B \ TB) / polymerZ incompat4D (z4D β) B
    set y := polymerZ incompat4D (z4D β) (B \ TA) / polymerZ incompat4D (z4D β) B
    set w := polymerZ incompat4D (z4D β) (A \ TA) / polymerZ incompat4D (z4D β) A
    rw [show x - w = (x - y) + (y - w) by ring]; exact norm_add_le _ _
  linarith

private lemma span_subset_isoBox_of_card_le {R T z₀ t₀ m M : ℕ} {γ₀ : Finset PlaqZ4}
    (hγ₀ : γ₀ ∈ boundaryConnectedSpansZ4 (isoBox m) (rectPlaqZ4 R T z₀ t₀)) (hCard : γ₀.card ≤ M) :
    γ₀ ⊆ boxPlaqs (isoBox (max R (max T (max z₀ t₀)) + M)) := by
  classical
  set R₀ := max R (max T (max z₀ t₀)); rcases Finset.mem_filter.mp hγ₀ with ⟨hSpan, hConn⟩; rcases Finset.mem_filter.mp hSpan with ⟨hSub, _⟩
  intro q hq; rw [mem_boxPlaqs_isoBox_iff]; refine ⟨(mem_boxPlaqs_isoBox_iff.mp (Finset.mem_powerset.mp hSub hq)).1, ?_⟩
  rcases hConn q hq with ⟨p, hp, ⟨e, heB, hep⟩, hPath⟩
  rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp heB).1 with ⟨pR, hpR, hepR⟩
  have hpRmax : plaqMaxZ4 pR ≤ (R₀ : ℤ) := by
    rcases Finset.mem_image.mp hpR with ⟨xy, _, rfl⟩; rw [plaqMaxZ4_le_iff]; intro ρ; fin_cases ρ <;> (simp [R₀]; try omega)
  have heMax : linkMaxZ4 e ≤ (R₀ : ℤ) := (linkMaxZ4_bounds_of_mem_edges hepR).2.trans hpRmax
  have hpMax : plaqMaxZ4 p ≤ (R₀ : ℤ) + 1 := by have := (linkMaxZ4_bounds_of_mem_edges hep).1; omega
  have hqMax := plaqMaxZ4_le_of_reach_in γ₀.card γ₀ rfl hp hPath; have : 1 ≤ γ₀.card := Finset.card_pos.mpr ⟨q, hq⟩; omega

private lemma small_spans_eq_of_ge (R T z₀ t₀ M k : ℕ) (hk : max R (max T (max z₀ t₀)) + M ≤ k) :
    (boundaryConnectedSpansZ4 (isoBox k) (rectPlaqZ4 R T z₀ t₀)).filter (fun S => S.card ≤ M) =
      (boundaryConnectedSpansZ4 (isoBox (max R (max T (max z₀ t₀)) + M)) (rectPlaqZ4 R T z₀ t₀)).filter (fun S => S.card ≤ M) := by
  ext S; simp only [Finset.mem_filter]; constructor
  · rintro ⟨hMem, hCard⟩
    have hSub0 := span_subset_isoBox_of_card_le hMem hCard
    refine ⟨?_, hCard⟩
    classical
    rcases Finset.mem_filter.mp hMem with ⟨hSpan, hConn⟩; rcases Finset.mem_filter.mp hSpan with ⟨_, hB⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSub0, hB⟩, hConn⟩
  · rintro ⟨hMem, hCard⟩; refine ⟨?_, hCard⟩
    classical
    rcases Finset.mem_filter.mp hMem with ⟨hSpan, hConn⟩; rcases Finset.mem_filter.mp hSpan with ⟨hS0, hB⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hS0).trans (boxPlaqs_mono fun _ => hk)), hB⟩, hConn⟩

/-- **Cauchy Property of Coupled 4D `ℤ₂` Wilson-Loop Expectations:** Along growing boxes `[0, n]^4`,
every rectangular Wilson-loop expectation is Cauchy in the strong-coupling polymer window. -/
theorem cauchySeq_wilsonRectSeq (R T z₀ t₀ : ℕ) {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 46 * Real.tanh β < 1) :
    CauchySeq (wilsonRectSeq R T z₀ t₀ β) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  have ⟨h28, hq1, _⟩ := thermo_window_bounds hβ hHighT; set t := Real.tanh β; set q := (2 : ℝ) ^ 20 * Real.exp 1 * t
  have ht0 : 0 < t := tanh_pos_of_pos hβ; have hq0 : 0 ≤ q := by positivity
  set Ctail : ℝ := (2 : ℝ) ^ (12 * (R + T)) / (1 - q)
  have hTailLim : Tendsto (fun M : ℕ => Ctail * q ^ (M + 1)) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)).const_mul Ctail
  obtain ⟨M, hM⟩ := ((tendsto_order.mp hTailLim).2 (ε / 3) (by linarith)).exists
  set R₀ := max R (max T (max z₀ t₀)); set n₀ := R₀ + M
  set ℬsmall := (boundaryConnectedSpansZ4 (isoBox n₀) (rectPlaqZ4 R T z₀ t₀)).filter (fun S => S.card ≤ M)
  set Khead : ℝ := ∑ γ₀ ∈ ℬsmall, t ^ γ₀.card * (3 * (γ₀.card : ℝ) * Real.exp (γ₀.card : ℝ))
  have hHeadLim : Tendsto (fun d : ℕ => Khead * Real.exp (-(d : ℝ))) atTop (nhds 0) := by
    have hExp0 : Tendsto (fun d : ℕ => Real.exp (-(d : ℝ))) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le) (inv_lt_one_of_one_lt₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]))).congr
        fun d => by rw [inv_pow, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
    simpa only [mul_zero] using hExp0.const_mul Khead
  obtain ⟨D, hD⟩ := ((tendsto_order.mp hHeadLim).2 (ε / 3) (by linarith)).exists
  refine ⟨n₀ + D, fun m hm n hn => ?_⟩
  have hBound : ∀ {u v : ℕ}, n₀ + D ≤ u → u ≤ v → dist (wilsonRectSeq R T z₀ t₀ β v) (wilsonRectSeq R T z₀ t₀ β u) < ε := by
    intro u v hu huv
    have huR : R ≤ u ∧ T ≤ u ∧ z₀ ≤ u ∧ t₀ ≤ u := ⟨by omega, by omega, by omega, by omega⟩
    have hvR : R ≤ v ∧ T ≤ v ∧ z₀ ≤ v ∧ t₀ ≤ v := ⟨by omega, by omega, by omega, by omega⟩
    let term (k : ℕ) (γ₀ : Finset PlaqZ4) : ℂ := ((t : ℂ) ^ γ₀.card) *
      (polymerZ incompat4D (z4D β) (boxPolymers (isoBox k) \ surfNbhd (boxPolymers (isoBox k)) γ₀) / polymerZ incompat4D (z4D β) (boxPolymers (isoBox k)))
    have hSplit : ∀ k : ℕ, (hk : R ≤ k ∧ T ≤ k ∧ z₀ ≤ k ∧ t₀ ≤ k) → n₀ ≤ k →
        (wilsonRectSeq R T z₀ t₀ β k : ℂ) = (∑ γ₀ ∈ ℬsmall, term k γ₀) +
          ∑ γ₀ ∈ (boundaryConnectedSpansZ4 (isoBox k) (rectPlaqZ4 R T z₀ t₀)).filter (fun S => M + 1 ≤ S.card), term k γ₀ := by
      intro k hk hkn0; rw [wilsonRectSeq, dif_pos hk, wilsonRectExpectation4D_eq_polymer_sum (isoBox k) R T z₀ t₀ hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 β]
      rw [← Finset.sum_filter_add_sum_filter_not (boundaryConnectedSpansZ4 (isoBox k) (rectPlaqZ4 R T z₀ t₀)) (fun S => S.card ≤ M)]
      have hTailSet : (boundaryConnectedSpansZ4 (isoBox k) (rectPlaqZ4 R T z₀ t₀)).filter (fun S => ¬ S.card ≤ M) =
          (boundaryConnectedSpansZ4 (isoBox k) (rectPlaqZ4 R T z₀ t₀)).filter (fun S => M + 1 ≤ S.card) := by
        ext S; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
      rw [small_spans_eq_of_ge R T z₀ t₀ M k hkn0, hTailSet]
    rw [Real.dist_eq, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hSplit v hvR (by omega), hSplit u huR (by omega)]
    set Hv := ∑ γ₀ ∈ ℬsmall, term v γ₀; set Hu := ∑ γ₀ ∈ ℬsmall, term u γ₀
    set Tv := ∑ γ₀ ∈ (boundaryConnectedSpansZ4 (isoBox v) (rectPlaqZ4 R T z₀ t₀)).filter (fun S => M + 1 ≤ S.card), term v γ₀
    set Tu := ∑ γ₀ ∈ (boundaryConnectedSpansZ4 (isoBox u) (rectPlaqZ4 R T z₀ t₀)).filter (fun S => M + 1 ≤ S.card), term u γ₀
    rw [show Hv + Tv - (Hu + Tu) = (Hv - Hu) + Tv - Tu by ring]
    have hTv : ‖Tv‖ < ε / 3 := lt_of_le_of_lt ((norm_sum_le _ _).trans (spans_tail_sum_le (isoBox v) R T z₀ t₀ (M + 1) hvR.1 hvR.2.1 hvR.2.2.1 hvR.2.2.2 hβ hHighT)) hM
    have hTu : ‖Tu‖ < ε / 3 := lt_of_le_of_lt ((norm_sum_le _ _).trans (spans_tail_sum_le (isoBox u) R T z₀ t₀ (M + 1) huR.1 huR.2.1 huR.2.2.1 huR.2.2.2 hβ hHighT)) hM
    have hH : ‖Hv - Hu‖ < ε / 3 := by
      have h1 : ‖Hv - Hu‖ ≤ Khead * Real.exp (-((u - n₀ : ℕ) : ℝ)) := by
        rw [show Hv - Hu = ∑ γ₀ ∈ ℬsmall, (term v γ₀ - term u γ₀) by simp only [Hv, Hu, Finset.sum_sub_distrib]]
        calc _ ≤ ∑ γ₀ ∈ ℬsmall, ‖term v γ₀ - term u γ₀‖ := norm_sum_le _ _
          _ ≤ ∑ γ₀ ∈ ℬsmall, t ^ γ₀.card * (3 * (γ₀.card : ℝ) * Real.exp (γ₀.card : ℝ) * Real.exp (-((u - n₀ : ℕ) : ℝ))) :=
              Finset.sum_le_sum fun γ₀ hγ₀ => by
                simp only [term, ← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
                have hBox0 : γ₀ ⊆ boxPlaqs (isoBox n₀) := by classical exact Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ₀).1).1).1
                exact mul_le_mul_of_nonneg_left (surfNbhd_ratio_diff_le huv (by omega) hBox0 hβ.le h28) (pow_nonneg ht0.le _)
          _ = Khead * Real.exp (-((u - n₀ : ℕ) : ℝ)) := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hKnn : 0 ≤ Khead := Finset.sum_nonneg fun _ _ => by positivity
      have hExpD : Real.exp (-((u - n₀ : ℕ) : ℝ)) ≤ Real.exp (-(D : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have : (D : ℝ) ≤ ((u - n₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : D ≤ u - n₀)
        linarith
      exact lt_of_le_of_lt (h1.trans (mul_le_mul_of_nonneg_left hExpD hKnn)) hD
    calc ‖(Hv - Hu) + Tv - Tu‖ ≤ ‖(Hv - Hu) + Tv‖ + ‖Tu‖ := norm_sub_le _ _
      _ ≤ ‖Hv - Hu‖ + ‖Tv‖ + ‖Tu‖ := by linarith [norm_add_le (Hv - Hu) Tv]
      _ < ε := by linarith
  rcases le_total n m with hnm | hmn; exact hBound hn hnm; rw [dist_comm]; exact hBound hm hmn

/-- **Existence of the 4D Infinite-Volume Thermodynamic Limit & Strict Infinite-Volume Area Law:**
For every rectangular Wilson loop `W(R × T)` (`R, T ≥ 1`) in the strong-coupling window, the
finite-volume expectations converge as `L → ∞` to a unique strictly positive limit `Linf` obeying
`0 < (tanh β)^(R * T) ≤ Linf ≤ thermoAreaPrefactor β * exp (-thermoStringTension β * R * T)`. -/
theorem tendsto_wilsonRectExpectation4D (R T z₀ t₀ : ℕ) (hR1 : 1 ≤ R) (hT1 : 1 ≤ T)
    {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 46 * Real.tanh β < 1) :
    ∃ Linf : ℝ, Tendsto (wilsonRectSeq R T z₀ t₀ β) atTop (nhds Linf) ∧
      0 < (Real.tanh β) ^ (R * T) ∧ (Real.tanh β) ^ (R * T) ≤ Linf ∧
      Linf ≤ thermoAreaPrefactor β * Real.exp (-thermoStringTension β * (R * T : ℝ)) := by
  obtain ⟨Linf, hLim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_wilsonRectSeq R T z₀ t₀ hβ hHighT)
  have hEv : ∀ᶠ n in atTop, (Real.tanh β) ^ (R * T) ≤ wilsonRectSeq R T z₀ t₀ β n ∧
      wilsonRectSeq R T z₀ t₀ β n ≤ thermoAreaPrefactor β * Real.exp (-thermoStringTension β * (R * T : ℝ)) :=
    Filter.eventually_atTop.mpr ⟨max R (max T (max z₀ t₀)), fun n hn => by
      have h : R ≤ n ∧ T ≤ n ∧ z₀ ≤ n ∧ t₀ ≤ n := ⟨by omega, by omega, by omega, by omega⟩
      rw [wilsonRectSeq, dif_pos h]; exact wilsonRectExpectation4D_polymer_area_law (isoBox n) R T z₀ t₀ hR1 hT1 h.1 h.2.1 h.2.2.1 h.2.2.2 hβ hHighT⟩
  exact ⟨Linf, hLim, pow_pos (tanh_pos_of_pos hβ) _, ge_of_tendsto hLim (hEv.mono fun _ h => h.1), le_of_tendsto hLim (hEv.mono fun _ h => h.2)⟩

/-- Corollary: Existence and strict positivity of the infinite-volume single-plaquette expectation. -/
theorem tendsto_singlePlaqExpect4D (z₀ t₀ : ℕ) {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 46 * Real.tanh β < 1) :
    ∃ Linf : ℝ, Tendsto (wilsonRectSeq 1 1 z₀ t₀ β) atTop (nhds Linf) ∧
      0 < Linf ∧ Linf ≤ thermoAreaPrefactor β * Real.exp (-thermoStringTension β) := by
  rcases tendsto_wilsonRectExpectation4D 1 1 z₀ t₀ le_rfl le_rfl hβ hHighT with ⟨Linf, hLim, hPos, hLo, hHi⟩
  exact ⟨Linf, hLim, lt_of_lt_of_le hPos hLo, by simpa using hHi⟩

/-! ### 5. Sanity Checks & Master Summary Theorem -/

/-- Non-vacuity witness for the combined 4D polymer, area-law, and thermodynamic-limit window. -/
theorem thermo4D_window_inhabited : 0 < (1 : ℝ) / 2 ^ 48 ∧ (2 : ℝ) ^ 46 * Real.tanh ((1 : ℝ) / 2 ^ 48) < 1 :=
  ⟨by positivity, by nlinarith [tanh_le_two_mul_of_nonneg (β := (1 : ℝ) / 2 ^ 48) (by positivity)]⟩

/-- Coupled 3-cube sanity check: `0 < ⟨W(1 × 1)⟩` on `cubeL = ![1, 1, 0, 1]` for all `β > 0`. -/
theorem wilsonRectExpectation4D_cubeL_pos {β : ℝ} (hβ : 0 < β) :
    0 < wilsonRectExpectation4D cubeL 1 1 (by decide) (by decide) 0 0 β :=
  lt_of_lt_of_le (by simpa using tanh_pos_of_pos hβ)
    (wilsonRectExpectation4D_ge_tanh_pow_area cubeL 1 1 (by decide) (by decide) 0 0 hβ.le)

/-- Single-plaquette box sanity check: `boxPolymers ![1, 1, 0, 0] = ∅` and `Z4D = cosh β`. -/
theorem Z4D_singlePlaq_exact (β : ℝ) : Z4D ![1, 1, 0, 0] β = Real.cosh β := by
  let L : Fin 4 → ℕ := ![1, 1, 0, 0]
  have h1 : (boxPlaqs L).card = 1 := by
    rw [card_boxPlaqs, ← Finset.card_univ]
    have hUniq : (Finset.univ : Finset (Plaq4D L)) = {⟨0, 1, ⟨rectSite4D 0 0 0 0, by decide, by decide, by decide⟩⟩} := by
      ext ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      fin_cases μ <;> fin_cases ν <;> simp [L] at hlt hμ hν
      exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun ρ => Fin.ext (by
        fin_cases ρ
        · change (v 0).1 = 0; omega
        · change (v 1).1 = 0; omega
        · change (v 2).1 = 0; have := (v 2).2; simp [L] at this; omega
        · change (v 3).1 = 0; have := (v 3).2; simp [L] at this; omega))))))
    rw [hUniq]; simp
  have hEmp : boxPolymers L = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun γ hγ => by
    have := Finset.card_le_card (mem_boxPolymers_iff.mp hγ); have := card_polymer4D_ge_six γ; omega
  exact Complex.ofReal_injective (by rw [Z4D_eq_cosh_mul_polymerZ, h1, hEmp, polymerZ_empty]; simp)

/-- **Master Summary Theorem:** Coupled 4D `ℤ₂` lattice gauge theory polymer expansion,
Kotecký–Preiss strong-coupling window, volume-uniform area law, and infinite-volume limit. -/
theorem coupled_4d_z2_polymer_area_law_and_thermodynamic_limit :
    (∃ β > 0, (2 : ℝ) ^ 46 * Real.tanh β < 1) ∧ Monotone (fun n => boxPolymers (isoBox n)) ∧ (∀ γ : Polymer4D, 6 ≤ γ.plaqs.card) ∧
    (∀ (L : Fin 4 → ℕ) (β : ℝ), (Z4D L β : ℂ) = ((Real.cosh β : ℂ) ^ (boxPlaqs L).card) * polymerZ incompat4D (z4D β) (boxPolymers L)) ∧
    (∀ {β : ℝ}, 0 < β → (2 : ℝ) ^ 46 * Real.tanh β < 1 →
      (∀ L : Fin 4 → ℕ, KoteckyPreissDecayCond incompat4D (z4D β) a4D b4D (boxPolymers L)) ∧
      0 < thermoAreaPrefactor β ∧ 0 < thermoStringTension β ∧
      (∀ (L : Fin 4 → ℕ) (R T z₀ t₀ : ℕ), 1 ≤ R → 1 ≤ T → ∀ (hR : R ≤ L 0) (hT : T ≤ L 1) (hz : z₀ ≤ L 2) (ht : t₀ ≤ L 3),
        (Real.tanh β) ^ (R * T) ≤ wilsonRectExpectation4D L R T hR hT ⟨z₀, Nat.lt_succ_of_le hz⟩ ⟨t₀, Nat.lt_succ_of_le ht⟩ β ∧
        wilsonRectExpectation4D L R T hR hT ⟨z₀, Nat.lt_succ_of_le hz⟩ ⟨t₀, Nat.lt_succ_of_le ht⟩ β ≤
          thermoAreaPrefactor β * Real.exp (-thermoStringTension β * (R * T : ℝ))) ∧
      (∀ (R T z₀ t₀ : ℕ), 1 ≤ R → 1 ≤ T →
        ∃ Linf : ℝ, Tendsto (wilsonRectSeq R T z₀ t₀ β) atTop (nhds Linf) ∧
          0 < Linf ∧ Linf ≤ thermoAreaPrefactor β * Real.exp (-thermoStringTension β * (R * T : ℝ)))) := by
  refine ⟨⟨1 / 2 ^ 48, thermo4D_window_inhabited.1, thermo4D_window_inhabited.2⟩,
    monotone_isoBoxPolymers, card_polymer4D_ge_six, Z4D_eq_cosh_mul_polymerZ, fun hβ hHighT => ?_⟩
  refine ⟨fun L => koteckyPreissDecayCond_4d L hβ.le (thermo_window_bounds hβ hHighT).1,
    thermoAreaPrefactor_pos hβ hHighT, thermoStringTension_pos hβ hHighT,
    fun L R T z₀ t₀ hR1 hT1 hR hT hz ht => wilsonRectExpectation4D_polymer_area_law L R T z₀ t₀ hR1 hT1 hR hT hz ht hβ hHighT,
    fun R T z₀ t₀ hR1 hT1 => by rcases tendsto_wilsonRectExpectation4D R T z₀ t₀ hR1 hT1 hβ hHighT with ⟨Linf, hLim, hPos, hLo, hHi⟩; exact ⟨Linf, hLim, lt_of_lt_of_le hPos hLo, hHi⟩⟩

end EverythingIsALie.LatticeGauge.Z2D4Thermo
