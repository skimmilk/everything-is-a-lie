/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1NoMassGap.FolnerProfiles

/-!
# Direction-Dependent Susceptibility, Non-Summability & Absence of 4D Exponential Decay (`β ≥ 170`)

Combines the infinite-volume bounds (`InfiniteVolumeBounds.lean`, infinite volume taken **FIRST**)
with the explicit longitudinal and transverse `(0, 1)`-plaquette Følner test families
(`FolnerProfiles.lean`, `R → ∞` / momentum `k → 0` taken **SECOND**) to prove for EVERY `β ≥ 170`:

1. **Direction-Dependent Infinite-Volume Susceptibility (`sqrt_longTest_susceptibility_ge`,
   `sqrt_transTest_susceptibility_le`):**
   - Longitudinal: `√(3 / (4 * β)) - √(96 / (β * R)) ≤ √(Q_β(f_R) / ‖f_R‖₂²)`.
   - Transverse: `√(Q_β(g_R) / ‖g_R‖₂²) ≤ √(2 * sharpMonopoleCoeff β * (1 + 96 / R)) + √(96 / (β * R))`.
   - Since `2 * sharpMonopoleCoeff β < 1 / (4 * β) < 3 / (4 * β)`, the longitudinal and transverse
     `k → 0` limits are strictly separated by a gap of width `> 1 / (2 * β)`.
2. **Non-Summability (`u1BulkFieldCorr_not_summable`):**
   `¬ Summable (fun z : SiteZ4 => |u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z)|)`.
3. **Absence of 4D Exponential Decay (`u1BulkFieldCorr_no_exponential_decay`):**
   There do not exist `C : ℝ` and `m > 0` such that
   `|u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z)| ≤ C * exp(-m * ∑ μ, |z μ|)` for all `z ∈ ℤ⁴`.
-/

open scoped Real BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.U1NoMassGap

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

noncomputable section

/-! ### 1. Direction-Dependent Susceptibility Separation (`β ≥ 170`, Infinite Volume FIRST) -/

section SusceptibilitySeparation

/-- **Infinite-Volume Longitudinal Susceptibility Lower Bound (`β ≥ 170`, `V → ∞` FIRST, then `R → ∞`):** -/
theorem sqrt_longTest_susceptibility_ge {β : ℝ} (hβ : 170 ≤ β) {R : ℕ} (hR : 1 ≤ R) :
    Real.sqrt (3 / (4 * β)) - Real.sqrt (96 / (β * (R : ℝ))) ≤
      Real.sqrt (u1BulkFieldQuad β (plaqEmbedDir dirPair01 (longTestSite R)) / l2SqSite (longTestSite R)) := by
  have hβPos : 0 < β := by linarith
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfPos : 0 < l2SqSite (longTestSite R) := l2SqSite_longTest_pos hR
  let r : PlaqZ4 →₀ ℝ :=
    plaqEmbedDir dirPair02 (diffSiteZ4 2 (longPotSite R)) +
    plaqEmbedDir dirPair03 (diffSiteZ4 3 (longPotSite R))
  have hDecomp : d1Z4_dir0 (longPotSite R) = plaqEmbedDir dirPair01 (longTestSite R) + r := by
    have hEq1 : diffSiteZ4 1 (longPotSite R) = longTestSite R := (diffSiteZ4_tensor4 _ _ _ _).2.1
    unfold d1Z4_dir0 r; rw [hEq1, add_assoc]
  have hRemNorm : l2Sq2Form r ≤ (96 / (R : ℝ)) * l2SqSite (longTestSite R) := by
    have hDisj : Disjoint (plaqEmbedDir dirPair02 (diffSiteZ4 2 (longPotSite R))).support
        (plaqEmbedDir dirPair03 (diffSiteZ4 3 (longPotSite R))).support :=
      Finset.disjoint_left.mpr fun p hp1 hp2 => by
        have h1 := Finsupp.mem_support_iff.mp hp1; have h2 := Finsupp.mem_support_iff.mp hp2
        rw [plaqEmbedDir_apply] at h1 h2; split_ifs at h1 h2 with c1 c2
        · exact absurd (c1.symm.trans c2) (by decide)
        · exact h2 rfl
        · exact h1 rfl
        · exact h1 rfl
    dsimp only [r]
    rw [l2Sq2Form_add_disjoint hDisj, l2Sq2Form_plaqEmbedDir, l2Sq2Form_plaqEmbedDir]
    unfold longPotSite longTestSite
    rw [(diffSiteZ4_tensor4 _ _ _ _).2.2.1, (diffSiteZ4_tensor4 _ _ _ _).2.2.2,
      l2SqSite_tensor4, l2SqSite_tensor4, l2SqSite_tensor4]
    have hRat := ratio_tent_ramp_le hR
    have ht0 := l2Sq1D_nonneg (tent1D (R ^ 2))
    have h1 := mul_le_mul_of_nonneg_left hRat (mul_nonneg ht0 ht0)
    have hEqL : l2Sq1D (tent1D (R ^ 2)) * l2Sq1D (ramp1D R (R ^ 2)) * l2Sq1D (diff1D (tent1D (R ^ 2))) * l2Sq1D (tent1D (R ^ 2)) +
        l2Sq1D (tent1D (R ^ 2)) * l2Sq1D (ramp1D R (R ^ 2)) * l2Sq1D (tent1D (R ^ 2)) * l2Sq1D (diff1D (tent1D (R ^ 2))) =
        2 * (l2Sq1D (tent1D (R ^ 2)) * l2Sq1D (tent1D (R ^ 2)) * (l2Sq1D (diff1D (tent1D (R ^ 2))) * l2Sq1D (ramp1D R (R ^ 2)))) := by ring
    have hEqR : 96 / (R : ℝ) * (l2Sq1D (tent1D (R ^ 2)) * l2Sq1D (diff1D (ramp1D R (R ^ 2))) * l2Sq1D (tent1D (R ^ 2)) * l2Sq1D (tent1D (R ^ 2))) =
        2 * (l2Sq1D (tent1D (R ^ 2)) * l2Sq1D (tent1D (R ^ 2)) * (48 / (R : ℝ) * (l2Sq1D (tent1D (R ^ 2)) * l2Sq1D (diff1D (ramp1D R (R ^ 2)))))) := by ring
    rw [hEqL, hEqR]; linarith
  have hTri := sqrt_u1BulkFieldQuad_add_le hβPos (plaqEmbedDir dirPair01 (longTestSite R)) r
  rw [← hDecomp] at hTri
  have hLow : Real.sqrt (3 / (4 * β)) * Real.sqrt (l2SqSite (longTestSite R)) ≤
      Real.sqrt (u1BulkFieldQuad β (d1Z4_dir0 (longPotSite R))) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hNormGe : l2SqSite (longTestSite R) ≤ l2Sq2Form (d1Z4_dir0 (longPotSite R)) := by
      rw [l2Sq2Form_d1Z4_dir0]
      have hEq1 : diffSiteZ4 1 (longPotSite R) = longTestSite R := (diffSiteZ4_tensor4 _ _ _ _).2.1
      rw [hEq1]; linarith [l2SqSite_nonneg (diffSiteZ4 2 (longPotSite R)), l2SqSite_nonneg (diffSiteZ4 3 (longPotSite R))]
    exact (mul_le_mul_of_nonneg_left hNormGe (by positivity)).trans (u1BulkFieldQuad_d1_dir0_ge hβ _)
  have hRemUp : Real.sqrt (u1BulkFieldQuad β r) ≤
      Real.sqrt (96 / (β * (R : ℝ))) * Real.sqrt (l2SqSite (longTestSite R)) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ((u1BulkFieldQuad_le_inv_beta hβ r).trans ?_)
    calc (1 / β) * l2Sq2Form r ≤ (1 / β) * ((96 / (R : ℝ)) * l2SqSite (longTestSite R)) :=
            mul_le_mul_of_nonneg_left hRemNorm (by positivity)
      _ = (96 / (β * (R : ℝ))) * l2SqSite (longTestSite R) := by ring
  have hSqrtDiv : Real.sqrt (u1BulkFieldQuad β (plaqEmbedDir dirPair01 (longTestSite R)) / l2SqSite (longTestSite R)) =
      Real.sqrt (u1BulkFieldQuad β (plaqEmbedDir dirPair01 (longTestSite R))) / Real.sqrt (l2SqSite (longTestSite R)) :=
    Real.sqrt_div (u1BulkFieldQuad_nonneg hβPos _) _
  rw [hSqrtDiv, le_div_iff₀ (Real.sqrt_pos.mpr hfPos)]
  linarith

/-- **Infinite-Volume Transverse Susceptibility Upper Bound (`β ≥ 170`, `V → ∞` FIRST, then `R → ∞`):** -/
theorem sqrt_transTest_susceptibility_le {β : ℝ} (hβ : 170 ≤ β) {R : ℕ} (hR : 1 ≤ R) :
    Real.sqrt (u1BulkFieldQuad β (plaqEmbedDir dirPair01 (transTestSite R)) / l2SqSite (transTestSite R)) ≤
      Real.sqrt (2 * sharpMonopoleCoeff β * (1 + 96 / (R : ℝ))) + Real.sqrt (96 / (β * (R : ℝ))) := by
  have hβPos : 0 < β := by linarith
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgPos : 0 < l2SqSite (transTestSite R) := l2SqSite_transTest_pos hR
  let r' : PlaqZ4 →₀ ℝ :=
    plaqEmbedDir dirPair02 (backDiffSiteZ4 1 (transPotSite R)) -
    plaqEmbedDir dirPair12 (backDiffSiteZ4 0 (transPotSite R))
  have hDecomp : plaqEmbedDir dirPair01 (transTestSite R) = d2AdjZ4_012 (transPotSite R) + r' := by
    have hEq2 : backDiffSiteZ4 2 (transPotSite R) = transTestSite R := (backDiffSiteZ4_tensor4 _ _ _ _).2.2.1
    unfold d2AdjZ4_012 r'; rw [hEq2]; abel
  have hSumRem : l2SqSite (backDiffSiteZ4 1 (transPotSite R)) + l2SqSite (backDiffSiteZ4 0 (transPotSite R)) ≤
      (96 / (R : ℝ)) * l2SqSite (transTestSite R) := by
    unfold transPotSite transTestSite
    rw [(backDiffSiteZ4_tensor4 _ _ _ _).2.1, (backDiffSiteZ4_tensor4 _ _ _ _).1,
      l2SqSite_tensor4, l2SqSite_tensor4, l2SqSite_tensor4, l2Sq1D_backDiff1D, l2Sq1D_backDiff1D]
    have hRat := ratio_tent_ramp_le hR
    have ht0 := l2Sq1D_nonneg (tent1D (R ^ 2))
    have h1 := mul_le_mul_of_nonneg_left hRat (mul_nonneg ht0 ht0)
    have hEqL : l2Sq1D (tent1D (R ^ 2)) * l2Sq1D (diff1D (tent1D (R ^ 2))) * l2Sq1D (ramp1D R (R ^ 2)) * l2Sq1D (tent1D (R ^ 2)) +
        l2Sq1D (diff1D (tent1D (R ^ 2))) * l2Sq1D (tent1D (R ^ 2)) * l2Sq1D (ramp1D R (R ^ 2)) * l2Sq1D (tent1D (R ^ 2)) =
        2 * (l2Sq1D (tent1D (R ^ 2)) * l2Sq1D (tent1D (R ^ 2)) * (l2Sq1D (diff1D (tent1D (R ^ 2))) * l2Sq1D (ramp1D R (R ^ 2)))) := by ring
    have hEqR : 96 / (R : ℝ) * (l2Sq1D (tent1D (R ^ 2)) * l2Sq1D (tent1D (R ^ 2)) * l2Sq1D (diff1D (ramp1D R (R ^ 2))) * l2Sq1D (tent1D (R ^ 2))) =
        2 * (l2Sq1D (tent1D (R ^ 2)) * l2Sq1D (tent1D (R ^ 2)) * (48 / (R : ℝ) * (l2Sq1D (tent1D (R ^ 2)) * l2Sq1D (diff1D (ramp1D R (R ^ 2)))))) := by ring
    rw [hEqL, hEqR]; linarith
  have hRemNorm : l2Sq2Form r' ≤ (96 / (R : ℝ)) * l2SqSite (transTestSite R) := by
    have hDisj : Disjoint (plaqEmbedDir dirPair02 (backDiffSiteZ4 1 (transPotSite R))).support
        (-plaqEmbedDir dirPair12 (backDiffSiteZ4 0 (transPotSite R))).support := by
      rw [Finsupp.support_neg]
      exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
        have h1 := Finsupp.mem_support_iff.mp hp1; have h2 := Finsupp.mem_support_iff.mp hp2
        rw [plaqEmbedDir_apply] at h1 h2; split_ifs at h1 h2 with c1 c2
        · exact absurd (c1.symm.trans c2) (by decide)
        · exact h2 rfl
        · exact h1 rfl
        · exact h1 rfl
    dsimp only [r']; rw [sub_eq_add_neg, l2Sq2Form_add_disjoint hDisj, l2Sq2Form_neg,
      l2Sq2Form_plaqEmbedDir, l2Sq2Form_plaqEmbedDir]
    exact hSumRem
  have hFullNorm : l2Sq2Form (d2AdjZ4_012 (transPotSite R)) ≤ (1 + 96 / (R : ℝ)) * l2SqSite (transTestSite R) := by
    rw [l2Sq2Form_d2AdjZ4_012]
    have hEq2 : backDiffSiteZ4 2 (transPotSite R) = transTestSite R := (backDiffSiteZ4_tensor4 _ _ _ _).2.2.1
    rw [hEq2]; linarith
  have hTri := sqrt_u1BulkFieldQuad_add_le hβPos (d2AdjZ4_012 (transPotSite R)) r'
  rw [← hDecomp] at hTri
  have hMonNonneg : 0 ≤ 2 * sharpMonopoleCoeff β := by unfold sharpMonopoleCoeff; positivity
  have hMainUp : Real.sqrt (u1BulkFieldQuad β (d2AdjZ4_012 (transPotSite R))) ≤
      Real.sqrt (2 * sharpMonopoleCoeff β * (1 + 96 / (R : ℝ))) * Real.sqrt (l2SqSite (transTestSite R)) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ((u1BulkFieldQuad_d2Adj_012_le hβ _).trans ?_)
    calc 2 * sharpMonopoleCoeff β * l2Sq2Form (d2AdjZ4_012 (transPotSite R))
        ≤ 2 * sharpMonopoleCoeff β * ((1 + 96 / (R : ℝ)) * l2SqSite (transTestSite R)) :=
          mul_le_mul_of_nonneg_left hFullNorm hMonNonneg
      _ = (2 * sharpMonopoleCoeff β * (1 + 96 / (R : ℝ))) * l2SqSite (transTestSite R) := by ring
  have hRemUp : Real.sqrt (u1BulkFieldQuad β r') ≤
      Real.sqrt (96 / (β * (R : ℝ))) * Real.sqrt (l2SqSite (transTestSite R)) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ((u1BulkFieldQuad_le_inv_beta hβ r').trans ?_)
    calc (1 / β) * l2Sq2Form r' ≤ (1 / β) * ((96 / (R : ℝ)) * l2SqSite (transTestSite R)) :=
            mul_le_mul_of_nonneg_left hRemNorm (by positivity)
      _ = (96 / (β * (R : ℝ))) * l2SqSite (transTestSite R) := by ring
  have hSqrtDiv : Real.sqrt (u1BulkFieldQuad β (plaqEmbedDir dirPair01 (transTestSite R)) / l2SqSite (transTestSite R)) =
      Real.sqrt (u1BulkFieldQuad β (plaqEmbedDir dirPair01 (transTestSite R))) / Real.sqrt (l2SqSite (transTestSite R)) :=
    Real.sqrt_div (u1BulkFieldQuad_nonneg hβPos _) _
  rw [hSqrtDiv, div_le_iff₀ (Real.sqrt_pos.mpr hgPos)]
  linarith

end SusceptibilitySeparation

/-! ### 2. Non-Summability & Absence of 4D Exponential Decay (`∀ β ≥ 170`) -/

section NonSummability

private def siteAutoCorr (h : SiteZ4 →₀ ℝ) (z : SiteZ4) : ℝ :=
  h.sum fun x a => a * h (transSiteZ4 z x)

private lemma siteAutoCorr_abs_le (h : SiteZ4 →₀ ℝ) (z : SiteZ4) :
    |siteAutoCorr h z| ≤ l2SqSite h := by
  have hShiftNorm : ∑ x ∈ h.support, (h (transSiteZ4 z x)) ^ 2 ≤ l2SqSite h := by
    let S := h.support.image (transSiteZ4 z)
    have hEq : ∑ x ∈ h.support, (h (transSiteZ4 z x)) ^ 2 = ∑ y ∈ S, (h y) ^ 2 := by
      rw [Finset.sum_image (fun x₁ _ x₂ _ hEq => by
        funext ρ; have := congrFun hEq ρ; simp [transSiteZ4] at this; omega)]
    rw [hEq]; unfold l2SqSite Finsupp.sum
    have hInter : ∑ y ∈ S, (h y) ^ 2 = ∑ y ∈ S ∩ h.support, (h y) ^ 2 :=
      (Finset.sum_subset_zero_on_sdiff Finset.inter_subset_left (fun y hy => by
        have hNot : y ∉ h.support := fun hIn => (Finset.mem_sdiff.mp hy).2
          (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy).1, hIn⟩)
        rw [Finsupp.notMem_support_iff.mp hNot, zero_pow (by decide : 2 ≠ 0)]) (fun _ _ => rfl)).symm
    rw [hInter]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => sq_nonneg _
  have hAMGM : ∀ x : SiteZ4, |h x * h (transSiteZ4 z x)| ≤ ((h x) ^ 2 + (h (transSiteZ4 z x)) ^ 2) / 2 := fun x => by
    rw [abs_mul]; nlinarith [sq_nonneg (|h x| - |h (transSiteZ4 z x)|), sq_abs (h x), sq_abs (h (transSiteZ4 z x))]
  calc |siteAutoCorr h z|
      ≤ ∑ x ∈ h.support, |h x * h (transSiteZ4 z x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ h.support, ((h x) ^ 2 + (h (transSiteZ4 z x)) ^ 2) / 2 := Finset.sum_le_sum fun x _ => hAMGM x
    _ = (l2SqSite h + ∑ x ∈ h.support, (h (transSiteZ4 z x)) ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]; rfl
    _ ≤ l2SqSite h := by linarith

private lemma l2SqSite_sub_shift_eq (h : SiteZ4 →₀ ℝ) (z : SiteZ4) :
    l2SqSite (h - Finsupp.mapDomain (fun x => transSiteZ4 (-z) x) h) =
      2 * l2SqSite h - 2 * siteAutoCorr h z := by
  let e : SiteZ4 ≃ SiteZ4 := ⟨fun u => transSiteZ4 (-z) u, fun u => transSiteZ4 z u,
    fun u => funext fun ρ => by simp [transSiteZ4], fun u => funext fun ρ => by simp [transSiteZ4]⟩
  let h' : SiteZ4 →₀ ℝ := Finsupp.mapDomain (fun x => transSiteZ4 (-z) x) h
  have hh' : ∀ x, h' x = h (transSiteZ4 z x) := fun x => Finsupp.mapDomain_equiv_apply (f := e) h x
  have hNorm' : l2SqSite h' = l2SqSite h :=
    Finsupp.sum_mapDomain_index_inj e.injective
  let S := h.support ∪ h'.support
  have h1 : l2SqSite (h - h') = ∑ x ∈ S, (h x - h' x) ^ 2 :=
    Finsupp.sum_of_support_subset (h - h') Finsupp.support_sub (fun _ c => c ^ 2) (fun _ _ => zero_pow (by decide : 2 ≠ 0))
  have h2 : l2SqSite h = ∑ x ∈ S, (h x) ^ 2 :=
    Finsupp.sum_of_support_subset h Finset.subset_union_left (fun _ c => c ^ 2) (fun _ _ => zero_pow (by decide : 2 ≠ 0))
  have h3 : l2SqSite h' = ∑ x ∈ S, (h' x) ^ 2 :=
    Finsupp.sum_of_support_subset h' Finset.subset_union_right (fun _ c => c ^ 2) (fun _ _ => zero_pow (by decide : 2 ≠ 0))
  have h4 : siteAutoCorr h z = ∑ x ∈ S, h x * h' x := by
    unfold siteAutoCorr
    rw [Finsupp.sum_of_support_subset h Finset.subset_union_left _ (fun _ _ => by simp)]
    exact Finset.sum_congr rfl fun x _ => by rw [hh' x]
  rw [h1, show 2 * l2SqSite h = l2SqSite h + l2SqSite h' by linarith, h2, h3, h4]
  have hExp : ∑ x ∈ S, (h x - h' x) ^ 2 =
      (∑ x ∈ S, (h x) ^ 2) + (∑ x ∈ S, (h' x) ^ 2) - 2 * (∑ x ∈ S, h x * h' x) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h2' : ∑ x ∈ S, 2 * h x * h' x = 2 * ∑ x ∈ S, h x * h' x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  rw [hExp]

private lemma l2SqSite_shift_sub_le (h : SiteZ4 →₀ ℝ) (z : SiteZ4) :
    Real.sqrt (l2SqSite (h - Finsupp.mapDomain (fun x => transSiteZ4 (-z) x) h)) ≤
      (∑ μ : Fin 4, |(z μ : ℝ)|) * Real.sqrt (∑ μ : Fin 4, l2SqSite (diffSiteZ4 μ h)) := by
  let N (f : SiteZ4 →₀ ℝ) : ℝ := Real.sqrt (l2SqSite f)
  have hTri : ∀ f g : SiteZ4 →₀ ℝ, N (f + g) ≤ N f + N g := fun f g => by
    dsimp only [N]
    let S := f.support ∪ g.support
    have hSq : l2SqSite (f + g) ≤ (Real.sqrt (l2SqSite f) + Real.sqrt (l2SqSite g)) ^ 2 := by
      have hfS : l2SqSite f = ∑ x ∈ S, (f x) ^ 2 :=
        Finsupp.sum_of_support_subset f Finset.subset_union_left (fun _ c => c ^ 2) (fun _ _ => zero_pow (by decide : 2 ≠ 0))
      have hgS : l2SqSite g = ∑ x ∈ S, (g x) ^ 2 :=
        Finsupp.sum_of_support_subset g Finset.subset_union_right (fun _ c => c ^ 2) (fun _ _ => zero_pow (by decide : 2 ≠ 0))
      have hfgS : l2SqSite (f + g) = ∑ x ∈ S, (f x + g x) ^ 2 :=
        Finsupp.sum_of_support_subset (f + g) Finsupp.support_add (fun _ c => c ^ 2) (fun _ _ => zero_pow (by decide : 2 ≠ 0))
      have hCS : (∑ x ∈ S, f x * g x) ^ 2 ≤ (∑ x ∈ S, (f x) ^ 2) * (∑ x ∈ S, (g x) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq S f g
      have hDot : ∑ x ∈ S, f x * g x ≤ Real.sqrt (l2SqSite f) * Real.sqrt (l2SqSite g) := by
        rw [← Real.sqrt_mul (l2SqSite_nonneg f), hfS, hgS]
        exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hCS)
      have hExp : ∑ x ∈ S, (f x + g x) ^ 2 = (∑ x ∈ S, (f x) ^ 2) + 2 * (∑ x ∈ S, f x * g x) + (∑ x ∈ S, (g x) ^ 2) := by
        simp_rw [add_sq, Finset.sum_add_distrib]
        have h2 : ∑ x ∈ S, 2 * f x * g x = 2 * ∑ x ∈ S, f x * g x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        linarith
      rw [hfgS, hExp, ← hfS, ← hgS]
      nlinarith [Real.sq_sqrt (l2SqSite_nonneg f), Real.sq_sqrt (l2SqSite_nonneg g)]
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hSq⟩
  have hTransInv : ∀ (w : SiteZ4) (f : SiteZ4 →₀ ℝ),
      N (Finsupp.mapDomain (fun x => transSiteZ4 w x) f) = N f := fun w f => by
    dsimp only [N]; congr 1; unfold l2SqSite
    exact Finsupp.sum_mapDomain_index_inj fun x₁ x₂ hEq => by
      funext ρ; have := congrFun hEq ρ; simp [transSiteZ4] at this; omega
  let T (w : SiteZ4) (f : SiteZ4 →₀ ℝ) : SiteZ4 →₀ ℝ := Finsupp.mapDomain (fun x => transSiteZ4 (-w) x) f
  have hT_apply : ∀ w g y, T w g y = g (transSiteZ4 w y) := fun w g y => by
    let e : SiteZ4 ≃ SiteZ4 := ⟨fun u => transSiteZ4 (-w) u, fun u => transSiteZ4 w u,
      fun u => funext fun ρ => by simp [transSiteZ4], fun u => funext fun ρ => by simp [transSiteZ4]⟩
    exact Finsupp.mapDomain_equiv_apply (f := e) g y
  have hT_add : ∀ w₁ w₂ f, T (w₁ + w₂) f = T w₁ (T w₂ f) := fun w₁ w₂ f => by
    ext x; rw [hT_apply, hT_apply, hT_apply]; congr 1; funext ρ; simp [transSiteZ4]; ring
  have hT_zero : ∀ f, T 0 f = f := fun f => by ext x; rw [hT_apply, transSiteZ4_zero]
  have hT_sub : ∀ w f g, T w (f - g) = T w f - T w g := fun w f g => Finsupp.mapDomain_sub
  have hStep : ∀ (μ : Fin 4) (s : ℤ),
      N (h - T (fun ρ => if ρ = μ then s else 0) h) ≤ |(s : ℝ)| * N (diffSiteZ4 μ h) := fun μ s => by
    let eμ : SiteZ4 := fun ρ => if ρ = μ then 1 else 0
    have hUnit : N (h - T eμ h) = N (diffSiteZ4 μ h) := by
      congr 1; ext x; rw [Finsupp.sub_apply, hT_apply, diffSiteZ4_apply]
      congr 2; funext ρ; by_cases hρ : ρ = μ <;> simp [transSiteZ4, eμ, stepZ4, hρ, add_comm]
    have hNegUnit : N (h - T (-eμ) h) = N (diffSiteZ4 μ h) := by
      have hEq : h - T (-eμ) h = -T (-eμ) (h - T eμ h) := by
        rw [hT_sub, ← hT_add, neg_add_cancel, hT_zero]; abel
      rw [hEq]
      have hNegN : ∀ f : SiteZ4 →₀ ℝ, N (-f) = N f := fun f => by
        dsimp only [N]; congr 1; unfold l2SqSite Finsupp.sum
        rw [Finsupp.support_neg]; exact Finset.sum_congr rfl fun _ _ => by simp
      rw [hNegN, hTransInv, hUnit]
    have hNat : ∀ (k : ℕ) (v : SiteZ4), N (h - T (k • v) h) ≤ (k : ℝ) * N (h - T v h) := fun k v => by
      induction k with
      | zero => simp only [zero_smul, Nat.cast_zero, zero_mul, hT_zero, sub_self]; simp [N, l2SqSite]
      | succ k ih =>
        have hSplit : h - T ((k + 1) • v) h = (h - T v h) + T v (h - T (k • v) h) := by
          rw [add_smul, one_smul, add_comm, hT_add, hT_sub]; abel
        rw [hSplit]
        calc N ((h - T v h) + T v (h - T (k • v) h))
            ≤ N (h - T v h) + N (T v (h - T (k • v) h)) := hTri _ _
          _ = N (h - T v h) + N (h - T (k • v) h) := by rw [hTransInv]
          _ ≤ N (h - T v h) + (k : ℝ) * N (h - T v h) := add_le_add le_rfl ih
          _ = ((k + 1 : ℕ) : ℝ) * N (h - T v h) := by push_cast; ring
    by_cases hs : 0 ≤ s
    · lift s to ℕ using hs
      have hVec : (fun ρ : Fin 4 => if ρ = μ then (s : ℤ) else 0) = s • eμ := by
        funext ρ; by_cases hρ : ρ = μ <;> simp [eμ, hρ]
      rw [hVec, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg s), ← hUnit]; exact hNat s eμ
    · push Not at hs
      let k : ℕ := (-s).toNat
      have hk : s = -(k : ℤ) := by omega
      have hVec : (fun ρ : Fin 4 => if ρ = μ then s else 0) = k • (-eμ) := by
        funext ρ; by_cases hρ : ρ = μ <;> simp [eμ, hρ, hk]
      rw [hVec, hk, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg k), ← hNegUnit]
      exact hNat k (-eμ)
  let z0 : SiteZ4 := fun ρ => if ρ = 0 then z 0 else 0
  let z1 : SiteZ4 := fun ρ => if ρ = 1 then z 1 else 0
  let z2 : SiteZ4 := fun ρ => if ρ = 2 then z 2 else 0
  let z3 : SiteZ4 := fun ρ => if ρ = 3 then z 3 else 0
  have hzSum : z = z0 + z1 + z2 + z3 := by funext ρ; fin_cases ρ <;> simp [z0, z1, z2, z3]
  have hDecomp : h - T z h =
      (h - T z0 h) + T z0 (h - T z1 h) + T (z0 + z1) (h - T z2 h) + T (z0 + z1 + z2) (h - T z3 h) := by
    rw [hzSum, hT_sub, hT_sub, hT_sub, ← hT_add, ← hT_add, ← hT_add]; abel
  have hEachLe : ∀ μ : Fin 4, N (diffSiteZ4 μ h) ≤ Real.sqrt (∑ ν : Fin 4, l2SqSite (diffSiteZ4 ν h)) := fun μ =>
    Real.sqrt_le_sqrt (Finset.single_le_sum (fun ν _ => l2SqSite_nonneg (diffSiteZ4 ν h)) (Finset.mem_univ μ))
  change N (h - T z h) ≤ _
  rw [hDecomp]
  calc N ((h - T z0 h) + T z0 (h - T z1 h) + T (z0 + z1) (h - T z2 h) + T (z0 + z1 + z2) (h - T z3 h))
      ≤ N (h - T z0 h) + N (T z0 (h - T z1 h)) + N (T (z0 + z1) (h - T z2 h)) + N (T (z0 + z1 + z2) (h - T z3 h)) := by
        linarith [hTri ((h - T z0 h) + T z0 (h - T z1 h) + T (z0 + z1) (h - T z2 h)) (T (z0 + z1 + z2) (h - T z3 h)),
          hTri ((h - T z0 h) + T z0 (h - T z1 h)) (T (z0 + z1) (h - T z2 h)),
          hTri (h - T z0 h) (T z0 (h - T z1 h))]
    _ = N (h - T z0 h) + N (h - T z1 h) + N (h - T z2 h) + N (h - T z3 h) := by
        rw [hTransInv, hTransInv, hTransInv]
    _ ≤ |(z 0 : ℝ)| * N (diffSiteZ4 0 h) + |(z 1 : ℝ)| * N (diffSiteZ4 1 h) +
        |(z 2 : ℝ)| * N (diffSiteZ4 2 h) + |(z 3 : ℝ)| * N (diffSiteZ4 3 h) := by
        linarith [hStep 0 (z 0), hStep 1 (z 1), hStep 2 (z 2), hStep 3 (z 3)]
    _ ≤ (|(z 0 : ℝ)| + |(z 1 : ℝ)| + |(z 2 : ℝ)| + |(z 3 : ℝ)|) *
          Real.sqrt (∑ ν : Fin 4, l2SqSite (diffSiteZ4 ν h)) := by
        have h0 := mul_le_mul_of_nonneg_left (hEachLe 0) (abs_nonneg (z 0 : ℝ))
        have h1 := mul_le_mul_of_nonneg_left (hEachLe 1) (abs_nonneg (z 1 : ℝ))
        have h2 := mul_le_mul_of_nonneg_left (hEachLe 2) (abs_nonneg (z 2 : ℝ))
        have h3 := mul_le_mul_of_nonneg_left (hEachLe 3) (abs_nonneg (z 3 : ℝ))
        linarith
    _ = (∑ μ : Fin 4, |(z μ : ℝ)|) * Real.sqrt (∑ μ : Fin 4, l2SqSite (diffSiteZ4 μ h)) := by
        congr 1; exact (Fin.sum_univ_four fun μ : Fin 4 => |(z μ : ℝ)|).symm

private lemma quad_plaqEmbedDir_eq_tsum {β : ℝ} (hβ : 0 < β) (h : SiteZ4 →₀ ℝ) :
    u1BulkFieldQuad β (plaqEmbedDir dirPair01 h) =
      ∑' z : SiteZ4, u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z) * siteAutoCorr h z := by
  let S : Finset SiteZ4 := (h.support ×ˢ h.support).image fun xy => transSiteZ4 (-xy.1) xy.2
  have hZeroOut : ∀ z : SiteZ4, z ∉ S → siteAutoCorr h z = 0 := fun z hz => by
    unfold siteAutoCorr Finsupp.sum
    refine Finset.sum_eq_zero fun x hx => ?_
    have hy : transSiteZ4 z x ∉ h.support := fun hIn => hz (Finset.mem_image.mpr
      ⟨(x, transSiteZ4 z x), Finset.mem_product.mpr ⟨hx, hIn⟩, funext fun ρ => by simp [transSiteZ4]⟩)
    dsimp only; rw [Finsupp.notMem_support_iff.mp hy, mul_zero]
  rw [tsum_eq_sum fun z hz => by rw [hZeroOut z hz, mul_zero]]
  unfold u1BulkFieldQuad plaqEmbedDir
  rw [Finsupp.sum_mapDomain_index_inj (fun _ _ hEq => congrArg Prod.snd hEq)]
  have hInner : ∀ x : SiteZ4,
      ((Finsupp.mapDomain (fun y => (dirPair01, y)) h).sum fun q b =>
        h x * b * u1BulkFieldCorr β (dirPair01, x) q) =
      ∑ y ∈ h.support, h x * h y * u1BulkFieldCorr β (dirPair01, 0) (dirPair01, transSiteZ4 (-x) y) := fun x => by
    rw [Finsupp.sum_mapDomain_index_inj (fun _ _ hEq => congrArg Prod.snd hEq)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hT := u1BulkFieldCorr_translate hβ (-x) (dirPair01, x) (dirPair01, y)
    have h0 : transSiteZ4 (-x) x = 0 := funext fun ρ => by simp [transSiteZ4]
    rw [h0] at hT; rw [hT]
  change ∑ x ∈ h.support, _ = _
  simp_rw [hInner]
  have hSwap : ∑ z ∈ S, u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z) * siteAutoCorr h z =
      ∑ x ∈ h.support, ∑ z ∈ S, h x * h (transSiteZ4 z x) * u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z) := by
    unfold siteAutoCorr Finsupp.sum
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  rw [hSwap]
  refine Finset.sum_congr rfl fun x hx => ?_
  let imX : Finset SiteZ4 := h.support.image (fun y => transSiteZ4 (-x) y)
  have hSub : imX ⊆ S := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  have hImEq : ∑ y ∈ h.support, h x * h y * u1BulkFieldCorr β (dirPair01, 0) (dirPair01, transSiteZ4 (-x) y) =
      ∑ z ∈ imX, h x * h (transSiteZ4 z x) * u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z) := by
    rw [Finset.sum_image (fun y₁ _ y₂ _ hEq => by
      funext ρ; have := congrFun hEq ρ; simp [transSiteZ4] at this; omega)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hCancel : transSiteZ4 (transSiteZ4 (-x) y) x = y := funext fun ρ => by simp [transSiteZ4]
    rw [hCancel]
  rw [hImEq]
  refine Finset.sum_subset_zero_on_sdiff hSub (fun z hz => ?_) (fun _ _ => rfl)
  have hNotIm : z ∉ imX := (Finset.mem_sdiff.mp hz).2
  have hNotSupp : transSiteZ4 z x ∉ h.support := fun hIn => hNotIm (Finset.mem_image.mpr
    ⟨transSiteZ4 z x, hIn, funext fun ρ => by simp [transSiteZ4]⟩)
  rw [Finsupp.notMem_support_iff.mp hNotSupp, mul_zero, zero_mul]

private lemma tendsto_susceptibility_of_summable {β : ℝ} (hβ : 0 < β)
    (hSum : Summable (fun z : SiteZ4 => |u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z)|))
    (hSeq : ℕ → (SiteZ4 →₀ ℝ))
    (hPos : ∀ R : ℕ, 1 ≤ R → 0 < l2SqSite (hSeq R))
    (hDiff : ∀ R : ℕ, 1 ≤ R → ∀ μ : Fin 4, l2SqSite (diffSiteZ4 μ (hSeq R)) ≤ (16 / (R : ℝ)) * l2SqSite (hSeq R)) :
    Tendsto (fun R : ℕ => u1BulkFieldQuad β (plaqEmbedDir dirPair01 (hSeq R)) / l2SqSite (hSeq R))
      atTop (𝓝 (∑' z : SiteZ4, u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z))) := by
  have hEq : ∀ᶠ R : ℕ in atTop,
      u1BulkFieldQuad β (plaqEmbedDir dirPair01 (hSeq R)) / l2SqSite (hSeq R) =
        ∑' z : SiteZ4, u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z) * (siteAutoCorr (hSeq R) z / l2SqSite (hSeq R)) := by
    filter_upwards [eventually_ge_atTop 1] with R _
    rw [quad_plaqEmbedDir_eq_tsum hβ (hSeq R), ← tsum_div_const]
    exact tsum_congr fun z => by ring
  refine Tendsto.congr' (hEq.mono fun _ h => h.symm) ?_
  have hLimRatio : ∀ z : SiteZ4,
      Tendsto (fun R : ℕ => siteAutoCorr (hSeq R) z / l2SqSite (hSeq R)) atTop (𝓝 1) := fun z => by
    have hBound : ∀ᶠ R : ℕ in atTop,
        |siteAutoCorr (hSeq R) z / l2SqSite (hSeq R) - 1| ≤
          32 * (∑ μ : Fin 4, |(z μ : ℝ)|) ^ 2 / (R : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with R hR
      have hP := hPos R hR
      have hDiffEq := l2SqSite_sub_shift_eq (hSeq R) z
      have hDiffGe : 0 ≤ l2SqSite (hSeq R - Finsupp.mapDomain (fun x => transSiteZ4 (-z) x) (hSeq R)) :=
        l2SqSite_nonneg _
      have hSubLe : 0 ≤ 1 - siteAutoCorr (hSeq R) z / l2SqSite (hSeq R) := by
        rw [sub_nonneg, div_le_one hP]; exact (le_abs_self _).trans (siteAutoCorr_abs_le _ _)
      have hEq1 : |siteAutoCorr (hSeq R) z / l2SqSite (hSeq R) - 1| =
          l2SqSite (hSeq R - Finsupp.mapDomain (fun x => transSiteZ4 (-z) x) (hSeq R)) / (2 * l2SqSite (hSeq R)) := by
        rw [abs_sub_comm, abs_of_nonneg hSubLe, hDiffEq]; field_simp [hP.ne']
      rw [hEq1, div_le_iff₀ (by positivity)]
      have hStep := l2SqSite_shift_sub_le (hSeq R) z
      have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hStep 2
      rw [Real.sq_sqrt hDiffGe, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => l2SqSite_nonneg _)] at hSq
      have hSumDiff : ∑ μ : Fin 4, l2SqSite (diffSiteZ4 μ (hSeq R)) ≤ (64 / (R : ℝ)) * l2SqSite (hSeq R) := by
        calc ∑ μ : Fin 4, l2SqSite (diffSiteZ4 μ (hSeq R))
            ≤ ∑ _μ : Fin 4, (16 / (R : ℝ)) * l2SqSite (hSeq R) := Finset.sum_le_sum fun μ _ => hDiff R hR μ
          _ = 4 * ((16 / (R : ℝ)) * l2SqSite (hSeq R)) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_cast
          _ = (64 / (R : ℝ)) * l2SqSite (hSeq R) := by ring
      calc l2SqSite (hSeq R - Finsupp.mapDomain (fun x => transSiteZ4 (-z) x) (hSeq R))
          ≤ (∑ μ : Fin 4, |(z μ : ℝ)|) ^ 2 * ((64 / (R : ℝ)) * l2SqSite (hSeq R)) :=
            hSq.trans (mul_le_mul_of_nonneg_left hSumDiff (sq_nonneg _))
        _ = 32 * (∑ μ : Fin 4, |(z μ : ℝ)|) ^ 2 / (R : ℝ) * (2 * l2SqSite (hSeq R)) := by ring
    have hZero : Tendsto (fun R : ℕ => 32 * (∑ μ : Fin 4, |(z μ : ℝ)|) ^ 2 / (R : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (32 * (∑ μ : Fin 4, |(z μ : ℝ)|) ^ 2))
    rw [Metric.tendsto_atTop] at hZero ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hZero ε hε
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hBound
    refine ⟨max N₁ N₂, fun R hR => ?_⟩
    have h1 := hN₂ R ((le_max_right _ _).trans hR)
    have h2 := hN₁ R ((le_max_left _ _).trans hR)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    rw [Real.dist_eq]; linarith
  refine tendsto_tsum_of_dominated_convergence hSum (fun z => ?_) ?_
  · simpa using (hLimRatio z).const_mul (u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z))
  · filter_upwards [eventually_ge_atTop 1] with R hR z
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hPos R hR)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (hPos R hR)).mpr (siteAutoCorr_abs_le _ _))

/-- **Non-Summability of Gauge-Invariant Field-Strength Correlations (`∀ β ≥ 170`):**
In the infinite-volume 4D compact `U(1)` Villain lattice gauge theory, for every `β ≥ 170`,
the gauge-invariant plaquette field-strength two-point function is NOT absolutely summable on `ℤ⁴`:
`¬ Summable (fun z : SiteZ4 => |u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z)|)`. -/
theorem u1BulkFieldCorr_not_summable {β : ℝ} (hβ : 170 ≤ β) :
    ¬ Summable (fun z : SiteZ4 => |u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z)|) := by
  intro hSum
  have hβPos : 0 < β := by linarith
  set S := ∑' z : SiteZ4, u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z)
  have hLimLong : Tendsto (fun R : ℕ => Real.sqrt (u1BulkFieldQuad β (plaqEmbedDir dirPair01 (longTestSite R)) / l2SqSite (longTestSite R)))
      atTop (𝓝 (Real.sqrt S)) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp
      (tendsto_susceptibility_of_summable hβPos hSum longTestSite
        (fun R hR => l2SqSite_longTest_pos hR) (fun R hR μ => diffSiteZ4_longTest_le hR μ))
  have hLimTrans : Tendsto (fun R : ℕ => Real.sqrt (u1BulkFieldQuad β (plaqEmbedDir dirPair01 (transTestSite R)) / l2SqSite (transTestSite R)))
      atTop (𝓝 (Real.sqrt S)) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp
      (tendsto_susceptibility_of_summable hβPos hSum transTestSite
        (fun R hR => l2SqSite_transTest_pos hR) (fun R hR μ => diffSiteZ4_transTest_le hR μ))
  have hZeroRem : Tendsto (fun R : ℕ => Real.sqrt (96 / (β * (R : ℝ)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℕ => 96 / (β * (R : ℝ))) atTop (𝓝 0) := by
      have hEq : (fun R : ℕ => 96 / (β * (R : ℝ))) = fun R : ℕ => (96 / β) / (R : ℝ) := funext fun R => by ring
      rw [hEq]; exact tendsto_const_div_atTop_nhds_zero_nat (96 / β)
    have h1 := (Real.continuous_sqrt.continuousAt.tendsto).comp h0
    rw [Real.sqrt_zero] at h1; exact h1
  have hLowLim : Real.sqrt (3 / (4 * β)) ≤ Real.sqrt S := by
    have hL : Tendsto (fun R : ℕ => Real.sqrt (3 / (4 * β)) - Real.sqrt (96 / (β * (R : ℝ))))
        atTop (𝓝 (Real.sqrt (3 / (4 * β)))) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := Real.sqrt (3 / (4 * β)))).sub hZeroRem
    exact le_of_tendsto_of_tendsto hL hLimLong
      (eventually_ge_atTop 1 |>.mono fun R hR => sqrt_longTest_susceptibility_ge hβ hR)
  have hUpLim : Real.sqrt S ≤ Real.sqrt (2 * sharpMonopoleCoeff β) := by
    have h1 : Tendsto (fun R : ℕ => 2 * sharpMonopoleCoeff β * (1 + 96 / (R : ℝ)))
        atTop (𝓝 (2 * sharpMonopoleCoeff β)) := by
      have hA : Tendsto (fun R : ℕ => (1 : ℝ) + 96 / (R : ℝ)) atTop (𝓝 1) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat 96)
      simpa only [mul_one] using hA.const_mul (2 * sharpMonopoleCoeff β)
    have hU : Tendsto (fun R : ℕ => Real.sqrt (2 * sharpMonopoleCoeff β * (1 + 96 / (R : ℝ))) + Real.sqrt (96 / (β * (R : ℝ))))
        atTop (𝓝 (Real.sqrt (2 * sharpMonopoleCoeff β))) := by
      have h2 : Tendsto (fun R : ℕ => Real.sqrt (2 * sharpMonopoleCoeff β * (1 + 96 / (R : ℝ))))
          atTop (𝓝 (Real.sqrt (2 * sharpMonopoleCoeff β))) := (Real.continuous_sqrt.continuousAt.tendsto).comp h1
      simpa only [add_zero] using h2.add hZeroRem
    exact le_of_tendsto_of_tendsto hLimTrans hU
      (eventually_ge_atTop 1 |>.mono fun R hR => sqrt_transTest_susceptibility_le hβ hR)
  have hSep : Real.sqrt (2 * sharpMonopoleCoeff β) < Real.sqrt (3 / (4 * β)) := by
    refine Real.sqrt_lt_sqrt (by unfold sharpMonopoleCoeff; positivity) ?_
    have h1 := two_mul_sharpMonopoleCoeff_lt_quarter_inv_beta hβ
    have h2 : 1 / (4 * β) < 3 / (4 * β) := div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  linarith

/-- Summability of `z ↦ exp(-m * ∑ μ, |z μ|)` on `ℤ⁴` for any `m > 0`. -/
lemma summable_exp_neg_l1_Z4 {m : ℝ} (hm : 0 < m) :
    Summable (fun z : SiteZ4 => Real.exp (-m * ∑ μ : Fin 4, |(z μ : ℝ)|)) := by
  have h1D : Summable (fun k : ℤ => Real.exp (-m * |(k : ℝ)|)) := by
    have hr : Real.exp (-m) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hNat : Summable (fun n : ℕ => Real.exp (-m) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le hr
    have hPos : Summable (fun n : ℕ => Real.exp (-m * ((n : ℤ) : ℝ))) :=
      hNat.congr fun n => by rw [← Real.exp_nat_mul]; congr 1; simp; ring
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · exact hPos.congr fun n => by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · exact hPos.congr fun n => by rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  let e4 : SiteZ4 ≃ ((ℤ × ℤ) × ℤ) × ℤ :=
    { toFun := fun z => (((z 0, z 1), z 2), z 3)
      invFun := fun t => ![t.1.1.1, t.1.1.2, t.1.2, t.2]
      left_inv := fun z => by ext μ; fin_cases μ <;> rfl
      right_inv := fun ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩ => rfl }
  have h2 := h1D.mul_of_nonneg h1D (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have h3 := h2.mul_of_nonneg h1D (fun _ => by positivity) (fun _ => (Real.exp_pos _).le)
  have h4 := h3.mul_of_nonneg h1D (fun _ => by positivity) (fun _ => (Real.exp_pos _).le)
  refine (h4.comp_injective e4.injective).congr fun z => ?_
  dsimp only [Function.comp_apply, e4, Equiv.coe_fn_mk]
  rw [Fin.sum_univ_four, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- **Absence of 4D Exponential Decay (`∀ β ≥ 170`):**
For every `β ≥ 170`, the infinite-volume gauge-invariant field-strength two-point function
`u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z)` does NOT decay exponentially at any rate `m > 0`. -/
theorem u1BulkFieldCorr_no_exponential_decay {β : ℝ} (hβ : 170 ≤ β) :
    ¬ ∃ (C m : ℝ), 0 < m ∧ ∀ z : SiteZ4,
      |u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z)| ≤
        C * Real.exp (-m * ∑ μ : Fin 4, |(z μ : ℝ)|) := by
  rintro ⟨C, m, hm, hBound⟩
  exact u1BulkFieldCorr_not_summable hβ
    (((summable_exp_neg_l1_Z4 hm).mul_left (max C 0)).of_nonneg_of_le (fun _ => abs_nonneg _) fun z =>
      (hBound z).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le))

end NonSummability

end
end SymmetryPhysics.LatticeGauge.U1NoMassGap
