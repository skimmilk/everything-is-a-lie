/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterInnermost

/-!
# Exact Non-Crossing Super-Polymer Factorization & Two-Ratio Wilson-Loop Formula

Completes the inductive super-polymer factorization `superIntegral_eq_prod` for all
`superIncompat rp`-compatible families `Γ ⊆ SuperBox rp` and proves the exact two-ratio
formula `qcdWilsonExpectAt_eq_superRatio`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Grassmann
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.FradkinShenkerSUN MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

section SuperFactorization
variable {L : Fin 4 → ℕ} {Nf N : ℕ}

/-! ### 4. Full Super-Polymer Factorization & Exact Two-Ratio Formula -/

/-- **Exact Non-Crossing Super-Polymer Factorization:**
For every `superIncompat rp`-compatible family `Γ ⊆ SuperBox rp`,
`superIntegral Γ = bareRingVal * ∏ S ∈ Γ, zSuper S`. -/
theorem superIntegral_eq_prod (hN : 2 ≤ N) (hNf : 1 ≤ Nf) {κ : ℝ} (hκ : 0 < κ)
    (rp : RectParams L) (β : ℝ) :
    ∀ Γ : Finset (Finset (OrbitAtom L)), Γ ⊆ SuperBox rp → IsCompatible (superIncompat rp) Γ →
      superIntegral rp N Nf β κ Γ =
        ((bareRingVal N Nf rp.perim κ : ℝ) : ℂ) * ∏ S ∈ Γ, (zSuper rp N Nf β κ S : ℂ) := by
  intro Γ
  induction hcard : Γ.card using Nat.strong_induction_on generalizing Γ with
  | _ n ih =>
    intro hSub hComp
    by_cases hEmp : Γ = ∅
    · subst hEmp; simp [superIntegral_empty hN]
    · by_cases hUnt : ∃ S ∈ Γ, touchIdx rp S = ∅
      · rcases hUnt with ⟨S, hS, hT⟩
        set Γ' := Γ.erase S
        have hEq : Γ = insert S Γ' := (Finset.insert_erase hS).symm
        have hSub' : Γ' ⊆ SuperBox rp := (Finset.erase_subset S Γ).trans hSub
        have hComp' : IsCompatible (superIncompat rp) Γ' := isCompatible_subset (Finset.erase_subset S Γ) hComp
        rw [hEq, superIntegral_insert_untouched rp (hSub hS) hSub' (Finset.notMem_erase S Γ) (hEq ▸ hComp) hT β κ,
          ih Γ'.card (hcard ▸ Finset.card_erase_lt_of_mem hS) Γ' rfl hSub' hComp',
          Finset.prod_insert (Finset.notMem_erase S Γ), ← zSuperC_eq_zBulkC_of_untouched hN hNf hκ rp (hSub hS) hT β,
          zSuperC_eq_ofReal]; ring
      · push Not at hUnt
        have hTouch : Γ ⊆ SuperTouchC rp := fun S hS => Finset.mem_filter.mpr ⟨hSub hS, hUnt S hS⟩
        by_cases hOne : Γ.card = 1
        · obtain ⟨S, rfl⟩ := Finset.card_eq_one.mp hOne
          rw [Finset.prod_singleton, ← zSuperC_eq_ofReal, zSuperC,
            mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (bareRingVal_pos (by omega) hNf hκ).ne')]
        · have hGe2 : 2 ≤ Γ.card := by
            have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmp); omega
          have hTdisj : ∀ S₁ ∈ Γ, ∀ S₂ ∈ Γ, S₁ ≠ S₂ → Disjoint (touchIdx rp S₁) (touchIdx rp S₂) := fun S₁ h₁ S₂ h₂ hne =>
            Finset.disjoint_left.mpr fun k hk₁ hk₂ => by
              rcases Finset.mem_filter.mp hk₁ with ⟨_, hlt, hv₁⟩; rcases Finset.mem_filter.mp hk₂ with ⟨_, _, hv₂⟩
              exact hComp S₁ h₁ S₂ h₂ hne (Or.inl (Or.inr (Finset.not_disjoint_iff.mpr ⟨rectVertAt rp ⟨k, hlt⟩, hv₁, hv₂⟩)))
          have hTnc : ∀ S₁ ∈ Γ, ∀ S₂ ∈ Γ, S₁ ≠ S₂ → ¬ Crosses (touchIdx rp S₁) (touchIdx rp S₂) := fun S₁ h₁ S₂ h₂ hne hCr =>
            hComp S₁ h₁ S₂ h₂ hne (Or.inr hCr)
          obtain ⟨S₀, hS₀, h₀, hIn⟩ := exists_innermost_block Γ (Finset.nonempty_iff_ne_empty.mpr hEmp)
            (touchIdx rp) (fun S hS => hUnt S hS) hTdisj hTnc
          set Γ' := Γ.erase S₀
          have hEq : Γ = insert S₀ Γ' := (Finset.insert_erase hS₀).symm
          have hNotFull : ¬ ((touchIdx rp S₀).min' h₀ = 0 ∧ (touchIdx rp S₀).max' h₀ = rp.perim - 1) := by
            rintro ⟨hmin, hmax⟩
            have hΓ'ne : Γ'.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hS₀]; omega)
            obtain ⟨S₁, hS₁⟩ := hΓ'ne
            obtain ⟨r₁, hr₁⟩ := hUnt S₁ (Finset.mem_of_mem_erase hS₁)
            have hrP : r₁ < rp.perim := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
            have := hIn S₁ (Finset.mem_of_mem_erase hS₁) (Finset.ne_of_mem_erase hS₁) r₁ hr₁; omega
          have hSub' : Γ' ⊆ SuperTouchC rp := (Finset.erase_subset S₀ Γ).trans hTouch
          have hComp' : IsCompatible (superIncompat rp) Γ' := isCompatible_subset (Finset.erase_subset S₀ Γ) hComp
          have hOut : ∀ S' ∈ Γ', ∀ r ∈ touchIdx rp S', r < (touchIdx rp S₀).min' h₀ ∨ (touchIdx rp S₀).max' h₀ < r :=
            fun S' hS' r hr => hIn S' (Finset.mem_of_mem_erase hS') (Finset.ne_of_mem_erase hS') r hr
          have hPull := superIntegral_insert_innermost hN hNf hκ rp (hTouch hS₀) hSub' (Finset.notMem_erase S₀ Γ)
            (hEq ▸ hComp) h₀ hNotFull hOut β
          have hPull0 := superIntegral_insert_innermost hN hNf hκ rp (hTouch hS₀) (Finset.empty_subset _)
            (Finset.notMem_empty S₀) (fun a ha b hb hne => absurd (by simp at ha hb; rw [ha, hb]) hne) h₀ hNotFull
            (fun _ h => absurd h (Finset.notMem_empty _)) β
          have hsc : blockPulloutScalar (N := N) hNf rp S₀ ((touchIdx rp S₀).min' h₀) ((touchIdx rp S₀).max' h₀) β κ =
              zSuperC rp N Nf β κ S₀ := by
            rw [zSuperC, show ({S₀} : Finset (Finset (OrbitAtom L))) = insert S₀ ∅ from rfl, hPull0, superIntegral_empty hN,
              mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (bareRingVal_pos (by omega) hNf hκ).ne')]
          rw [hEq, hPull, hsc, zSuperC_eq_ofReal, ih Γ'.card (hcard ▸ Finset.card_erase_lt_of_mem hS₀) Γ' rfl
            ((Finset.erase_subset S₀ Γ).trans hSub) hComp', Finset.prod_insert (Finset.notMem_erase S₀ Γ)]; ring

/-- Bare rectangular Wilson-loop expectation at arbitrary anchor `rp : RectParams L`. -/
def qcdWilsonExpectAt (N Nf : ℕ) (rp : RectParams L) (β κ : ℝ) : ℂ :=
  (∫ U : Config4D N L,
      rectWilsonLoopAt N rp U *
        (((∏ p : Plaq4DZ L, linkWeight N β (plaqHol4D N U p)) * (wilsonDirac U κ).det.re ^ Nf : ℝ) : ℂ)
      ∂(μConfig4D N L)) /
    (qcdPartitionFnCoupled N L β κ Nf : ℂ)

/-- **Exact Untouched-Polymer Matching & Two-Ratio Formula for `qcdWilsonExpectAt`.** -/
theorem qcdWilsonExpectAt_eq_superRatio (hN : 2 ≤ N) (hNf : 1 ≤ Nf) {κ : ℝ} (hκ : 0 < κ)
    (rp : RectParams L) (β : ℝ) :
    polymerZ (superIncompat rp) (fun S => (zSuper rp N Nf β κ S : ℂ)) (SuperBox rp \ SuperTouchC rp) =
      polymerZ (@bulkIncompatR L) (fun γ => (zBulk N Nf β κ γ : ℂ)) (BulkBox L \ BulkTouchC rp) ∧
    (∫ U : Config4D N L,
      rectWilsonLoopAt N rp U *
        (((∏ p : Plaq4DZ L, linkWeight N β (plaqHol4D N U p)) * (wilsonDirac U κ).det.re ^ Nf : ℝ) : ℂ)
      ∂(μConfig4D N L)) =
      ((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Plaq4DZ L) *
        ((bareRingVal N Nf rp.perim κ : ℝ) : ℂ) *
        polymerZ (superIncompat rp) (fun S => (zSuper rp N Nf β κ S : ℂ)) (SuperBox rp) := by
  refine ⟨?_, ?_⟩
  · have hNotT : ∀ γ ∈ BulkBox L \ BulkTouchC rp, touchIdx rp γ = ∅ := fun γ hγ => by
      rcases Finset.mem_sdiff.mp hγ with ⟨hB, hNot⟩
      by_contra hNe; exact hNot (Finset.mem_filter.mpr ⟨hB, Finset.nonempty_iff_ne_empty.mpr hNe⟩)
    rw [superBox_sdiff_eq_bulkBox_sdiff rp, polymerZ, polymerZ]
    have hCompEq : ∀ Γ ∈ (BulkBox L \ BulkTouchC rp).powerset,
        IsCompatible (superIncompat rp) Γ ↔ IsCompatible (@bulkIncompatR L) Γ := fun Γ hΓ => by
      refine ⟨fun h a ha b hb hne hinc => h a ha b hb hne (Or.inl hinc), fun h a ha b hb hne hinc => ?_⟩
      rcases hinc with hinc | hCr; (exact h a ha b hb hne hinc)
      rw [crossRelS, hNotT b (Finset.mem_powerset.mp hΓ hb)] at hCr; exact not_crosses_empty_right _ hCr
    rw [Finset.filter_congr hCompEq]
    refine Finset.sum_congr rfl fun Γ hΓ => Finset.prod_congr rfl fun S hS => ?_
    have hSm := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1 hS
    have hSB : S ∈ SuperBox rp := (Finset.mem_sdiff.mp ((superBox_sdiff_eq_bulkBox_sdiff rp).symm ▸ hSm)).1
    rw [zSuper_eq_zBulk_of_untouched hN hNf hκ rp hSB (hNotT S hSm) β]
  · have hpt : (fun U : Config4D N L => rectWilsonLoopAt N rp U *
        (((∏ p : Plaq4DZ L, linkWeight N β (plaqHol4D N U p)) * (wilsonDirac U κ).det.re ^ Nf : ℝ) : ℂ)) =
        fun U => ((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Plaq4DZ L) *
          ∑ A ∈ (allOrbitAtoms L).powerset.filter (AdmissibleAtoms rp),
            rectWilsonLoopAt N rp U *
              berezinInt (gExp (massAll L Nf N) * (numWeightE (Nf := Nf) rp A U β κ * bareLinksWeightE (Nf := Nf) rp A U κ).1) :=
      funext fun U => by rw [Complex.ofReal_mul, ← mul_assoc, num_integrand_orbit_expand rp U β κ]
    have hW_cont : Continuous fun U : Config4D N L => rectWilsonLoopAt N rp U := by
      unfold rectWilsonLoopAt; simp_rw [← rectArcMat_zero_full rp, Matrix.trace, Matrix.diag]
      exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_rectArcMat_entry rp 0 rp.perim i i)
    rw [hpt, integral_const_mul, mul_assoc]; congr 1
    rw [integral_finsetSum (f := fun A U => rectWilsonLoopAt N rp U *
        berezinInt (gExp (massAll L Nf N) * (numWeightE (Nf := Nf) rp A U β κ * bareLinksWeightE (Nf := Nf) rp A U κ).1)) _
      fun A _ => (hW_cont.mul (continuous_berezinInt_const_mul _
      (continuous_even_mul_cfg (continuous_numWeightE (Nf := Nf) rp A β κ) (continuous_bareLinksWeightE (Nf := Nf) rp A κ)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    have hZ : ∑ A ∈ (allOrbitAtoms L).powerset.filter (AdmissibleAtoms rp),
        (∫ U : Config4D N L, rectWilsonLoopAt N rp U *
          berezinInt (gExp (massAll L Nf N) * (numWeightE (Nf := Nf) rp A U β κ * bareLinksWeightE (Nf := Nf) rp A U κ).1) ∂(μConfig4D N L)) =
        ((bareRingVal N Nf rp.perim κ : ℝ) : ℂ) *
          polymerZ (superIncompat rp) (fun S => (zSuper rp N Nf β κ S : ℂ)) (SuperBox rp) := by
      rw [← sum_admissible_eq_superZ rp
        (fun A => (∫ U : Config4D N L, rectWilsonLoopAt N rp U *
          berezinInt (gExp (massAll L Nf N) * (numWeightE (Nf := Nf) rp A U β κ * bareLinksWeightE (Nf := Nf) rp A U κ).1) ∂(μConfig4D N L)) /
          ((bareRingVal N Nf rp.perim κ : ℝ) : ℂ))
        (fun S => (zSuper rp N Nf β κ S : ℂ))
        (fun A hAdm => by
          have heq : (∫ U : Config4D N L, rectWilsonLoopAt N rp U *
              berezinInt (gExp (massAll L Nf N) * (numWeightE (Nf := Nf) rp A U β κ * bareLinksWeightE (Nf := Nf) rp A U κ).1) ∂(μConfig4D N L)) =
              superIntegral rp N Nf β κ (superComponents rp A) := by
            unfold superIntegral; rw [biUnion_superComponents rp A]
          rw [heq, superIntegral_eq_prod hN hNf hκ rp β (superComponents rp A)
            (fun S hS => superComponents_mem_SuperBox hAdm hS) (superComponents_compatible rp hAdm.1),
            mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (bareRingVal_pos (by omega) hNf hκ).ne')])]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ =>
        (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (bareRingVal_pos (by omega) hNf hκ).ne')).symm
    exact hZ

end SuperFactorization

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
