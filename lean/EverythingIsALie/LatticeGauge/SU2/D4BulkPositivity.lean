/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SU2.D4BulkLimit

/-!
# Coupled 4D `SU(2)` Bulk Limit: Non-Vacuity, Strict `1 × 1` Positivity, and Master Theorem

Establishes non-vacuity and strict non-triviality of the coupled 4D non-Abelian `SU(2)` bulk
infinite-volume limit constructed in `LatticeSU2D4BulkLimit.lean`:
1. Explicit non-vacuity witnesses: `bulkWindow_nonempty` (`0 < β` with `2⁴⁵ · e⁵ · (e^{2β} - 1) < 1`)
   and `bulkPosWindow_nonempty` (`0 < β` with `2²⁹ · 2⁴⁵ · e⁵ · (e^{2β} - 1) < 1`).
2. Exact leading boundary-cluster integral `wilsonClusterIntZ4_singlePlaq_eq_charRatio`
   (`wilsonClusterIntZ4 v₀ 1 1 β {plaq03At v₀} = charRatio 1 β`) and explicit lower bound
   `charRatio_one_ge` (`β / 8 ≤ charRatio 1 β` for `0 < β ≤ 1`).
3. Uniform strict lower bound `β / 32 ≤ wilsonRectBulkSU2 lo L v₀ 1 1 β` on every finite box
   containing `(v₀, 1, 1)` (`wilsonRectBulkSU2_singlePlaq_ge`), passing to strict positivity of the
   infinite-volume non-Abelian `1 × 1` plaquette limit `0 < β / 32 ≤ wilsonRectBulkLimitSU2 v₀ 1 1 β`
   (`wilsonRectBulkLimitSU2_singlePlaq_pos`).
4. Master summary theorem `coupled_4d_su2_bulk_thermodynamic_limit_master`.
-/

namespace EverythingIsALie.LatticeGauge.SU2D4Bulk
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.Z2D4 Filter Topology
open EverythingIsALie.LatticeGauge.SU2D4Coupled
open EverythingIsALie.LatticeGauge.Z2D4Thermo
  (SiteZ4 LinkZ4 DirPair4 PlaqZ4 stepZ4 unstepZ4 plaqEdgesZ4
   sharesLinkZ4 sharesLinkZ4_refl sharesLinkZ4_symm exp_one_le_four)
noncomputable section

/-- Explicit witness `β₀ > 0` in `InBulkWindow β₀` with strictly positive bulk string tension `σ(β₀) > 0`. -/
theorem bulkWindow_nonempty : ∃ β₀ : ℝ, InBulkWindow β₀ ∧ 0 < su2BulkStringTension β₀ := by
  let β₀ : ℝ := Real.log (1 + ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹) / 2
  have hinv : 0 < ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹ := by positivity
  have hβ0 : 0 < β₀ := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hq : su2BulkDecayBase β₀ = 1 / 2 := by
    have hexp : Real.exp (2 * β₀) - 1 = ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹ := by
      rw [show 2 * β₀ = Real.log (1 + ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹) by ring, Real.exp_log (by linarith)]; ring
    unfold su2BulkDecayBase; rw [hexp]; have hne : (2 : ℝ) ^ 45 * Real.exp 5 ≠ 0 := by positivity
    rw [show (2 : ℝ) ^ 46 * Real.exp 5 = 2 * ((2 : ℝ) ^ 45 * Real.exp 5) by ring]; field_simp [hne]
  exact ⟨β₀, ⟨hβ0, by rw [hq]; norm_num⟩, su2BulkStringTension_pos ⟨hβ0, by rw [hq]; norm_num⟩⟩

private def plaq03At (v₀ : SiteZ4) : PlaqZ4 := (⟨(0, 3), by decide⟩, v₀)

private lemma rectLoopEdgesZ4_one_one (v₀ : SiteZ4) : rectLoopEdgesZ4 v₀ 1 1 = plaqEdgesZ4 (plaq03At v₀) := by
  ext e; simp only [rectLoopEdgesZ4, plaqEdgesZ4, plaq03At, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  have hFin1 : ∀ (P : Fin 1 → Prop), (∃ x : Fin 1, P x) ↔ P 0 := fun P => ⟨fun ⟨x, hx⟩ => by rw [Fin.eq_zero x] at hx; exact hx, fun h => ⟨0, h⟩⟩
  simp only [hFin1, Fin.val_zero, Nat.cast_one]
  have h1 : rectLink0Z4 v₀ 0 (v₀ 3) = (0, v₀) := Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [rectLink0Z4, site03Z4])
  have h2 : rectLink3Z4 v₀ (v₀ 0 + 1) 0 = (3, stepZ4 v₀ 0) := Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [rectLink3Z4, site03Z4, stepZ4])
  have h3 : rectLink0Z4 v₀ 0 (v₀ 3 + 1) = (0, stepZ4 v₀ 3) := Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [rectLink0Z4, site03Z4, stepZ4])
  have h4 : rectLink3Z4 v₀ (v₀ 0) 0 = (3, v₀) := Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [rectLink3Z4, site03Z4])
  rw [h1, h2, h3, h4]; tauto

lemma wilsonClusterIntZ4_singlePlaq_eq_charRatio (v₀ : SiteZ4) (β : ℝ) :
    wilsonClusterIntZ4 v₀ 1 1 β {plaq03At v₀} = charRatio 1 β := by
  classical
  have hFit : LoopFitsInBox v₀ singlePlaqBox v₀ 1 1 := by unfold LoopFitsInBox singlePlaqBox; simp
  have hBox : boxPlaqsZ4 v₀ singlePlaqBox = {plaq03At v₀} := by
    ext p; rw [mem_boxPlaqsZ4_iff, Finset.mem_singleton]; constructor
    · rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩; rintro ⟨hlo, hhi, h1, h2⟩
      have hl1 := hlo 1; have hl2 := hlo 2; dsimp only at hl1 hl2
      fin_cases μ <;> fin_cases ν <;> simp [singlePlaqBox] at hlt h1 h2 <;> try omega
      have hv : v = v₀ := funext fun ρ => by
        have h1ρ := hlo ρ; have h2ρ := hhi ρ; fin_cases ρ <;> simp [singlePlaqBox] at h1ρ h2ρ ⊢ <;> omega
      exact Prod.ext (by ext <;> rfl) hv
    · rintro rfl; simp [plaq03At, singlePlaqBox]
  have hPol : boxPolymersSU2 v₀ singlePlaqBox =
      {⟨{plaq03At v₀}, Finset.singleton_nonempty _, fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩} := by
    ext γ; rw [mem_boxPolymersSU2_iff, hBox, Finset.mem_singleton]; constructor
    · intro hSub; rcases γ.nonempty with ⟨p, hp⟩
      exact PolymerSU2Z4.ext (Finset.Subset.antisymm hSub (Finset.singleton_subset_iff.mpr (by rwa [Finset.mem_singleton.mp (hSub hp)] at hp)))
    · rintro rfl; exact Finset.Subset.rfl
  set γ₀ : PolymerSU2Z4 := ⟨{plaq03At v₀}, Finset.singleton_nonempty _, fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩
  have hZden : polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (boxPolymersSU2 v₀ singlePlaqBox) = 1 := by
    rw [hPol, polymerZ_eq_erase_add_mul_sdiff_closedNbhd incompatSU2Z4_refl incompatSU2Z4_symm _ (Finset.mem_singleton_self γ₀)]
    have hz0 : polymerActivitySU2Z4C β γ₀ = 0 := by simp [polymerActivitySU2Z4C, γ₀, polymerActivityZ4_singleton]
    rw [Finset.erase_singleton, polymerZ_empty, hz0, zero_mul, add_zero]
  have hForb : boxPolymersSU2 v₀ singlePlaqBox \ forbiddenPolymersZ4 (boxPolymersSU2 v₀ singlePlaqBox) (rectLoopEdgesZ4 v₀ 1 1) {plaq03At v₀} = ∅ := by
    ext γ; simp only [Finset.mem_sdiff, mem_forbiddenPolymersZ4_iff, hPol, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, hNot⟩; exact hNot ⟨rfl, plaq03At v₀, Finset.mem_singleton_self _, Or.inr ⟨plaq03At v₀, rfl, sharesLinkZ4_refl _⟩⟩
  have hSum := wilsonRectBulkSU2_eq_polymer_sum hFit β
  rw [wilsonRectBulkSU2_singlePlaq_exact] at hSum
  have hMemP0 : {plaq03At v₀} ∈ bdryClustersZ4 (boxPlaqsZ4 v₀ singlePlaqBox) (rectLoopEdgesZ4 v₀ 1 1) :=
    mem_bdryClustersZ4_iff.mpr ⟨by rw [hBox], fun q hq => by
      rw [Finset.mem_singleton.mp hq]
      exact ⟨plaq03At v₀, Finset.mem_singleton_self _, ⟨(0, v₀), by rw [rectLoopEdgesZ4_one_one]; simp [plaqEdgesZ4, plaq03At], by simp [plaqEdgesZ4, plaq03At]⟩, .refl⟩⟩
  have hSingle : ∑ C₀ ∈ bdryClustersZ4 (boxPlaqsZ4 v₀ singlePlaqBox) (rectLoopEdgesZ4 v₀ 1 1),
      (wilsonClusterIntZ4 v₀ 1 1 β C₀ : ℂ) * (polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β)
        (boxPolymersSU2 v₀ singlePlaqBox \ forbiddenPolymersZ4 (boxPolymersSU2 v₀ singlePlaqBox) (rectLoopEdgesZ4 v₀ 1 1) C₀) /
       polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (boxPolymersSU2 v₀ singlePlaqBox)) = (wilsonClusterIntZ4 v₀ 1 1 β {plaq03At v₀} : ℂ) := by
    rw [Finset.sum_eq_single {plaq03At v₀}]
    · rw [hForb, hZden, polymerZ_empty, div_one, mul_one]
    · intro C₀ hC₀ hne
      have hSub : C₀ ⊆ {plaq03At v₀} := hBox ▸ (mem_bdryClustersZ4_iff.mp hC₀).1
      have hEmp : C₀ = ∅ := (Finset.subset_singleton_iff.mp hSub).resolve_right hne
      have hZero : wilsonClusterIntZ4 v₀ 1 1 β C₀ = 0 := by
        by_contra hne0; have := area_le_card_of_wilsonClusterIntZ4_ne_zero hFit β (mem_bdryClustersZ4_iff.mp hC₀).1 hne0
        rw [hEmp, Finset.card_empty] at this; omega
      simp [hZero]
    · intro h; exact absurd hMemP0 h
  rw [hSingle] at hSum; exact Complex.ofReal_injective hSum.symm

/-- Sub-window guaranteeing strict positivity of the infinite-volume `1 × 1` Wilson loop limit. -/
def InBulkPosWindow (β : ℝ) : Prop := 0 < β ∧ (2 : ℝ) ^ 29 * su2BulkDecayBase β < 1

lemma inBulkWindow_of_posWindow {β : ℝ} (hP : InBulkPosWindow β) : InBulkWindow β := by
  have he2β : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hP.1] : (0 : ℝ) < 2 * β)]
  have hpos : 0 < su2BulkDecayBase β := mul_pos (by positivity) he2β
  exact ⟨hP.1, by nlinarith [hP.2, hpos, show (1 : ℝ) ≤ (2 : ℝ) ^ 29 by norm_num]⟩

lemma charRatio_one_ge {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) : β / 8 ≤ charRatio 1 β := by
  have hc1 : β / 2 ≤ plaqCharCoeff 1 β := by simpa using plaqCharCoeff_ge_leading 1 hβ0
  have hc0 : plaqCharCoeff 0 β ≤ 2 := by
    have h1 := (le_abs_self _).trans (abs_plaqCharCoeff_le 0 β); simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] at h1
    have h2 : Real.exp (β ^ 2 / 4) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by nlinarith)
    have h3 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hp : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    linarith
  have hc0p : 0 < plaqCharCoeff 0 β := plaqCharCoeff_zero_pos β
  rw [charRatio, le_div_iff₀ (by positivity : (0 : ℝ) < (((1 : ℕ) : ℝ) + 1) * plaqCharCoeff 0 β)]; norm_num; nlinarith

/-- Uniform strict lower bound `β / 32 ≤ wilsonRectBulkSU2 lo L v₀ 1 1 β` on every box containing `(v₀, 1, 1)`. -/
theorem wilsonRectBulkSU2_singlePlaq_ge {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4}
    (hFit : LoopFitsInBox lo L v₀ 1 1) {β : ℝ} (hP : InBulkPosWindow β) :
    β / 32 ≤ wilsonRectBulkSU2 lo L v₀ 1 1 β := by
  classical
  have hW := inBulkWindow_of_posWindow hP; have hSmall3 := kp_small3_of_bulkWindow hW
  have he2β : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hP.1] : (0 : ℝ) < 2 * β)]
  have hβQuarter : β ≤ 1 / 4 := by
    have h2β : 2 * β ≤ Real.exp (2 * β) - 1 := by linarith [Real.add_one_le_exp (2 * β)]
    have hE5 : (1 : ℝ) ≤ Real.exp 5 := Real.one_le_exp (by norm_num)
    have : 2 * β * (2 : ℝ) ^ 45 ≤ su2BulkDecayBase β := by unfold su2BulkDecayBase; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 45 by positivity]
    nlinarith [hW.2, show (4 : ℝ) ≤ (2 : ℝ) ^ 45 by norm_num]
  have he2β_le : Real.exp (2 * β) - 1 ≤ 4 * β := by
    have h1 : 1 - 2 * β ≤ Real.exp (-2 * β) := by linarith [Real.add_one_le_exp (-2 * β)]
    have hprod : Real.exp (2 * β) * Real.exp (-2 * β) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (2 * β)]
  set U := boxPlaqsZ4 lo L; set B := rectLoopEdgesZ4 v₀ 1 1; set Λ := boxPolymersSU2 lo L; set p₀ := plaq03At v₀
  have hp₀U : p₀ ∈ U := mem_boxPlaqsZ4_iff.mpr (by
    rcases hFit with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨fun ρ => by fin_cases ρ <;> simp [p₀, plaq03At] <;> omega,
      fun ρ => by fin_cases ρ <;> simp [p₀, plaq03At] <;> omega,
      by simp [p₀, plaq03At]; omega, by simp [p₀, plaq03At]; omega⟩)
  have hp₀Mem : {p₀} ∈ bdryClustersZ4 U B := mem_bdryClustersZ4_iff.mpr ⟨Finset.singleton_subset_iff.mpr hp₀U, fun q hq => by
    rw [Finset.mem_singleton.mp hq]
    exact ⟨p₀, Finset.mem_singleton_self _, ⟨(0, v₀), by change (0, v₀) ∈ rectLoopEdgesZ4 v₀ 1 1; rw [rectLoopEdgesZ4_one_one]; simp [plaqEdgesZ4, plaq03At], by simp [plaqEdgesZ4, p₀, plaq03At]⟩, .refl⟩⟩
  let term (C₀ : Finset PlaqZ4) : ℂ := (wilsonClusterIntZ4 v₀ 1 1 β C₀ : ℂ) *
    (polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (Λ \ forbiddenPolymersZ4 Λ B C₀) / polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) Λ)
  have hDecomp : ((wilsonRectBulkSU2 lo L v₀ 1 1 β : ℝ) : ℂ) = term {p₀} + ∑ C₀ ∈ (bdryClustersZ4 U B).filter (fun S => 2 ≤ S.card), term C₀ := by
    rw [wilsonRectBulkSU2_eq_polymer_sum hFit β, ← Finset.sum_filter_add_sum_filter_not (bdryClustersZ4 U B) (fun S => S.card ≤ 1)]
    have hSmall : ∑ C₀ ∈ (bdryClustersZ4 U B).filter (fun S => S.card ≤ 1), term C₀ = term {p₀} := by
      rw [Finset.sum_eq_single {p₀}]
      · intro C₀ hC₀ hne; rcases Finset.mem_filter.mp hC₀ with ⟨hBC, hCard1⟩
        have hZero : wilsonClusterIntZ4 v₀ 1 1 β C₀ = 0 := by
          by_contra hne0
          have hGe := area_le_card_of_wilsonClusterIntZ4_ne_zero hFit β (mem_bdryClustersZ4_iff.mp hBC).1 hne0
          rcases Finset.card_eq_one.mp (by omega : C₀.card = 1) with ⟨p, rfl⟩
          have hFiber : p.1.1.1 = 0 ∧ p.1.1.2 = 3 ∧ p.2 0 = v₀ 0 ∧ p.2 3 = v₀ 3 := by
            by_contra hNot; exact hne0 (wilsonClusterIntZ4_eq_zero_of_missing_fiber hFit β (mem_bdryClustersZ4_iff.mp hBC).1 0 0 fun q hq => by
              rw [Finset.mem_singleton.mp hq]; simpa using hNot)
          rcases (mem_bdryClustersZ4_iff.mp hBC).2 p (Finset.mem_singleton_self p) with ⟨q, hq, ⟨e, heB, heq⟩, _⟩
          rw [Finset.mem_singleton.mp hq] at heq
          have he12 : e.2 1 = v₀ 1 ∧ e.2 2 = v₀ 2 := by
            change e ∈ rectLoopEdgesZ4 v₀ 1 1 at heB
            rw [rectLoopEdgesZ4_one_one] at heB; simp only [plaqEdgesZ4, plaq03At, Finset.mem_insert, Finset.mem_singleton] at heB
            rcases heB with rfl | rfl | rfl | rfl <;> simp [stepZ4]
          have hp12 : p.2 1 = e.2 1 ∧ p.2 2 = e.2 2 := by
            rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩; dsimp only at hFiber; rcases hFiber with ⟨rfl, rfl, _, _⟩
            simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at heq
            rcases heq with rfl | rfl | rfl | rfl <;> simp [stepZ4]
          exact hne (congrArg (fun x : PlaqZ4 => ({x} : Finset PlaqZ4)) (Prod.ext (Subtype.ext (Prod.ext hFiber.1 hFiber.2.1))
            (funext fun ρ => by fin_cases ρ <;> simp [p₀, plaq03At] <;> omega)))
        simp [term, hZero]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨hp₀Mem, by simp⟩) h
    have hGe2 : (bdryClustersZ4 U B).filter (fun S => ¬ S.card ≤ 1) = (bdryClustersZ4 U B).filter (fun S => 2 ≤ S.card) := by
      ext S; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
    rw [hSmall, hGe2]
  have hLeadRe : (1 / 2 : ℝ) * charRatio 1 β ≤ (term {p₀}).re := by
    set R := polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (Λ \ forbiddenPolymersZ4 Λ B {p₀}) / polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) Λ
    have hFsub : forbiddenPolymersZ4 Λ B {p₀} ⊆ plaqTouchingPolymersSU2 Λ p₀ := fun γ hγ => by
      rcases mem_forbiddenPolymersZ4_iff.mp hγ with ⟨hIn, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hq, hSh⟩⟩
      · exact Finset.mem_filter.mpr ⟨hIn, p, hpγ, ⟨e, rectLoopEdgesZ4_one_one v₀ ▸ heB, hep⟩⟩
      · rw [Finset.mem_singleton.mp hq] at hSh; exact Finset.mem_filter.mpr ⟨hIn, p, hpγ, sharesLinkZ4_symm hSh⟩
    have hSumF : ∑ γ ∈ forbiddenPolymersZ4 Λ B {p₀}, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ) ≤ 1 / 4 := by
      have h1 : ∑ γ ∈ forbiddenPolymersZ4 Λ B {p₀}, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ) ≤
          ∑ γ ∈ plaqTouchingPolymersSU2 Λ p₀, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ + bSU2 γ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans
          (Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold bSU2; linarith [Nat.cast_nonneg (α := ℝ) γ.plaqs.card])) (norm_nonneg _))
      have h2 := h1.trans (sum_plaqTouchingPolymersSU2_le U p₀ hP.1.le hSmall3)
      have h3 : 4 * (84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1))) ≤ su2BulkDecayBase β := by
        unfold su2BulkDecayBase; rw [show (5 : ℝ) = 2 + 3 by norm_num, Real.exp_add]
        have hE2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
        have h336 : (336 : ℝ) ≤ (2 : ℝ) ^ 25 * Real.exp 2 := by nlinarith [show (336 : ℝ) ≤ (2 : ℝ) ^ 25 by norm_num]
        nlinarith [mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20 * Real.exp 3) he2β]
      linarith [hW.2]
    have hDiff : ‖R - 1‖ ≤ 1 / 2 := by
      have h1 : ‖R - 1‖ ≤ Real.exp (∑ γ ∈ forbiddenPolymersZ4 Λ B {p₀}, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ)) - 1 :=
        polymerZ_sdiff_ratio_sub_one_le incompatSU2Z4_refl incompatSU2Z4_symm
          (koteckyPreissDecayCond_su2_z4 U hP.1.le hSmall3).toKoteckyPreissCond (forbiddenPolymersZ4_subset Λ B {p₀})
      have hExp : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
        have : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
        have hp : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (1 / 4 : ℝ)]
      linarith [h1.trans (sub_le_sub_right (Real.exp_le_exp.mpr hSumF) 1)]
    have hReR : 1 / 2 ≤ R.re := by
      have := (Complex.abs_re_le_norm (R - 1)).trans hDiff; simp only [Complex.sub_re, Complex.one_re] at this
      linarith [(abs_le.mp this).1]
    have hcPos : 0 < charRatio 1 β := charRatio_pos 1 hP.1
    change (1 / 2 : ℝ) * charRatio 1 β ≤ ((wilsonClusterIntZ4 v₀ 1 1 β {p₀} : ℂ) * R).re
    rw [wilsonClusterIntZ4_singlePlaq_eq_charRatio, Complex.re_ofReal_mul]; nlinarith
  have hTailNorm : ‖∑ C₀ ∈ (bdryClustersZ4 U B).filter (fun S => 2 ≤ S.card), term C₀‖ ≤ β / 32 := by
    set u₁ : ℝ := (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)
    have h1 : ‖∑ C₀ ∈ (bdryClustersZ4 U B).filter (fun S => 2 ≤ S.card), term C₀‖ ≤ 2 * ((2 : ℝ) ^ 12 * Real.exp 2) ^ (1 + 1) * u₁ ^ 2 :=
      (norm_sum_le _ _).trans (bdryClustersZ4_tail_sum_le lo L v₀ 1 1 2 hW)
    have hEq : 2 * ((2 : ℝ) ^ 12 * Real.exp 2) ^ (1 + 1) * u₁ ^ 2 = su2BulkDecayBase β * u₁ := by
      simp only [u₁, su2BulkDecayBase]; rw [show (5 : ℝ) = 2 + 2 + 1 by norm_num, Real.exp_add, Real.exp_add]; ring
    have hu₁_le : u₁ ≤ (2 : ℝ) ^ 24 * β := by
      have := exp_one_le_four; simp only [u₁]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 20 by positivity]
    have hBase : su2BulkDecayBase β ≤ 1 / (2 : ℝ) ^ 29 := by linarith [hP.2]
    calc _ ≤ su2BulkDecayBase β * u₁ := by linarith [h1, hEq]
      _ ≤ (1 / (2 : ℝ) ^ 29) * ((2 : ℝ) ^ 24 * β) := mul_le_mul hBase hu₁_le (by positivity) (by positivity)
      _ = β / 32 := by norm_num; ring
  have hReEq : wilsonRectBulkSU2 lo L v₀ 1 1 β = (term {p₀}).re + (∑ C₀ ∈ (bdryClustersZ4 U B).filter (fun S => 2 ≤ S.card), term C₀).re := by
    have := congrArg Complex.re hDecomp; simpa using this
  have hTailRe := (abs_le.mp ((Complex.abs_re_le_norm _).trans hTailNorm)).1
  have hChar := charRatio_one_ge hP.1 (by linarith)
  linarith

/-- **Strict Positivity of the Infinite-Volume Non-Abelian `1 × 1` Plaquette Limit:**
`0 < β / 32 ≤ wilsonRectBulkLimitSU2 v₀ 1 1 β` for all `v₀ : SiteZ4` and `InBulkPosWindow β`. -/
theorem wilsonRectBulkLimitSU2_singlePlaq_pos (v₀ : SiteZ4) {β : ℝ} (hP : InBulkPosWindow β) :
    β / 32 ≤ wilsonRectBulkLimitSU2 v₀ 1 1 β ∧ 0 < wilsonRectBulkLimitSU2 v₀ 1 1 β := by
  have hW := inBulkWindow_of_posWindow hP
  obtain ⟨N, hN⟩ := centeredBox_hasMargin v₀ 1 1 0
  have hLo : β / 32 ≤ wilsonRectBulkLimitSU2 v₀ 1 1 β :=
    ge_of_tendsto (tendsto_wilsonRectBulkSU2_centeredBox v₀ 1 1 hW)
      (Filter.eventually_atTop.mpr ⟨N, fun n hn => wilsonRectBulkSU2_singlePlaq_ge (loopFitsInBox_of_margin (hN n hn)) hP⟩)
  exact ⟨hLo, lt_of_lt_of_le (by linarith [hP.1]) hLo⟩

/-- Explicit witness `β₀ > 0` in `InBulkPosWindow β₀ ∩ InBulkWindow β₀` with `σ(β₀) > 0`. -/
theorem bulkPosWindow_nonempty : ∃ β₀ : ℝ, InBulkPosWindow β₀ ∧ InBulkWindow β₀ ∧ 0 < su2BulkStringTension β₀ := by
  let β₀ : ℝ := Real.log (1 + ((2 : ℝ) ^ 75 * Real.exp 5)⁻¹) / 2
  have hinv : 0 < ((2 : ℝ) ^ 75 * Real.exp 5)⁻¹ := by positivity
  have hβ0 : 0 < β₀ := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hq : (2 : ℝ) ^ 29 * su2BulkDecayBase β₀ = 1 / 2 := by
    have hexp : Real.exp (2 * β₀) - 1 = ((2 : ℝ) ^ 75 * Real.exp 5)⁻¹ := by
      rw [show 2 * β₀ = Real.log (1 + ((2 : ℝ) ^ 75 * Real.exp 5)⁻¹) by ring, Real.exp_log (by linarith)]; ring
    unfold su2BulkDecayBase; rw [hexp]; have hne : (2 : ℝ) ^ 74 * Real.exp 5 ≠ 0 := by positivity
    rw [show (2 : ℝ) ^ 75 * Real.exp 5 = 2 * ((2 : ℝ) ^ 74 * Real.exp 5) by ring,
      show (2 : ℝ) ^ 29 * ((2 : ℝ) ^ 45 * Real.exp 5 * (2 * ((2 : ℝ) ^ 74 * Real.exp 5))⁻¹) =
        ((2 : ℝ) ^ 74 * Real.exp 5) * (2 * ((2 : ℝ) ^ 74 * Real.exp 5))⁻¹ by ring]
    field_simp [hne]
  have hP : InBulkPosWindow β₀ := ⟨hβ0, by rw [hq]; norm_num⟩
  exact ⟨β₀, hP, inBulkWindow_of_posWindow hP, su2BulkStringTension_pos (inBulkWindow_of_posWindow hP)⟩

/-- **Master Summary Theorem for Coupled 4D Non-Abelian `SU(2)` Bulk Yang–Mills Theory:**
Combines explicit strong-coupling non-vacuity, finite-volume `ℤ⁴` translation invariance,
two-weight Kotecký–Preiss decay, exact ambient polymer-ratio expansion, bulk infinite-volume
convergence along centered cubes and all arbitrary box exhaustions, bulk `ℤ⁴` translation
invariance, strict infinite-volume area law, and strict positivity of the infinite-volume `1 × 1`
plaquette expectation. -/
theorem coupled_4d_su2_bulk_thermodynamic_limit_master :
    (∃ β₀ : ℝ, InBulkPosWindow β₀ ∧ InBulkWindow β₀ ∧ 0 < su2BulkStringTension β₀ ∧
      ∀ v₀ : SiteZ4, 0 < wilsonRectBulkLimitSU2 v₀ 1 1 β₀) ∧
    (∀ (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ w : SiteZ4) (R T : ℕ) (β : ℝ),
      wilsonRectBulkSU2 (shiftSiteZ4 w lo) L (shiftSiteZ4 w v₀) R T β = wilsonRectBulkSU2 lo L v₀ R T β) ∧
    (∀ (v₀ : SiteZ4) (β : ℝ), wilsonRectBulkSU2 v₀ singlePlaqBox v₀ 1 1 β = charRatio 1 β) ∧
    (∀ {β : ℝ}, InBulkWindow β → 0 < su2BulkStringTension β ∧
      (∀ U : Finset PlaqZ4, KoteckyPreissDecayCond incompatSU2Z4 (polymerActivitySU2Z4C β) aSU2 bSU2 (polymersSU2In U)) ∧
      (∀ (v₀ : SiteZ4) (R T : ℕ), 1 ≤ R → 1 ≤ T →
        Tendsto (fun n : ℕ => wilsonRectBulkSU2 (centeredBox n).lo (centeredBox n).L v₀ R T β)
          atTop (nhds (wilsonRectBulkLimitSU2 v₀ R T β)) ∧
        |wilsonRectBulkLimitSU2 v₀ R T β| ≤ Real.exp (-su2BulkStringTension β * ((R * T : ℕ) : ℝ)) ∧
        (∀ (lo : ℕ → SiteZ4) (L : ℕ → Fin 4 → ℕ), IsBoxExhaustion lo L →
          Tendsto (fun k : ℕ => wilsonRectBulkSU2 (lo k) (L k) v₀ R T β)
            atTop (nhds (wilsonRectBulkLimitSU2 v₀ R T β))) ∧
        (∀ v₁ : SiteZ4, wilsonRectBulkLimitSU2 v₀ R T β = wilsonRectBulkLimitSU2 v₁ R T β))) := by
  refine ⟨?_, wilsonRectBulkSU2_translate, wilsonRectBulkSU2_singlePlaq_exact, fun {_β} hW =>
    ⟨su2BulkStringTension_pos hW, fun U => koteckyPreissDecayCond_su2_z4 U hW.1.le (kp_small3_of_bulkWindow hW),
      fun v₀ R T hR1 hT1 => ⟨tendsto_wilsonRectBulkSU2_centeredBox v₀ R T hW,
        wilsonRectBulkLimitSU2_area_law v₀ R T hR1 hT1 hW,
        fun _ _ hExh => tendsto_wilsonRectBulkSU2_arbitrary_exhaustion hExh v₀ R T hW,
        fun v₁ => wilsonRectBulkLimitSU2_translation_invariant v₀ v₁ R T hW⟩⟩⟩
  obtain ⟨β₀, hP₀, hW₀, hσ₀⟩ := bulkPosWindow_nonempty
  exact ⟨β₀, hP₀, hW₀, hσ₀, fun v₀ => (wilsonRectBulkLimitSU2_singlePlaq_pos v₀ hP₀).2⟩

end
end EverythingIsALie.LatticeGauge.SU2D4Bulk
