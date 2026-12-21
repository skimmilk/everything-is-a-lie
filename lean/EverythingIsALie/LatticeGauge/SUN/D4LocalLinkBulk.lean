/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4LocalLinkObs

/-!
# Infinite-Volume Bulk Limits, Symmetries & Exponential Cluster Decay for `LocalLinkObs N`

Proves exhaustion-independent bulk `ℤ⁴` thermodynamic convergence, exact `ℂ`-linearity,
`∗`-invariance, `ℤ⁴` translation invariance, and infinite-volume connected exponential decay for
ALL finite-link-support continuous observables `F, F₁, F₂ : LocalLinkObs N` in coupled 4D pure
`SU(N)` Yang–Mills lattice gauge theory for all `N : ℕ` throughout `SUND4Gap.InGapWindow β`
(`0 < β` and `84 · 2²⁰ · e³ · (e^{2β} - 1) ≤ 1`):

- `tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion`: exhaustion-independent convergence of
  `localLinkExpectBulkSUN` to `localLinkExpectInfSUN N β F`.
- `localLinkExpectInfSUN_translate`, `localLinkConnInfSUN_translate`: exact `ℤ⁴` translation
  invariance.
- `localLinkConnInfSUN_exp_decay`, `localLinkConnInfSUN_time_exp_decay`: infinite-volume
  connected exponential decay in both `linkSetDistZ4 E₁ E₂` and `linkSetTimeDistZ4 E₁ E₂` for
  ANY `F₁, F₂ : LocalLinkObs N`.
-/

namespace EverythingIsALie.LatticeGauge.SUND4OSBulk
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.Z2D4 Filter Topology MeasureTheory
open EverythingIsALie.LatticeGauge.SUND4Coupled EverythingIsALie.LatticeGauge.SUND4Bulk
open EverythingIsALie.LatticeGauge.SU2D4Bulk
  (BoxZ4 centeredBox shiftSiteZ4 embedPlaqZ4 embedPlaqZ4_edges boxPlaqsZ4
   mem_boxPlaqsZ4_iff IsBoxExhaustion)
open EverythingIsALie.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4 PlaqZ4)
noncomputable section

/-! ### 1. Finite- & Infinite-Volume Expectations and Exhaustion-Independent Convergence -/

/-- Finite-volume bulk expectation and connected correlator of `LocalLinkObs N` on `B : BoxZ4`. -/
def localLinkExpectBulkSUN (N : ℕ) (B : BoxZ4) (F : LocalLinkObs N) (β : ℝ) : ℂ :=
  (∫ U, F.1 (extendBoxSUN B.lo U) * (boltzmann4D N β U : ℂ) ∂(μConfig4D N B.L)) /
    (SUND4Coupled.partitionFn4D N B.L β : ℂ)

def localLinkConnBulkSUN (N : ℕ) (B : BoxZ4) (F₁ F₂ : LocalLinkObs N) (β : ℝ) : ℂ :=
  localLinkExpectBulkSUN N B (F₁ * F₂) β - localLinkExpectBulkSUN N B F₁ β * localLinkExpectBulkSUN N B F₂ β

/-- Infinite-volume bulk expectation and connected correlator of `LocalLinkObs N` (centered-cube limit). -/
def localLinkExpectInfSUN (N : ℕ) (β : ℝ) (F : LocalLinkObs N) : ℂ :=
  limUnder atTop (fun n : ℕ => localLinkExpectBulkSUN N (centeredBox n) F β)

def localLinkConnInfSUN (N : ℕ) (β : ℝ) (F₁ F₂ : LocalLinkObs N) : ℂ :=
  localLinkExpectInfSUN N β (F₁ * F₂) - localLinkExpectInfSUN N β F₁ * localLinkExpectInfSUN N β F₂

private lemma isLocalPlaqObs_part {N : ℕ} (F : LocalLinkObs N) (E : Finset LinkZ4) (hE : F.SupportedOn E)
    (part : ℂ → ℝ) (hContP : Continuous part) (hNormP : ∀ z : ℂ, |part z| ≤ ‖z‖) :
    IsLocalPlaqObs N (coverPlaqsOfLinks E) (fun U => part (F.1 U) / F.bound) where
  abs_le_one U := by
    rw [abs_div, abs_of_pos F.bound_pos, div_le_one F.bound_pos]
    exact (hNormP _).trans (F.norm_le_bound U)
  dep U V hUV := congrArg (fun z : ℂ => part z / F.bound)
    (hE U V fun e he => hUV e (subset_plaqSetEdgesZ4_coverPlaqsOfLinks E he))
  cont_ext E' _ := (hContP.comp (F.cont_ext E')).div_const _
  cont_box lo L := (hContP.comp (F.cont_box lo L)).div_const _

lemma continuous_boltzmann4D_box {N : ℕ} (L : Fin 4 → ℕ) (β : ℝ) :
    Continuous (boltzmann4D (L := L) N β) :=
  continuous_finsetProd _ fun p _ => Real.continuous_exp.comp (continuous_const.mul ((suNReTr_continuous N).comp
    ((((continuous_apply (SU2D4Coupled.plaqEdge1 p)).mul (continuous_apply (SU2D4Coupled.plaqEdge2 p))).mul
      (continuous_apply (SU2D4Coupled.plaqEdge3 p)).inv).mul (continuous_apply (SU2D4Coupled.plaqEdge4 p)).inv)))

lemma localLinkExpectBulkSUN_re_im {N : ℕ} (B : BoxZ4) (F : LocalLinkObs N) (β : ℝ) :
    (localLinkExpectBulkSUN N B F β).re =
      (∫ U, (F.1 (extendBoxSUN B.lo U)).re * boltzmann4D N β U ∂(μConfig4D N B.L)) / SUND4Coupled.partitionFn4D N B.L β ∧
    (localLinkExpectBulkSUN N B F β).im =
      (∫ U, (F.1 (extendBoxSUN B.lo U)).im * boltzmann4D N β U ∂(μConfig4D N B.L)) / SUND4Coupled.partitionFn4D N B.L β := by
  have hint : Integrable (fun U : Config4D N B.L => F.1 (extendBoxSUN B.lo U) * (boltzmann4D N β U : ℂ)) (μConfig4D N B.L) :=
    ((F.cont_box B.lo B.L).mul (Complex.continuous_ofReal.comp (continuous_boltzmann4D_box B.L β))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRe := Complex.reCLM.integral_comp_comm hint; have hIm := Complex.imCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add] at hRe hIm
  unfold localLinkExpectBulkSUN; rw [Complex.div_ofReal_re, Complex.div_ofReal_im, ← hRe, ← hIm]; exact ⟨rfl, rfl⟩

private lemma localLinkExpectBulkSUN_eq_obsExpect {N : ℕ} {B : BoxZ4} {F : LocalLinkObs N} {E : Finset LinkZ4}
    (hSub : coverPlaqsOfLinks E ⊆ boxPlaqsZ4 B.lo B.L) (β : ℝ) :
    localLinkExpectBulkSUN N B F β =
      ((F.bound * obsExpectBulkSUN N B (coverPlaqsOfLinks E) (fun U => (F.1 U).re / F.bound) β : ℝ) : ℂ) +
      Complex.I * ((F.bound * obsExpectBulkSUN N B (coverPlaqsOfLinks E) (fun U => (F.1 U).im / F.bound) β : ℝ) : ℂ) := by
  have hM : F.bound ≠ 0 := F.bound_pos.ne'
  obtain ⟨hRe, hIm⟩ := localLinkExpectBulkSUN_re_im B F β
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    rw [hRe, obsExpectBulkSUN, if_pos hSub, ← mul_div_assoc, ← integral_const_mul]
    exact congrArg (· / _) (integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; field_simp [hM]))
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    rw [hIm, obsExpectBulkSUN, if_pos hSub, ← mul_div_assoc, ← integral_const_mul]
    exact congrArg (· / _) (integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; field_simp [hM]))

private lemma eventually_plaqSet_subset_exhaustion {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}
    (hExh : IsBoxExhaustion lo L) (P : Finset PlaqZ4) : ∀ᶠ k in atTop, P ⊆ boxPlaqsZ4 (lo k) (L k) :=
  (Filter.eventually_all_finset P).mpr fun p _ => by
    have hLo : ∀ ρ : Fin 4, ∀ᶠ k in atTop, lo k ρ ≤ p.2 ρ := fun ρ => (tendsto_atBot.mp (hExh.1 ρ)) _
    have hHi : ∀ ρ : Fin 4, ∀ᶠ k in atTop, p.2 ρ + 1 ≤ lo k ρ + (L k ρ : ℤ) := fun ρ => (tendsto_atTop.mp (hExh.2 ρ)) _
    filter_upwards [hLo 0, hLo 1, hLo 2, hLo 3, hHi 0, hHi 1, hHi 2, hHi 3] with k l0 l1 l2 l3 u0 u1 u2 u3
    have hLo' : ∀ ρ : Fin 4, lo k ρ ≤ p.2 ρ := fun ρ => by fin_cases ρ <;> assumption
    have hHi' : ∀ ρ : Fin 4, p.2 ρ + 1 ≤ lo k ρ + (L k ρ : ℤ) := fun ρ => by fin_cases ρ <;> assumption
    rw [mem_boxPlaqsZ4_iff]
    exact ⟨hLo', fun ρ => by have := hHi' ρ; omega, by have := hHi' p.1.1.1; omega, by have := hHi' p.1.1.2; omega⟩

/-- **Exhaustion-Independent Infinite-Volume Bulk Convergence** for EVERY `F : LocalLinkObs N`. -/
theorem tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion (N : ℕ) {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}
    (hExh : IsBoxExhaustion lo L) (F : LocalLinkObs N) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    Tendsto (fun k : ℕ => localLinkExpectBulkSUN N ⟨lo k, L k⟩ F β) atTop (nhds (localLinkExpectInfSUN N β F)) := by
  set P := coverPlaqsOfLinks F.supp
  let limVal : ℂ :=
    ((F.bound * obsExpectInfSUN N P (fun U => (F.1 U).re / F.bound) β : ℝ) : ℂ) +
    Complex.I * ((F.bound * obsExpectInfSUN N P (fun U => (F.1 U).im / F.bound) β : ℝ) : ℂ)
  have hTend : ∀ {lo' : ℕ → SiteZ4} {L' : ℕ → Fin 4 → ℕ}, IsBoxExhaustion lo' L' →
      Tendsto (fun k => localLinkExpectBulkSUN N ⟨lo' k, L' k⟩ F β) atTop (nhds limVal) := by
    intro lo' L' hE
    have hRe := (tendsto_obsExpectBulkSUN_arbitrary_exhaustion hE
      (isLocalPlaqObs_part F F.supp F.supportedOn_supp Complex.re Complex.continuous_re Complex.abs_re_le_norm) hW.1.le hW.2).const_mul F.bound
    have hIm := (tendsto_obsExpectBulkSUN_arbitrary_exhaustion hE
      (isLocalPlaqObs_part F F.supp F.supportedOn_supp Complex.im Complex.continuous_im Complex.abs_im_le_norm) hW.1.le hW.2).const_mul F.bound
    have hReC : Tendsto (fun k : ℕ => ((F.bound * obsExpectBulkSUN N ⟨lo' k, L' k⟩ P (fun U => (F.1 U).re / F.bound) β : ℝ) : ℂ))
        atTop (nhds ((F.bound * obsExpectInfSUN N P (fun U => (F.1 U).re / F.bound) β : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hRe
    have hImC : Tendsto (fun k : ℕ => Complex.I * ((F.bound * obsExpectBulkSUN N ⟨lo' k, L' k⟩ P (fun U => (F.1 U).im / F.bound) β : ℝ) : ℂ))
        atTop (nhds (Complex.I * ((F.bound * obsExpectInfSUN N P (fun U => (F.1 U).im / F.bound) β : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hIm).const_mul Complex.I
    exact (hReC.add hImC).congr' ((eventually_plaqSet_subset_exhaustion hE P).mono fun k hk =>
      (localLinkExpectBulkSUN_eq_obsExpect (B := ⟨lo' k, L' k⟩) (F := F) (E := F.supp) hk β).symm)
  have hEq : localLinkExpectInfSUN N β F = limVal := (hTend centeredBox_isBoxExhaustion).limUnder_eq
  rw [hEq]; exact hTend hExh

theorem tendsto_localLinkConnBulkSUN_arbitrary_exhaustion (N : ℕ) {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}
    (hExh : IsBoxExhaustion lo L) (F₁ F₂ : LocalLinkObs N) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    Tendsto (fun k : ℕ => localLinkConnBulkSUN N ⟨lo k, L k⟩ F₁ F₂ β) atTop (nhds (localLinkConnInfSUN N β F₁ F₂)) :=
  (tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N hExh (F₁ * F₂) hW).sub
    ((tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N hExh F₁ hW).mul
      (tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N hExh F₂ hW))

/-! ### 2. Linearity, Star-Invariance & Exact `ℤ⁴` Translation Invariance -/

@[simp] theorem localLinkExpectBulkSUN_one (N : ℕ) (B : BoxZ4) (β : ℝ) : localLinkExpectBulkSUN N B 1 β = 1 := by
  unfold localLinkExpectBulkSUN
  have hC : ∫ U, (1 : ℂ) * (boltzmann4D N β U : ℂ) ∂(μConfig4D N B.L) = (SUND4Coupled.partitionFn4D N B.L β : ℂ) := by
    simp_rw [one_mul]; simpa [SUND4Coupled.partitionFn4D] using (Complex.ofRealCLM.integral_comp_comm
      ((continuous_boltzmann4D_box B.L β).integrable_of_hasCompactSupport (μ := μConfig4D N B.L) (HasCompactSupport.of_compactSpace _)))
  exact (congrArg (· / _) hC).trans (div_self (Complex.ofReal_ne_zero.mpr (SUND4Coupled.partitionFn4D_pos N B.L β).ne'))

lemma localLinkExpectBulkSUN_add (N : ℕ) (B : BoxZ4) (F G : LocalLinkObs N) (β : ℝ) :
    localLinkExpectBulkSUN N B (F + G) β = localLinkExpectBulkSUN N B F β + localLinkExpectBulkSUN N B G β := by
  have hInt : ∀ H : LocalLinkObs N, Integrable (fun U : Config4D N B.L => H.1 (extendBoxSUN B.lo U) * (boltzmann4D N β U : ℂ)) (μConfig4D N B.L) := fun H =>
    ((H.cont_box B.lo B.L).mul (Complex.continuous_ofReal.comp (continuous_boltzmann4D_box B.L β))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold localLinkExpectBulkSUN
  have hPt : ∀ U : Config4D N B.L, (F + G).1 (extendBoxSUN B.lo U) * (boltzmann4D N β U : ℂ) =
      F.1 (extendBoxSUN B.lo U) * (boltzmann4D N β U : ℂ) + G.1 (extendBoxSUN B.lo U) * (boltzmann4D N β U : ℂ) :=
    fun U => add_mul _ _ _
  simp_rw [hPt]; rw [integral_add (hInt F) (hInt G), add_div]

lemma localLinkExpectBulkSUN_smul (N : ℕ) (B : BoxZ4) (c : ℂ) (F : LocalLinkObs N) (β : ℝ) :
    localLinkExpectBulkSUN N B (c • F) β = c * localLinkExpectBulkSUN N B F β := by
  unfold localLinkExpectBulkSUN
  have hPt : ∀ U : Config4D N B.L, (c • F).1 (extendBoxSUN B.lo U) * (boltzmann4D N β U : ℂ) =
      c * (F.1 (extendBoxSUN B.lo U) * (boltzmann4D N β U : ℂ)) := fun U => mul_assoc _ _ _
  simp_rw [hPt]; rw [integral_const_mul, mul_div_assoc]

lemma localLinkExpectBulkSUN_star (N : ℕ) (B : BoxZ4) (F : LocalLinkObs N) (β : ℝ) :
    localLinkExpectBulkSUN N B (star F) β = starRingEnd ℂ (localLinkExpectBulkSUN N B F β) := by
  obtain ⟨hRe1, hIm1⟩ := localLinkExpectBulkSUN_re_im B (star F) β
  obtain ⟨hRe2, hIm2⟩ := localLinkExpectBulkSUN_re_im B F β
  apply Complex.ext
  · change (localLinkExpectBulkSUN N B (star F) β).re = (localLinkExpectBulkSUN N B F β).re; rw [hRe1, hRe2]; rfl
  · change (localLinkExpectBulkSUN N B (star F) β).im = -(localLinkExpectBulkSUN N B F β).im
    rw [hIm1, hIm2]
    have hPt : ∀ U : Config4D N B.L, ((star F).1 (extendBoxSUN B.lo U)).im * boltzmann4D N β U =
        -((F.1 (extendBoxSUN B.lo U)).im * boltzmann4D N β U) := fun U => by
      change (starRingEnd ℂ (F.1 (extendBoxSUN B.lo U))).im * _ = _; simp
    simp_rw [hPt]; rw [integral_neg, neg_div]

@[simp] theorem localLinkExpectInfSUN_one (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    localLinkExpectInfSUN N β 1 = 1 := by
  have h := tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion (1 : LocalLinkObs N) hW
  simp_rw [localLinkExpectBulkSUN_one] at h; exact tendsto_nhds_unique h tendsto_const_nhds

theorem localLinkExpectInfSUN_add (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (F G : LocalLinkObs N) :
    localLinkExpectInfSUN N β (F + G) = localLinkExpectInfSUN N β F + localLinkExpectInfSUN N β G := by
  have h1 := tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion (F + G) hW
  have h2 := (tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion F hW).add
    (tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion G hW)
  simp_rw [localLinkExpectBulkSUN_add] at h1; exact tendsto_nhds_unique h1 h2

theorem localLinkExpectInfSUN_smul (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (c : ℂ) (F : LocalLinkObs N) :
    localLinkExpectInfSUN N β (c • F) = c * localLinkExpectInfSUN N β F := by
  have h1 := tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion (c • F) hW
  have h2 := (tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion F hW).const_mul c
  simp_rw [localLinkExpectBulkSUN_smul] at h1; exact tendsto_nhds_unique h1 h2

@[simp] theorem localLinkExpectInfSUN_zero (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    localLinkExpectInfSUN N β 0 = 0 := by
  have h := localLinkExpectInfSUN_smul N hW 0 (1 : LocalLinkObs N); simpa using h

theorem localLinkExpectInfSUN_sub (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (F G : LocalLinkObs N) :
    localLinkExpectInfSUN N β (F - G) = localLinkExpectInfSUN N β F - localLinkExpectInfSUN N β G := by
  rw [sub_eq_add_neg, localLinkExpectInfSUN_add N hW, show -G = (-1 : ℂ) • G by simp, localLinkExpectInfSUN_smul N hW]; ring

theorem localLinkExpectInfSUN_star (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (F : LocalLinkObs N) :
    localLinkExpectInfSUN N β (star F) = starRingEnd ℂ (localLinkExpectInfSUN N β F) := by
  have h1 := tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion (star F) hW
  have h2 := Complex.continuous_conj.continuousAt.tendsto.comp
    (tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion F hW)
  simp_rw [localLinkExpectBulkSUN_star] at h1; exact tendsto_nhds_unique h1 h2

/-- **Exact Finite-Volume `ℤ⁴` Translation Invariance** for arbitrary `F : LocalLinkObs N`. -/
theorem localLinkExpectBulkSUN_translate (N : ℕ) (B : BoxZ4) (w : SiteZ4) (F : LocalLinkObs N) (β : ℝ) :
    localLinkExpectBulkSUN N (shiftBoxZ4 w B) (shiftLocalLinkObs w F) β = localLinkExpectBulkSUN N B F β := by
  unfold localLinkExpectBulkSUN shiftBoxZ4; dsimp only
  simp_rw [shiftLocalLinkObs_apply, show ∀ U : Config4D N B.L, (fun e => extendBoxSUN (shiftSiteZ4 w B.lo) U (shiftLinkZ4 w e)) =
    extendBoxSUN B.lo U from fun U => funext fun e => extendBoxSUN_shift B.lo w U e]

private lemma isBoxExhaustion_shift_link (w : SiteZ4) :
    IsBoxExhaustion (fun n => shiftSiteZ4 w (centeredBox n).lo) (fun n => (centeredBox n).L) := by
  refine ⟨fun μ => ?_, fun μ => ?_⟩
  · rw [tendsto_atBot]; intro b; rw [Filter.eventually_atTop]; refine ⟨(w μ - b).toNat, fun n hn => ?_⟩; simp only [shiftSiteZ4, centeredBox]; omega
  · rw [tendsto_atTop]; intro b; rw [Filter.eventually_atTop]; refine ⟨(b - w μ).toNat, fun n hn => ?_⟩; simp only [shiftSiteZ4, centeredBox]; omega

/-- **Exact Infinite-Volume `ℤ⁴` Translation Invariance** for EVERY `F : LocalLinkObs N`. -/
theorem localLinkExpectInfSUN_translate (N : ℕ) (w : SiteZ4) (F : LocalLinkObs N) {β : ℝ}
    (hW : SUND4Gap.InGapWindow β) :
    localLinkExpectInfSUN N β (shiftLocalLinkObs w F) = localLinkExpectInfSUN N β F := by
  have hSh := tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N (isBoxExhaustion_shift_link w) (shiftLocalLinkObs w F) hW
  have hEq : (fun n => localLinkExpectBulkSUN N ⟨shiftSiteZ4 w (centeredBox n).lo, (centeredBox n).L⟩ (shiftLocalLinkObs w F) β) =
      fun n => localLinkExpectBulkSUN N (centeredBox n) F β := funext fun n => localLinkExpectBulkSUN_translate N (centeredBox n) w F β
  rw [hEq] at hSh
  exact tendsto_nhds_unique hSh (tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion F hW)

theorem localLinkConnInfSUN_translate (N : ℕ) (w : SiteZ4) (F₁ F₂ : LocalLinkObs N) {β : ℝ}
    (hW : SUND4Gap.InGapWindow β) :
    localLinkConnInfSUN N β (shiftLocalLinkObs w F₁) (shiftLocalLinkObs w F₂) = localLinkConnInfSUN N β F₁ F₂ := by
  unfold localLinkConnInfSUN
  rw [← shiftLocalLinkObs_mul, localLinkExpectInfSUN_translate N w _ hW,
    localLinkExpectInfSUN_translate N w F₁ hW, localLinkExpectInfSUN_translate N w F₂ hW]

/-! ### 3. Infinite-Volume Connected Exponential Decay for Arbitrary `F₁, F₂ : LocalLinkObs N` -/

private lemma finset_preimage_boxPlaqs_link {B : BoxZ4} {S : Finset PlaqZ4} (hS : S ⊆ boxPlaqsZ4 B.lo B.L) :
    ∃ P : Finset (Z2D4.Plaq4D B.L), P.map (embedPlaqZ4 B.lo) = S ∧ P.card = S.card := by
  classical
  let P : Finset (Z2D4.Plaq4D B.L) := Finset.univ.filter (fun q => embedPlaqZ4 B.lo q ∈ S)
  have hMap : P.map (embedPlaqZ4 B.lo) = S := by
    ext p; simp only [Finset.mem_map, P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨q, hq, hqp⟩ => hqp ▸ hq, fun hp => by rcases Finset.mem_map.mp (hS hp) with ⟨q, _, hqp⟩; exact ⟨q, hqp.symm ▸ hp, hqp⟩⟩
  exact ⟨P, hMap, by rw [← hMap, Finset.card_map]⟩

private lemma plaqSetDistZ4_map_embed_link {B : BoxZ4} (P₁ P₂ : Finset (Z2D4.Plaq4D B.L)) :
    plaqSetDistZ4 (P₁.map (embedPlaqZ4 B.lo)) (P₂.map (embedPlaqZ4 B.lo)) = SUND4Gap.plaqSetDist4D P₁ P₂ := by
  unfold plaqSetDistZ4 SUND4Gap.plaqSetDist4D
  have h1 : (P₁.map (embedPlaqZ4 B.lo)).Nonempty ↔ P₁.Nonempty := Finset.map_nonempty
  have h2 : (P₂.map (embedPlaqZ4 B.lo)).Nonempty ↔ P₂.Nonempty := Finset.map_nonempty
  by_cases h : P₁.Nonempty ∧ P₂.Nonempty
  · rw [dif_pos ⟨h1.mpr h.1, h2.mpr h.2⟩, dif_pos h]
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]; intro x hx; rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
      have hm : (embedPlaqZ4 B.lo x.1, embedPlaqZ4 B.lo x.2) ∈ P₁.map (embedPlaqZ4 B.lo) ×ˢ P₂.map (embedPlaqZ4 B.lo) :=
        Finset.mem_product.mpr ⟨Finset.mem_map_of_mem _ hx1, Finset.mem_map_of_mem _ hx2⟩
      exact (Finset.inf'_le (fun y : PlaqZ4 × PlaqZ4 => plaqDistZ4 y.1 y.2) hm).trans_eq
        (plaqDistZ4_embedPlaqZ4 B.lo x.1 x.2)
    · rw [Finset.le_inf'_iff]; rintro ⟨y₁, y₂⟩ hy; rcases Finset.mem_product.mp hy with ⟨hy1, hy2⟩
      rcases Finset.mem_map.mp hy1 with ⟨q₁, hq₁, rfl⟩; rcases Finset.mem_map.mp hy2 with ⟨q₂, hq₂, rfl⟩
      rw [plaqDistZ4_embedPlaqZ4]
      have hm : (q₁, q₂) ∈ P₁ ×ˢ P₂ := Finset.mem_product.mpr ⟨hq₁, hq₂⟩
      exact Finset.inf'_le (fun x : Z2D4.Plaq4D B.L × Z2D4.Plaq4D B.L => SUND4Gap.plaqDist4D x.1 x.2) hm
  · rw [dif_neg (fun ⟨a, b⟩ => h ⟨h1.mp a, h2.mp b⟩), dif_neg h]

private lemma localLinkConnBulkSUN_re_im_split {N : ℕ} (B : BoxZ4) (F₁ F₂ : LocalLinkObs N) (β : ℝ) :
    let a₁ : Config4D N B.L → ℝ := fun U => (F₁.1 (extendBoxSUN B.lo U)).re / F₁.bound
    let b₁ : Config4D N B.L → ℝ := fun U => (F₁.1 (extendBoxSUN B.lo U)).im / F₁.bound
    let a₂ : Config4D N B.L → ℝ := fun U => (F₂.1 (extendBoxSUN B.lo U)).re / F₂.bound
    let b₂ : Config4D N B.L → ℝ := fun U => (F₂.1 (extendBoxSUN B.lo U)).im / F₂.bound
    (localLinkConnBulkSUN N B F₁ F₂ β).re =
      F₁.bound * F₂.bound * (SUND4Gap.obsConnCorr4D N B.L a₁ a₂ β - SUND4Gap.obsConnCorr4D N B.L b₁ b₂ β) ∧
    (localLinkConnBulkSUN N B F₁ F₂ β).im =
      F₁.bound * F₂.bound * (SUND4Gap.obsConnCorr4D N B.L a₁ b₂ β + SUND4Gap.obsConnCorr4D N B.L b₁ a₂ β) := by
  intro a₁ b₁ a₂ b₂
  have hM1 : F₁.bound ≠ 0 := F₁.bound_pos.ne'; have hM2 : F₂.bound ≠ 0 := F₂.bound_pos.ne'
  have hIntR : ∀ g : Config4D N B.L → ℝ, Continuous g → Integrable (fun U => g U * boltzmann4D N β U) (μConfig4D N B.L) :=
    fun g hg => (hg.mul (continuous_boltzmann4D_box B.L β)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc1a : Continuous a₁ := (Complex.continuous_re.comp (F₁.cont_box B.lo B.L)).div_const _
  have hc1b : Continuous b₁ := (Complex.continuous_im.comp (F₁.cont_box B.lo B.L)).div_const _
  have hc2a : Continuous a₂ := (Complex.continuous_re.comp (F₂.cont_box B.lo B.L)).div_const _
  have hc2b : Continuous b₂ := (Complex.continuous_im.comp (F₂.cont_box B.lo B.L)).div_const _
  obtain ⟨hRe1, hIm1⟩ := localLinkExpectBulkSUN_re_im B F₁ β
  obtain ⟨hRe2, hIm2⟩ := localLinkExpectBulkSUN_re_im B F₂ β
  obtain ⟨hRe12, hIm12⟩ := localLinkExpectBulkSUN_re_im B (F₁ * F₂) β
  have hScale : ∀ (F : LocalLinkObs N) (part : ℂ → ℝ),
      (∫ U, part (F.1 (extendBoxSUN B.lo U)) * boltzmann4D N β U ∂(μConfig4D N B.L)) / SUND4Coupled.partitionFn4D N B.L β =
        F.bound * SUND4Gap.obsExpect4D N B.L (fun U => part (F.1 (extendBoxSUN B.lo U)) / F.bound) β := fun F part => by
    rw [SUND4Gap.obsExpect4D, ← mul_div_assoc, ← integral_const_mul]
    exact congrArg (· / _) (integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; field_simp [F.bound_pos.ne']))
  rw [hScale F₁ Complex.re] at hRe1; rw [hScale F₁ Complex.im] at hIm1
  rw [hScale F₂ Complex.re] at hRe2; rw [hScale F₂ Complex.im] at hIm2
  refine ⟨?_, ?_⟩
  · unfold localLinkConnBulkSUN; simp only [Complex.sub_re, Complex.mul_re, hRe12, hRe1, hIm1, hRe2, hIm2]
    have hP : ∫ U, ((F₁ * F₂).1 (extendBoxSUN B.lo U)).re * boltzmann4D N β U ∂(μConfig4D N B.L) =
        F₁.bound * F₂.bound * ((∫ U, a₁ U * a₂ U * boltzmann4D N β U ∂(μConfig4D N B.L)) -
          ∫ U, b₁ U * b₂ U * boltzmann4D N β U ∂(μConfig4D N B.L)) := by
      rw [← integral_sub (hIntR (fun U => a₁ U * a₂ U) (hc1a.mul hc2a)) (hIntR (fun U => b₁ U * b₂ U) (hc1b.mul hc2b)), ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
        change ((F₁.1 _).re * (F₂.1 _).re - (F₁.1 _).im * (F₂.1 _).im) * _ = _; dsimp only [a₁, b₁, a₂, b₂]; field_simp [hM1, hM2])
    rw [hP]; unfold SUND4Gap.obsConnCorr4D SUND4Gap.obsExpect4D; dsimp only [a₁, b₁, a₂, b₂]; ring
  · unfold localLinkConnBulkSUN; simp only [Complex.sub_im, Complex.mul_im, hIm12, hRe1, hIm1, hRe2, hIm2]
    have hP : ∫ U, ((F₁ * F₂).1 (extendBoxSUN B.lo U)).im * boltzmann4D N β U ∂(μConfig4D N B.L) =
        F₁.bound * F₂.bound * ((∫ U, a₁ U * b₂ U * boltzmann4D N β U ∂(μConfig4D N B.L)) +
          ∫ U, b₁ U * a₂ U * boltzmann4D N β U ∂(μConfig4D N B.L)) := by
      rw [← integral_add (hIntR (fun U => a₁ U * b₂ U) (hc1a.mul hc2b)) (hIntR (fun U => b₁ U * a₂ U) (hc1b.mul hc2a)), ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
        change ((F₁.1 _).re * (F₂.1 _).im + (F₁.1 _).im * (F₂.1 _).re) * _ = _; dsimp only [a₁, b₁, a₂, b₂]; field_simp [hM1, hM2])
    rw [hP]; unfold SUND4Gap.obsConnCorr4D SUND4Gap.obsExpect4D; dsimp only [a₁, b₁, a₂, b₂]; ring

/-- **Infinite-Volume Connected Exponential Decay for ANY Two Local Link Observables (`linkSetDistZ4`):**
for all `N : ℕ`, `β ∈ InGapWindow β`, and ANY `F₁, F₂ : LocalLinkObs N` supported on `E₁, E₂ : Finset LinkZ4`,
`‖localLinkConnInfSUN N β F₁ F₂‖ ≤ 4 * F₁.bound * F₂.bound * multiPlaqGapPrefactor E₁.card E₂.card * exp (-linkSetDistZ4 E₁ E₂)`. -/
theorem localLinkConnInfSUN_exp_decay (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {F₁ F₂ : LocalLinkObs N} {E₁ E₂ : Finset LinkZ4}
    (hE₁ : F₁.SupportedOn E₁) (hE₂ : F₂.SupportedOn E₂) :
    ‖localLinkConnInfSUN N β F₁ F₂‖ ≤
      4 * F₁.bound * F₂.bound * SUND4Gap.multiPlaqGapPrefactor E₁.card E₂.card *
        Real.exp (-(linkSetDistZ4 E₁ E₂ : ℝ)) := by
  set S₁ := coverPlaqsOfLinks E₁; set S₂ := coverPlaqsOfLinks E₂
  obtain ⟨K, hK⟩ := centeredBox_plaqSetHasMargin (S₁ ∪ S₂) 0
  refine le_of_tendsto (tendsto_localLinkConnBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion F₁ F₂ hW).norm
    (Filter.eventually_atTop.mpr ⟨K, fun n hn => ?_⟩)
  set B := centeredBox n
  have hSubU : S₁ ∪ S₂ ⊆ boxPlaqsZ4 B.lo B.L := plaqSet_subset_boxPlaqs_of_margin (hK n hn)
  obtain ⟨P₁, hP₁Map, hP₁Card⟩ := finset_preimage_boxPlaqs_link (Finset.subset_union_left.trans hSubU)
  obtain ⟨P₂, hP₂Map, hP₂Card⟩ := finset_preimage_boxPlaqs_link (Finset.subset_union_right.trans hSubU)
  have hDep : ∀ (F : LocalLinkObs N) (E : Finset LinkZ4) (_hE : F.SupportedOn E) (P : Finset (Z2D4.Plaq4D B.L)),
      P.map (embedPlaqZ4 B.lo) = coverPlaqsOfLinks E → ∀ U V : Config4D N B.L,
        (∀ e ∈ SU2D4Coupled.plaqSetEdges P, U e = V e) → F.1 (extendBoxSUN B.lo U) = F.1 (extendBoxSUN B.lo V) :=
    fun F E hE P hMap U V hUV => hE _ _ fun e he => by
      have heS := subset_plaqSetEdgesZ4_coverPlaqsOfLinks E he; rw [← hMap] at heS
      rcases Finset.mem_biUnion.mp heS with ⟨pZ, hpZ, hepZ⟩
      rcases Finset.mem_map.mp hpZ with ⟨q, hqP, rfl⟩
      rw [embedPlaqZ4_edges, Finset.mem_map] at hepZ; rcases hepZ with ⟨e4, he4q, rfl⟩
      rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]; exact hUV e4 (Finset.mem_biUnion.mpr ⟨q, hqP, he4q⟩)
  have hPartDec : ∀ (p₁ p₂ : ℂ → ℝ), Continuous p₁ → Continuous p₂ → (∀ z, |p₁ z| ≤ ‖z‖) → (∀ z, |p₂ z| ≤ ‖z‖) →
      |SUND4Gap.obsConnCorr4D N B.L (fun U => p₁ (F₁.1 (extendBoxSUN B.lo U)) / F₁.bound)
          (fun U => p₂ (F₂.1 (extendBoxSUN B.lo U)) / F₂.bound) β| ≤
        SUND4Gap.multiPlaqGapPrefactor E₁.card E₂.card * Real.exp (-(linkSetDistZ4 E₁ E₂ : ℝ)) :=
    fun p₁ p₂ hc1 hc2 hn1 hn2 => by
      have h0 := SUND4Gap.obsConnCorr4D_uniform_exp_decay N hW B.L P₁ P₂ _ _
        (isLocalPlaqObs_part F₁ E₁ hE₁ p₁ hc1 hn1 |>.cont_box B.lo B.L)
        (isLocalPlaqObs_part F₂ E₂ hE₂ p₂ hc2 hn2 |>.cont_box B.lo B.L)
        (fun U => (isLocalPlaqObs_part F₁ E₁ hE₁ p₁ hc1 hn1).abs_le_one _)
        (fun U => (isLocalPlaqObs_part F₂ E₂ hE₂ p₂ hc2 hn2).abs_le_one _)
        (fun U V h => congrArg (fun z : ℂ => p₁ z / F₁.bound) (hDep F₁ E₁ hE₁ P₁ hP₁Map U V h))
        (fun U V h => congrArg (fun z : ℂ => p₂ z / F₂.bound) (hDep F₂ E₂ hE₂ P₂ hP₂Map U V h))
      rw [← plaqSetDistZ4_map_embed_link P₁ P₂, hP₁Map, hP₂Map, plaqSetDistZ4_coverPlaqsOfLinks, hP₁Card, hP₂Card] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right
        (multiPlaqGapPrefactor_mono (card_coverPlaqsOfLinks_le E₁) (card_coverPlaqsOfLinks_le E₂)) (Real.exp_nonneg _))
  obtain ⟨hReSplit, hImSplit⟩ := localLinkConnBulkSUN_re_im_split B F₁ F₂ β
  have hAA := hPartDec Complex.re Complex.re Complex.continuous_re Complex.continuous_re Complex.abs_re_le_norm Complex.abs_re_le_norm
  have hBB := hPartDec Complex.im Complex.im Complex.continuous_im Complex.continuous_im Complex.abs_im_le_norm Complex.abs_im_le_norm
  have hAB := hPartDec Complex.re Complex.im Complex.continuous_re Complex.continuous_im Complex.abs_re_le_norm Complex.abs_im_le_norm
  have hBA := hPartDec Complex.im Complex.re Complex.continuous_im Complex.continuous_re Complex.abs_im_le_norm Complex.abs_re_le_norm
  have hNormLe := Complex.norm_le_abs_re_add_abs_im (localLinkConnBulkSUN N B F₁ F₂ β)
  rw [hReSplit, hImSplit, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_pos F₁.bound_pos, abs_of_pos F₂.bound_pos] at hNormLe
  have h1 := abs_sub (SUND4Gap.obsConnCorr4D N B.L (fun U => (F₁.1 (extendBoxSUN B.lo U)).re / F₁.bound)
    (fun U => (F₂.1 (extendBoxSUN B.lo U)).re / F₂.bound) β)
    (SUND4Gap.obsConnCorr4D N B.L (fun U => (F₁.1 (extendBoxSUN B.lo U)).im / F₁.bound)
      (fun U => (F₂.1 (extendBoxSUN B.lo U)).im / F₂.bound) β)
  have h2 := abs_add_le (SUND4Gap.obsConnCorr4D N B.L (fun U => (F₁.1 (extendBoxSUN B.lo U)).re / F₁.bound)
    (fun U => (F₂.1 (extendBoxSUN B.lo U)).im / F₂.bound) β)
    (SUND4Gap.obsConnCorr4D N B.L (fun U => (F₁.1 (extendBoxSUN B.lo U)).im / F₁.bound)
      (fun U => (F₂.1 (extendBoxSUN B.lo U)).re / F₂.bound) β)
  have hMpos : 0 ≤ F₁.bound * F₂.bound := mul_nonneg F₁.bound_pos.le F₂.bound_pos.le
  nlinarith

/-- **Infinite-Volume Euclidean-Time Connected Exponential Decay (`linkSetTimeDistZ4`)** for ANY `F₁, F₂ : LocalLinkObs N`. -/
theorem localLinkConnInfSUN_time_exp_decay (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {F₁ F₂ : LocalLinkObs N} {E₁ E₂ : Finset LinkZ4}
    (hE₁ : F₁.SupportedOn E₁) (hE₂ : F₂.SupportedOn E₂) :
    ‖localLinkConnInfSUN N β F₁ F₂‖ ≤
      4 * F₁.bound * F₂.bound * SUND4Gap.multiPlaqGapPrefactor E₁.card E₂.card *
        Real.exp (-(linkSetTimeDistZ4 E₁ E₂ : ℝ)) := by
  have hPre : 0 ≤ 4 * F₁.bound * F₂.bound * SUND4Gap.multiPlaqGapPrefactor E₁.card E₂.card :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) F₁.bound_pos.le) F₂.bound_pos.le)
      (SUND4Gap.multiPlaqGapPrefactor_pos _ _).le
  refine (localLinkConnInfSUN_exp_decay N hW hE₁ hE₂).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hPre)
  have hle : (linkSetTimeDistZ4 E₁ E₂ : ℝ) ≤ (linkSetDistZ4 E₁ E₂ : ℝ) := by
    exact_mod_cast linkSetTimeDistZ4_le_linkSetDistZ4 E₁ E₂
  linarith

end
end EverythingIsALie.LatticeGauge.SUND4OSBulk
