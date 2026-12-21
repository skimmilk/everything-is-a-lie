/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4BulkCorrelator
import EverythingIsALie.LatticeGauge.SUN.D4MultiPlaqGap

/-!
# Coupled 4D `SU(N)` Multi-Plaquette Monomials, Infinite-Volume Correlators & Cluster Decay

Extends the coupled 4D pure `SU(N)` Yang–Mills infinite-volume bulk correlator theory from single
plaquettes to arbitrary finite products and powers of plaquettes `∏_{p ∈ M} O_p` (`M : Multiset PlaqZ4`)
for all `N : ℕ` (in particular every `N ≥ 2`) throughout `SUND4Gap.InGapWindow β`
(`0 < β` and `84 · 2²⁰ · e³ · (e^{2β} - 1) ≤ 1`):

1. **Multi-Plaquette Monomials:** Defines `plaqMonom N M U = (M.map (fun p => plaqObsZ4 N p U)).prod`,
   proving `|plaqMonom N M U| ≤ 1`, exact multiplicativity `plaqMonom N (M₁ + M₂) U = plaqMonom N M₁ U * plaqMonom N M₂ U`,
   exact local `SU(N)` gauge invariance `plaqMonom_gauge_invariant`, and `isLocalPlaqObs_plaqMonom`.
2. **Exhaustion-Independent Bulk Limits & `ℤ⁴` Translation Invariance:** Defines finite-volume
   `multiPlaqExpectBulkSUN`, `multiPlaqConnBulkSUN` and infinite-volume `multiPlaqExpectInfSUN`,
   `multiPlaqConnInfSUN`, proving arbitrary box-exhaustion convergence, agreement with `1`,
   `plaqExpectInfSUN`, `twoPlaqExpectInfSUN`, and `connPlaqCorrInfSUN` on degrees `0, 1, 2`, and
   exact `ℤ⁴` translation invariance `multiPlaqExpectInfSUN_translate`, `multiPlaqConnInfSUN_translate`.
3. **Infinite-Volume Multi-Point Exponential Cluster Decay:** Defines ambient plaquette-set
   distances `plaqSetDistZ4` and `plaqSetTimeDistZ4 ≤ plaqSetDistZ4` and proves
   `|multiPlaqConnInfSUN N M₁ M₂ β| ≤ multiPlaqGapPrefactor M₁.toFinset.card M₂.toFinset.card * exp (-d)`
   for both `d = plaqSetDistZ4 M₁.toFinset M₂.toFinset` and `d = plaqSetTimeDistZ4 M₁.toFinset M₂.toFinset`.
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
  (BoxZ4 centeredBox shiftSiteZ4 embedPlaqZ4 embedPlaqZ4_edges boxPlaqsZ4 mem_boxPlaqsZ4_iff
   plaqSetEdgesZ4 IsBoxExhaustion)
open EverythingIsALie.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4 PlaqZ4 stepZ4 plaqEdgesZ4)
noncomputable section

/-! ### 1. Multi-Plaquette Monomials, Gauge Invariance & `IsLocalPlaqObs` -/

/-- Multi-plaquette monomial `∏_{p ∈ M} Re Tr(U_p) / N` indexed by a finite multiset of plaquettes
(allowing both multi-plaquette products and arbitrary powers `O_p^k`, with `M = 0` giving `1`). -/
def plaqMonom (N : ℕ) (M : Multiset PlaqZ4) (U : LinkZ4 → CompactSU N) : ℝ :=
  (M.map (fun p => plaqObsZ4 N p U)).prod

@[simp] lemma plaqMonom_zero (N : ℕ) (U : LinkZ4 → CompactSU N) : plaqMonom N 0 U = 1 := by
  simp [plaqMonom]

@[simp] lemma plaqMonom_singleton (N : ℕ) (p : PlaqZ4) (U : LinkZ4 → CompactSU N) :
    plaqMonom N {p} U = plaqObsZ4 N p U := by
  simp [plaqMonom]

lemma plaqMonom_cons (N : ℕ) (p : PlaqZ4) (M : Multiset PlaqZ4) (U : LinkZ4 → CompactSU N) :
    plaqMonom N (p ::ₘ M) U = plaqObsZ4 N p U * plaqMonom N M U := by
  simp [plaqMonom]

lemma plaqMonom_add (N : ℕ) (M₁ M₂ : Multiset PlaqZ4) (U : LinkZ4 → CompactSU N) :
    plaqMonom N (M₁ + M₂) U = plaqMonom N M₁ U * plaqMonom N M₂ U := by
  simp [plaqMonom]

/-- Uniform unit bound `|plaqMonom N M U| ≤ 1` for every `N`, multiset `M`, and configuration `U`. -/
theorem abs_plaqMonom_le_one (N : ℕ) (M : Multiset PlaqZ4) (U : LinkZ4 → CompactSU N) :
    |plaqMonom N M U| ≤ 1 := by
  induction M using Multiset.induction_on with
  | empty => simp [plaqMonom]
  | cons p M ih =>
    rw [plaqMonom_cons, abs_mul]
    exact (mul_le_mul (abs_plaqObsZ4_le_one N p U) ih (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma plaqMonom_eq_of_eq_on_edges (N : ℕ) (M : Multiset PlaqZ4) {U V : LinkZ4 → CompactSU N}
    (h : ∀ e ∈ plaqSetEdgesZ4 M.toFinset, U e = V e) : plaqMonom N M U = plaqMonom N M V := by
  unfold plaqMonom
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun p hp => plaqObsZ4_eq_of_eq_on_edges N p fun e he =>
    h e (Finset.mem_biUnion.mpr ⟨p, Multiset.mem_toFinset.mpr hp, he⟩))

/-- Exact local 4D `SU(N)` gauge invariance of every multi-plaquette monomial supported inside a box. -/
theorem plaqMonom_gauge_invariant {N : ℕ} {L : Fin 4 → ℕ} {lo : SiteZ4} {M : Multiset PlaqZ4}
    (hM : M.toFinset ⊆ boxPlaqsZ4 lo L) (g : GaugeTransform4D N L) (U : Config4D N L) :
    plaqMonom N M (extendBoxSUN lo (gaugeAct4D N g U)) = plaqMonom N M (extendBoxSUN lo U) := by
  unfold plaqMonom
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun p hp =>
    plaqObsZ4_gauge_invariant (hM (Multiset.mem_toFinset.mpr hp)) g U)

/-- Every multi-plaquette monomial `plaqMonom N M` is a bounded continuous local observable on `M.toFinset`. -/
theorem isLocalPlaqObs_plaqMonom (N : ℕ) (M : Multiset PlaqZ4) :
    IsLocalPlaqObs N M.toFinset (plaqMonom N M) where
  abs_le_one := abs_plaqMonom_le_one N M
  dep _ _ h := plaqMonom_eq_of_eq_on_edges N M h
  cont_ext E hE := by
    induction M using Multiset.induction_on with
    | empty => simp only [plaqMonom_zero]; exact continuous_const
    | cons p M ih =>
      have hpE : plaqEdgesZ4 p ⊆ E :=
        (Finset.subset_biUnion_of_mem plaqEdgesZ4 (Multiset.mem_toFinset.mpr (Multiset.mem_cons_self p M))).trans hE
      have hME : plaqSetEdgesZ4 M.toFinset ⊆ E :=
        (Finset.biUnion_subset_biUnion_of_subset_left plaqEdgesZ4 fun q hq =>
          Multiset.mem_toFinset.mpr (Multiset.mem_cons_of_mem (Multiset.mem_toFinset.mp hq))).trans hE
      simp_rw [plaqMonom_cons]
      exact (((suNReTr_continuous N).comp (continuous_plaqHolSUNZ4_extend hpE)).div_const _).mul (ih hME)
  cont_box lo L := by
    induction M using Multiset.induction_on with
    | empty => simp only [plaqMonom_zero]; exact continuous_const
    | cons p M ih =>
      simp_rw [plaqMonom_cons]
      exact (((suNReTr_continuous N).comp (continuous_plaqHolSUNZ4_extendBoxSUN lo p)).div_const _).mul ih

/-! ### 2. Finite- and Infinite-Volume Multi-Plaquette Expectations & `ℤ⁴` Translation Invariance -/

/-- Ambient `ℤ⁴` translation of a multiset of plaquettes. -/
def shiftMultisetPlaq (w : SiteZ4) (M : Multiset PlaqZ4) : Multiset PlaqZ4 :=
  M.map (shiftPlaqZ4 w)

@[simp] lemma shiftMultisetPlaq_zero (w : SiteZ4) : shiftMultisetPlaq w 0 = 0 := rfl

lemma shiftMultisetPlaq_add (w : SiteZ4) (M₁ M₂ : Multiset PlaqZ4) :
    shiftMultisetPlaq w (M₁ + M₂) = shiftMultisetPlaq w M₁ + shiftMultisetPlaq w M₂ :=
  Multiset.map_add _ _ _

lemma shiftMultisetPlaq_zero_vec (M : Multiset PlaqZ4) : shiftMultisetPlaq 0 M = M := by
  unfold shiftMultisetPlaq
  rw [show shiftPlaqZ4 0 = id from funext fun p => Prod.ext rfl (funext fun ρ => by simp [shiftPlaqZ4, shiftSiteZ4]),
    Multiset.map_id]

lemma shiftMultisetPlaq_add_vec (w₁ w₂ : SiteZ4) (M : Multiset PlaqZ4) :
    shiftMultisetPlaq w₁ (shiftMultisetPlaq w₂ M) =
      shiftMultisetPlaq (fun μ => w₁ μ + w₂ μ) M := by
  unfold shiftMultisetPlaq
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => Prod.ext rfl (funext fun ρ => ?_)
  simp only [Function.comp_apply, shiftPlaqZ4, shiftSiteZ4]; ring

/-- Finite-volume multi-plaquette expectation and connected correlator on `B : BoxZ4`. -/
def multiPlaqExpectBulkSUN (N : ℕ) (B : BoxZ4) (M : Multiset PlaqZ4) (β : ℝ) : ℝ :=
  obsExpectBulkSUN N B M.toFinset (plaqMonom N M) β

def multiPlaqConnBulkSUN (N : ℕ) (B : BoxZ4) (M₁ M₂ : Multiset PlaqZ4) (β : ℝ) : ℝ :=
  multiPlaqExpectBulkSUN N B (M₁ + M₂) β -
    multiPlaqExpectBulkSUN N B M₁ β * multiPlaqExpectBulkSUN N B M₂ β

/-- Infinite-volume multi-plaquette expectation and connected correlator (centered-cube limit). -/
def multiPlaqExpectInfSUN (N : ℕ) (M : Multiset PlaqZ4) (β : ℝ) : ℝ :=
  obsExpectInfSUN N M.toFinset (plaqMonom N M) β

def multiPlaqConnInfSUN (N : ℕ) (M₁ M₂ : Multiset PlaqZ4) (β : ℝ) : ℝ :=
  multiPlaqExpectInfSUN N (M₁ + M₂) β -
    multiPlaqExpectInfSUN N M₁ β * multiPlaqExpectInfSUN N M₂ β

/-- **Exhaustion-Independent Infinite-Volume Multi-Plaquette Expectation Limit.** -/
theorem tendsto_multiPlaqExpectBulkSUN_arbitrary_exhaustion (N : ℕ) {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}
    (hExh : IsBoxExhaustion lo L) (M : Multiset PlaqZ4) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    Tendsto (fun k : ℕ => multiPlaqExpectBulkSUN N ⟨lo k, L k⟩ M β) atTop
      (nhds (multiPlaqExpectInfSUN N M β)) :=
  tendsto_obsExpectBulkSUN_arbitrary_exhaustion hExh (isLocalPlaqObs_plaqMonom N M) hW.1.le hW.2

/-- **Exhaustion-Independent Infinite-Volume Multi-Plaquette Connected Correlator Limit.** -/
theorem tendsto_multiPlaqConnBulkSUN_arbitrary_exhaustion (N : ℕ) {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}
    (hExh : IsBoxExhaustion lo L) (M₁ M₂ : Multiset PlaqZ4) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    Tendsto (fun k : ℕ => multiPlaqConnBulkSUN N ⟨lo k, L k⟩ M₁ M₂ β) atTop
      (nhds (multiPlaqConnInfSUN N M₁ M₂ β)) :=
  (tendsto_multiPlaqExpectBulkSUN_arbitrary_exhaustion N hExh (M₁ + M₂) hW).sub
    ((tendsto_multiPlaqExpectBulkSUN_arbitrary_exhaustion N hExh M₁ hW).mul
      (tendsto_multiPlaqExpectBulkSUN_arbitrary_exhaustion N hExh M₂ hW))

@[simp] theorem multiPlaqExpectBulkSUN_zero (N : ℕ) (B : BoxZ4) (β : ℝ) :
    multiPlaqExpectBulkSUN N B 0 β = 1 := by
  unfold multiPlaqExpectBulkSUN obsExpectBulkSUN
  rw [if_pos (by simp)]
  simp only [plaqMonom_zero, one_mul]
  exact div_self (SUND4Coupled.partitionFn4D_pos N B.L β).ne'

@[simp] theorem multiPlaqExpectInfSUN_zero (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    multiPlaqExpectInfSUN N 0 β = 1 := by
  have hLim := tendsto_multiPlaqExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion 0 hW
  simp_rw [multiPlaqExpectBulkSUN_zero] at hLim
  exact tendsto_nhds_unique hLim tendsto_const_nhds

@[simp] theorem multiPlaqConnInfSUN_zero_left (N : ℕ) (M : Multiset PlaqZ4) {β : ℝ}
    (hW : SUND4Gap.InGapWindow β) : multiPlaqConnInfSUN N 0 M β = 0 := by
  unfold multiPlaqConnInfSUN; rw [zero_add, multiPlaqExpectInfSUN_zero N hW, one_mul, sub_self]

@[simp] theorem multiPlaqConnInfSUN_zero_right (N : ℕ) (M : Multiset PlaqZ4) {β : ℝ}
    (hW : SUND4Gap.InGapWindow β) : multiPlaqConnInfSUN N M 0 β = 0 := by
  unfold multiPlaqConnInfSUN; rw [add_zero, multiPlaqExpectInfSUN_zero N hW, mul_one, sub_self]

theorem multiPlaqExpectInfSUN_singleton (N : ℕ) (p : PlaqZ4) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    multiPlaqExpectInfSUN N {p} β = plaqExpectInfSUN N β := by
  have h1 := tendsto_multiPlaqExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion {p} hW
  have h2 := tendsto_plaqExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion p hW
  have hEq : (fun n : ℕ => multiPlaqExpectBulkSUN N (centeredBox n) {p} β) =
      fun n : ℕ => plaqExpectBulkSUN N (centeredBox n) p β := funext fun n => by
    unfold multiPlaqExpectBulkSUN plaqExpectBulkSUN
    simp only [Multiset.toFinset_singleton]; congr 1; funext U; exact plaqMonom_singleton N p U
  rw [hEq] at h1; exact tendsto_nhds_unique h1 h2

theorem multiPlaqExpectInfSUN_pair (N : ℕ) (p₁ p₂ : PlaqZ4) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    multiPlaqExpectInfSUN N {p₁, p₂} β = twoPlaqExpectInfSUN N p₁ p₂ β := by
  have h1 := tendsto_multiPlaqExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion {p₁, p₂} hW
  have h2 := tendsto_twoPlaqExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion p₁ p₂ hW
  have hEq : (fun n : ℕ => multiPlaqExpectBulkSUN N (centeredBox n) {p₁, p₂} β) =
      fun n : ℕ => twoPlaqExpectBulkSUN N (centeredBox n) p₁ p₂ β := funext fun n => by
    unfold multiPlaqExpectBulkSUN twoPlaqExpectBulkSUN
    have hSet : ({p₁, p₂} : Multiset PlaqZ4).toFinset = {p₁, p₂} := by
      ext q; simp
    rw [hSet]; congr 1; funext U
    simp [plaqMonom]
  rw [hEq] at h1; exact tendsto_nhds_unique h1 h2

theorem multiPlaqConnInfSUN_singleton (N : ℕ) (p₁ p₂ : PlaqZ4) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    multiPlaqConnInfSUN N {p₁} {p₂} β = connPlaqCorrInfSUN N p₁ p₂ β := by
  unfold multiPlaqConnInfSUN connPlaqCorrInfSUN
  have hAdd : ({p₁} : Multiset PlaqZ4) + {p₂} = {p₁, p₂} := by
    rw [Multiset.singleton_add]; rfl
  rw [hAdd, multiPlaqExpectInfSUN_pair N p₁ p₂ hW,
    multiPlaqExpectInfSUN_singleton N p₁ hW, multiPlaqExpectInfSUN_singleton N p₂ hW]

private lemma plaqObsZ4_shift_local {N : ℕ} {L : Fin 4 → ℕ} (lo w : SiteZ4) (U : Config4D N L) (p : PlaqZ4) :
    plaqObsZ4 N (shiftPlaqZ4 w p) (extendBoxSUN (shiftSiteZ4 w lo) U) = plaqObsZ4 N p (extendBoxSUN lo U) := by
  have hstep : ∀ (v : SiteZ4) (α : Fin 4), stepZ4 (shiftSiteZ4 w v) α = shiftSiteZ4 w (stepZ4 v α) := fun v α =>
    funext fun ρ => by by_cases h : ρ = α <;> simp [stepZ4, shiftSiteZ4, h]; ring
  unfold plaqObsZ4 plaqHolSUNZ4 shiftPlaqZ4; dsimp only
  rw [hstep, hstep, extendBoxSUN_shift lo w U (p.1.1.1, p.2),
    extendBoxSUN_shift lo w U (p.1.1.2, stepZ4 p.2 p.1.1.1),
    extendBoxSUN_shift lo w U (p.1.1.1, stepZ4 p.2 p.1.1.2),
    extendBoxSUN_shift lo w U (p.1.1.2, p.2)]

private lemma shiftPlaqZ4_mem_box_iff_local (w : SiteZ4) (B : BoxZ4) (p : PlaqZ4) :
    shiftPlaqZ4 w p ∈ boxPlaqsZ4 (shiftBoxZ4 w B).lo (shiftBoxZ4 w B).L ↔ p ∈ boxPlaqsZ4 B.lo B.L := by
  simp only [mem_boxPlaqsZ4_iff, shiftPlaqZ4, shiftBoxZ4, shiftSiteZ4]; constructor <;>
    (rintro ⟨h1, h2, h3, h4⟩; refine ⟨fun ρ => ?_, fun ρ => ?_, ?_, ?_⟩ <;> [have := h1 ρ; have := h2 ρ; skip; skip] <;> omega)

private lemma isBoxExhaustion_shift_local (w : SiteZ4) :
    IsBoxExhaustion (fun n => shiftSiteZ4 w (centeredBox n).lo) (fun n => (centeredBox n).L) := by
  refine ⟨fun μ => ?_, fun μ => ?_⟩
  · rw [tendsto_atBot]; intro b; rw [Filter.eventually_atTop]
    refine ⟨(w μ - b).toNat, fun n hn => ?_⟩; simp only [shiftSiteZ4, centeredBox]; omega
  · rw [tendsto_atTop]; intro b; rw [Filter.eventually_atTop]
    refine ⟨(b - w μ).toNat, fun n hn => ?_⟩; simp only [shiftSiteZ4, centeredBox]; omega

/-- **Exact Finite-Volume `ℤ⁴` Translation Invariance** for arbitrary multi-plaquette expectations. -/
theorem multiPlaqExpectBulkSUN_translate (N : ℕ) (B : BoxZ4) (w : SiteZ4) (M : Multiset PlaqZ4) (β : ℝ) :
    multiPlaqExpectBulkSUN N (shiftBoxZ4 w B) (shiftMultisetPlaq w M) β =
      multiPlaqExpectBulkSUN N B M β := by
  have hSub : (shiftMultisetPlaq w M).toFinset ⊆ boxPlaqsZ4 (shiftBoxZ4 w B).lo (shiftBoxZ4 w B).L ↔
      M.toFinset ⊆ boxPlaqsZ4 B.lo B.L := by
    constructor
    · intro h p hp
      exact (shiftPlaqZ4_mem_box_iff_local w B p).mp
        (h (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.mp hp))))
    · intro h q hq
      rcases Multiset.mem_map.mp (Multiset.mem_toFinset.mp hq) with ⟨p, hp, rfl⟩
      exact (shiftPlaqZ4_mem_box_iff_local w B p).mpr (h (Multiset.mem_toFinset.mpr hp))
  have hMonom : ∀ U : Config4D N B.L,
      plaqMonom N (shiftMultisetPlaq w M) (extendBoxSUN (shiftSiteZ4 w B.lo) U) =
        plaqMonom N M (extendBoxSUN B.lo U) := fun U => by
    unfold plaqMonom shiftMultisetPlaq
    rw [Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun p _ => plaqObsZ4_shift_local B.lo w U p)
  unfold multiPlaqExpectBulkSUN obsExpectBulkSUN
  by_cases hM : M.toFinset ⊆ boxPlaqsZ4 B.lo B.L
  · rw [if_pos (hSub.mpr hM), if_pos hM]; dsimp only [shiftBoxZ4]; simp_rw [hMonom]; rfl
  · rw [if_neg (fun h => hM (hSub.mp h)), if_neg hM]

/-- **Exact Infinite-Volume `ℤ⁴` Translation Invariance** for arbitrary multi-plaquette expectations. -/
theorem multiPlaqExpectInfSUN_translate (N : ℕ) (w : SiteZ4) (M : Multiset PlaqZ4) {β : ℝ}
    (hW : SUND4Gap.InGapWindow β) :
    multiPlaqExpectInfSUN N (shiftMultisetPlaq w M) β = multiPlaqExpectInfSUN N M β := by
  have hSh := tendsto_multiPlaqExpectBulkSUN_arbitrary_exhaustion N (isBoxExhaustion_shift_local w)
    (shiftMultisetPlaq w M) hW
  have hFun : (fun n : ℕ => multiPlaqExpectBulkSUN N ⟨shiftSiteZ4 w (centeredBox n).lo, (centeredBox n).L⟩
      (shiftMultisetPlaq w M) β) = fun n : ℕ => multiPlaqExpectBulkSUN N (centeredBox n) M β :=
    funext fun n => multiPlaqExpectBulkSUN_translate N (centeredBox n) w M β
  rw [hFun] at hSh
  exact tendsto_nhds_unique hSh
    (tendsto_multiPlaqExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion M hW)

/-- **Exact Infinite-Volume `ℤ⁴` Translation Invariance** for connected multi-plaquette correlators. -/
theorem multiPlaqConnInfSUN_translate (N : ℕ) (w : SiteZ4) (M₁ M₂ : Multiset PlaqZ4) {β : ℝ}
    (hW : SUND4Gap.InGapWindow β) :
    multiPlaqConnInfSUN N (shiftMultisetPlaq w M₁) (shiftMultisetPlaq w M₂) β =
      multiPlaqConnInfSUN N M₁ M₂ β := by
  unfold multiPlaqConnInfSUN
  rw [← shiftMultisetPlaq_add, multiPlaqExpectInfSUN_translate N w (M₁ + M₂) hW,
    multiPlaqExpectInfSUN_translate N w M₁ hW, multiPlaqExpectInfSUN_translate N w M₂ hW]

/-! ### 3. Infinite-Volume Multi-Point Exponential Cluster Decay -/

/-- Ambient minimum 4D `ℓ∞` distance between two finite plaquette sets `S₁, S₂ : Finset PlaqZ4`. -/
def plaqSetDistZ4 (S₁ S₂ : Finset PlaqZ4) : ℕ :=
  if h : S₁.Nonempty ∧ S₂.Nonempty then
    (S₁ ×ˢ S₂).inf' (h.1.product h.2) (fun x => plaqDistZ4 x.1 x.2)
  else 0

/-- Ambient minimum Euclidean time separation between two finite plaquette sets `S₁, S₂`. -/
def plaqSetTimeDistZ4 (S₁ S₂ : Finset PlaqZ4) : ℕ :=
  if h : S₁.Nonempty ∧ S₂.Nonempty then
    (S₁ ×ˢ S₂).inf' (h.1.product h.2) (fun x => timeDistZ4 x.1 x.2)
  else 0

theorem plaqSetTimeDistZ4_le_plaqSetDistZ4 (S₁ S₂ : Finset PlaqZ4) :
    plaqSetTimeDistZ4 S₁ S₂ ≤ plaqSetDistZ4 S₁ S₂ := by
  unfold plaqSetTimeDistZ4 plaqSetDistZ4
  split_ifs with h
  · rw [Finset.le_inf'_iff]; intro x hx
    exact (Finset.inf'_le (fun y : PlaqZ4 × PlaqZ4 => timeDistZ4 y.1 y.2) hx).trans
      (timeDistZ4_le_plaqDistZ4 x.1 x.2)
  · exact le_rfl

private lemma finset_preimage_boxPlaqs {B : BoxZ4} {S : Finset PlaqZ4} (hS : S ⊆ boxPlaqsZ4 B.lo B.L) :
    ∃ P : Finset (Z2D4.Plaq4D B.L), P.map (embedPlaqZ4 B.lo) = S ∧ P.card = S.card := by
  classical
  let P : Finset (Z2D4.Plaq4D B.L) := Finset.univ.filter (fun q => embedPlaqZ4 B.lo q ∈ S)
  have hMap : P.map (embedPlaqZ4 B.lo) = S := by
    ext p; simp only [Finset.mem_map, P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨q, hq, hqp⟩ => hqp ▸ hq, fun hp => by
      rcases Finset.mem_map.mp (hS hp) with ⟨q, _, hqp⟩; exact ⟨q, hqp.symm ▸ hp, hqp⟩⟩
  exact ⟨P, hMap, by rw [← hMap, Finset.card_map]⟩

private lemma plaqSetDistZ4_map_embed {B : BoxZ4} (P₁ P₂ : Finset (Z2D4.Plaq4D B.L)) :
    plaqSetDistZ4 (P₁.map (embedPlaqZ4 B.lo)) (P₂.map (embedPlaqZ4 B.lo)) = SUND4Gap.plaqSetDist4D P₁ P₂ := by
  unfold plaqSetDistZ4 SUND4Gap.plaqSetDist4D
  have hNe1 : (P₁.map (embedPlaqZ4 B.lo)).Nonempty ↔ P₁.Nonempty := Finset.map_nonempty
  have hNe2 : (P₂.map (embedPlaqZ4 B.lo)).Nonempty ↔ P₂.Nonempty := Finset.map_nonempty
  by_cases h : P₁.Nonempty ∧ P₂.Nonempty
  · rw [dif_pos ⟨hNe1.mpr h.1, hNe2.mpr h.2⟩, dif_pos h]
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]; intro x hx; rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
      have hm : (embedPlaqZ4 B.lo x.1, embedPlaqZ4 B.lo x.2) ∈
          P₁.map (embedPlaqZ4 B.lo) ×ˢ P₂.map (embedPlaqZ4 B.lo) :=
        Finset.mem_product.mpr ⟨Finset.mem_map_of_mem _ h1, Finset.mem_map_of_mem _ h2⟩
      exact (Finset.inf'_le (fun y : PlaqZ4 × PlaqZ4 => plaqDistZ4 y.1 y.2) hm).trans_eq
        (plaqDistZ4_embedPlaqZ4 B.lo x.1 x.2)
    · rw [Finset.le_inf'_iff]; rintro ⟨y₁, y₂⟩ hy
      rcases Finset.mem_product.mp hy with ⟨h1, h2⟩
      rcases Finset.mem_map.mp h1 with ⟨q₁, hq₁, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨q₂, hq₂, rfl⟩
      rw [plaqDistZ4_embedPlaqZ4]
      have hMem : (q₁, q₂) ∈ P₁ ×ˢ P₂ := Finset.mem_product.mpr ⟨hq₁, hq₂⟩
      exact Finset.inf'_le (fun x : Z2D4.Plaq4D B.L × Z2D4.Plaq4D B.L => SUND4Gap.plaqDist4D x.1 x.2) hMem
  · rw [dif_neg (fun ⟨h1, h2⟩ => h ⟨hNe1.mp h1, hNe2.mp h2⟩), dif_neg h]

/-- **Infinite-Volume Multi-Point Exponential Cluster Decay (`plaqSetDistZ4`):**
for all `N : ℕ`, `β ∈ InGapWindow β`, and arbitrary finite plaquette multisets `M₁, M₂`,
`|multiPlaqConnInfSUN N M₁ M₂ β| ≤ multiPlaqGapPrefactor M₁.toFinset.card M₂.toFinset.card * exp (-plaqSetDistZ4 M₁.toFinset M₂.toFinset)`. -/
theorem multiPlaqConnInfSUN_exp_decay (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (M₁ M₂ : Multiset PlaqZ4) :
    |multiPlaqConnInfSUN N M₁ M₂ β| ≤
      SUND4Gap.multiPlaqGapPrefactor M₁.toFinset.card M₂.toFinset.card *
        Real.exp (-(plaqSetDistZ4 M₁.toFinset M₂.toFinset : ℝ)) := by
  obtain ⟨K, hK⟩ := centeredBox_plaqSetHasMargin (M₁.toFinset ∪ M₂.toFinset) 0
  refine le_of_tendsto (tendsto_multiPlaqConnBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion M₁ M₂ hW).abs
    (Filter.eventually_atTop.mpr ⟨K, fun n hn => ?_⟩)
  set B := centeredBox n
  have hSubU : M₁.toFinset ∪ M₂.toFinset ⊆ boxPlaqsZ4 B.lo B.L := plaqSet_subset_boxPlaqs_of_margin (hK n hn)
  have hSub1 : M₁.toFinset ⊆ boxPlaqsZ4 B.lo B.L := Finset.subset_union_left.trans hSubU
  have hSub2 : M₂.toFinset ⊆ boxPlaqsZ4 B.lo B.L := Finset.subset_union_right.trans hSubU
  have hSub12 : (M₁ + M₂).toFinset ⊆ boxPlaqsZ4 B.lo B.L := by
    rw [Multiset.toFinset_add]; exact hSubU
  obtain ⟨P₁, hP₁Map, hP₁Card⟩ := finset_preimage_boxPlaqs hSub1
  obtain ⟨P₂, hP₂Map, hP₂Card⟩ := finset_preimage_boxPlaqs hSub2
  let f₁ : Config4D N B.L → ℝ := fun U => plaqMonom N M₁ (extendBoxSUN B.lo U)
  let f₂ : Config4D N B.L → ℝ := fun U => plaqMonom N M₂ (extendBoxSUN B.lo U)
  have hConnEq : multiPlaqConnBulkSUN N B M₁ M₂ β = SUND4Gap.obsConnCorr4D N B.L f₁ f₂ β := by
    unfold multiPlaqConnBulkSUN multiPlaqExpectBulkSUN obsExpectBulkSUN SUND4Gap.obsConnCorr4D SUND4Gap.obsExpect4D
    rw [if_pos hSub12, if_pos hSub1, if_pos hSub2]
    simp_rw [plaqMonom_add]; rfl
  have hDep : ∀ (M : Multiset PlaqZ4) (P : Finset (Z2D4.Plaq4D B.L)), P.map (embedPlaqZ4 B.lo) = M.toFinset →
      ∀ U V : Config4D N B.L, (∀ e ∈ SU2D4Coupled.plaqSetEdges P, U e = V e) →
        plaqMonom N M (extendBoxSUN B.lo U) = plaqMonom N M (extendBoxSUN B.lo V) := fun M P hMap U V hUV => by
    refine plaqMonom_eq_of_eq_on_edges N M fun e he => ?_
    rw [← hMap] at he
    rcases Finset.mem_biUnion.mp he with ⟨pZ, hpZ, hepZ⟩
    rcases Finset.mem_map.mp hpZ with ⟨q, hqP, rfl⟩
    rw [embedPlaqZ4_edges, Finset.mem_map] at hepZ
    rcases hepZ with ⟨e4, he4q, rfl⟩
    rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]
    exact hUV e4 (Finset.mem_biUnion.mpr ⟨q, hqP, he4q⟩)
  rw [hConnEq, ← hP₁Card, ← hP₂Card, ← hP₁Map, ← hP₂Map, plaqSetDistZ4_map_embed]
  exact SUND4Gap.obsConnCorr4D_uniform_exp_decay N hW B.L P₁ P₂ f₁ f₂
    ((isLocalPlaqObs_plaqMonom N M₁).cont_box B.lo B.L)
    ((isLocalPlaqObs_plaqMonom N M₂).cont_box B.lo B.L)
    (fun U => abs_plaqMonom_le_one N M₁ _)
    (fun U => abs_plaqMonom_le_one N M₂ _)
    (hDep M₁ P₁ hP₁Map) (hDep M₂ P₂ hP₂Map)

/-- **Infinite-Volume Multi-Point Euclidean-Time Exponential Cluster Decay (`plaqSetTimeDistZ4`).** -/
theorem multiPlaqConnInfSUN_time_exp_decay (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (M₁ M₂ : Multiset PlaqZ4) :
    |multiPlaqConnInfSUN N M₁ M₂ β| ≤
      SUND4Gap.multiPlaqGapPrefactor M₁.toFinset.card M₂.toFinset.card *
        Real.exp (-(plaqSetTimeDistZ4 M₁.toFinset M₂.toFinset : ℝ)) := by
  refine (multiPlaqConnInfSUN_exp_decay N hW M₁ M₂).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (SUND4Gap.multiPlaqGapPrefactor_pos _ _).le)
  have hle : (plaqSetTimeDistZ4 M₁.toFinset M₂.toFinset : ℝ) ≤ (plaqSetDistZ4 M₁.toFinset M₂.toFinset : ℝ) := by
    exact_mod_cast plaqSetTimeDistZ4_le_plaqSetDistZ4 M₁.toFinset M₂.toFinset
  linarith

end
end EverythingIsALie.LatticeGauge.SUND4OSBulk
