/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4BulkPolymer

/-!
# Coupled 4D `SU(N)` Bulk Wilson Loops: Exact Polymer-Ratio Expansion and Uniform Area Law

Defines complex-valued shifted rectangular `(0, 3)` Wilson-loop expectations
`wilsonRectBulkSUN N lo L v₀ R T β : ℂ` for coupled 4D pure `SU(N)` Yang–Mills lattice gauge theory
(`N ≥ 2`, including pure `SU(3)` Yang–Mills, the QCD gauge group) on arbitrary finite integer boxes
`[lo, lo + L] ⊂ ℤ⁴` with free boundary conditions, and proves:
1. Local 4D `SU(N)` gauge invariance (`wilsonLoopSUNZ4_extendBoxSUN_gauge_invariant`), exact
   finite-volume `ℤ⁴` translation invariance (`wilsonRectBulkSUN_translate`), and the exact
   single-plaquette benchmark `wilsonRectBulkSUN_singlePlaq_exact` (`= (fundEigenvalue N β : ℂ)`).
2. Box-independent ambient boundary-cluster integrals `wilsonClusterIntSUNZ4`, `ℤ_N`-center
   half-hyperplane flip vanishing (`wilsonClusterIntSUNZ4_eq_zero_of_missing_fiber`), and
   all-`N` (`N ≥ 2`) minimal-area lower bound `R * T ≤ |C₀|`
   (`area_le_card_of_wilsonClusterIntSUNZ4_ne_zero`).
3. Exact ambient `ℤ⁴` boundary-cluster / polymer-ratio decomposition
   `wilsonRectBulkSUN_eq_polymer_sum`.
4. Explicit `N`- and volume-independent bulk strong-coupling window `InBulkWindow β` (`0 < β` and
   `2⁴⁵ · e⁵ · (e^{2β} - 1) < 1`), two-weight forbidden-polymer sum bound
   `sum_forbiddenPolymersSUNZ4_le`, geometric cluster tail bound `bdryClustersZ4_tail_sum_suN_le`,
   and the `N`-uniform and volume-uniform area law
   `‖wilsonRectBulkSUN N lo L v₀ R T β‖ ≤ exp(-suNBulkStringTension β · R · T)`.
-/

namespace EverythingIsALie.LatticeGauge.SUND4Bulk
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.Z2D4 MeasureTheory
open EverythingIsALie.LatticeGauge.SUND4Coupled
open EverythingIsALie.LatticeGauge.SU2D4Bulk
  (BoxZ4 centeredBox BoxSubset shiftSiteZ4 embedSiteZ4 embedLinkZ4 embedPlaqZ4 embedLinkZ4_eq
   embedSiteZ4_injective embedSiteZ4_stepSite embedPlaqZ4_edges boxPlaqsZ4 card_boxPlaqsZ4
   mem_boxPlaqsZ4_iff PolymerSU2Z4 incompatSU2Z4 incompatSU2Z4_refl incompatSU2Z4_symm
   polymersSU2In mem_polymersSU2In_iff boxPolymersSU2 mem_boxPolymersSU2_iff plaqSetEdgesZ4
   componentsZ4_bij LoopFitsInBox site03Z4 rectLink0Z4 rectLink3Z4 rectLoopEdgesZ4
   card_rectLoopEdgesZ4_le rectLoopEdgesZ4_in_box reachInZ4 bdryClustersZ4 forbiddenPolymersZ4
   mem_bdryClustersZ4_iff mem_forbiddenPolymersZ4_iff)
open EverythingIsALie.LatticeGauge.Z2D4Thermo
  (SiteZ4 LinkZ4 PlaqZ4 stepZ4 plaqEdgesZ4 incidentPlaqsZ4 card_incidentPlaqsZ4_le_six
   mem_incidentPlaqsZ4_of_mem_edges sharesLinkZ4 sharesLinkZ4_symm frontierClustersZ4
   mem_frontierClustersZ4_iff card_frontierClustersZ4_le geom_sum_Icc_le)
noncomputable section

/-! ### 1. Shifted Rectangular `(0, 3)` `SU(N)` Wilson Loops, Gauge & Translation Invariance -/

def rectLoopHolSUNZ4 {N : ℕ} (v₀ : SiteZ4) (R T : ℕ) (U : LinkZ4 → CompactSU N) : CompactSU N :=
  prodPath (fun x : Fin R => U (rectLink0Z4 v₀ x.1 (v₀ 3))) * prodPath (fun t : Fin T => U (rectLink3Z4 v₀ (v₀ 0 + (R : ℤ)) t.1)) *
  (prodPath (fun x : Fin R => U (rectLink0Z4 v₀ x.1 (v₀ 3 + (T : ℤ)))))⁻¹ * (prodPath (fun t : Fin T => U (rectLink3Z4 v₀ (v₀ 0) t.1)))⁻¹

def wilsonLoopSUNZ4 (N : ℕ) (v₀ : SiteZ4) (R T : ℕ) (U : LinkZ4 → CompactSU N) : ℂ :=
  ((1 : ℂ) / (N : ℂ)) * (rectLoopHolSUNZ4 v₀ R T U).1.trace

lemma norm_wilsonLoopSUNZ4_le_one (N : ℕ) (v₀ : SiteZ4) (R T : ℕ) (U : LinkZ4 → CompactSU N) :
    ‖wilsonLoopSUNZ4 N v₀ R T U‖ ≤ 1 := by
  unfold wilsonLoopSUNZ4; rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have htr : ‖(rectLoopHolSUNZ4 v₀ R T U).1.trace‖ ≤ (N : ℝ) := by
    rw [Matrix.trace]; exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_suN_entry_le_one N _ i i).trans_eq (by simp))
  by_cases hN : N = 0; (simp [hN])
  exact (mul_le_mul_of_nonneg_left htr (by positivity)).trans_eq (one_div_mul_cancel (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)).ne')

lemma wilsonLoopSUNZ4_eq_of_eq_on_edges (N : ℕ) (v₀ : SiteZ4) (R T : ℕ) {U V : LinkZ4 → CompactSU N}
    (h : ∀ e ∈ rectLoopEdgesZ4 v₀ R T, U e = V e) : wilsonLoopSUNZ4 N v₀ R T U = wilsonLoopSUNZ4 N v₀ R T V := by
  have hHol : rectLoopHolSUNZ4 v₀ R T U = rectLoopHolSUNZ4 v₀ R T V := by
    unfold rectLoopHolSUNZ4
    rw [prodPath_congr fun x => h _ (by simp [rectLoopEdgesZ4]), prodPath_congr fun t => h _ (by simp [rectLoopEdgesZ4]),
      prodPath_congr fun x => h _ (by simp [rectLoopEdgesZ4]), prodPath_congr fun t => h _ (by simp [rectLoopEdgesZ4])]
  unfold wilsonLoopSUNZ4; rw [hHol]

private lemma continuous_wilsonLoopSUNZ4_of_edges {N : ℕ} {X : Type*} [TopologicalSpace X] {v₀ : SiteZ4} {R T : ℕ}
    (U : X → LinkZ4 → CompactSU N) (hC : ∀ e ∈ rectLoopEdgesZ4 v₀ R T, Continuous (fun x => U x e)) :
    Continuous (fun x => wilsonLoopSUNZ4 N v₀ R T (U x)) := by
  have hHol : Continuous (fun x => rectLoopHolSUNZ4 v₀ R T (U x)) :=
    (((continuous_prodPath fun _ => hC _ (by simp [rectLoopEdgesZ4])).mul
      (continuous_prodPath fun _ => hC _ (by simp [rectLoopEdgesZ4]))).mul
      (continuous_prodPath fun _ => hC _ (by simp [rectLoopEdgesZ4])).inv).mul
      (continuous_prodPath fun _ => hC _ (by simp [rectLoopEdgesZ4])).inv
  exact continuous_const.mul ((continuous_suN_trace N).comp hHol)

lemma continuous_wilsonLoopSUNZ4_extendBoxSUN {N : ℕ} {L : Fin 4 → ℕ} (lo v₀ : SiteZ4) (R T : ℕ) :
    Continuous (fun U : Config4D N L => wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo U)) :=
  continuous_wilsonLoopSUNZ4_of_edges _ fun e _ => continuous_extendBoxSUN_apply lo e

private lemma rect_gauge_cancel {G : Type*} [Group G] (g00 gR0 gRT g0T p1 p2 p3 p4 : G) :
    (g00 * p1 * gR0⁻¹) * (gR0 * p2 * gRT⁻¹) * (g0T * p3 * gRT⁻¹)⁻¹ * (g00 * p4 * g0T⁻¹)⁻¹ =
      g00 * (p1 * p2 * p3⁻¹ * p4⁻¹) * g00⁻¹ := by group

private lemma suN_trace_conj' {N : ℕ} (h g : CompactSU N) : (h * g * h⁻¹).1.trace = g.1.trace := by
  change (h.1 * g.1 * h⁻¹.1).trace = g.1.trace
  rw [Matrix.trace_mul_cycle, show h⁻¹.1 * h.1 = 1 from h.2.1.1, Matrix.one_mul]

/-- **Exact local 4D `SU(N)` gauge invariance** of the shifted bulk Wilson loop on `[lo, lo + L]`. -/
theorem wilsonLoopSUNZ4_extendBoxSUN_gauge_invariant {N : ℕ} {L : Fin 4 → ℕ} {lo v₀ : SiteZ4} {R T : ℕ}
    (hFit : LoopFitsInBox lo L v₀ R T) (g : GaugeTransform4D N L) (U : Config4D N L) :
    wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo (gaugeAct4D N g U)) =
      wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo U) := by
  classical
  let G : SiteZ4 → CompactSU N := fun vZ =>
    if h : ∃ v : Site4D L, embedSiteZ4 lo v = vZ then g (Classical.choose h) else 1
  have hG : ∀ v : Site4D L, G (embedSiteZ4 lo v) = g v := fun v => by
    have h : ∃ v' : Site4D L, embedSiteZ4 lo v' = embedSiteZ4 lo v := ⟨v, rfl⟩
    simp only [G, dif_pos h]; rw [embedSiteZ4_injective lo (Classical.choose_spec h)]
  have hEdge : ∀ e ∈ rectLoopEdgesZ4 v₀ R T,
      extendBoxSUN lo (gaugeAct4D N g U) e = G e.2 * extendBoxSUN lo U e * (G (stepZ4 e.2 e.1))⁻¹ := fun e he => by
    rcases rectLoopEdgesZ4_in_box hFit e he with ⟨⟨μ, ⟨v, hμ⟩⟩, rfl⟩
    rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4, gaugeAct4D, embedLinkZ4_eq, hG v,
      ← embedSiteZ4_stepSite lo v μ hμ, hG]
  have h0 : ∀ (t : ℤ), (∀ x : Fin R, rectLink0Z4 v₀ x.1 t ∈ rectLoopEdgesZ4 v₀ R T) →
      prodPath (fun x : Fin R => extendBoxSUN lo (gaugeAct4D N g U) (rectLink0Z4 v₀ x.1 t)) =
        G (site03Z4 (v₀ 0) (v₀ 1) (v₀ 2) t) * prodPath (fun x : Fin R => extendBoxSUN lo U (rectLink0Z4 v₀ x.1 t)) *
          (G (site03Z4 (v₀ 0 + (R : ℤ)) (v₀ 1) (v₀ 2) t))⁻¹ := fun t ht => by
    let gs : Fin (R + 1) → CompactSU N := fun i => G (site03Z4 (v₀ 0 + (i.1 : ℤ)) (v₀ 1) (v₀ 2) t)
    have hStep : ∀ x : Fin R, extendBoxSUN lo (gaugeAct4D N g U) (rectLink0Z4 v₀ x.1 t) =
        gs x.castSucc * extendBoxSUN lo U (rectLink0Z4 v₀ x.1 t) * (gs x.succ)⁻¹ := fun x => by
      have hS : stepZ4 (site03Z4 (v₀ 0 + (x.1 : ℤ)) (v₀ 1) (v₀ 2) t) 0 =
          site03Z4 (v₀ 0 + ((x.succ : Fin (R + 1)).1 : ℤ)) (v₀ 1) (v₀ 2) t :=
        funext fun ρ => by fin_cases ρ <;> simp [stepZ4, site03Z4]; ring
      rw [hEdge _ (ht x)]
      change G (site03Z4 (v₀ 0 + (x.1 : ℤ)) (v₀ 1) (v₀ 2) t) * _ *
        (G (stepZ4 (site03Z4 (v₀ 0 + (x.1 : ℤ)) (v₀ 1) (v₀ 2) t) 0))⁻¹ = _
      rw [hS]; rfl
    rw [prodPath_congr hStep, prodPath_gauge_telescope gs]; simp [gs]
  have h3 : ∀ (x : ℤ), (∀ t : Fin T, rectLink3Z4 v₀ x t.1 ∈ rectLoopEdgesZ4 v₀ R T) →
      prodPath (fun t : Fin T => extendBoxSUN lo (gaugeAct4D N g U) (rectLink3Z4 v₀ x t.1)) =
        G (site03Z4 x (v₀ 1) (v₀ 2) (v₀ 3)) * prodPath (fun t : Fin T => extendBoxSUN lo U (rectLink3Z4 v₀ x t.1)) *
          (G (site03Z4 x (v₀ 1) (v₀ 2) (v₀ 3 + (T : ℤ))))⁻¹ := fun x hx => by
    let gs : Fin (T + 1) → CompactSU N := fun i => G (site03Z4 x (v₀ 1) (v₀ 2) (v₀ 3 + (i.1 : ℤ)))
    have hStep : ∀ t : Fin T, extendBoxSUN lo (gaugeAct4D N g U) (rectLink3Z4 v₀ x t.1) =
        gs t.castSucc * extendBoxSUN lo U (rectLink3Z4 v₀ x t.1) * (gs t.succ)⁻¹ := fun t => by
      have hS : stepZ4 (site03Z4 x (v₀ 1) (v₀ 2) (v₀ 3 + (t.1 : ℤ))) 3 =
          site03Z4 x (v₀ 1) (v₀ 2) (v₀ 3 + ((t.succ : Fin (T + 1)).1 : ℤ)) :=
        funext fun ρ => by fin_cases ρ <;> simp [stepZ4, site03Z4]; ring
      rw [hEdge _ (hx t)]
      change G (site03Z4 x (v₀ 1) (v₀ 2) (v₀ 3 + (t.1 : ℤ))) * _ *
        (G (stepZ4 (site03Z4 x (v₀ 1) (v₀ 2) (v₀ 3 + (t.1 : ℤ))) 3))⁻¹ = _
      rw [hS]; rfl
    rw [prodPath_congr hStep, prodPath_gauge_telescope gs]; simp [gs]
  have hHol : rectLoopHolSUNZ4 v₀ R T (extendBoxSUN lo (gaugeAct4D N g U)) =
      G (site03Z4 (v₀ 0) (v₀ 1) (v₀ 2) (v₀ 3)) * rectLoopHolSUNZ4 v₀ R T (extendBoxSUN lo U) *
        (G (site03Z4 (v₀ 0) (v₀ 1) (v₀ 2) (v₀ 3)))⁻¹ := by
    unfold rectLoopHolSUNZ4
    rw [h0 (v₀ 3) (fun _ => by simp [rectLoopEdgesZ4]),
      h3 (v₀ 0 + (R : ℤ)) (fun _ => by simp [rectLoopEdgesZ4]),
      h0 (v₀ 3 + (T : ℤ)) (fun _ => by simp [rectLoopEdgesZ4]),
      h3 (v₀ 0) (fun _ => by simp [rectLoopEdgesZ4])]
    exact rect_gauge_cancel _ _ _ _ _ _ _ _
  unfold wilsonLoopSUNZ4; rw [hHol, suN_trace_conj']

/-- Genuine gauge-theoretic complex-valued bulk rectangular `(0, 3)` `SU(N)` Wilson-loop expectation
on `[lo, lo + L] ⊂ ℤ⁴`. -/
def wilsonRectBulkSUN (N : ℕ) (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ) (β : ℝ) : ℂ :=
  if LoopFitsInBox lo L v₀ R T then
    (∫ U, wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo U) * (boltzmann4D N β U : ℂ) ∂(μConfig4D N L)) /
      (SUND4Coupled.partitionFn4D N L β : ℂ)
  else 0

/-- **Exact finite-volume `ℤ⁴` translation invariance** of `wilsonRectBulkSUN`. -/
theorem wilsonRectBulkSUN_translate (N : ℕ) (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ w : SiteZ4) (R T : ℕ) (β : ℝ) :
    wilsonRectBulkSUN N (shiftSiteZ4 w lo) L (shiftSiteZ4 w v₀) R T β = wilsonRectBulkSUN N lo L v₀ R T β := by
  have hFits : LoopFitsInBox (shiftSiteZ4 w lo) L (shiftSiteZ4 w v₀) R T ↔ LoopFitsInBox lo L v₀ R T := by
    unfold LoopFitsInBox shiftSiteZ4; constructor <;> (intro h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
  have hLoop : ∀ U : Config4D N L,
      wilsonLoopSUNZ4 N (shiftSiteZ4 w v₀) R T (extendBoxSUN (shiftSiteZ4 w lo) U) =
        wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo U) := fun U => by
    have hL0 : ∀ (x : ℕ) (t : ℤ),
        rectLink0Z4 (shiftSiteZ4 w v₀) x (t + w 3) = ((rectLink0Z4 v₀ x t).1, shiftSiteZ4 w (rectLink0Z4 v₀ x t).2) :=
      fun x t => Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [rectLink0Z4, site03Z4, shiftSiteZ4]; ring)
    have hL3 : ∀ (x : ℤ) (t : ℕ),
        rectLink3Z4 (shiftSiteZ4 w v₀) (x + w 0) t = ((rectLink3Z4 v₀ x t).1, shiftSiteZ4 w (rectLink3Z4 v₀ x t).2) :=
      fun x t => Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [rectLink3Z4, site03Z4, shiftSiteZ4]; ring)
    have hHol : rectLoopHolSUNZ4 (shiftSiteZ4 w v₀) R T (extendBoxSUN (shiftSiteZ4 w lo) U) =
        rectLoopHolSUNZ4 v₀ R T (extendBoxSUN lo U) := by
      unfold rectLoopHolSUNZ4
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
          (prodPath_congr fun x : Fin R => by
            rw [show shiftSiteZ4 w v₀ 3 = v₀ 3 + w 3 from rfl, hL0, extendBoxSUN_shift])
          (prodPath_congr fun t : Fin T => by
            rw [show shiftSiteZ4 w v₀ 0 + (R : ℤ) = (v₀ 0 + (R : ℤ)) + w 0 by simp [shiftSiteZ4]; ring,
              hL3, extendBoxSUN_shift]))
        (congrArg Inv.inv (prodPath_congr fun x : Fin R => by
          rw [show shiftSiteZ4 w v₀ 3 + (T : ℤ) = (v₀ 3 + (T : ℤ)) + w 3 by simp [shiftSiteZ4]; ring,
            hL0, extendBoxSUN_shift])))
        (congrArg Inv.inv (prodPath_congr fun t : Fin T => by
          rw [show shiftSiteZ4 w v₀ 0 = v₀ 0 + w 0 from rfl, hL3, extendBoxSUN_shift]))
    unfold wilsonLoopSUNZ4; rw [hHol]
  unfold wilsonRectBulkSUN; simp only [hFits, hLoop]

/-- Exact single-plaquette benchmark: on `[v₀, v₀ + (1,0,0,1)]`,
`wilsonRectBulkSUN N v₀ singlePlaqBox v₀ 1 1 β = (fundEigenvalue N β : ℂ)`. -/
theorem wilsonRectBulkSUN_singlePlaq_exact (N : ℕ) (v₀ : SiteZ4) (β : ℝ) :
    wilsonRectBulkSUN N v₀ SU2D4Coupled.singlePlaqBox v₀ 1 1 β = (fundEigenvalue N β : ℂ) := by
  have hFit : LoopFitsInBox v₀ SU2D4Coupled.singlePlaqBox v₀ 1 1 := by
    unfold LoopFitsInBox SU2D4Coupled.singlePlaqBox; simp
  have he1 : embedLinkZ4 v₀ (SU2D4Coupled.rectLink0 (L := SU2D4Coupled.singlePlaqBox) (R := 1) (by decide) 0 0 0 0) =
      rectLink0Z4 v₀ 0 (v₀ 3) :=
    Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [embedSiteZ4, SU2D4Coupled.rectLink0, SU2D4Coupled.site03, rectLink0Z4, site03Z4])
  have he2 : embedLinkZ4 v₀ (SU2D4Coupled.rectLink3 (L := SU2D4Coupled.singlePlaqBox) (T := 1) (by decide) 0 0 ⟨1, by decide⟩ 0) =
      rectLink3Z4 v₀ (v₀ 0 + 1) 0 :=
    Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [embedSiteZ4, SU2D4Coupled.rectLink3, SU2D4Coupled.site03, rectLink3Z4, site03Z4])
  have he3 : embedLinkZ4 v₀ (SU2D4Coupled.rectLink0 (L := SU2D4Coupled.singlePlaqBox) (R := 1) (by decide) 0 0 0 ⟨1, by decide⟩) =
      rectLink0Z4 v₀ 0 (v₀ 3 + 1) :=
    Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [embedSiteZ4, SU2D4Coupled.rectLink0, SU2D4Coupled.site03, rectLink0Z4, site03Z4])
  have he4 : embedLinkZ4 v₀ (SU2D4Coupled.rectLink3 (L := SU2D4Coupled.singlePlaqBox) (T := 1) (by decide) 0 0 0 0) =
      rectLink3Z4 v₀ (v₀ 0) 0 :=
    Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [embedSiteZ4, SU2D4Coupled.rectLink3, SU2D4Coupled.site03, rectLink3Z4, site03Z4])
  rw [wilsonRectBulkSUN, if_pos hFit, ← wilsonExpect4D_singlePlaq_eq_fundEigenvalue N β]
  unfold wilsonExpect4D
  refine congrArg (· / (SUND4Coupled.partitionFn4D N SU2D4Coupled.singlePlaqBox β : ℂ))
    (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_))
  have hHol : rectLoopHolSUNZ4 v₀ 1 1 (extendBoxSUN v₀ U) =
      rectLoopHol4D N (L := SU2D4Coupled.singlePlaqBox) (R := 1) (T := 1) (by decide) (by decide) 0 0 U := by
    unfold rectLoopHolSUNZ4 rectLoopHol4D; simp only [prodPath_one, Fin.val_zero, Nat.cast_one]
    rw [← he1, ← he2, ← he3, ← he4, extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4,
      extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]
  dsimp only
  rw [show wilsonLoopSUNZ4 N v₀ 1 1 (extendBoxSUN v₀ U) =
      wilsonLoop4D N (L := SU2D4Coupled.singlePlaqBox) (R := 1) (T := 1) (by decide) (by decide) 0 0 U by
    unfold wilsonLoopSUNZ4 wilsonLoop4D; rw [hHol]]

/-! ### 2. Ambient Boundary-Cluster Integrals and All-`N` `ℤ_N`-Center Minimal-Area Vanishing -/

private lemma plaqSetEdgesZ4_in_box {lo : SiteZ4} {L : Fin 4 → ℕ} {C₀ : Finset PlaqZ4} (hSub : C₀ ⊆ boxPlaqsZ4 lo L) :
    ∀ e ∈ plaqSetEdgesZ4 C₀, ∃ e4 : Link4D L, embedLinkZ4 lo e4 = e := fun e he => by
  rcases Finset.mem_biUnion.mp he with ⟨pZ, hpZ, hepZ⟩; rcases Finset.mem_map.mp (hSub hpZ) with ⟨p4, _, hpEq⟩
  rw [← hpEq, embedPlaqZ4_edges, Finset.mem_map] at hepZ; rcases hepZ with ⟨e4, _, he4⟩; exact ⟨e4, he4⟩

/-- Box-independent ambient `ℤ⁴` complex `SU(N)` Wilson boundary-cluster integral. -/
def wilsonClusterIntSUNZ4 (N : ℕ) (v₀ : SiteZ4) (R T : ℕ) (β : ℝ) (C₀ : Finset PlaqZ4) : ℂ :=
  ∫ u : { e : LinkZ4 // e ∈ rectLoopEdgesZ4 v₀ R T ∪ plaqSetEdgesZ4 C₀ } → CompactSU N,
    wilsonLoopSUNZ4 N v₀ R T (extendByOneSUN u) *
      (∏ p ∈ C₀, (plaqPerturb N β (plaqHolSUNZ4 (extendByOneSUN u) p) : ℂ))
    ∂(Measure.pi fun _ => suNHaarMeasure N)

lemma norm_wilsonClusterIntSUNZ4_le (N : ℕ) (v₀ : SiteZ4) (R T : ℕ) {β : ℝ} (hβ : 0 ≤ β) (C₀ : Finset PlaqZ4) :
    ‖wilsonClusterIntSUNZ4 N v₀ R T β C₀‖ ≤ (Real.exp (2 * β) - 1) ^ C₀.card := by
  set E := rectLoopEdgesZ4 v₀ R T ∪ plaqSetEdgesZ4 C₀
  have hContW := continuous_wilsonLoopSUNZ4_of_edges
    (fun u : { e : LinkZ4 // e ∈ E } → CompactSU N => extendByOneSUN u) fun e he => by
      rw [show (fun u : { e : LinkZ4 // e ∈ E } → CompactSU N => extendByOneSUN u e) =
          fun u => u ⟨e, Finset.mem_union_left _ he⟩ from funext fun _ => dif_pos (Finset.mem_union_left _ he)]
      exact continuous_apply _
  have hint := integrable_of_continuous_finsetLinksSUN (N := N) (E := E)
    (hContW.mul (continuous_finsetProd C₀ fun p hp =>
      Complex.continuous_ofReal.comp ((continuous_plaqPerturb N β).comp
        (continuous_plaqHolSUNZ4_extend ((Finset.subset_biUnion_of_mem plaqEdgesZ4 hp).trans Finset.subset_union_right)))))
  calc ‖wilsonClusterIntSUNZ4 N v₀ R T β C₀‖
      ≤ ∫ u, ‖wilsonLoopSUNZ4 N v₀ R T (extendByOneSUN u) *
          (∏ p ∈ C₀, (plaqPerturb N β (plaqHolSUNZ4 (extendByOneSUN u) p) : ℂ))‖
          ∂(Measure.pi fun _ : { e : LinkZ4 // e ∈ E } => suNHaarMeasure N) := norm_integral_le_integral_norm _
    _ ≤ ∫ _u, (Real.exp (2 * β) - 1) ^ C₀.card
          ∂(Measure.pi fun _ : { e : LinkZ4 // e ∈ E } => suNHaarMeasure N) :=
        integral_mono hint.norm (integrable_const _) fun u => by
          rw [norm_mul, norm_prod]
          refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            (norm_wilsonLoopSUNZ4_le_one N v₀ R T _)).trans ?_
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p _ => by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_plaqPerturb_le N hβ _
    _ = (Real.exp (2 * β) - 1) ^ C₀.card := by simp

lemma wilsonClusterIntSUNZ4_eq_box_integral {N : ℕ} {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T : ℕ}
    (hFit : LoopFitsInBox lo L v₀ R T) (β : ℝ) {C₀ : Finset PlaqZ4} (hSub : C₀ ⊆ boxPlaqsZ4 lo L) :
    ∫ U, wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo U) *
        (∏ p ∈ C₀, (plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo U) p) : ℂ)) ∂(μConfig4D N L) =
      wilsonClusterIntSUNZ4 N v₀ R T β C₀ :=
  integral_config4D_extendBoxSUN_eq_finsetLinkZ4 lo (rectLoopEdgesZ4 v₀ R T ∪ plaqSetEdgesZ4 C₀)
    (fun e he => (Finset.mem_union.mp he).elim (rectLoopEdgesZ4_in_box hFit e) (plaqSetEdgesZ4_in_box hSub e))
    (fun U => wilsonLoopSUNZ4 N v₀ R T U * ∏ p ∈ C₀, (plaqPerturb N β (plaqHolSUNZ4 U p) : ℂ)) fun U V hUV => by
      rw [wilsonLoopSUNZ4_eq_of_eq_on_edges N v₀ R T fun e he => hUV e (Finset.mem_union_left _ he)]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun p hp =>
        congrArg (fun x => (plaqPerturb N β x : ℂ))
          (plaqHolSUNZ4_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))))

/-- **Exact `ℤ_N`-center fiber vanishing in ambient `ℤ⁴`** for every `N ≥ 2`. -/
theorem wilsonClusterIntSUNZ4_eq_zero_of_missing_fiber {N : ℕ} (hN : 2 ≤ N) {lo : SiteZ4} {L : Fin 4 → ℕ}
    {v₀ : SiteZ4} {R T : ℕ} (hFit : LoopFitsInBox lo L v₀ R T) (β : ℝ) {C₀ : Finset PlaqZ4}
    (hSub : C₀ ⊆ boxPlaqsZ4 lo L) (i : Fin R) (j : Fin T)
    (hMiss : ∀ p ∈ C₀, ¬ (p.1.1.1 = 0 ∧ p.1.1.2 = 3 ∧ p.2 0 = v₀ 0 + (i.1 : ℤ) ∧ p.2 3 = v₀ 3 + (j.1 : ℤ))) :
    wilsonClusterIntSUNZ4 N v₀ R T β C₀ = 0 := by
  set ii : ℕ := (v₀ 0 - lo 0).toNat + i.1; set jj : ℕ := (v₀ 3 - lo 3).toNat + j.1
  have hFlipE : ∀ (U : Config4D N L) (e : LinkZ4), (∃ e4 : Link4D L, embedLinkZ4 lo e4 = e) →
      extendBoxSUN lo (centerFlip4D N hN ii jj U) e =
        if e.1 = 0 ∧ e.2 0 = v₀ 0 + (i.1 : ℤ) ∧ e.2 3 ≤ v₀ 3 + (j.1 : ℤ) then
          suNCenterGen N hN * extendBoxSUN lo U e
        else extendBoxSUN lo U e := by
    rintro U e ⟨e4, rfl⟩; rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4, centerFlip4D]
    have h0 := hFit.1; have h3 := hFit.2.2.2.2.2.2.1
    have hc : (e4.1 = 0 ∧ (e4.2.1 0).1 = ii ∧ (e4.2.1 3).1 ≤ jj) ↔
        ((embedLinkZ4 lo e4).1 = 0 ∧ (embedLinkZ4 lo e4).2 0 = v₀ 0 + (i.1 : ℤ) ∧
          (embedLinkZ4 lo e4).2 3 ≤ v₀ 3 + (j.1 : ℤ)) := by
      simp only [embedLinkZ4_eq, embedSiteZ4]; omega
    by_cases h : e4.1 = 0 ∧ (e4.2.1 0).1 = ii ∧ (e4.2.1 3).1 ≤ jj
    · rw [if_pos h, if_pos (hc.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]
  have hW : ∀ U : Config4D N L, wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo (centerFlip4D N hN ii jj U)) =
      suNCenterPhase N * wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo U) := fun U => by
    have hBot : prodPath (fun x : Fin R => extendBoxSUN lo (centerFlip4D N hN ii jj U) (rectLink0Z4 v₀ x.1 (v₀ 3))) =
        suNCenterGen N hN * prodPath (fun x : Fin R => extendBoxSUN lo U (rectLink0Z4 v₀ x.1 (v₀ 3))) := by
      rw [← prodPath_center_flip (suNCenterGen_mem_center hN) i]; refine prodPath_congr fun x => ?_
      rw [hFlipE U _ (rectLoopEdgesZ4_in_box hFit _ (by simp [rectLoopEdgesZ4]))]; simp only [rectLink0Z4, site03Z4, true_and]
      by_cases hx : x = i; (subst hx; simp)
      simp [show v₀ 0 + (x.1 : ℤ) ≠ v₀ 0 + (i.1 : ℤ) from fun h => hx (Fin.ext (by omega)), hx]
    have hTop : prodPath (fun x : Fin R => extendBoxSUN lo (centerFlip4D N hN ii jj U) (rectLink0Z4 v₀ x.1 (v₀ 3 + (T : ℤ)))) =
        prodPath (fun x : Fin R => extendBoxSUN lo U (rectLink0Z4 v₀ x.1 (v₀ 3 + (T : ℤ)))) := prodPath_congr fun x => by
      rw [hFlipE U _ (rectLoopEdgesZ4_in_box hFit _ (by simp [rectLoopEdgesZ4]))]
      simp [rectLink0Z4, site03Z4, show ¬ v₀ 3 + (T : ℤ) ≤ v₀ 3 + (j.1 : ℤ) by omega]
    have h3 : ∀ (x : ℤ), (∀ t : Fin T, rectLink3Z4 v₀ x t.1 ∈ rectLoopEdgesZ4 v₀ R T) →
        prodPath (fun t : Fin T => extendBoxSUN lo (centerFlip4D N hN ii jj U) (rectLink3Z4 v₀ x t.1)) =
          prodPath (fun t : Fin T => extendBoxSUN lo U (rectLink3Z4 v₀ x t.1)) := fun x hx => prodPath_congr fun t => by
      rw [hFlipE U _ (rectLoopEdgesZ4_in_box hFit _ (hx t))]; simp [rectLink3Z4]
    have hHol : rectLoopHolSUNZ4 v₀ R T (extendBoxSUN lo (centerFlip4D N hN ii jj U)) =
        suNCenterGen N hN * rectLoopHolSUNZ4 v₀ R T (extendBoxSUN lo U) := by
      unfold rectLoopHolSUNZ4
      rw [hBot, hTop, h3 (v₀ 0 + (R : ℤ)) (fun _ => by simp [rectLoopEdgesZ4]), h3 (v₀ 0) (fun _ => by simp [rectLoopEdgesZ4])]
      simp only [mul_assoc]
    unfold wilsonLoopSUNZ4; rw [hHol, trace_suNCenterGen_mul hN]; ring
  have hP : ∀ U : Config4D N L, ∀ p ∈ C₀,
      plaqHolSUNZ4 (extendBoxSUN lo (centerFlip4D N hN ii jj U)) p = plaqHolSUNZ4 (extendBoxSUN lo U) p :=
    fun U p hp => by
      rcases Finset.mem_map.mp (hSub hp) with ⟨p4, _, rfl⟩
      rw [plaqHolSUNZ4_extendBoxSUN, plaqHolSUNZ4_extendBoxSUN]
      refine plaqHol4D_centerFlip4D_eq hN ii jj U fun h => hMiss (embedPlaqZ4 lo p4) hp
        ⟨h.1, h.2.1, by have := hFit.1; simp [embedSiteZ4]; omega,
          by have := hFit.2.2.2.2.2.2.1; simp [embedSiteZ4]; omega⟩
  rw [← wilsonClusterIntSUNZ4_eq_box_integral hFit β hSub]
  have hInv := (measurePreserving_centerFlipEquiv4D (L := L) N hN ii jj).integral_comp'
    (g := fun U => wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo U) *
      ∏ p ∈ C₀, (plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo U) p) : ℂ))
  have hPhase : ∫ U, wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo (centerFlip4D N hN ii jj U)) *
        (∏ p ∈ C₀, (plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo (centerFlip4D N hN ii jj U)) p) : ℂ))
        ∂(μConfig4D N L) =
      suNCenterPhase N * ∫ U, wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo U) *
        (∏ p ∈ C₀, (plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo U) p) : ℂ)) ∂(μConfig4D N L) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [hW U, Finset.prod_congr rfl fun p hp => congrArg (fun x => (plaqPerturb N β x : ℂ)) (hP U p hp), mul_assoc]
  change _ = _ at hInv
  rw [show (centerFlipEquiv4D N hN ii jj : Config4D N L → Config4D N L) = centerFlip4D N hN ii jj from rfl,
    hPhase] at hInv
  exact (mul_eq_zero.mp (show (suNCenterPhase N - 1) * _ = 0 by linear_combination hInv)).resolve_left
    (sub_ne_zero.mpr (suNCenterPhase_ne_one hN))

/-- **All-`N` (`N ≥ 2`) Minimal-Area Theorem in Ambient `ℤ⁴`:** every nonvanishing boundary cluster
satisfies `R * T ≤ C₀.card`. -/
theorem area_le_card_of_wilsonClusterIntSUNZ4_ne_zero {N : ℕ} (hN : 2 ≤ N) {lo : SiteZ4} {L : Fin 4 → ℕ}
    {v₀ : SiteZ4} {R T : ℕ} (hFit : LoopFitsInBox lo L v₀ R T) (β : ℝ) {C₀ : Finset PlaqZ4}
    (hSub : C₀ ⊆ boxPlaqsZ4 lo L) (hne : wilsonClusterIntSUNZ4 N v₀ R T β C₀ ≠ 0) : R * T ≤ C₀.card := by
  have hHit : ∀ ab : Fin R × Fin T, ∃ p ∈ C₀, p.2 0 = v₀ 0 + (ab.1.1 : ℤ) ∧ p.2 3 = v₀ 3 + (ab.2.1 : ℤ) :=
    fun ⟨i, j⟩ => by
      by_contra hNo; push Not at hNo
      exact hne (wilsonClusterIntSUNZ4_eq_zero_of_missing_fiber hN hFit β hSub i j fun p hp h => hNo p hp h.2.2.1 h.2.2.2)
  let f : Fin R × Fin T → PlaqZ4 := fun ab => Classical.choose (hHit ab)
  have hInj : Set.InjOn f (Finset.univ : Finset (Fin R × Fin T)) := fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hEq => by
    have h1 := (Classical.choose_spec (hHit (i₁, j₁))).2; have h2 := (Classical.choose_spec (hHit (i₂, j₂))).2
    have hEq' : Classical.choose (hHit (i₁, j₁)) = Classical.choose (hHit (i₂, j₂)) := hEq
    rw [hEq'] at h1; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  simpa using Finset.card_le_card_of_injOn f (fun ab _ => (Classical.choose_spec (hHit ab)).1) hInj

/-! ### 3. Exact Ambient `ℤ⁴` Boundary-Cluster / Polymer-Ratio Representation -/

private lemma integral_wilson_prod_factor_suN {N : ℕ} {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T : ℕ}
    (hFit : LoopFitsInBox lo L v₀ R T) (β : ℝ) {S : Finset PlaqZ4} (hSU : S ⊆ boxPlaqsZ4 lo L) :
    ∫ V, wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo V) *
        (∏ p ∈ S, (plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo V) p) : ℂ)) ∂(μConfig4D N L) =
      wilsonClusterIntSUNZ4 N v₀ R T β (bdryCompZ4 (rectLoopEdgesZ4 v₀ R T) S) *
        ∫ V, (∏ p ∈ S \ bdryCompZ4 (rectLoopEdgesZ4 v₀ R T) S,
          (plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo V) p) : ℂ)) ∂(μConfig4D N L) := by
  classical
  set B := rectLoopEdgesZ4 v₀ R T; set C₀ := bdryCompZ4 B S; set S' := S \ C₀
  have hMemBC : ∀ x, x ∈ C₀ ↔ x ∈ S ∧ reachInZ4 B S x := fun x => by unfold C₀ bdryCompZ4; simp
  have hSubBC : C₀ ⊆ S := fun _ hx => (hMemBC _).mp hx |>.1
  have hS'U : S' ⊆ boxPlaqsZ4 lo L := Finset.sdiff_subset.trans hSU
  have hEdgeDisj : Disjoint (B ∪ plaqSetEdgesZ4 C₀) (plaqSetEdgesZ4 S') := Finset.disjoint_left.mpr fun e he1 he2 => by
    rcases Finset.mem_biUnion.mp he2 with ⟨p, hpS', hep⟩; rcases Finset.mem_union.mp he1 with heB | heC
    · exact (Finset.mem_sdiff.mp hpS').2 ((hMemBC p).mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
    · rcases Finset.mem_biUnion.mp heC with ⟨q, hqC, heq⟩; rcases (hMemBC q).mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
      exact (Finset.mem_sdiff.mp hpS').2 ((hMemBC p).mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB, hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, ⟨e, heq, hep⟩⟩⟩)
  let E4 : Finset (Link4D L) := Finset.univ.filter (fun e => embedLinkZ4 lo e ∈ B ∪ plaqSetEdgesZ4 C₀)
  have hSplitU : ∀ V : Config4D N L,
      wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo V) * (∏ p ∈ S, (plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo V) p) : ℂ)) =
      (wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo V) * ∏ p ∈ C₀, (plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo V) p) : ℂ)) *
        ∏ p ∈ S', (plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo V) p) : ℂ) := fun V => by
    rw [← Finset.union_sdiff_of_subset hSubBC, Finset.prod_union disjoint_sdiff_self_right, mul_assoc]
  simp_rw [hSplitU]
  rw [integral_mul_of_disjoint_linkDeps_rclike E4
    (f := fun V => wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo V) * ∏ p ∈ C₀, (plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo V) p) : ℂ))
    (g := fun V => ∏ p ∈ S', (plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo V) p) : ℂ))
    (fun V₁ V₂ hUV => by
      have hExt : ∀ e ∈ B ∪ plaqSetEdgesZ4 C₀, extendBoxSUN lo V₁ e = extendBoxSUN lo V₂ e := fun e he => by
        rcases (Finset.mem_union.mp he).elim (rectLoopEdgesZ4_in_box hFit e) (plaqSetEdgesZ4_in_box (hSubBC.trans hSU) e) with ⟨e4, rfl⟩
        rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]; exact hUV e4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      rw [wilsonLoopSUNZ4_eq_of_eq_on_edges N v₀ R T fun e he => hExt e (Finset.mem_union_left _ he)]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun p hp =>
        congrArg (fun x => (plaqPerturb N β x : ℂ))
          (plaqHolSUNZ4_eq_of_eq_on_edges fun e he => hExt e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)))))
    (fun V₁ V₂ hUV => Finset.prod_congr rfl fun p hp => congrArg (fun x => (plaqPerturb N β x : ℂ)) (by
      rcases Finset.mem_map.mp (hS'U hp) with ⟨p4, _, rfl⟩; rw [plaqHolSUNZ4_extendBoxSUN, plaqHolSUNZ4_extendBoxSUN]
      refine plaqHol4D_eq_of_eq_on_edges fun e he => hUV e fun hMem => Finset.disjoint_left.mp hEdgeDisj
        (Finset.mem_filter.mp hMem).2 (Finset.mem_biUnion.mpr ⟨embedPlaqZ4 lo p4, hp, by
          rw [embedPlaqZ4_edges]; exact Finset.mem_map_of_mem _ he⟩)))]
  rw [wilsonClusterIntSUNZ4_eq_box_integral hFit β (hSubBC.trans hSU)]

private lemma wilsonNumSUNZ4_eq_sum_bdryClusters {N : ℕ} {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T : ℕ}
    (hFit : LoopFitsInBox lo L v₀ R T) (β : ℝ) :
    (∫ V, wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo V) * (boltzmann4D N β V : ℂ) ∂(μConfig4D N L)) =
      ((linkPartition N β : ℝ) : ℂ) ^ (boxPlaqsZ4 lo L).card *
        ∑ C₀ ∈ bdryClustersZ4 (boxPlaqsZ4 lo L) (rectLoopEdgesZ4 v₀ R T),
          wilsonClusterIntSUNZ4 N v₀ R T β C₀ *
            polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β)
              (boxPolymersSU2 lo L \ forbiddenPolymersZ4 (boxPolymersSU2 lo L) (rectLoopEdgesZ4 v₀ R T) C₀) := by
  classical
  set U := boxPlaqsZ4 lo L; set B := rectLoopEdgesZ4 v₀ R T; set Λ := boxPolymersSU2 lo L
  obtain ⟨toΓ, hMemΓ, hLeftΓ, hRightΓ⟩ := componentsZ4_bij U
  have hMemBC : ∀ S x, x ∈ bdryCompZ4 B S ↔ x ∈ S ∧ reachInZ4 B S x := fun S x => by unfold bdryCompZ4; simp
  have hSubBC : ∀ S, bdryCompZ4 B S ⊆ S := fun S _ hx => (hMemBC S _).mp hx |>.1
  simp_rw [show ∀ V : Config4D N L, wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo V) * (boltzmann4D N β V : ℂ) =
      ((linkPartition N β : ℝ) : ℂ) ^ U.card *
        ∑ S ∈ U.powerset, wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo V) *
          ∏ p ∈ S, (plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo V) p) : ℂ) from fun V => by
      rw [boltzmann4D_eq_sum_boxPlaqsZ4_suN N lo L β V, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_sum, mul_left_comm, Finset.mul_sum]
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun S _ => by rw [Complex.ofReal_prod])]
  rw [integral_const_mul, integral_finsetSum U.powerset
    (f := fun S V => wilsonLoopSUNZ4 N v₀ R T (extendBoxSUN lo V) *
      ∏ p ∈ S, (plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo V) p) : ℂ))
    fun S _ => integrable_of_continuous_config4D ((continuous_wilsonLoopSUNZ4_extendBoxSUN lo v₀ R T).mul
      (continuous_finsetProd S fun p _ =>
        Complex.continuous_ofReal.comp ((continuous_plaqPerturb N β).comp (continuous_plaqHolSUNZ4_extendBoxSUN lo p))))]
  refine congrArg (_ * ·) ?_
  have hRHS : ∑ C₀ ∈ bdryClustersZ4 U B, wilsonClusterIntSUNZ4 N v₀ R T β C₀ *
        polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (Λ \ forbiddenPolymersZ4 Λ B C₀) =
      ∑ x ∈ (bdryClustersZ4 U B).sigma (fun C₀ => (Λ \ forbiddenPolymersZ4 Λ B C₀).powerset.filter (IsCompatible incompatSU2Z4)),
        wilsonClusterIntSUNZ4 N v₀ R T β x.1 * ∏ γ ∈ x.2, polymerActivitySUNZ4C N β γ := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun C₀ _ => ?_
    rw [polymerZ, Finset.mul_sum]
  rw [hRHS]
  refine Finset.sum_nbij' (fun S => ⟨bdryCompZ4 B S, toΓ (S \ bdryCompZ4 B S)⟩)
    (fun x => x.1 ∪ x.2.biUnion PolymerSU2Z4.plaqs) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have hS' : S \ bdryCompZ4 B S ∈ U.powerset := Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hS))
    have hM := hMemΓ _ hS'; rw [Finset.mem_filter, Finset.mem_powerset] at hM; rcases hM with ⟨hSub, hComp⟩
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨bdryCompZ4_mem_bdryClusters B (Finset.mem_powerset.mp hS), fun γ hγ => Finset.mem_sdiff.mpr ⟨hSub hγ, fun hF => ?_⟩, hComp⟩
    rcases mem_forbiddenPolymersZ4_iff.mp hF with ⟨_, p, hpγ, hTouch⟩
    have hpS' : p ∈ S \ bdryCompZ4 B S := by rw [← hLeftΓ _ hS']; exact Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩
    rcases hTouch with ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩
    · exact (Finset.mem_sdiff.mp hpS').2 ((hMemBC S p).mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
    · rcases (hMemBC S q).mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
      exact (Finset.mem_sdiff.mp hpS').2 ((hMemBC S p).mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB, hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, sharesLinkZ4_symm hSh⟩⟩)
  · rintro ⟨C₀, Γ⟩ hx; rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hx
    exact Finset.mem_powerset.mpr (Finset.union_subset (mem_bdryClustersZ4_iff.mp hx.1).1
      (Finset.biUnion_subset.mpr fun γ hγ => mem_boxPolymersSU2_iff.mp (Finset.mem_sdiff.mp (hx.2.1 hγ)).1))
  · intro S hS
    rw [hLeftΓ _ (Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hS)))]
    exact Finset.union_sdiff_of_subset (hSubBC S)
  · rintro ⟨C₀, Γ⟩ hx; rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hx; rcases hx with ⟨hC₀, hSub, hComp⟩
    obtain ⟨hBC, hDisj⟩ := bdryCompZ4_union_eq hC₀
      (fun p hp e heB hep => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (Finset.mem_sdiff.mp (hSub hγ)).2 (mem_forbiddenPolymersZ4_iff.mpr ⟨(Finset.mem_sdiff.mp (hSub hγ)).1, p, hpγ, Or.inl ⟨e, heB, hep⟩⟩))
      (fun p hp q hq hSh => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (Finset.mem_sdiff.mp (hSub hγ)).2 (mem_forbiddenPolymersZ4_iff.mpr ⟨(Finset.mem_sdiff.mp (hSub hγ)).1, p, hpγ, Or.inr ⟨q, hq, hSh⟩⟩))
    refine Sigma.ext hBC (heq_of_eq ?_)
    change toΓ ((C₀ ∪ Γ.biUnion PolymerSU2Z4.plaqs) \ bdryCompZ4 B (C₀ ∪ Γ.biUnion PolymerSU2Z4.plaqs)) = Γ
    rw [hBC, Finset.union_sdiff_cancel_left hDisj]
    have hR := hRightΓ Γ (by rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨fun γ hγ => mem_polymersSU2In_iff.mpr (mem_boxPolymersSU2_iff.mp (Finset.mem_sdiff.mp (hSub hγ)).1), hComp⟩)
    exact (congrArg toΓ (by ext p; simp only [Finset.mem_biUnion])).trans hR
  · intro S hS; rw [integral_wilson_prod_factor_suN hFit β (Finset.mem_powerset.mp hS)]
    have hS' : S \ bdryCompZ4 B S ∈ U.powerset := Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hS))
    have hMS' := hMemΓ _ hS'; rw [Finset.mem_filter, Finset.mem_powerset] at hMS'
    have hAct := integral_prod_plaqPerturbSUN_z4 (N := N) lo β hMS'.1 hMS'.2; rw [hLeftΓ _ hS'] at hAct
    have hActC : ∫ V, (∏ p ∈ S \ bdryCompZ4 B S, (plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo V) p) : ℂ)) ∂(μConfig4D N L) =
        ∏ γ ∈ toΓ (S \ bdryCompZ4 B S), polymerActivitySUNZ4C N β γ := by
      rw [show (fun V => ∏ p ∈ S \ bdryCompZ4 B S, (plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo V) p) : ℂ)) =
            fun V => ((∏ p ∈ S \ bdryCompZ4 B S, plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo V) p) : ℝ) : ℂ) from
          funext fun V => (Complex.ofReal_prod _ _).symm,
        show (∫ V, ((∏ p ∈ S \ bdryCompZ4 B S, plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo V) p) : ℝ) : ℂ) ∂(μConfig4D N L)) =
            ((∫ V, (∏ p ∈ S \ bdryCompZ4 B S, plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo V) p)) ∂(μConfig4D N L) : ℝ) : ℂ) from
          integral_ofReal,
        hAct, Complex.ofReal_prod]; rfl
    exact congrArg (_ * ·) hActC

/-- **Exact Ambient `ℤ⁴` Boundary-Cluster / Polymer-Ratio Representation** of `wilsonRectBulkSUN`. -/
theorem wilsonRectBulkSUN_eq_polymer_sum (N : ℕ) {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T : ℕ}
    (hFit : LoopFitsInBox lo L v₀ R T) (β : ℝ) :
    wilsonRectBulkSUN N lo L v₀ R T β = ∑ C₀ ∈ bdryClustersZ4 (boxPlaqsZ4 lo L) (rectLoopEdgesZ4 v₀ R T),
      wilsonClusterIntSUNZ4 N v₀ R T β C₀ *
        (polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β)
          (boxPolymersSU2 lo L \ forbiddenPolymersZ4 (boxPolymersSU2 lo L) (rectLoopEdgesZ4 v₀ R T) C₀) /
        polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (boxPolymersSU2 lo L)) := by
  have hc0ne : ((linkPartition N β : ℝ) : ℂ) ^ (boxPlaqsZ4 lo L).card ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (linkPartition_pos N β).ne')
  rw [wilsonRectBulkSUN, if_pos hFit, wilsonNumSUNZ4_eq_sum_bdryClusters hFit β,
    partitionFn4D_eq_polymerZ_suN_z4 N lo L β, mul_div_mul_left _ _ hc0ne, Finset.sum_div]
  exact Finset.sum_congr rfl fun C₀ _ => mul_div_assoc _ _ _

/-! ### 4. Geometric Boundary-Cluster Tail Bound and `N`-Uniform Volume-Uniform Area Law -/

/-- `N`-uniform and volume-uniform geometric tail bound over boundary clusters of size `≥ d`. -/
theorem bdryClustersZ4_tail_sum_suN_le (N : ℕ) (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T d : ℕ)
    {β : ℝ} (hW : InBulkWindow β) :
    ∑ C₀ ∈ (bdryClustersZ4 (boxPlaqsZ4 lo L) (rectLoopEdgesZ4 v₀ R T)).filter (fun C₀ => d ≤ C₀.card),
      ‖wilsonClusterIntSUNZ4 N v₀ R T β C₀ * (polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β)
        (boxPolymersSU2 lo L \ forbiddenPolymersZ4 (boxPolymersSU2 lo L) (rectLoopEdgesZ4 v₀ R T) C₀) /
        polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (boxPolymersSU2 lo L))‖ ≤
      2 * ((2 : ℝ) ^ 12 * Real.exp 2) ^ (R + T) * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ^ d := by
  classical
  have hβ := hW.1.le; have hSmall3 := kp_small3_of_bulkWindow hW
  have he2β : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)]
  set B := rectLoopEdgesZ4 v₀ R T; set F := B.biUnion incidentPlaqsZ4; set U := boxPlaqsZ4 lo L; set M := U.card
  set u₁ : ℝ := (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1); set P₀ : ℝ := (2 : ℝ) ^ 12 * Real.exp 2
  have hu₁0 : 0 ≤ u₁ := by positivity
  have hu₁Half : u₁ ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have : u₁ ≤ (2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1) := by
      simp only [u₁]; rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    linarith
  have hBcard : B.card ≤ 2 * (R + T) := card_rectLoopEdgesZ4_le v₀ R T
  have hFcard : F.card ≤ 12 * (R + T) :=
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => card_incidentPlaqsZ4_le_six e)).trans (by simp; omega)
  have hSubFC : (bdryClustersZ4 U B).filter (fun C₀ => d ≤ C₀.card) ⊆
      (Finset.Icc d M).biUnion (fun m => frontierClustersZ4 U F m) := fun C₀ hC₀ => by
    rcases Finset.mem_filter.mp hC₀ with ⟨hBC, hd⟩; rcases mem_bdryClustersZ4_iff.mp hBC with ⟨hSubU, hReach⟩
    exact Finset.mem_biUnion.mpr ⟨C₀.card, Finset.mem_Icc.mpr ⟨hd, Finset.card_le_card hSubU⟩,
      mem_frontierClustersZ4_iff.mpr ⟨hSubU, rfl, fun q hq =>
        let ⟨p, hpC, ⟨e, heB, hep⟩, hpq⟩ := hReach q hq
        ⟨p, hpC, Finset.mem_biUnion.mpr ⟨e, heB, mem_incidentPlaqsZ4_of_mem_edges hep⟩, hpq⟩⟩⟩
  have hDisjM : Set.PairwiseDisjoint (Finset.Icc d M : Set ℕ) (fun m => frontierClustersZ4 U F m) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne ((mem_frontierClustersZ4_iff.mp h1).2.1.symm.trans (mem_frontierClustersZ4_iff.mp h2).2.1)
  calc _ ≤ ∑ C₀ ∈ (bdryClustersZ4 U B).filter (fun C₀ => d ≤ C₀.card),
            (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp (2 * ((R + T : ℕ) : ℝ) + (C₀.card : ℝ)) :=
        Finset.sum_le_sum fun C₀ _ => by
          rw [norm_mul]; have hBc : (B.card : ℝ) ≤ 2 * ((R + T : ℕ) : ℝ) := by exact_mod_cast hBcard
          exact mul_le_mul (norm_wilsonClusterIntSUNZ4_le N v₀ R T hβ C₀)
            ((forbidden_ratio_le_exp_suN_z4 N U B C₀ hβ hSmall3).trans (Real.exp_le_exp.mpr (by linarith)))
            (norm_nonneg _) (pow_nonneg he2β.le _)
    _ ≤ ∑ C₀ ∈ (Finset.Icc d M).biUnion (fun m => frontierClustersZ4 U F m),
          (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp (2 * ((R + T : ℕ) : ℝ) + (C₀.card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubFC fun _ _ _ => mul_nonneg (pow_nonneg he2β.le _) (Real.exp_nonneg _)
    _ = ∑ m ∈ Finset.Icc d M, ∑ C₀ ∈ frontierClustersZ4 U F m,
          (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp (2 * ((R + T : ℕ) : ℝ) + (C₀.card : ℝ)) := Finset.sum_biUnion hDisjM
    _ ≤ ∑ m ∈ Finset.Icc d M, P₀ ^ (R + T) * u₁ ^ m := Finset.sum_le_sum fun m _ => by
        calc ∑ C₀ ∈ frontierClustersZ4 U F m, (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp (2 * ((R + T : ℕ) : ℝ) + (C₀.card : ℝ))
            = ((frontierClustersZ4 U F m).card : ℝ) * (Real.exp 2 ^ (R + T) * ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m) := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_congr rfl fun C₀ hC₀ => ?_
              rw [(mem_frontierClustersZ4_iff.mp hC₀).2.1, Real.exp_add, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
                mul_one, mul_comm ((R + T : ℕ) : ℝ) 2]; ring
          _ ≤ (((2 : ℝ) ^ 12) ^ (R + T) * ((2 : ℝ) ^ 20) ^ m) * (Real.exp 2 ^ (R + T) * ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (show (frontierClustersZ4 U F m).card ≤ (2 ^ 12) ^ (R + T) * (2 ^ 20) ^ m by
                rw [← pow_mul]; exact (card_frontierClustersZ4_le U m F).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hFcard)))) (by positivity)
          _ = P₀ ^ (R + T) * u₁ ^ m := by simp only [P₀, u₁]; rw [mul_pow, mul_pow, mul_pow]; ring
    _ = P₀ ^ (R + T) * ∑ m ∈ Finset.Icc d M, u₁ ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ P₀ ^ (R + T) * (u₁ ^ d / (1 - u₁)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le hu₁0 (by linarith) d M) (by positivity)
    _ ≤ 2 * P₀ ^ (R + T) * u₁ ^ d := by
        have h2 : u₁ ^ d / (1 - u₁) ≤ 2 * u₁ ^ d := by rw [div_le_iff₀ (by linarith : 0 < 1 - u₁)]; nlinarith [pow_nonneg hu₁0 d]
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ P₀) (R + T)]

/-- **`N`-Uniform and Volume-Uniform Area Law for Shifted Bulk 4D Pure `SU(N)` Wilson Loops (`N ≥ 2`).** -/
theorem wilsonRectBulkSUN_area_law_uniform {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hW : InBulkWindow β)
    (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ) (hR1 : 1 ≤ R) (hT1 : 1 ≤ T) :
    ‖wilsonRectBulkSUN N lo L v₀ R T β‖ ≤ Real.exp (-suNBulkStringTension β * ((R * T : ℕ) : ℝ)) := by
  classical
  by_cases hFit : LoopFitsInBox lo L v₀ R T
  · have he2β : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)]
    set B := rectLoopEdgesZ4 v₀ R T; set U := boxPlaqsZ4 lo L
    set P₀ : ℝ := (2 : ℝ) ^ 12 * Real.exp 2; set u₁ : ℝ := (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)
    have hP0_ge : 1 ≤ P₀ := by have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2); nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 12 by norm_num]
    let term (C₀ : Finset PlaqZ4) : ℂ := wilsonClusterIntSUNZ4 N v₀ R T β C₀ *
      (polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (boxPolymersSU2 lo L \ forbiddenPolymersZ4 (boxPolymersSU2 lo L) B C₀) /
        polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (boxPolymersSU2 lo L))
    have hFilt : ∑ C₀ ∈ bdryClustersZ4 U B, term C₀ = ∑ C₀ ∈ (bdryClustersZ4 U B).filter (fun C₀ => R * T ≤ C₀.card), term C₀ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun C₀ hC₀ => ?_
      by_cases hA : R * T ≤ C₀.card
      · exact (if_pos hA).symm
      · rw [if_neg hA]
        simp [term, show wilsonClusterIntSUNZ4 N v₀ R T β C₀ = 0 from by
          by_contra hne; exact hA (area_le_card_of_wilsonClusterIntSUNZ4_ne_zero hN hFit β (mem_bdryClustersZ4_iff.mp hC₀).1 hne)]
    have hSumBound : ‖wilsonRectBulkSUN N lo L v₀ R T β‖ ≤ 2 * P₀ ^ (R + T) * u₁ ^ (R * T) := by
      rw [wilsonRectBulkSUN_eq_polymer_sum N hFit β]
      change ‖∑ C₀ ∈ bdryClustersZ4 U B, term C₀‖ ≤ _; rw [hFilt]
      exact (norm_sum_le _ _).trans (bdryClustersZ4_tail_sum_suN_le N lo L v₀ R T (R * T) hW)
    have hqPos : 0 < suNBulkDecayBase β := mul_pos (by positivity) he2β
    have hqEq : 2 * P₀ ^ 2 * u₁ = suNBulkDecayBase β := by
      simp only [P₀, u₁, suNBulkDecayBase]
      rw [mul_pow, ← Real.exp_nat_mul, show (5 : ℝ) = ((2 : ℕ) : ℝ) * 2 + 1 by norm_num, Real.exp_add]; ring
    calc ‖wilsonRectBulkSUN N lo L v₀ R T β‖ ≤ 2 * P₀ ^ (R + T) * u₁ ^ (R * T) := hSumBound
      _ ≤ (2 : ℝ) ^ (R * T) * P₀ ^ (2 * (R * T)) * u₁ ^ (R * T) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_pos hR1 hT1))
            (pow_le_pow_right₀ hP0_ge (by nlinarith)) (by positivity) (by positivity)) (by positivity)
      _ = (suNBulkDecayBase β) ^ (R * T) := by rw [pow_mul P₀ 2 (R * T), ← mul_pow, ← mul_pow, hqEq]
      _ = Real.exp (-suNBulkStringTension β * ((R * T : ℕ) : ℝ)) := by
          unfold suNBulkStringTension; rw [neg_neg, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log hqPos]
  · rw [wilsonRectBulkSUN, if_neg hFit, norm_zero]; exact (Real.exp_pos _).le

end
end EverythingIsALie.LatticeGauge.SUND4Bulk
