/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SU2.D4BulkPolymer

/-!
# Coupled 4D `SU(2)` Bulk Wilson Loops: Exact Polymer-Ratio Expansion and Uniform Area Law

Defines shifted rectangular `(0, 3)` Wilson-loop expectations `wilsonRectBulkSU2 lo L v₀ R T β`
on arbitrary finite integer boxes `[lo, lo + L] ⊂ ℤ⁴` with free boundary conditions, and proves:
1. Local 4D `SU(2)` gauge invariance (`wilsonLoopZ4_extendBox_gauge_invariant`), exact finite-volume
   `ℤ⁴` translation invariance (`wilsonRectBulkSU2_translate`), and the exact single-plaquette
   benchmark `wilsonRectBulkSU2_singlePlaq_exact` (`= charRatio 1 β`).
2. Box-independent ambient boundary-cluster integrals `wilsonClusterIntZ4`, `ℤ₂`-center
   half-hyperplane flip vanishing (`wilsonClusterIntZ4_eq_zero_of_missing_fiber`), and minimal-area
   lower bound `R * T ≤ |C₀|` (`area_le_card_of_wilsonClusterIntZ4_ne_zero`).
3. Exact ambient `ℤ⁴` boundary-cluster / polymer-ratio decomposition
   `wilsonRectBulkSU2_eq_polymer_sum`.
4. Explicit bulk strong-coupling window `InBulkWindow β` (`0 < β` and
   `2⁴⁵ · e⁵ · (e^{2β} - 1) < 1`), two-weight forbidden-polymer sum bound
   `sum_forbiddenPolymersZ4_le`, geometric cluster tail bound `bdryClustersZ4_tail_sum_le`, and
   the volume-uniform area law `|wilsonRectBulkSU2 lo L v₀ R T β| ≤ exp(-su2BulkStringTension β · R · T)`.
-/

namespace EverythingIsALie.LatticeGauge.SU2D4Bulk
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.Z2D4 MeasureTheory
open EverythingIsALie.LatticeGauge.SU2D4Coupled
open EverythingIsALie.LatticeGauge.Z2D4Thermo
  (SiteZ4 LinkZ4 DirPair4 PlaqZ4 stepZ4 unstepZ4 plaqEdgesZ4 card_plaqEdgesZ4
   incidentPlaqsZ4 card_incidentPlaqsZ4_le_six mem_incidentPlaqsZ4_of_mem_edges
   mem_edges_of_mem_incidentPlaqsZ4 sharesLinkZ4 sharesLinkZ4_refl sharesLinkZ4_symm
   plaqNeighborsZ4 mem_plaqNeighborsZ4_iff card_plaqNeighborsZ4_le_twenty
   adjInZ4 IsLinkConnectedZ4 adjInZ4_symm reach_symm
   frontierClustersZ4 mem_frontierClustersZ4_iff card_frontierClustersZ4_le
   geom_sum_Icc_le exp_one_le_four)
noncomputable section

/-! ### 1. Shifted Rectangular `(0, 3)` Wilson Loops, Gauge Invariance, and Translation Invariance -/

/-- Whether the rectangular `(0, 3)` loop `[v₀ 0, v₀ 0 + R] × {v₀ 1} × {v₀ 2} × [v₀ 3, v₀ 3 + T]` fits in `[lo, lo + L]`. -/
def LoopFitsInBox (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ) : Prop :=
  lo 0 ≤ v₀ 0 ∧ v₀ 0 + (R : ℤ) ≤ lo 0 + (L 0 : ℤ) ∧ lo 1 ≤ v₀ 1 ∧ v₀ 1 ≤ lo 1 + (L 1 : ℤ) ∧
  lo 2 ≤ v₀ 2 ∧ v₀ 2 ≤ lo 2 + (L 2 : ℤ) ∧ lo 3 ≤ v₀ 3 ∧ v₀ 3 + (T : ℤ) ≤ lo 3 + (L 3 : ℤ)
instance instDecidableLoopFitsInBox (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ) : Decidable (LoopFitsInBox lo L v₀ R T) := by
  unfold LoopFitsInBox; infer_instance

def site03Z4 (x y z t : ℤ) : SiteZ4 | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => z | ⟨3, _⟩ => t
def rectLink0Z4 (v₀ : SiteZ4) (x : ℕ) (t : ℤ) : LinkZ4 := (0, site03Z4 (v₀ 0 + (x : ℤ)) (v₀ 1) (v₀ 2) t)
def rectLink3Z4 (v₀ : SiteZ4) (x : ℤ) (t : ℕ) : LinkZ4 := (3, site03Z4 x (v₀ 1) (v₀ 2) (v₀ 3 + (t : ℤ)))

def rectLoopHolZ4 (v₀ : SiteZ4) (R T : ℕ) (U : LinkZ4 → CompactSU 2) : CompactSU 2 :=
  prodPath (fun x : Fin R => U (rectLink0Z4 v₀ x.1 (v₀ 3))) * prodPath (fun t : Fin T => U (rectLink3Z4 v₀ (v₀ 0 + (R : ℤ)) t.1)) *
  (prodPath (fun x : Fin R => U (rectLink0Z4 v₀ x.1 (v₀ 3 + (T : ℤ)))))⁻¹ * (prodPath (fun t : Fin T => U (rectLink3Z4 v₀ (v₀ 0) t.1)))⁻¹

def wilsonLoopZ4 (v₀ : SiteZ4) (R T : ℕ) (U : LinkZ4 → CompactSU 2) : ℝ := ((rectLoopHolZ4 v₀ R T U).1.trace).re / 2

def rectLoopEdgesZ4 (v₀ : SiteZ4) (R T : ℕ) : Finset LinkZ4 :=
  ((Finset.univ : Finset (Fin R)).image fun x => rectLink0Z4 v₀ x.1 (v₀ 3)) ∪
  ((Finset.univ : Finset (Fin T)).image fun t => rectLink3Z4 v₀ (v₀ 0 + (R : ℤ)) t.1) ∪
  ((Finset.univ : Finset (Fin R)).image fun x => rectLink0Z4 v₀ x.1 (v₀ 3 + (T : ℤ))) ∪
  ((Finset.univ : Finset (Fin T)).image fun t => rectLink3Z4 v₀ (v₀ 0) t.1)

lemma card_rectLoopEdgesZ4_le (v₀ : SiteZ4) (R T : ℕ) : (rectLoopEdgesZ4 v₀ R T).card ≤ 2 * (R + T) := by
  have hI : ∀ {n : ℕ} (f : Fin n → LinkZ4), ((Finset.univ : Finset (Fin n)).image f).card ≤ n := fun _ => Finset.card_image_le.trans (by simp)
  unfold rectLoopEdgesZ4
  exact (Finset.card_union_le _ _).trans ((Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add (hI _) (hI _))) (hI _))) (hI _)).trans (by omega))

lemma rectLoopEdgesZ4_in_box {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T : ℕ} (hFit : LoopFitsInBox lo L v₀ R T) :
    ∀ e ∈ rectLoopEdgesZ4 v₀ R T, ∃ e4 : Link4D L, embedLinkZ4 lo e4 = e := by
  intro e he; rw [exists_embedLinkZ4_iff]; simp only [rectLoopEdgesZ4, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
  rcases hFit with ⟨h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h⟩
  rcases he with (((⟨x, rfl⟩ | ⟨t, rfl⟩) | ⟨x, rfl⟩) | ⟨t, rfl⟩)
  all_goals exact ⟨fun ρ => by fin_cases ρ <;> simp [rectLink0Z4, rectLink3Z4, site03Z4] <;> omega,
    by simp [rectLink0Z4, rectLink3Z4, site03Z4]; omega⟩

lemma abs_wilsonLoopZ4_le_one (v₀ : SiteZ4) (R T : ℕ) (U : LinkZ4 → CompactSU 2) : |wilsonLoopZ4 v₀ R T U| ≤ 1 := by
  have h1 := abs_su2CharOnGroup_le 1 (rectLoopHolZ4 v₀ R T U); rw [su2CharOnGroup_one] at h1; norm_num at h1
  unfold wilsonLoopZ4; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith

lemma wilsonLoopZ4_eq_of_eq_on_edges (v₀ : SiteZ4) (R T : ℕ) {U V : LinkZ4 → CompactSU 2}
    (h : ∀ e ∈ rectLoopEdgesZ4 v₀ R T, U e = V e) : wilsonLoopZ4 v₀ R T U = wilsonLoopZ4 v₀ R T V := by
  have hHol : rectLoopHolZ4 v₀ R T U = rectLoopHolZ4 v₀ R T V := by
    unfold rectLoopHolZ4
    rw [prodPath_congr fun x => h _ (by simp [rectLoopEdgesZ4]), prodPath_congr fun t => h _ (by simp [rectLoopEdgesZ4]),
      prodPath_congr fun x => h _ (by simp [rectLoopEdgesZ4]), prodPath_congr fun t => h _ (by simp [rectLoopEdgesZ4])]
  unfold wilsonLoopZ4; rw [hHol]

private lemma continuous_wilsonLoopZ4_of_edges {X : Type*} [TopologicalSpace X] {v₀ : SiteZ4} {R T : ℕ}
    (U : X → LinkZ4 → CompactSU 2) (hC : ∀ e ∈ rectLoopEdgesZ4 v₀ R T, Continuous (fun x => U x e)) :
    Continuous (fun x => wilsonLoopZ4 v₀ R T (U x)) := by
  have hHol : Continuous (fun x => rectLoopHolZ4 v₀ R T (U x)) :=
    (((continuous_prodPath fun _ => hC _ (by simp [rectLoopEdgesZ4])).mul
      (continuous_prodPath fun _ => hC _ (by simp [rectLoopEdgesZ4]))).mul
      (continuous_prodPath fun _ => hC _ (by simp [rectLoopEdgesZ4])).inv).mul
      (continuous_prodPath fun _ => hC _ (by simp [rectLoopEdgesZ4])).inv
  rw [show (fun x => wilsonLoopZ4 v₀ R T (U x)) = fun x => su2CharOnGroup 1 (rectLoopHolZ4 v₀ R T (U x)) / 2 from
    funext fun _ => by simp [wilsonLoopZ4, su2CharOnGroup_one]]
  exact ((continuous_su2CharOnGroup 1).comp hHol).div_const 2

lemma continuous_wilsonLoopZ4_extendBox {L : Fin 4 → ℕ} (lo v₀ : SiteZ4) (R T : ℕ) :
    Continuous (fun U : Config4D L => wilsonLoopZ4 v₀ R T (extendBox lo U)) :=
  continuous_wilsonLoopZ4_of_edges _ fun e _ => continuous_extendBox_apply lo e

/-- **Exact local 4D `SU(2)` gauge invariance** of the shifted bulk Wilson loop on `[lo, lo + L]`. -/
theorem wilsonLoopZ4_extendBox_gauge_invariant {L : Fin 4 → ℕ} {lo v₀ : SiteZ4} {R T : ℕ}
    (hFit : LoopFitsInBox lo L v₀ R T) (g : GaugeTransform4D L) (U : Config4D L) :
    wilsonLoopZ4 v₀ R T (extendBox lo (gaugeAct4D g U)) = wilsonLoopZ4 v₀ R T (extendBox lo U) := by
  classical
  let G : SiteZ4 → CompactSU 2 := fun vZ => if h : ∃ v : Site4D L, embedSiteZ4 lo v = vZ then g (Classical.choose h) else 1
  have hG : ∀ v : Site4D L, G (embedSiteZ4 lo v) = g v := fun v => by
    have h : ∃ v' : Site4D L, embedSiteZ4 lo v' = embedSiteZ4 lo v := ⟨v, rfl⟩
    simp only [G, dif_pos h]; rw [embedSiteZ4_injective lo (Classical.choose_spec h)]
  have hEdge : ∀ e ∈ rectLoopEdgesZ4 v₀ R T,
      extendBox lo (gaugeAct4D g U) e = G e.2 * extendBox lo U e * (G (stepZ4 e.2 e.1))⁻¹ := fun e he => by
    rcases rectLoopEdgesZ4_in_box hFit e he with ⟨⟨μ, ⟨v, hμ⟩⟩, rfl⟩
    rw [extendBox_embedLinkZ4, extendBox_embedLinkZ4, gaugeAct4D, embedLinkZ4_eq, hG v, ← embedSiteZ4_stepSite lo v μ hμ, hG]
  have h0 : ∀ (t : ℤ), (∀ x : Fin R, rectLink0Z4 v₀ x.1 t ∈ rectLoopEdgesZ4 v₀ R T) →
      prodPath (fun x : Fin R => extendBox lo (gaugeAct4D g U) (rectLink0Z4 v₀ x.1 t)) =
        G (site03Z4 (v₀ 0) (v₀ 1) (v₀ 2) t) * prodPath (fun x : Fin R => extendBox lo U (rectLink0Z4 v₀ x.1 t)) *
          (G (site03Z4 (v₀ 0 + (R : ℤ)) (v₀ 1) (v₀ 2) t))⁻¹ := fun t ht => by
    let gs : Fin (R + 1) → CompactSU 2 := fun i => G (site03Z4 (v₀ 0 + (i.1 : ℤ)) (v₀ 1) (v₀ 2) t)
    have hStep : ∀ x : Fin R, extendBox lo (gaugeAct4D g U) (rectLink0Z4 v₀ x.1 t) = gs x.castSucc * extendBox lo U (rectLink0Z4 v₀ x.1 t) * (gs x.succ)⁻¹ := fun x => by
      have hS : stepZ4 (site03Z4 (v₀ 0 + (x.1 : ℤ)) (v₀ 1) (v₀ 2) t) 0 = site03Z4 (v₀ 0 + ((x.succ : Fin (R + 1)).1 : ℤ)) (v₀ 1) (v₀ 2) t :=
        funext fun ρ => by fin_cases ρ <;> simp [stepZ4, site03Z4]; ring
      rw [hEdge _ (ht x)]; change G (site03Z4 (v₀ 0 + (x.1 : ℤ)) (v₀ 1) (v₀ 2) t) * _ * (G (stepZ4 (site03Z4 (v₀ 0 + (x.1 : ℤ)) (v₀ 1) (v₀ 2) t) 0))⁻¹ = _; rw [hS]; rfl
    rw [prodPath_congr hStep, prodPath_gauge_telescope gs]; simp [gs]
  have h3 : ∀ (x : ℤ), (∀ t : Fin T, rectLink3Z4 v₀ x t.1 ∈ rectLoopEdgesZ4 v₀ R T) →
      prodPath (fun t : Fin T => extendBox lo (gaugeAct4D g U) (rectLink3Z4 v₀ x t.1)) =
        G (site03Z4 x (v₀ 1) (v₀ 2) (v₀ 3)) * prodPath (fun t : Fin T => extendBox lo U (rectLink3Z4 v₀ x t.1)) *
          (G (site03Z4 x (v₀ 1) (v₀ 2) (v₀ 3 + (T : ℤ))))⁻¹ := fun x hx => by
    let gs : Fin (T + 1) → CompactSU 2 := fun i => G (site03Z4 x (v₀ 1) (v₀ 2) (v₀ 3 + (i.1 : ℤ)))
    have hStep : ∀ t : Fin T, extendBox lo (gaugeAct4D g U) (rectLink3Z4 v₀ x t.1) = gs t.castSucc * extendBox lo U (rectLink3Z4 v₀ x t.1) * (gs t.succ)⁻¹ := fun t => by
      have hS : stepZ4 (site03Z4 x (v₀ 1) (v₀ 2) (v₀ 3 + (t.1 : ℤ))) 3 = site03Z4 x (v₀ 1) (v₀ 2) (v₀ 3 + ((t.succ : Fin (T + 1)).1 : ℤ)) :=
        funext fun ρ => by fin_cases ρ <;> simp [stepZ4, site03Z4]; ring
      rw [hEdge _ (hx t)]; change G (site03Z4 x (v₀ 1) (v₀ 2) (v₀ 3 + (t.1 : ℤ))) * _ * (G (stepZ4 (site03Z4 x (v₀ 1) (v₀ 2) (v₀ 3 + (t.1 : ℤ))) 3))⁻¹ = _; rw [hS]; rfl
    rw [prodPath_congr hStep, prodPath_gauge_telescope gs]; simp [gs]
  have hHol : rectLoopHolZ4 v₀ R T (extendBox lo (gaugeAct4D g U)) =
      G (site03Z4 (v₀ 0) (v₀ 1) (v₀ 2) (v₀ 3)) * rectLoopHolZ4 v₀ R T (extendBox lo U) * (G (site03Z4 (v₀ 0) (v₀ 1) (v₀ 2) (v₀ 3)))⁻¹ := by
    unfold rectLoopHolZ4
    rw [h0 _ (fun _ => by simp [rectLoopEdgesZ4]), h3 _ (fun _ => by simp [rectLoopEdgesZ4]),
      h0 _ (fun _ => by simp [rectLoopEdgesZ4]), h3 _ (fun _ => by simp [rectLoopEdgesZ4])]; group
  unfold wilsonLoopZ4; rw [hHol, ← su2CharOnGroup_one, su2CharOnGroup_conj, su2CharOnGroup_one]

/-- Genuine gauge-theoretic bulk rectangular `(0, 3)` Wilson-loop expectation on `[lo, lo + L] ⊂ ℤ⁴`. -/
def wilsonRectBulkSU2 (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ) (β : ℝ) : ℝ :=
  if LoopFitsInBox lo L v₀ R T then
    (∫ U, wilsonLoopZ4 v₀ R T (extendBox lo U) * boltzmann4D β U ∂(μConfig4D L)) / SU2D4Coupled.partitionFn4D L β
  else 0

/-- **Exact finite-volume `ℤ⁴` translation invariance** of `wilsonRectBulkSU2`. -/
theorem wilsonRectBulkSU2_translate (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ w : SiteZ4) (R T : ℕ) (β : ℝ) :
    wilsonRectBulkSU2 (shiftSiteZ4 w lo) L (shiftSiteZ4 w v₀) R T β = wilsonRectBulkSU2 lo L v₀ R T β := by
  have hFits : LoopFitsInBox (shiftSiteZ4 w lo) L (shiftSiteZ4 w v₀) R T ↔ LoopFitsInBox lo L v₀ R T := by
    unfold LoopFitsInBox shiftSiteZ4; constructor <;> (intro h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
  have hLoop : ∀ U : Config4D L, wilsonLoopZ4 (shiftSiteZ4 w v₀) R T (extendBox (shiftSiteZ4 w lo) U) = wilsonLoopZ4 v₀ R T (extendBox lo U) := fun U => by
    have hL0 : ∀ (x : ℕ) (t : ℤ), rectLink0Z4 (shiftSiteZ4 w v₀) x (t + w 3) = ((rectLink0Z4 v₀ x t).1, shiftSiteZ4 w (rectLink0Z4 v₀ x t).2) := fun x t =>
      Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [rectLink0Z4, site03Z4, shiftSiteZ4]; ring)
    have hL3 : ∀ (x : ℤ) (t : ℕ), rectLink3Z4 (shiftSiteZ4 w v₀) (x + w 0) t = ((rectLink3Z4 v₀ x t).1, shiftSiteZ4 w (rectLink3Z4 v₀ x t).2) := fun x t =>
      Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [rectLink3Z4, site03Z4, shiftSiteZ4]; ring)
    have hHol : rectLoopHolZ4 (shiftSiteZ4 w v₀) R T (extendBox (shiftSiteZ4 w lo) U) = rectLoopHolZ4 v₀ R T (extendBox lo U) := by
      unfold rectLoopHolZ4
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
          (prodPath_congr fun x : Fin R => by rw [show shiftSiteZ4 w v₀ 3 = v₀ 3 + w 3 from rfl, hL0, extendBox_shift])
          (prodPath_congr fun t : Fin T => by rw [show shiftSiteZ4 w v₀ 0 + (R : ℤ) = (v₀ 0 + (R : ℤ)) + w 0 by simp [shiftSiteZ4]; ring, hL3, extendBox_shift]))
        (congrArg Inv.inv (prodPath_congr fun x : Fin R => by rw [show shiftSiteZ4 w v₀ 3 + (T : ℤ) = (v₀ 3 + (T : ℤ)) + w 3 by simp [shiftSiteZ4]; ring, hL0, extendBox_shift])))
        (congrArg Inv.inv (prodPath_congr fun t : Fin T => by rw [show shiftSiteZ4 w v₀ 0 = v₀ 0 + w 0 from rfl, hL3, extendBox_shift]))
    unfold wilsonLoopZ4; rw [hHol]
  unfold wilsonRectBulkSU2; simp only [hFits, hLoop]

/-- Exact single-plaquette benchmark: on `[v₀, v₀ + (1,0,0,1)]`, `wilsonRectBulkSU2 = charRatio 1 β`. -/
theorem wilsonRectBulkSU2_singlePlaq_exact (v₀ : SiteZ4) (β : ℝ) :
    wilsonRectBulkSU2 v₀ singlePlaqBox v₀ 1 1 β = charRatio 1 β := by
  have hFit : LoopFitsInBox v₀ singlePlaqBox v₀ 1 1 := by unfold LoopFitsInBox singlePlaqBox; simp
  have he1 : embedLinkZ4 v₀ (rectLink0 (L := singlePlaqBox) (R := 1) (by decide) 0 0 0 0) = rectLink0Z4 v₀ 0 (v₀ 3) :=
    Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [embedSiteZ4, rectLink0, site03, rectLink0Z4, site03Z4])
  have he2 : embedLinkZ4 v₀ (rectLink3 (L := singlePlaqBox) (T := 1) (by decide) 0 0 ⟨1, by decide⟩ 0) = rectLink3Z4 v₀ (v₀ 0 + 1) 0 :=
    Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [embedSiteZ4, rectLink3, site03, rectLink3Z4, site03Z4])
  have he3 : embedLinkZ4 v₀ (rectLink0 (L := singlePlaqBox) (R := 1) (by decide) 0 0 0 ⟨1, by decide⟩) = rectLink0Z4 v₀ 0 (v₀ 3 + 1) :=
    Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [embedSiteZ4, rectLink0, site03, rectLink0Z4, site03Z4])
  have he4 : embedLinkZ4 v₀ (rectLink3 (L := singlePlaqBox) (T := 1) (by decide) 0 0 0 0) = rectLink3Z4 v₀ (v₀ 0) 0 :=
    Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [embedSiteZ4, rectLink3, site03, rectLink3Z4, site03Z4])
  rw [wilsonRectBulkSU2, if_pos hFit, ← wilsonExpect4D_singlePlaq_eq_charRatio β]
  unfold wilsonExpect4D; refine congrArg (· / SU2D4Coupled.partitionFn4D singlePlaqBox β) (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_))
  have hHol : rectLoopHolZ4 v₀ 1 1 (extendBox v₀ U) = rectLoopHol4D (L := singlePlaqBox) (R := 1) (T := 1) (by decide) (by decide) 0 0 U := by
    unfold rectLoopHolZ4 rectLoopHol4D; simp only [prodPath_one, Fin.val_zero, Nat.cast_one]
    rw [← he1, ← he2, ← he3, ← he4, extendBox_embedLinkZ4, extendBox_embedLinkZ4, extendBox_embedLinkZ4, extendBox_embedLinkZ4]
  dsimp only; rw [show wilsonLoopZ4 v₀ 1 1 (extendBox v₀ U) = wilsonLoop4D (L := singlePlaqBox) (R := 1) (T := 1) (by decide) (by decide) 0 0 U by unfold wilsonLoopZ4 wilsonLoop4D; rw [hHol]]

/-! ### 2. Ambient Boundary-Cluster Integrals and Minimal-Area Vanishing -/

private lemma plaqHolZ4_eq_of_eq_on_edges {p : PlaqZ4} {U V : LinkZ4 → CompactSU 2} (h : ∀ e ∈ plaqEdgesZ4 p, U e = V e) :
    plaqHolZ4 U p = plaqHolZ4 V p := by
  have hm : (p.1.1.1, p.2) ∈ plaqEdgesZ4 p ∧ (p.1.1.2, stepZ4 p.2 p.1.1.1) ∈ plaqEdgesZ4 p ∧
      (p.1.1.1, stepZ4 p.2 p.1.1.2) ∈ plaqEdgesZ4 p ∧ (p.1.1.2, p.2) ∈ plaqEdgesZ4 p := by simp [plaqEdgesZ4]
  simp only [plaqHolZ4, h _ hm.1, h _ hm.2.1, h _ hm.2.2.1, h _ hm.2.2.2]

private lemma plaqSetEdgesZ4_in_box {lo : SiteZ4} {L : Fin 4 → ℕ} {C₀ : Finset PlaqZ4} (hSub : C₀ ⊆ boxPlaqsZ4 lo L) :
    ∀ e ∈ plaqSetEdgesZ4 C₀, ∃ e4 : Link4D L, embedLinkZ4 lo e4 = e := fun e he => by
  rcases Finset.mem_biUnion.mp he with ⟨pZ, hpZ, hepZ⟩; rcases Finset.mem_map.mp (hSub hpZ) with ⟨p4, _, hpEq⟩
  rw [← hpEq, embedPlaqZ4_edges, Finset.mem_map] at hepZ; rcases hepZ with ⟨e4, _, he4⟩; exact ⟨e4, he4⟩

/-- Box-independent ambient `ℤ⁴` Wilson boundary-cluster integral. -/
def wilsonClusterIntZ4 (v₀ : SiteZ4) (R T : ℕ) (β : ℝ) (C₀ : Finset PlaqZ4) : ℝ :=
  ∫ u : { e : LinkZ4 // e ∈ rectLoopEdgesZ4 v₀ R T ∪ plaqSetEdgesZ4 C₀ } → CompactSU 2,
    wilsonLoopZ4 v₀ R T (extendByOne u) * (∏ p ∈ C₀, plaqPerturb β (plaqHolZ4 (extendByOne u) p))
    ∂(Measure.pi fun _ => su2HaarMeasure)

lemma abs_wilsonClusterIntZ4_le (v₀ : SiteZ4) (R T : ℕ) {β : ℝ} (hβ : 0 ≤ β) (C₀ : Finset PlaqZ4) :
    |wilsonClusterIntZ4 v₀ R T β C₀| ≤ (Real.exp (2 * β) - 1) ^ C₀.card := by
  set E := rectLoopEdgesZ4 v₀ R T ∪ plaqSetEdgesZ4 C₀
  have hContW := continuous_wilsonLoopZ4_of_edges (fun u : { e : LinkZ4 // e ∈ E } → CompactSU 2 => extendByOne u) fun e he => by
    rw [show (fun u : { e : LinkZ4 // e ∈ E } → CompactSU 2 => extendByOne u e) = fun u => u ⟨e, Finset.mem_union_left _ he⟩ from funext fun _ => dif_pos (Finset.mem_union_left _ he)]
    exact continuous_apply _
  have hint := integrable_of_continuous_finsetLinks (hContW.mul (continuous_finsetProd C₀ fun p hp =>
    (continuous_plaqPerturb β).comp (continuous_plaqHolZ4_extend ((Finset.subset_biUnion_of_mem plaqEdgesZ4 hp).trans Finset.subset_union_right))))
  calc |wilsonClusterIntZ4 v₀ R T β C₀|
      = ‖∫ u, wilsonLoopZ4 v₀ R T (extendByOne u) * (∏ p ∈ C₀, plaqPerturb β (plaqHolZ4 (extendByOne u) p)) ∂(Measure.pi fun _ : { e : LinkZ4 // e ∈ E } => su2HaarMeasure)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u, ‖wilsonLoopZ4 v₀ R T (extendByOne u) * (∏ p ∈ C₀, plaqPerturb β (plaqHolZ4 (extendByOne u) p))‖ ∂(Measure.pi fun _ : { e : LinkZ4 // e ∈ E } => su2HaarMeasure) := norm_integral_le_integral_norm _
    _ ≤ ∫ _u, (Real.exp (2 * β) - 1) ^ C₀.card ∂(Measure.pi fun _ : { e : LinkZ4 // e ∈ E } => su2HaarMeasure) :=
        integral_mono hint.norm (integrable_const _) fun u => by
          rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
          refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) (abs_wilsonLoopZ4_le_one v₀ R T _)).trans ?_
          rw [← Finset.prod_const]; exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => abs_plaqPerturb_le_exp_two_mul_sub_one hβ _
    _ = (Real.exp (2 * β) - 1) ^ C₀.card := by simp

lemma wilsonClusterIntZ4_eq_box_integral {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T : ℕ}
    (hFit : LoopFitsInBox lo L v₀ R T) (β : ℝ) {C₀ : Finset PlaqZ4} (hSub : C₀ ⊆ boxPlaqsZ4 lo L) :
    ∫ U, wilsonLoopZ4 v₀ R T (extendBox lo U) * (∏ p ∈ C₀, plaqPerturb β (plaqHolZ4 (extendBox lo U) p)) ∂(μConfig4D L) = wilsonClusterIntZ4 v₀ R T β C₀ :=
  integral_config4D_extendBox_eq_finsetLinkZ4 lo (rectLoopEdgesZ4 v₀ R T ∪ plaqSetEdgesZ4 C₀)
    (fun e he => (Finset.mem_union.mp he).elim (rectLoopEdgesZ4_in_box hFit e) (plaqSetEdgesZ4_in_box hSub e))
    (fun U => wilsonLoopZ4 v₀ R T U * ∏ p ∈ C₀, plaqPerturb β (plaqHolZ4 U p)) fun U V hUV => by
      rw [wilsonLoopZ4_eq_of_eq_on_edges v₀ R T fun e he => hUV e (Finset.mem_union_left _ he)]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun p hp => congrArg (plaqPerturb β) (plaqHolZ4_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))))

/-- Exact `ℤ₂`-center fiber vanishing in ambient `ℤ⁴`. -/
theorem wilsonClusterIntZ4_eq_zero_of_missing_fiber {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T : ℕ}
    (hFit : LoopFitsInBox lo L v₀ R T) (β : ℝ) {C₀ : Finset PlaqZ4} (hSub : C₀ ⊆ boxPlaqsZ4 lo L) (i : Fin R) (j : Fin T)
    (hMiss : ∀ p ∈ C₀, ¬ (p.1.1.1 = 0 ∧ p.1.1.2 = 3 ∧ p.2 0 = v₀ 0 + (i.1 : ℤ) ∧ p.2 3 = v₀ 3 + (j.1 : ℤ))) :
    wilsonClusterIntZ4 v₀ R T β C₀ = 0 := by
  set ii : ℕ := (v₀ 0 - lo 0).toNat + i.1; set jj : ℕ := (v₀ 3 - lo 3).toNat + j.1
  have hFlipE : ∀ (U : Config4D L) (e : LinkZ4), (∃ e4 : Link4D L, embedLinkZ4 lo e4 = e) →
      extendBox lo (centerFlip4D ii jj U) e =
        if e.1 = 0 ∧ e.2 0 = v₀ 0 + (i.1 : ℤ) ∧ e.2 3 ≤ v₀ 3 + (j.1 : ℤ) then SU2D4Coupled.su2NegOne * extendBox lo U e else extendBox lo U e := by
    rintro U e ⟨e4, rfl⟩; rw [extendBox_embedLinkZ4, extendBox_embedLinkZ4, centerFlip4D]
    have h0 := hFit.1; have h3 := hFit.2.2.2.2.2.2.1
    have hc : (e4.1 = 0 ∧ (e4.2.1 0).1 = ii ∧ (e4.2.1 3).1 ≤ jj) ↔
        ((embedLinkZ4 lo e4).1 = 0 ∧ (embedLinkZ4 lo e4).2 0 = v₀ 0 + (i.1 : ℤ) ∧ (embedLinkZ4 lo e4).2 3 ≤ v₀ 3 + (j.1 : ℤ)) := by
      simp only [embedLinkZ4_eq, embedSiteZ4]; omega
    by_cases h : e4.1 = 0 ∧ (e4.2.1 0).1 = ii ∧ (e4.2.1 3).1 ≤ jj; (rw [if_pos h, if_pos (hc.mp h)]); (rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))])
  have hW : ∀ U : Config4D L, wilsonLoopZ4 v₀ R T (extendBox lo (centerFlip4D ii jj U)) = -wilsonLoopZ4 v₀ R T (extendBox lo U) := fun U => by
    have hBot : prodPath (fun x : Fin R => extendBox lo (centerFlip4D ii jj U) (rectLink0Z4 v₀ x.1 (v₀ 3))) =
        SU2D4Coupled.su2NegOne * prodPath (fun x : Fin R => extendBox lo U (rectLink0Z4 v₀ x.1 (v₀ 3))) := by
      rw [← prodPath_center_flip su2NegOne_mul_comm i]; refine prodPath_congr fun x => ?_
      rw [hFlipE U _ (rectLoopEdgesZ4_in_box hFit _ (by simp [rectLoopEdgesZ4]))]; simp only [rectLink0Z4, site03Z4, true_and]
      by_cases hx : x = i; (subst hx; simp); simp [show v₀ 0 + (x.1 : ℤ) ≠ v₀ 0 + (i.1 : ℤ) from fun h => hx (Fin.ext (by omega)), hx]
    have hTop : prodPath (fun x : Fin R => extendBox lo (centerFlip4D ii jj U) (rectLink0Z4 v₀ x.1 (v₀ 3 + (T : ℤ)))) =
        prodPath (fun x : Fin R => extendBox lo U (rectLink0Z4 v₀ x.1 (v₀ 3 + (T : ℤ)))) := prodPath_congr fun x => by
      rw [hFlipE U _ (rectLoopEdgesZ4_in_box hFit _ (by simp [rectLoopEdgesZ4]))]; simp [rectLink0Z4, site03Z4, show ¬ v₀ 3 + (T : ℤ) ≤ v₀ 3 + (j.1 : ℤ) by omega]
    have h3 : ∀ (x : ℤ), (∀ t : Fin T, rectLink3Z4 v₀ x t.1 ∈ rectLoopEdgesZ4 v₀ R T) →
        prodPath (fun t : Fin T => extendBox lo (centerFlip4D ii jj U) (rectLink3Z4 v₀ x t.1)) = prodPath (fun t : Fin T => extendBox lo U (rectLink3Z4 v₀ x t.1)) :=
      fun x hx => prodPath_congr fun t => by rw [hFlipE U _ (rectLoopEdgesZ4_in_box hFit _ (hx t))]; simp [rectLink3Z4]
    have hHol : rectLoopHolZ4 v₀ R T (extendBox lo (centerFlip4D ii jj U)) = SU2D4Coupled.su2NegOne * rectLoopHolZ4 v₀ R T (extendBox lo U) := by
      unfold rectLoopHolZ4; rw [hBot, hTop, h3 _ (fun _ => by simp [rectLoopEdgesZ4]), h3 _ (fun _ => by simp [rectLoopEdgesZ4])]; group
    unfold wilsonLoopZ4; rw [hHol, trace_re_su2NegOne_mul, neg_div]
  have hP : ∀ U : Config4D L, ∀ p ∈ C₀, plaqHolZ4 (extendBox lo (centerFlip4D ii jj U)) p = plaqHolZ4 (extendBox lo U) p := fun U p hp => by
    rcases Finset.mem_map.mp (hSub hp) with ⟨p4, _, rfl⟩; rw [plaqHolZ4_extendBox, plaqHolZ4_extendBox]
    refine plaqHol4D_centerFlip4D_eq ii jj U fun h => hMiss (embedPlaqZ4 lo p4) hp
      ⟨h.1, h.2.1, by have := hFit.1; simp [embedSiteZ4]; omega, by have := hFit.2.2.2.2.2.2.1; simp [embedSiteZ4]; omega⟩
  rw [← wilsonClusterIntZ4_eq_box_integral hFit β hSub]
  have hInv := (measurePreserving_centerFlipEquiv4D (L := L) ii jj).integral_comp'
    (g := fun U => wilsonLoopZ4 v₀ R T (extendBox lo U) * ∏ p ∈ C₀, plaqPerturb β (plaqHolZ4 (extendBox lo U) p))
  have hNeg : ∫ U, wilsonLoopZ4 v₀ R T (extendBox lo (centerFlip4D ii jj U)) * (∏ p ∈ C₀, plaqPerturb β (plaqHolZ4 (extendBox lo (centerFlip4D ii jj U)) p)) ∂(μConfig4D L) =
      -(∫ U, wilsonLoopZ4 v₀ R T (extendBox lo U) * (∏ p ∈ C₀, plaqPerturb β (plaqHolZ4 (extendBox lo U) p)) ∂(μConfig4D L)) := by
    rw [← integral_neg]; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; rw [hW U, Finset.prod_congr rfl fun p hp => congrArg (plaqPerturb β) (hP U p hp), neg_mul]
  change _ = _ at hInv; rw [show (centerFlipEquiv4D ii jj : Config4D L → Config4D L) = centerFlip4D ii jj from rfl, hNeg] at hInv; linarith

theorem area_le_card_of_wilsonClusterIntZ4_ne_zero {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T : ℕ}
    (hFit : LoopFitsInBox lo L v₀ R T) (β : ℝ) {C₀ : Finset PlaqZ4} (hSub : C₀ ⊆ boxPlaqsZ4 lo L)
    (hne : wilsonClusterIntZ4 v₀ R T β C₀ ≠ 0) : R * T ≤ C₀.card := by
  have hHit : ∀ ab : Fin R × Fin T, ∃ p ∈ C₀, p.2 0 = v₀ 0 + (ab.1.1 : ℤ) ∧ p.2 3 = v₀ 3 + (ab.2.1 : ℤ) := fun ⟨i, j⟩ => by
    by_contra hNo; push Not at hNo
    exact hne (wilsonClusterIntZ4_eq_zero_of_missing_fiber hFit β hSub i j fun p hp h => hNo p hp h.2.2.1 h.2.2.2)
  let f : Fin R × Fin T → PlaqZ4 := fun ab => Classical.choose (hHit ab)
  have hInj : Set.InjOn f (Finset.univ : Finset (Fin R × Fin T)) := fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hEq => by
    have h1 := (Classical.choose_spec (hHit (i₁, j₁))).2; have h2 := (Classical.choose_spec (hHit (i₂, j₂))).2
    have hEq' : Classical.choose (hHit (i₁, j₁)) = Classical.choose (hHit (i₂, j₂)) := hEq
    rw [hEq'] at h1; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  simpa using Finset.card_le_card_of_injOn f (fun ab _ => (Classical.choose_spec (hHit ab)).1) hInj

/-! ### 3. Exact Ambient `ℤ⁴` Boundary-Cluster / Polymer-Ratio Representation -/

def reachInZ4 (B : Finset LinkZ4) (S : Finset PlaqZ4) (q : PlaqZ4) : Prop :=
  ∃ p ∈ S, (∃ e ∈ B, e ∈ plaqEdgesZ4 p) ∧ Relation.ReflTransGen (adjInZ4 S) p q
def bdryClustersZ4 (U : Finset PlaqZ4) (B : Finset LinkZ4) : Finset (Finset PlaqZ4) := by
  classical exact U.powerset.filter (fun C₀ => ∀ q ∈ C₀, reachInZ4 B C₀ q)
def forbiddenPolymersZ4 (Λ : Finset PolymerSU2Z4) (B : Finset LinkZ4) (C₀ : Finset PlaqZ4) : Finset PolymerSU2Z4 := by
  classical exact Λ.filter (fun γ => ∃ p ∈ γ.plaqs, (∃ e ∈ B, e ∈ plaqEdgesZ4 p) ∨ ∃ q ∈ C₀, sharesLinkZ4 p q)

lemma mem_bdryClustersZ4_iff {U : Finset PlaqZ4} {B : Finset LinkZ4} {C₀ : Finset PlaqZ4} :
    C₀ ∈ bdryClustersZ4 U B ↔ C₀ ⊆ U ∧ ∀ q ∈ C₀, reachInZ4 B C₀ q := by classical simp [bdryClustersZ4]
lemma mem_forbiddenPolymersZ4_iff {Λ : Finset PolymerSU2Z4} {B : Finset LinkZ4} {C₀ : Finset PlaqZ4} {γ : PolymerSU2Z4} :
    γ ∈ forbiddenPolymersZ4 Λ B C₀ ↔ γ ∈ Λ ∧ ∃ p ∈ γ.plaqs, (∃ e ∈ B, e ∈ plaqEdgesZ4 p) ∨ ∃ q ∈ C₀, sharesLinkZ4 p q := by
  classical simp [forbiddenPolymersZ4]
lemma forbiddenPolymersZ4_subset (Λ : Finset PolymerSU2Z4) (B : Finset LinkZ4) (C₀ : Finset PlaqZ4) :
    forbiddenPolymersZ4 Λ B C₀ ⊆ Λ := fun _ h => (mem_forbiddenPolymersZ4_iff.mp h).1

private def bdryCompZ4 (B : Finset LinkZ4) (S : Finset PlaqZ4) : Finset PlaqZ4 := by
  classical exact S.filter (fun q => reachInZ4 B S q)

private lemma bdryCompZ4_mem_bdryClusters {U S : Finset PlaqZ4} (B : Finset LinkZ4) (hS : S ⊆ U) :
    bdryCompZ4 B S ∈ bdryClustersZ4 U B := by
  classical
  refine mem_bdryClustersZ4_iff.mpr ⟨(by unfold bdryCompZ4; exact (Finset.filter_subset _ S).trans hS), fun q hq => ?_⟩
  have hq' : q ∈ S ∧ reachInZ4 B S q := by unfold bdryCompZ4 at hq; simpa using hq
  rcases hq'.2 with ⟨r, hrS, hrB, hrq⟩; clear hq hq'
  refine ⟨r, by unfold bdryCompZ4; exact Finset.mem_filter.mpr ⟨hrS, r, hrS, hrB, .refl⟩, hrB, ?_⟩
  induction hrq with
  | refl => exact .refl
  | @tail a b hra hab ih =>
    exact ih.tail ⟨by unfold bdryCompZ4; exact Finset.mem_filter.mpr ⟨hab.1, r, hrS, hrB, hra⟩,
      by unfold bdryCompZ4; exact Finset.mem_filter.mpr ⟨hab.2.1, r, hrS, hrB, hra.tail hab⟩, hab.2.2⟩

private lemma bdryCompZ4_union_eq {U C₀ S' : Finset PlaqZ4} {B : Finset LinkZ4}
    (hC₀ : C₀ ∈ bdryClustersZ4 U B) (hNoB : ∀ p ∈ S', ∀ e ∈ B, e ∉ plaqEdgesZ4 p)
    (hNoC : ∀ p ∈ S', ∀ q ∈ C₀, ¬ sharesLinkZ4 p q) :
    bdryCompZ4 B (C₀ ∪ S') = C₀ ∧ Disjoint C₀ S' := by
  classical
  refine ⟨?_, Finset.disjoint_left.mpr fun p hpC hpS => hNoC p hpS p hpC (sharesLinkZ4_refl p)⟩
  ext q; unfold bdryCompZ4; rw [Finset.mem_filter]; constructor
  · rintro ⟨hqU, r, hrU, ⟨e, heB, her⟩, hrq⟩; clear hqU
    have hrC : r ∈ C₀ := (Finset.mem_union.mp hrU).resolve_right fun hrS => hNoB r hrS e heB her
    induction hrq with
    | refl => exact hrC
    | @tail a b _ hab ih => exact (Finset.mem_union.mp hab.2.1).resolve_right fun hbS => hNoC b hbS a ih (sharesLinkZ4_symm hab.2.2)
  · intro hqC; refine ⟨Finset.mem_union_left _ hqC, ?_⟩
    rcases (mem_bdryClustersZ4_iff.mp hC₀).2 q hqC with ⟨r, hrC, hrB, hrq⟩; clear hqC
    refine ⟨r, Finset.mem_union_left _ hrC, hrB, ?_⟩
    induction hrq with | refl => exact .refl | @tail a b _ hab ih => exact ih.tail ⟨Finset.mem_union_left _ hab.1, Finset.mem_union_left _ hab.2.1, hab.2.2⟩

private lemma integral_wilson_prod_factor {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T : ℕ}
    (hFit : LoopFitsInBox lo L v₀ R T) (β : ℝ) {S : Finset PlaqZ4} (hSU : S ⊆ boxPlaqsZ4 lo L) :
    ∫ V, wilsonLoopZ4 v₀ R T (extendBox lo V) * (∏ p ∈ S, plaqPerturb β (plaqHolZ4 (extendBox lo V) p)) ∂(μConfig4D L) =
      wilsonClusterIntZ4 v₀ R T β (bdryCompZ4 (rectLoopEdgesZ4 v₀ R T) S) *
        ∫ V, (∏ p ∈ S \ bdryCompZ4 (rectLoopEdgesZ4 v₀ R T) S, plaqPerturb β (plaqHolZ4 (extendBox lo V) p)) ∂(μConfig4D L) := by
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
  have hSplitU : ∀ V : Config4D L, wilsonLoopZ4 v₀ R T (extendBox lo V) * (∏ p ∈ S, plaqPerturb β (plaqHolZ4 (extendBox lo V) p)) =
      (wilsonLoopZ4 v₀ R T (extendBox lo V) * ∏ p ∈ C₀, plaqPerturb β (plaqHolZ4 (extendBox lo V) p)) *
        ∏ p ∈ S', plaqPerturb β (plaqHolZ4 (extendBox lo V) p) := fun V => by rw [← Finset.union_sdiff_of_subset hSubBC, Finset.prod_union disjoint_sdiff_self_right, mul_assoc]
  simp_rw [hSplitU]
  rw [integral_mul_of_disjoint_linkDeps E4
    (f := fun V => wilsonLoopZ4 v₀ R T (extendBox lo V) * ∏ p ∈ C₀, plaqPerturb β (plaqHolZ4 (extendBox lo V) p))
    (g := fun V => ∏ p ∈ S', plaqPerturb β (plaqHolZ4 (extendBox lo V) p))
    (fun V₁ V₂ hUV => by
      have hExt : ∀ e ∈ B ∪ plaqSetEdgesZ4 C₀, extendBox lo V₁ e = extendBox lo V₂ e := fun e he => by
        rcases (Finset.mem_union.mp he).elim (rectLoopEdgesZ4_in_box hFit e) (plaqSetEdgesZ4_in_box (hSubBC.trans hSU) e) with ⟨e4, rfl⟩
        rw [extendBox_embedLinkZ4, extendBox_embedLinkZ4]; exact hUV e4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      rw [wilsonLoopZ4_eq_of_eq_on_edges v₀ R T fun e he => hExt e (Finset.mem_union_left _ he)]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun p hp => congrArg (plaqPerturb β) (plaqHolZ4_eq_of_eq_on_edges fun e he => hExt e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)))))
    (fun V₁ V₂ hUV => Finset.prod_congr rfl fun p hp => congrArg (plaqPerturb β) (by
      rcases Finset.mem_map.mp (hS'U hp) with ⟨p4, _, rfl⟩; rw [plaqHolZ4_extendBox, plaqHolZ4_extendBox]
      refine plaqHol4D_eq_of_eq_on_edges fun e he => hUV e fun hMem => Finset.disjoint_left.mp hEdgeDisj
        (Finset.mem_filter.mp hMem).2 (Finset.mem_biUnion.mpr ⟨embedPlaqZ4 lo p4, hp, by rw [embedPlaqZ4_edges]; exact Finset.mem_map_of_mem _ he⟩)))]
  rw [wilsonClusterIntZ4_eq_box_integral hFit β (hSubBC.trans hSU)]

private lemma boltzmann4D_eq_sum_boxPlaqsZ4 (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ) (V : Config4D L) :
    boltzmann4D β V = (plaqCharCoeff 0 β) ^ (boxPlaqsZ4 lo L).card *
      ∑ S ∈ (boxPlaqsZ4 lo L).powerset, ∏ p ∈ S, plaqPerturb β (plaqHolZ4 (extendBox lo V) p) := by
  rw [boltzmann4D_eq_charCoeff_mul_sum, ← card_boxPlaqsZ4 lo L]; refine congrArg (_ * ·) ?_
  refine Finset.sum_bij (fun S _ => S.map (embedPlaqZ4 lo)) (fun _ _ => Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ _)))
    (fun _ _ _ _ h => Finset.map_injective (embedPlaqZ4 lo) h)
    (fun SZ hSZ => ⟨Finset.univ.filter (fun p => embedPlaqZ4 lo p ∈ SZ), Finset.mem_powerset.mpr (Finset.subset_univ _), by
      ext q; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨p, hp, hEq⟩ => hEq ▸ hp, fun hq => by rcases Finset.mem_map.mp (Finset.mem_powerset.mp hSZ hq) with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩⟩)
    (fun S _ => by rw [Finset.prod_map]; exact Finset.prod_congr rfl fun p _ => congrArg (plaqPerturb β) (plaqHolZ4_extendBox lo V p).symm)

private lemma wilsonNumZ4_eq_sum_bdryClusters {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T : ℕ}
    (hFit : LoopFitsInBox lo L v₀ R T) (β : ℝ) :
    (∫ V, wilsonLoopZ4 v₀ R T (extendBox lo V) * boltzmann4D β V ∂(μConfig4D L)) = (plaqCharCoeff 0 β) ^ (boxPlaqsZ4 lo L).card *
      ∑ C₀ ∈ bdryClustersZ4 (boxPlaqsZ4 lo L) (rectLoopEdgesZ4 v₀ R T), wilsonClusterIntZ4 v₀ R T β C₀ *
        ∑ Γ ∈ (boxPolymersSU2 lo L \ forbiddenPolymersZ4 (boxPolymersSU2 lo L) (rectLoopEdgesZ4 v₀ R T) C₀).powerset.filter (IsCompatible incompatSU2Z4),
          ∏ γ ∈ Γ, polymerActivityZ4 β γ.plaqs := by
  set U := boxPlaqsZ4 lo L; set B := rectLoopEdgesZ4 v₀ R T; set Λ := boxPolymersSU2 lo L
  obtain ⟨toΓ, hMemΓ, hLeftΓ, hRightΓ⟩ := componentsZ4_bij U
  have hMemBC : ∀ S x, x ∈ bdryCompZ4 B S ↔ x ∈ S ∧ reachInZ4 B S x := fun S x => by classical unfold bdryCompZ4; simp
  have hSubBC : ∀ S, bdryCompZ4 B S ⊆ S := fun S _ hx => (hMemBC S _).mp hx |>.1
  simp_rw [show ∀ V : Config4D L, wilsonLoopZ4 v₀ R T (extendBox lo V) * boltzmann4D β V = (plaqCharCoeff 0 β) ^ U.card *
      ∑ S ∈ U.powerset, wilsonLoopZ4 v₀ R T (extendBox lo V) * ∏ p ∈ S, plaqPerturb β (plaqHolZ4 (extendBox lo V) p) from
    fun V => by rw [boltzmann4D_eq_sum_boxPlaqsZ4 lo L β V, mul_left_comm, Finset.mul_sum]]
  rw [integral_const_mul, integral_finsetSum U.powerset
    (f := fun S V => wilsonLoopZ4 v₀ R T (extendBox lo V) * ∏ p ∈ S, plaqPerturb β (plaqHolZ4 (extendBox lo V) p))
    fun S _ => integrable_of_continuous_config4D ((continuous_wilsonLoopZ4_extendBox lo v₀ R T).mul
      (continuous_finsetProd S fun p _ => (continuous_plaqPerturb β).comp (continuous_plaqHolZ4_extendBox lo p)))]
  refine congrArg (_ * ·) ?_; simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma (s := bdryClustersZ4 U B) (t := fun C₀ => (Λ \ forbiddenPolymersZ4 Λ B C₀).powerset.filter (IsCompatible incompatSU2Z4))
    (f := fun x => wilsonClusterIntZ4 v₀ R T β x.1 * ∏ γ ∈ x.2, polymerActivityZ4 β γ.plaqs)]
  refine Finset.sum_nbij' (fun S => ⟨bdryCompZ4 B S, toΓ (S \ bdryCompZ4 B S)⟩) (fun x => x.1 ∪ x.2.biUnion PolymerSU2Z4.plaqs) ?_ ?_ ?_ ?_ ?_
  · intro S hS; have hS' : S \ bdryCompZ4 B S ∈ U.powerset := Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hS))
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
  · intro S hS; rw [hLeftΓ _ (Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hS)))]; exact Finset.union_sdiff_of_subset (hSubBC S)
  · rintro ⟨C₀, Γ⟩ hx; rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hx; rcases hx with ⟨hC₀, hSub, hComp⟩
    obtain ⟨hBC, hDisj⟩ := bdryCompZ4_union_eq hC₀
      (fun p hp e heB hep => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (Finset.mem_sdiff.mp (hSub hγ)).2 (mem_forbiddenPolymersZ4_iff.mpr ⟨(Finset.mem_sdiff.mp (hSub hγ)).1, p, hpγ, Or.inl ⟨e, heB, hep⟩⟩))
      (fun p hp q hq hSh => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (Finset.mem_sdiff.mp (hSub hγ)).2 (mem_forbiddenPolymersZ4_iff.mpr ⟨(Finset.mem_sdiff.mp (hSub hγ)).1, p, hpγ, Or.inr ⟨q, hq, hSh⟩⟩))
    refine Sigma.ext hBC (heq_of_eq ?_); change toΓ ((C₀ ∪ Γ.biUnion PolymerSU2Z4.plaqs) \ bdryCompZ4 B (C₀ ∪ Γ.biUnion PolymerSU2Z4.plaqs)) = Γ
    rw [hBC, Finset.union_sdiff_cancel_left hDisj]
    have hR := hRightΓ Γ (by rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨fun γ hγ => mem_polymersSU2In_iff.mpr (mem_boxPolymersSU2_iff.mp (Finset.mem_sdiff.mp (hSub hγ)).1), hComp⟩)
    exact (congrArg toΓ (by ext p; simp only [Finset.mem_biUnion])).trans hR
  · intro S hS; rw [integral_wilson_prod_factor hFit β (Finset.mem_powerset.mp hS)]
    have hS' : S \ bdryCompZ4 B S ∈ U.powerset := Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hS))
    have hMS' := hMemΓ _ hS'; rw [Finset.mem_filter, Finset.mem_powerset] at hMS'
    have hAct := integral_prod_plaqPerturb_z4 lo β hMS'.1 hMS'.2; rw [hLeftΓ _ hS'] at hAct; exact congrArg (_ * ·) hAct

/-- **Exact Ambient `ℤ⁴` Boundary-Cluster / Polymer-Ratio Representation** of `wilsonRectBulkSU2`. -/
theorem wilsonRectBulkSU2_eq_polymer_sum {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T : ℕ}
    (hFit : LoopFitsInBox lo L v₀ R T) (β : ℝ) :
    ((wilsonRectBulkSU2 lo L v₀ R T β : ℝ) : ℂ) = ∑ C₀ ∈ bdryClustersZ4 (boxPlaqsZ4 lo L) (rectLoopEdgesZ4 v₀ R T),
      (wilsonClusterIntZ4 v₀ R T β C₀ : ℂ) * (polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β)
        (boxPolymersSU2 lo L \ forbiddenPolymersZ4 (boxPolymersSU2 lo L) (rectLoopEdgesZ4 v₀ R T) C₀) /
        polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (boxPolymersSU2 lo L)) := by
  set U := boxPlaqsZ4 lo L; set B := rectLoopEdgesZ4 v₀ R T; set Λ := boxPolymersSU2 lo L
  have hc0ne : ((plaqCharCoeff 0 β : ℝ) : ℂ) ^ U.card ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (plaqCharCoeff_zero_pos β).ne')
  have hNumC : ((∫ V, wilsonLoopZ4 v₀ R T (extendBox lo V) * boltzmann4D β V ∂(μConfig4D L) : ℝ) : ℂ) = ((plaqCharCoeff 0 β : ℝ) : ℂ) ^ U.card *
      ∑ C₀ ∈ bdryClustersZ4 U B, (wilsonClusterIntZ4 v₀ R T β C₀ : ℂ) * polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (Λ \ forbiddenPolymersZ4 Λ B C₀) := by
    rw [wilsonNumZ4_eq_sum_bdryClusters hFit β, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun C₀ _ => ?_)
    rw [Complex.ofReal_mul, Complex.ofReal_sum, polymerZ]
    refine congrArg (_ * ·) (Finset.sum_congr (by ext Γ; simp only [Finset.mem_filter]; rfl) fun Γ _ => ?_); rw [Complex.ofReal_prod]; rfl
  rw [wilsonRectBulkSU2, if_pos hFit, Complex.ofReal_div, hNumC, partitionFn4D_eq_polymerZ_z4 lo L β, mul_div_mul_left _ _ hc0ne, Finset.sum_div]
  exact Finset.sum_congr rfl fun C₀ _ => mul_div_assoc _ _ _

/-! ### 4. Strong-Coupling Bulk Window, Forbidden-Sum Bound, Tail Bound, and Area Law -/

def su2BulkDecayBase (β : ℝ) : ℝ := (2 : ℝ) ^ 45 * Real.exp 5 * (Real.exp (2 * β) - 1)
def su2BulkStringTension (β : ℝ) : ℝ := -Real.log (su2BulkDecayBase β)
def InBulkWindow (β : ℝ) : Prop := 0 < β ∧ su2BulkDecayBase β < 1

lemma su2BulkStringTension_pos {β : ℝ} (hW : InBulkWindow β) : 0 < su2BulkStringTension β := by
  have hpos : 0 < su2BulkDecayBase β := mul_pos (by positivity) (by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)])
  unfold su2BulkStringTension; linarith [Real.log_neg hpos hW.2]

lemma kp_small3_of_bulkWindow {β : ℝ} (hW : InBulkWindow β) : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1 := by
  have he2β : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)]
  have hExp2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hq : ((2 : ℝ) ^ 25 * Real.exp 2) * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) < 1 :=
    (show su2BulkDecayBase β = ((2 : ℝ) ^ 25 * Real.exp 2) * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) by
      unfold su2BulkDecayBase; rw [show (5 : ℝ) = 2 + 3 by norm_num, Real.exp_add]; ring) ▸ hW.2
  have h84 : (84 : ℝ) ≤ (2 : ℝ) ^ 25 * Real.exp 2 := by nlinarith [show (84 : ℝ) ≤ (2 : ℝ) ^ 25 by norm_num]
  nlinarith [mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20 * Real.exp 3) he2β]

theorem sum_forbiddenPolymersZ4_le (U : Finset PlaqZ4) (B : Finset LinkZ4) (C₀ : Finset PlaqZ4) {β : ℝ}
    (hβ : 0 ≤ β) (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) :
    ∑ γ ∈ forbiddenPolymersZ4 (polymersSU2In U) B C₀, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ + bSU2 γ) ≤ (B.card : ℝ) + (C₀.card : ℝ) := by
  classical
  set f : PolymerSU2Z4 → ℝ := fun γ => ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ + bSU2 γ)
  have hnn : ∀ γ, 0 ≤ f γ := fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  let touchE : LinkZ4 → Finset PolymerSU2Z4 := fun e => (polymersSU2In U).filter (fun γ => ∃ p ∈ γ.plaqs, e ∈ plaqEdgesZ4 p)
  have hSingle : ∀ q, ∑ γ ∈ plaqTouchingPolymersSU2 (polymersSU2In U) q, f γ ≤ 1 := fun q => (sum_plaqTouchingPolymersSU2_le U q hβ hSmall3).trans hSmall3
  have hTouchE : ∀ e, ∑ γ ∈ touchE e, f γ ≤ 1 := fun e => by
    by_cases hEmp : (touchE e).Nonempty
    · obtain ⟨γ₀, hγ₀⟩ := hEmp; obtain ⟨p₀, _, hep₀⟩ := (Finset.mem_filter.mp hγ₀).2
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun γ hγ => by
        rcases Finset.mem_filter.mp hγ with ⟨hIn, p, hpγ, hep⟩; exact Finset.mem_filter.mpr ⟨hIn, p, hpγ, ⟨e, hep₀, hep⟩⟩) fun γ _ _ => hnn γ).trans (hSingle p₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.sum_empty]; norm_num
  have hCover : forbiddenPolymersZ4 (polymersSU2In U) B C₀ ⊆ B.biUnion touchE ∪ C₀.biUnion (fun q => plaqTouchingPolymersSU2 (polymersSU2In U) q) := fun γ hγ => by
    rcases mem_forbiddenPolymersZ4_iff.mp hγ with ⟨hIn, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heB, Finset.mem_filter.mpr ⟨hIn, p, hpγ, hep⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqC, Finset.mem_filter.mpr ⟨hIn, p, hpγ, sharesLinkZ4_symm hSh⟩⟩)
  have hUI := Finset.sum_union_inter (s₁ := B.biUnion touchE) (s₂ := C₀.biUnion fun q => plaqTouchingPolymersSU2 (polymersSU2In U) q) (f := f)
  have h0 : 0 ≤ ∑ γ ∈ B.biUnion touchE ∩ C₀.biUnion (fun q => plaqTouchingPolymersSU2 (polymersSU2In U) q), f γ := Finset.sum_nonneg fun γ _ => hnn γ
  have hB : ∑ γ ∈ B.biUnion touchE, f γ ≤ (B.card : ℝ) := (SU2D4Coupled.sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun e _ => hTouchE e).trans (by simp))
  have hC : ∑ γ ∈ C₀.biUnion (fun q => plaqTouchingPolymersSU2 (polymersSU2In U) q), f γ ≤ (C₀.card : ℝ) := (SU2D4Coupled.sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun q _ => hSingle q).trans (by simp))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hCover fun γ _ _ => hnn γ).trans (by linarith)

theorem forbidden_ratio_le_exp_z4 (U : Finset PlaqZ4) (B : Finset LinkZ4) (C₀ : Finset PlaqZ4) {β : ℝ}
    (hβ : 0 ≤ β) (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) :
    ‖polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (polymersSU2In U \ forbiddenPolymersZ4 (polymersSU2In U) B C₀) /
      polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (polymersSU2In U)‖ ≤ Real.exp ((B.card : ℝ) + (C₀.card : ℝ)) :=
  (polymerZ_sdiff_ratio_le incompatSU2Z4_refl incompatSU2Z4_symm (koteckyPreissDecayCond_su2_z4 U hβ hSmall3).toKoteckyPreissCond
    (forbiddenPolymersZ4_subset (polymersSU2In U) B C₀)).trans (Real.exp_le_exp.mpr ((Finset.sum_le_sum fun γ _ =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold bSU2; linarith [Nat.cast_nonneg (α := ℝ) γ.plaqs.card])) (norm_nonneg _)).trans
        (sum_forbiddenPolymersZ4_le U B C₀ hβ hSmall3)))

/-- Uniform geometric tail bound over boundary clusters of size `≥ d`. -/
theorem bdryClustersZ4_tail_sum_le (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T d : ℕ) {β : ℝ} (hW : InBulkWindow β) :
    ∑ C₀ ∈ (bdryClustersZ4 (boxPlaqsZ4 lo L) (rectLoopEdgesZ4 v₀ R T)).filter (fun C₀ => d ≤ C₀.card),
      ‖(wilsonClusterIntZ4 v₀ R T β C₀ : ℂ) * (polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β)
        (boxPolymersSU2 lo L \ forbiddenPolymersZ4 (boxPolymersSU2 lo L) (rectLoopEdgesZ4 v₀ R T) C₀) /
        polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (boxPolymersSU2 lo L))‖ ≤
      2 * ((2 : ℝ) ^ 12 * Real.exp 2) ^ (R + T) * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ^ d := by
  classical
  have hβ := hW.1.le; have hSmall3 := kp_small3_of_bulkWindow hW
  have he2β : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)]
  set B := rectLoopEdgesZ4 v₀ R T; set F := B.biUnion incidentPlaqsZ4; set U := boxPlaqsZ4 lo L; set N := U.card
  set u₁ : ℝ := (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1); set P₀ : ℝ := (2 : ℝ) ^ 12 * Real.exp 2
  have hu₁0 : 0 ≤ u₁ := by positivity
  have hu₁Half : u₁ ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have : u₁ ≤ (2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1) := by simp only [u₁]; rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    linarith
  have hBcard : B.card ≤ 2 * (R + T) := card_rectLoopEdgesZ4_le v₀ R T
  have hFcard : F.card ≤ 12 * (R + T) := (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => card_incidentPlaqsZ4_le_six e)).trans (by simp; omega)
  have hSubFC : (bdryClustersZ4 U B).filter (fun C₀ => d ≤ C₀.card) ⊆ (Finset.Icc d N).biUnion (fun m => frontierClustersZ4 U F m) := fun C₀ hC₀ => by
    rcases Finset.mem_filter.mp hC₀ with ⟨hBC, hd⟩; rcases mem_bdryClustersZ4_iff.mp hBC with ⟨hSubU, hReach⟩
    exact Finset.mem_biUnion.mpr ⟨C₀.card, Finset.mem_Icc.mpr ⟨hd, Finset.card_le_card hSubU⟩, mem_frontierClustersZ4_iff.mpr ⟨hSubU, rfl, fun q hq =>
      let ⟨p, hpC, ⟨e, heB, hep⟩, hpq⟩ := hReach q hq; ⟨p, hpC, Finset.mem_biUnion.mpr ⟨e, heB, mem_incidentPlaqsZ4_of_mem_edges hep⟩, hpq⟩⟩⟩
  have hDisjM : Set.PairwiseDisjoint (Finset.Icc d N : Set ℕ) (fun m => frontierClustersZ4 U F m) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => hne ((mem_frontierClustersZ4_iff.mp h1).2.1.symm.trans (mem_frontierClustersZ4_iff.mp h2).2.1)
  calc _ ≤ ∑ C₀ ∈ (bdryClustersZ4 U B).filter (fun C₀ => d ≤ C₀.card), (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp (2 * ((R + T : ℕ) : ℝ) + (C₀.card : ℝ)) :=
        Finset.sum_le_sum fun C₀ _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; have hBc : (B.card : ℝ) ≤ 2 * ((R + T : ℕ) : ℝ) := by exact_mod_cast hBcard
          exact mul_le_mul (abs_wilsonClusterIntZ4_le v₀ R T hβ C₀) ((forbidden_ratio_le_exp_z4 U B C₀ hβ hSmall3).trans (Real.exp_le_exp.mpr (by linarith)))
            (norm_nonneg _) (pow_nonneg he2β.le _)
    _ ≤ ∑ C₀ ∈ (Finset.Icc d N).biUnion (fun m => frontierClustersZ4 U F m), (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp (2 * ((R + T : ℕ) : ℝ) + (C₀.card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubFC fun _ _ _ => mul_nonneg (pow_nonneg he2β.le _) (Real.exp_nonneg _)
    _ = ∑ m ∈ Finset.Icc d N, ∑ C₀ ∈ frontierClustersZ4 U F m, (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp (2 * ((R + T : ℕ) : ℝ) + (C₀.card : ℝ)) := Finset.sum_biUnion hDisjM
    _ ≤ ∑ m ∈ Finset.Icc d N, P₀ ^ (R + T) * u₁ ^ m := Finset.sum_le_sum fun m _ => by
        calc ∑ C₀ ∈ frontierClustersZ4 U F m, (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp (2 * ((R + T : ℕ) : ℝ) + (C₀.card : ℝ))
            = ((frontierClustersZ4 U F m).card : ℝ) * (Real.exp 2 ^ (R + T) * ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m) := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_congr rfl fun C₀ hC₀ => ?_
              rw [(mem_frontierClustersZ4_iff.mp hC₀).2.1, Real.exp_add, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_one, mul_comm ((R + T : ℕ) : ℝ) 2]; ring
          _ ≤ (((2 : ℝ) ^ 12) ^ (R + T) * ((2 : ℝ) ^ 20) ^ m) * (Real.exp 2 ^ (R + T) * ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (show (frontierClustersZ4 U F m).card ≤ (2 ^ 12) ^ (R + T) * (2 ^ 20) ^ m by
                rw [← pow_mul]; exact (card_frontierClustersZ4_le U m F).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hFcard)))) (by positivity)
          _ = P₀ ^ (R + T) * u₁ ^ m := by simp only [P₀, u₁]; rw [mul_pow, mul_pow, mul_pow]; ring
    _ = P₀ ^ (R + T) * ∑ m ∈ Finset.Icc d N, u₁ ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ P₀ ^ (R + T) * (u₁ ^ d / (1 - u₁)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le hu₁0 (by linarith) d N) (by positivity)
    _ ≤ 2 * P₀ ^ (R + T) * u₁ ^ d := by
        have h2 : u₁ ^ d / (1 - u₁) ≤ 2 * u₁ ^ d := by rw [div_le_iff₀ (by linarith : 0 < 1 - u₁)]; nlinarith [pow_nonneg hu₁0 d]
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ P₀) (R + T)]

/-- **Volume-Uniform Area Law for Shifted Bulk 4D `SU(2)` Wilson Loops.** -/
theorem wilsonRectBulkSU2_area_law_uniform {β : ℝ} (hW : InBulkWindow β)
    (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ) (hR1 : 1 ≤ R) (hT1 : 1 ≤ T) :
    |wilsonRectBulkSU2 lo L v₀ R T β| ≤ Real.exp (-su2BulkStringTension β * ((R * T : ℕ) : ℝ)) := by
  classical
  by_cases hFit : LoopFitsInBox lo L v₀ R T
  · have he2β : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)]
    set B := rectLoopEdgesZ4 v₀ R T; set U := boxPlaqsZ4 lo L
    set P₀ : ℝ := (2 : ℝ) ^ 12 * Real.exp 2; set u₁ : ℝ := (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)
    have hP0_ge : 1 ≤ P₀ := by have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2); nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 12 by norm_num]
    let term (C₀ : Finset PlaqZ4) : ℂ := (wilsonClusterIntZ4 v₀ R T β C₀ : ℂ) *
      (polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (boxPolymersSU2 lo L \ forbiddenPolymersZ4 (boxPolymersSU2 lo L) B C₀) /
        polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (boxPolymersSU2 lo L))
    have hFilt : ∑ C₀ ∈ bdryClustersZ4 U B, term C₀ = ∑ C₀ ∈ (bdryClustersZ4 U B).filter (fun C₀ => R * T ≤ C₀.card), term C₀ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun C₀ hC₀ => ?_
      by_cases hA : R * T ≤ C₀.card; exact (if_pos hA).symm
      rw [if_neg hA]; simp [term, show wilsonClusterIntZ4 v₀ R T β C₀ = 0 from by by_contra hne; exact hA (area_le_card_of_wilsonClusterIntZ4_ne_zero hFit β (mem_bdryClustersZ4_iff.mp hC₀).1 hne)]
    have hSumBound : |wilsonRectBulkSU2 lo L v₀ R T β| ≤ 2 * P₀ ^ (R + T) * u₁ ^ (R * T) := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, wilsonRectBulkSU2_eq_polymer_sum hFit β]
      change ‖∑ C₀ ∈ bdryClustersZ4 U B, term C₀‖ ≤ _; rw [hFilt]
      exact (norm_sum_le _ _).trans (bdryClustersZ4_tail_sum_le lo L v₀ R T (R * T) hW)
    have hqPos : 0 < su2BulkDecayBase β := mul_pos (by positivity) he2β
    have hqEq : 2 * P₀ ^ 2 * u₁ = su2BulkDecayBase β := by
      simp only [P₀, u₁, su2BulkDecayBase]; rw [mul_pow, ← Real.exp_nat_mul, show (5 : ℝ) = ((2 : ℕ) : ℝ) * 2 + 1 by norm_num, Real.exp_add]; ring
    calc |wilsonRectBulkSU2 lo L v₀ R T β| ≤ 2 * P₀ ^ (R + T) * u₁ ^ (R * T) := hSumBound
      _ ≤ (2 : ℝ) ^ (R * T) * P₀ ^ (2 * (R * T)) * u₁ ^ (R * T) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_pos hR1 hT1))
            (pow_le_pow_right₀ hP0_ge (by nlinarith)) (by positivity) (by positivity)) (by positivity)
      _ = (su2BulkDecayBase β) ^ (R * T) := by rw [pow_mul P₀ 2 (R * T), ← mul_pow, ← mul_pow, hqEq]
      _ = Real.exp (-su2BulkStringTension β * ((R * T : ℕ) : ℝ)) := by unfold su2BulkStringTension; rw [neg_neg, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log hqPos]
  · rw [wilsonRectBulkSU2, if_neg hFit, abs_zero]; exact (Real.exp_pos _).le

end
end EverythingIsALie.LatticeGauge.SU2D4Bulk
