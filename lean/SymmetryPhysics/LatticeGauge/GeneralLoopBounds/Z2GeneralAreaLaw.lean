/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.MinimalSpanningArea
import SymmetryPhysics.LatticeGauge.U1Coulomb.LatticeAnimal

/-!
# General-Loop Small-`β` Area Law for 4D Pure `ℤ₂` Lattice Gauge Theory

Proves the universal small-`β` exponential area law governed by the global `ℤ⁴` minimal
spanning-surface area `minSpanAreaZ2` for **EVERY** finite closed mod-2 1-chain
`J : ClosedChainZ2` (including arbitrary non-planar and multi-component loops):

With explicit string tension `z2AreaTension β = -Real.log (2 ^ 49 * Real.tanh β) > 0` for
`0 < β ≤ 1 / 2 ^ 50`, every `J : ClosedChainZ2` satisfies
`0 ≤ z2BulkWilson β J ≤ Real.exp (-z2AreaTension β * (minSpanAreaZ2 J : ℝ))`.
-/

namespace SymmetryPhysics.LatticeGauge.GeneralLoopBounds

open scoped Real BigOperators
open Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-- Explicit small-`β` `ℤ₂` area-law tension `-log(2^49 * tanh β)`, strictly positive for
`0 < β ≤ 1 / 2^50`. -/
def z2AreaTension (β : ℝ) : ℝ := -Real.log ((2 : ℝ) ^ 49 * Real.tanh β)

lemma tanh_pos_and_le {β : ℝ} (hβ : 0 < β) : 0 < Real.tanh β ∧ Real.tanh β ≤ β := by
  have hSpos : 0 < Real.sinh β := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -β < β by linarith)]
  have hCpos : 0 < Real.cosh β := Real.cosh_pos β
  refine ⟨by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hSpos hCpos, ?_⟩
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ hCpos]
  let f : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hDeriv : ∀ x, HasDerivAt f (x * Real.sinh x) x := fun x => by
    have hExpNeg : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    have hC : HasDerivAt (fun y : ℝ => Real.cosh y) (Real.sinh x) x := by
      have h := ((Real.hasDerivAt_exp x).add hExpNeg).div_const (2 : ℝ)
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [Real.cosh_eq])).congr_deriv
        (by rw [Real.sinh_eq]; ring)
    have hS : HasDerivAt (fun y : ℝ => Real.sinh y) (Real.cosh x) x := by
      have h := ((Real.hasDerivAt_exp x).sub hExpNeg).div_const (2 : ℝ)
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [Real.sinh_eq])).congr_deriv
        (by rw [Real.cosh_eq]; ring)
    exact (((hasDerivAt_id' x).mul hC).sub hS).congr_deriv (by ring)
  have hMono : MonotoneOn f (Set.Icc 0 β) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 β)
      (fun x _ => (hDeriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hDeriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hDeriv x).deriv]
        have hx0 : 0 ≤ x := (interior_Icc (a := (0 : ℝ)) (b := β) ▸ hx).1.le
        have hSnn : 0 ≤ Real.sinh x := by
          rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]
        exact mul_nonneg hx0 hSnn)
  have h0le : f 0 ≤ f β := hMono ⟨le_rfl, hβ.le⟩ ⟨hβ.le, le_rfl⟩ hβ.le
  simp only [f, zero_mul, Real.sinh_zero, sub_zero] at h0le
  linarith

lemma z2AreaTension_pos {β : ℝ} (hβ : 0 < β) (hSmall : β ≤ 1 / (2 : ℝ) ^ 50) :
    0 < z2AreaTension β := by
  have ⟨htPos, htLe⟩ := tanh_pos_and_le hβ
  have hProdPos : 0 < (2 : ℝ) ^ 49 * Real.tanh β := by positivity
  have hProdLt : (2 : ℝ) ^ 49 * Real.tanh β < 1 := by
    calc (2 : ℝ) ^ 49 * Real.tanh β ≤ (2 : ℝ) ^ 49 * β := mul_le_mul_of_nonneg_left htLe (by positivity)
      _ ≤ (2 : ℝ) ^ 49 * (1 / (2 : ℝ) ^ 50) := mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = 1 / 2 := by norm_num
      _ < 1 := by norm_num
  unfold z2AreaTension
  linarith [Real.log_neg hProdPos hProdLt]

/-- Express `z2ChainBoxExpect` as `wilsonSurfaceExpect4D` for any spanning surface `A` in `[0, L]`. -/
lemma z2ChainBoxExpect_eq_wilsonSurfaceExpect4D (lo : SiteZ4) (L : Fin 4 → ℕ)
    {J : ClosedChainZ2} (hIn : ChainInBoxZ2 lo L J.1)
    {A : Finset (Z2D4.Plaq4D L)}
    (hA : ∀ e : Link4D L, boundary4D A e = if e ∈ restrictChainZ2 lo L J.1 then 1 else 0) (β : ℝ) :
    z2ChainBoxExpect lo L J.1 β = wilsonSurfaceExpect4D L A β := by
  unfold z2ChainBoxExpect wilsonSurfaceExpect4D
  rw [if_pos hIn, gksExpect_const_eq_sum]
  congr 1; refine Finset.sum_congr rfl fun U _ => ?_; congr 1
  have hEqB : boundaryLinks4D A = restrictChainZ2 lo L J.1 := by
    ext e; simp only [boundaryLinks4D, Finset.mem_filter, Finset.mem_univ, true_and, hA e]
    split_ifs with h <;> simp [h]
  rw [wilsonSurface4D, hEqB]; rfl

/-- Link-sharing adjacency between `Z2D4.Plaq4D L` plaquettes. -/
private def plaq4DLinkAdj {L : Fin 4 → ℕ} (p q : Z2D4.Plaq4D L) : Prop :=
  ∃ e : Link4D L, e ∈ plaq4DEdges p ∧ e ∈ plaq4DEdges q

private instance instDecPlaq4DLinkAdj {L : Fin 4 → ℕ} : DecidableRel (plaq4DLinkAdj (L := L)) :=
  fun _ _ => by unfold plaq4DLinkAdj; infer_instance

private lemma card_plaq4DLinkAdj_le {L : Fin 4 → ℕ} (p : Z2D4.Plaq4D L) :
    ((Finset.univ : Finset (Z2D4.Plaq4D L)).filter (plaq4DLinkAdj p)).card ≤ 24 := by
  have hSub : (Finset.univ : Finset (Z2D4.Plaq4D L)).filter (plaq4DLinkAdj p) ⊆
      (plaq4DEdges p).biUnion fun e => (Finset.univ : Finset (Z2D4.Plaq4D L)).filter (fun q => e ∈ plaq4DEdges q) := by
    intro q hq; rcases (Finset.mem_filter.mp hq).2 with ⟨e, hep, heq⟩
    exact Finset.mem_biUnion.mpr ⟨e, hep, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
  have hLinkCard : ∀ e : Link4D L, ((Finset.univ : Finset (Z2D4.Plaq4D L)).filter (fun q => e ∈ plaq4DEdges q)).card ≤ 6 := fun e => by
    have hMap : ∀ q ∈ (Finset.univ : Finset (Z2D4.Plaq4D L)).filter (fun q => e ∈ plaq4DEdges q),
        embedPlaq4D q ∈ incidentPlaqsZ4 (embedLink4D e) := fun q hq => by
      have hmem : embedLink4D e ∈ plaqEdgesZ4 (embedPlaq4D q) := by
        rw [embedPlaq4D_edges]; exact Finset.mem_map_of_mem _ (Finset.mem_filter.mp hq).2
      exact mem_incidentPlaqsZ4_of_mem_edges hmem
    exact (Finset.card_le_card_of_injOn embedPlaq4D hMap (fun _ _ _ _ h => embedPlaq4D.injective h)).trans
      (card_incidentPlaqsZ4_le_six _)
  have hEdges4 : (plaq4DEdges p).card ≤ 4 := by
    rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; unfold plaq4DEdges
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  calc _ ≤ ((plaq4DEdges p).biUnion fun e => (Finset.univ : Finset (Z2D4.Plaq4D L)).filter (fun q => e ∈ plaq4DEdges q)).card :=
        Finset.card_le_card hSub
    _ ≤ ∑ e ∈ plaq4DEdges p, ((Finset.univ : Finset (Z2D4.Plaq4D L)).filter (fun q => e ∈ plaq4DEdges q)).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ plaq4DEdges p, 6 := Finset.sum_le_sum fun e _ => hLinkCard e
    _ = (plaq4DEdges p).card * 6 := by simp
    _ ≤ 24 := by omega

/-- **Finite-Box General-Loop Small-`β` Area Law for 4D Pure `ℤ₂`:**
For every `0 < β ≤ 1 / 2^50`, every `J : ClosedChainZ2`, and every box `[lo, lo + L]` containing `J`:
`z2ChainBoxExpect lo L J.1 β ≤ Real.exp (-z2AreaTension β * (minSpanAreaZ2 J : ℝ))`. -/
theorem z2ChainBoxExpect_general_area_law (lo : SiteZ4) (L : Fin 4 → ℕ)
    {J : ClosedChainZ2} (hIn : ChainInBoxZ2 lo L J.1)
    {β : ℝ} (hβ : 0 < β) (hSmall : β ≤ 1 / (2 : ℝ) ^ 50) :
    z2ChainBoxExpect lo L J.1 β ≤ Real.exp (-z2AreaTension β * (minSpanAreaZ2 J : ℝ)) := by
  classical
  by_cases hJ0 : J = 0
  · subst hJ0; rw [minSpanAreaZ2_zero, Nat.cast_zero, mul_zero, Real.exp_zero]
    exact (z2ChainBoxExpect_bounds lo L (0 : ClosedChainZ2).1 hβ.le).2
  set A := minSpanAreaZ2 J
  have hApos : 1 ≤ A := minSpanAreaZ2_pos_of_ne_zero hJ0
  obtain ⟨S₀_Z4, hS₀Sub, hS₀B⟩ := exists_spanning_surface_Z2_in_box hIn
  let S₀ : Finset (Z2D4.Plaq4D L) := Finset.univ.filter fun p => shiftedEmbedPlaq4D lo p ∈ S₀_Z4
  have hS₀Map : S₀.map (shiftedEmbedPlaq4D lo) = S₀_Z4 := by
    ext q; simp only [Finset.mem_map, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hp
    · intro hq; have hInB := hS₀Sub hq; rw [shiftedBoxPlaqs_eq_map] at hInB
      rcases Finset.mem_map.mp hInB with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩
  have hS₀Bound : ∀ e : Link4D L, boundary4D S₀ e = if e ∈ restrictChainZ2 lo L J.1 then 1 else 0 := fun e => by
    rw [← boundaryZ4_shiftedMap_embedLink lo S₀ e, hS₀Map, hS₀B]
    simp only [restrictChainZ2, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases z2_cases (J.1 (shiftedEmbedLink4D lo e)) with h | h <;> simp [h]
  rw [z2ChainBoxExpect_eq_wilsonSurfaceExpect4D lo L hIn hS₀Bound β, wilsonSurfaceExpect4D_eq_ratio]
  let B : Finset (Link4D L) := restrictChainZ2 lo L J.1
  let rootPlaqs : Finset (Z2D4.Plaq4D L) := B.biUnion fun e => Finset.univ.filter (fun p => e ∈ plaq4DEdges p)
  have hCardB : B.card ≤ J.1.support.card := by
    have hMap : ∀ e ∈ B, shiftedEmbedLink4D lo e ∈ J.1.support := fun e he =>
      Finsupp.mem_support_iff.mpr (by rw [(Finset.mem_filter.mp he).2]; decide)
    exact Finset.card_le_card_of_injOn (shiftedEmbedLink4D lo) hMap (fun _ _ _ _ h => (shiftedEmbedLink4D lo).injective h)
  have hCardRoot : rootPlaqs.card ≤ 24 * A := by
    have hLinkCard : ∀ e : Link4D L, ((Finset.univ : Finset (Z2D4.Plaq4D L)).filter (fun q => e ∈ plaq4DEdges q)).card ≤ 6 := fun e => by
      have hMap : ∀ q ∈ (Finset.univ : Finset (Z2D4.Plaq4D L)).filter (fun q => e ∈ plaq4DEdges q),
          embedPlaq4D q ∈ incidentPlaqsZ4 (embedLink4D e) := fun q hq =>
        mem_incidentPlaqsZ4_of_mem_edges
          (by rw [embedPlaq4D_edges]; exact Finset.mem_map_of_mem _ (Finset.mem_filter.mp hq).2)
      exact (Finset.card_le_card_of_injOn embedPlaq4D hMap (fun _ _ _ _ h => embedPlaq4D.injective h)).trans
        (card_incidentPlaqsZ4_le_six _)
    have h1 : rootPlaqs.card ≤ B.card * 6 :=
      (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun e _ => hLinkCard e).trans (by simp))
    have h2 : J.1.support.card ≤ 4 * A := card_support_le_four_mul_minSpanAreaZ2 J
    omega
  let M_all := Fintype.card (Z2D4.Plaq4D L)
  let BClust := (Finset.Icc A M_all).biUnion (frontierSets (plaq4DLinkAdj (L := L)) rootPlaqs)
  have hDenPos : 0 < ∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ C.card := closedSurfaces4D_sum_pos L β
  have ⟨htPos, htLe⟩ := tanh_pos_and_le hβ
  let split : Finset (Z2D4.Plaq4D L) → Finset (Z2D4.Plaq4D L) × Finset (Z2D4.Plaq4D L) := fun S =>
    let C₀ := S.filter (fun p => reachInGraph (plaq4DLinkAdj (L := L)) rootPlaqs S p)
    (C₀, S \ C₀)
  have hSplitMaps : ∀ S ∈ spanningSurfaces4D S₀, split S ∈ BClust ×ˢ closedSurfaces4D L := fun S hS => by
    have hSpan : ∀ e : Link4D L, boundary4D S e = boundary4D S₀ e := (Finset.mem_filter.mp hS).2
    let C₀ := S.filter (fun p => reachInGraph (plaq4DLinkAdj (L := L)) rootPlaqs S p)
    have hDisj : Disjoint C₀ (S \ C₀) := disjoint_sdiff_self_right
    have hUnion : C₀ ∪ (S \ C₀) = S := Finset.union_sdiff_of_subset (Finset.filter_subset _ S)
    have hExtClosed : ∀ e : Link4D L, boundary4D (S \ C₀) e = 0 := fun e => by
      by_cases hTouch : ∃ p ∈ C₀, e ∈ plaq4DEdges p
      · obtain ⟨p₀, hp₀C, hp₀e⟩ := hTouch
        refine Finset.sum_eq_zero fun q hq => ?_
        have hNotE : e ∉ plaq4DEdges q := fun hqe => by
          rcases Finset.mem_sdiff.mp hq with ⟨hqS, hqNotC⟩
          rcases Finset.mem_filter.mp hp₀C with ⟨hp₀S, r, hrR, hrS, hrp₀⟩
          exact hqNotC (Finset.mem_filter.mpr ⟨hqS, r, hrR, hrS, hrp₀.tail ⟨hp₀S, hqS, ⟨e, hp₀e, hqe⟩⟩⟩)
        simp [hNotE]
      · push Not at hTouch
        have hC0e : boundary4D C₀ e = 0 := Finset.sum_eq_zero fun p hp => by
          simp [show e ∉ plaq4DEdges p from fun hpe => hTouch p hp hpe]
        have hSe : boundary4D S e = 0 := by
          rw [hSpan e, hS₀Bound e]
          by_cases heB : e ∈ B
          · exfalso
            have h1 : boundary4D S e = 1 := by rw [hSpan e, hS₀Bound e, if_pos heB]
            have hEx : ∃ p ∈ S, e ∈ plaq4DEdges p := by
              by_contra hNo; push Not at hNo
              have h0 : boundary4D S e = 0 := Finset.sum_eq_zero fun p hp => by simp [hNo p hp]
              exact zero_ne_one (h0.symm.trans h1)
            obtain ⟨p, hpS, hpe⟩ := hEx
            have hpR : p ∈ rootPlaqs := Finset.mem_biUnion.mpr ⟨e, heB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe⟩⟩
            exact hTouch p (Finset.mem_filter.mpr ⟨hpS, p, hpR, hpS, .refl⟩) hpe
          · rw [if_neg heB]
        have hAdd := boundary4D_disjoint_union hDisj e
        rw [hUnion, hSe, hC0e, zero_add] at hAdd; exact hAdd.symm
    have hC0Bound : ∀ e : Link4D L, boundary4D C₀ e = if e ∈ restrictChainZ2 lo L J.1 then 1 else 0 := fun e => by
      have hAdd := boundary4D_disjoint_union hDisj e
      rw [hUnion, hExtClosed e, add_zero] at hAdd
      rw [← hAdd, hSpan e, hS₀Bound e]
    have hC0GeA : A ≤ C₀.card := minSpanAreaZ2_le_box_surface hIn hC0Bound
    refine Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨C₀.card, Finset.mem_Icc.mpr ⟨hC0GeA, Finset.card_le_univ C₀⟩, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hExtClosed⟩⟩
    simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨rfl, fun x hx => ?_⟩
    rcases Finset.mem_filter.mp hx with ⟨_, r, hrR, hrS, hrPath⟩
    refine ⟨r, hrR, Finset.mem_filter.mpr ⟨hrS, r, hrR, hrS, .refl⟩, ?_⟩
    clear hx; induction hrPath with
    | refl => exact .refl
    | @tail a b hra hab ih =>
      exact (ih hab.1).tail ⟨Finset.mem_filter.mpr ⟨hab.1, r, hrR, hrS, hra⟩,
        Finset.mem_filter.mpr ⟨hab.2.1, r, hrR, hrS, hra.tail hab⟩, hab.2.2⟩
  have hSplitInj : Set.InjOn split (spanningSurfaces4D S₀) := fun S₁ _ S₂ _ hEq => by
    have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
    dsimp only [split] at h1 h2
    rw [← Finset.union_sdiff_of_subset (Finset.filter_subset (fun p => reachInGraph (plaq4DLinkAdj (L := L)) rootPlaqs S₁ p) S₁),
      ← Finset.union_sdiff_of_subset (Finset.filter_subset (fun p => reachInGraph (plaq4DLinkAdj (L := L)) rootPlaqs S₂ p) S₂)]
    exact congrArg₂ (· ∪ ·) h1 h2
  have hNumLe : (∑ S ∈ spanningSurfaces4D S₀, (Real.tanh β) ^ S.card) ≤
      (∑ C₀ ∈ BClust, (Real.tanh β) ^ C₀.card) * (∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ C.card) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hPowEq : ∀ S ∈ spanningSurfaces4D S₀, (Real.tanh β) ^ S.card =
        (Real.tanh β) ^ (split S).1.card * (Real.tanh β) ^ (split S).2.card := fun S _ => by
      dsimp only [split]
      rw [← pow_add, ← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ S)]
    rw [Finset.sum_congr rfl hPowEq, ← Finset.sum_image (f := fun p : Finset (Z2D4.Plaq4D L) × Finset (Z2D4.Plaq4D L) =>
        (Real.tanh β) ^ p.1.card * (Real.tanh β) ^ p.2.card) (g := split) hSplitInj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hSplitMaps)
      fun _ _ _ => mul_nonneg (pow_nonneg htPos.le _) (pow_nonneg htPos.le _)
  rw [div_le_iff₀ hDenPos]
  refine hNumLe.trans (mul_le_mul_of_nonneg_right ?_ hDenPos.le)
  have hDisjB : Set.PairwiseDisjoint (Finset.Icc A M_all : Set ℕ) (frontierSets (plaq4DLinkAdj (L := L)) rootPlaqs) :=
    fun n₁ _ n₂ _ hne => Finset.disjoint_left.mpr fun C h1 h2 => by
      simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.1.symm.trans h2.1)
  rw [Finset.sum_biUnion hDisjB]
  set r : ℝ := (2 : ℝ) ^ 49 * Real.tanh β
  set u : ℝ := (1 / 2 : ℝ) * r
  have hrPos : 0 < r := by positivity
  have hrLe : r ≤ 1 / 2 := by
    calc r ≤ (2 : ℝ) ^ 49 * β := mul_le_mul_of_nonneg_left htLe (by positivity)
      _ ≤ (2 : ℝ) ^ 49 * (1 / (2 : ℝ) ^ 50) := mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = 1 / 2 := by norm_num
  have hu0 : 0 ≤ u := by positivity
  have huLe : u ≤ 1 / 2 := by dsimp only [u]; linarith
  have hEachN : ∀ n ∈ Finset.Icc A M_all,
      ∑ C₀ ∈ frontierSets (plaq4DLinkAdj (L := L)) rootPlaqs n, (Real.tanh β) ^ C₀.card ≤ u ^ n := fun n hn => by
    have hnGe : A ≤ n := (Finset.mem_Icc.mp hn).1
    have hCardF := card_frontierSets_le (plaq4DLinkAdj (L := L)) card_plaq4DLinkAdj_le n rootPlaqs
    have hCard48 : ((frontierSets (plaq4DLinkAdj (L := L)) rootPlaqs n).card : ℝ) ≤ ((2 : ℝ) ^ 48) ^ n := by
      have hNat : (frontierSets (plaq4DLinkAdj (L := L)) rootPlaqs n).card ≤ (2 ^ 48) ^ n :=
        hCardF.trans (by
          calc 2 ^ rootPlaqs.card * (2 ^ 24) ^ n ≤ 2 ^ (24 * n) * (2 ^ 24) ^ n :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (hCardRoot.trans (Nat.mul_le_mul_left 24 hnGe)))
            _ = (2 ^ 24) ^ n * (2 ^ 24) ^ n := by rw [pow_mul]
            _ = (2 ^ 48) ^ n := by rw [← mul_pow]; norm_num)
      exact_mod_cast hNat
    calc ∑ C₀ ∈ frontierSets (plaq4DLinkAdj (L := L)) rootPlaqs n, (Real.tanh β) ^ C₀.card
        = ((frontierSets (plaq4DLinkAdj (L := L)) rootPlaqs n).card : ℝ) * (Real.tanh β) ^ n := by
            rw [Finset.sum_congr rfl fun C₀ hC₀ => by
              simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and] at hC₀; rw [hC₀.1]]
            simp
      _ ≤ ((2 : ℝ) ^ 48) ^ n * (Real.tanh β) ^ n := mul_le_mul_of_nonneg_right hCard48 (pow_nonneg htPos.le n)
      _ = u ^ n := by rw [← mul_pow]; congr 1; dsimp only [u, r]; ring
  calc ∑ n ∈ Finset.Icc A M_all, ∑ C₀ ∈ frontierSets (plaq4DLinkAdj (L := L)) rootPlaqs n, (Real.tanh β) ^ C₀.card
      ≤ ∑ n ∈ Finset.Icc A M_all, u ^ n := Finset.sum_le_sum hEachN
    _ ≤ ∑' k : ℕ, u ^ (A + k) := by
        have hSumK : Summable (fun k : ℕ => u ^ (A + k)) := by
          simp_rw [pow_add]; exact (summable_geometric_of_lt_one hu0 (by linarith)).mul_left _
        have hInj : Function.Injective (fun n : Finset.Icc A M_all => n.1 - A) := fun a b h => Subtype.ext (by
          dsimp only at h; have ha := (Finset.mem_Icc.mp a.2).1; have hb := (Finset.mem_Icc.mp b.2).1; omega)
        rw [← Finset.sum_coe_sort (Finset.Icc A M_all)]
        have hRe : ∑ n : Finset.Icc A M_all, u ^ n.1 = ∑ n : Finset.Icc A M_all, u ^ (A + (n.1 - A)) :=
          Finset.sum_congr rfl fun n _ => by rw [Nat.add_sub_of_le (Finset.mem_Icc.mp n.2).1]
        rw [hRe, ← Finset.sum_image (s := Finset.univ) (f := fun k => u ^ (A + k))
            (g := fun n : Finset.Icc A M_all => n.1 - A) (fun _ _ _ _ h => hInj h)]
        exact hSumK.sum_le_tsum _ fun _ _ => pow_nonneg hu0 _
    _ = u ^ A * (1 - u)⁻¹ := by simp_rw [pow_add]; rw [tsum_mul_left, tsum_geometric_of_lt_one hu0 (by linarith)]
    _ ≤ (1 / 2 : ℝ) ^ A * r ^ A * 2 := by
        have hInv : (1 - u)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        rw [show u ^ A = (1 / 2 : ℝ) ^ A * r ^ A from mul_pow _ _ A]
        exact mul_le_mul_of_nonneg_left hInv (by positivity)
    _ ≤ r ^ A := by
        have hPow : (1 / 2 : ℝ) ^ A ≤ 1 / 2 :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hApos).trans_eq (pow_one _)
        nlinarith [pow_nonneg hrPos.le A]
    _ = Real.exp (-z2AreaTension β * (A : ℝ)) := by
        unfold z2AreaTension; rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hrPos]

/-- **Infinite-Volume General-Loop Small-`β` Area Law for 4D Pure `ℤ₂`:**
For every `0 < β ≤ 1 / 2^50` and EVERY closed mod-2 1-chain `J : ClosedChainZ2` (arbitrary
non-planar, multi-component loops), `0 ≤ z2BulkWilson β J ≤ exp(-z2AreaTension β * minSpanAreaZ2 J)`
with `0 < z2AreaTension β`. -/
theorem z2BulkWilson_general_area_law {β : ℝ} (hβ : 0 < β) (hSmall : β ≤ 1 / (2 : ℝ) ^ 50)
    (J : ClosedChainZ2) :
    0 ≤ z2BulkWilson β J ∧
    z2BulkWilson β J ≤ Real.exp (-z2AreaTension β * (minSpanAreaZ2 J : ℝ)) ∧
    0 < z2AreaTension β := by
  refine ⟨(z2BulkWilson_bounds J hβ.le).1, ?_, z2AreaTension_pos hβ hSmall⟩
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_chain J.1
  have hLim := tendsto_z2ChainBoxExpect_centeredBox J hβ.le
  refine le_of_tendsto hLim ?_
  filter_upwards [isExhaustionZ4_centeredBox.eventually_boxLe lo₀ L₀] with n hLe
  exact z2ChainBoxExpect_general_area_law _ _ (chainInBoxZ2_mono hLe hIn₀) hβ hSmall

end
end SymmetryPhysics.LatticeGauge.GeneralLoopBounds
