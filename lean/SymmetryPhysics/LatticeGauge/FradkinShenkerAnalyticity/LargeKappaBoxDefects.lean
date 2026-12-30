/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.LargeKappaPolymer
import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.LargeKappaClustering
import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.SmallBetaObservables

/-!
# Large-`κ` Ambient Box Defect Weights, Finite-Box Identities & Interior Margin Geometry

Provides the bridge between finite-box expectations (`expectProca4D` and `expectProcaBC4D`) and
ambient `ℤ⁴` defect-link sums used by `LargeKappaObservables.lean`:

1. **Ambient Box Defect Weights (`boxDefectWeight`, `ambientDefectWeight`):** Positivity,
   exact factorization across `linkAdjZ4`-separated sets, interior matching, uniform-in-`β ≥ 0`
   decay `exp (-2 κ |D|)`, and arbitrary fixed-BC splitting bound `exp ((-2 κ + 12 β) |A|)`.
2. **Exact Finite-Box Reductions (`expectProca4D_eq_ambient_defect`,
   `expectProcaBC4D_eq_ambient_defect`):** Rewrites free-BC and fixed-BC expectations as ambient
   defect-link averages over `(shiftedBoxLinks lo L).powerset` and `Λ_int.powerset`.
3. **Interior Margin Geometry (`boxInteriorLinks`, `boxInteriorLinks_props`):** Links at distance
   `≥ 2` from the boundary of `[lo, lo + L]` have all incident plaquettes inside the box and are
   `linkAdjZ4`-separated from `boxBoundaryLinks L`.
-/

open scoped BigOperators Real Topology NNReal ENNReal
open Set Metric Filter MeasureTheory

namespace SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
open SymmetryPhysics.LatticeGauge.FradkinShenkerZ2

noncomputable section

local instance instTopZMod2LKBox : TopologicalSpace (ZMod 2) := ⊥
local instance instDiscZMod2LKBox : DiscreteTopology (ZMod 2) := ⟨rfl⟩
local instance instBorelZMod2LKBox : BorelSpace (ZMod 2) :=
  ⟨le_antisymm
    (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
    (fun _ _ => MeasurableSpace.measurableSet_top)⟩

/-! ### 1. Ambient Box Defect Weights & Factorization -/

/-- Plaquettes in `P` frustrated by the defect link set `D`. -/
def frustPlaqsIn (P : Finset PlaqZ4) (D : Finset LinkZ4) : Finset PlaqZ4 :=
  P.filter fun p => defectPlaqZ4 D p = 1

/-- Defect-link Boltzmann weight restricted to plaquettes in `P`. -/
def boxDefectWeight (P : Finset PlaqZ4) (β κ : ℝ) (D : Finset LinkZ4) : ℝ :=
  Real.exp (-2 * κ * (D.card : ℝ) - 2 * β * ((frustPlaqsIn P D).card : ℝ))

/-- Translation-invariant ambient defect-link weight using all `ℤ⁴` plaquettes. -/
def ambientDefectWeight (β κ : ℝ) (D : Finset LinkZ4) : ℝ :=
  Real.exp (-2 * κ * (D.card : ℝ) - 2 * β * ((frustPlaqsZ4 D).card : ℝ))

/-- Evaluation of a local observable `F` on the configuration with defect set `D`. -/
def evalObsOnDefects (F : LocalLinkObsG (ZMod 2)) (D : Finset LinkZ4) : ℝ :=
  F.fn (fun e => if e ∈ D then (1 : ZMod 2) else 0)

lemma evalObsOnDefects_dep (F : LocalLinkObsG (ZMod 2)) {D₁ D₂ : Finset LinkZ4}
    (h : D₁ ∩ F.supp = D₂ ∩ F.supp) : evalObsOnDefects F D₁ = evalObsOnDefects F D₂ :=
  F.dep _ _ fun e he => by
    have hIff : e ∈ D₁ ↔ e ∈ D₂ := by
      have := Finset.ext_iff.mp h e; simpa only [Finset.mem_inter, he, and_true] using this
    simp only [hIff]

lemma boxDefectWeight_pos (P : Finset PlaqZ4) (β κ : ℝ) (D : Finset LinkZ4) :
    0 < boxDefectWeight P β κ D := Real.exp_pos _

lemma boxDefectWeight_le_exp_neg_two_kappa (P : Finset PlaqZ4) {β : ℝ} (hβ : 0 ≤ β) (κ : ℝ) (D : Finset LinkZ4) :
    boxDefectWeight P β κ D ≤ (Real.exp (-2 * κ)) ^ D.card := by
  unfold boxDefectWeight; rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by have : 0 ≤ ((frustPlaqsIn P D).card : ℝ) := Nat.cast_nonneg _; nlinarith)

lemma boxDefectWeight_union_separated (P : Finset PlaqZ4) (β κ : ℝ) {A R : Finset LinkZ4}
    (hSep : ∀ a ∈ A, ∀ r ∈ R, ¬ linkAdjZ4 a r) :
    boxDefectWeight P β κ (A ∪ R) = boxDefectWeight P β κ A * boxDefectWeight P β κ R := by
  have hDisj : Disjoint A R := Finset.disjoint_left.mpr fun e ha hr => hSep e ha e hr (linkAdjZ4_refl e)
  have hFrust : frustPlaqsIn P (A ∪ R) = frustPlaqsIn P A ∪ frustPlaqsIn P R := by
    ext p; simp only [frustPlaqsIn, Finset.mem_union, Finset.mem_filter]
    have hNotBoth : ¬ (∃ a ∈ A, a ∈ plaqEdgesZ4 p) ∨ ¬ (∃ r ∈ R, r ∈ plaqEdgesZ4 p) := by
      by_contra hBoth; push Not at hBoth
      rcases hBoth with ⟨⟨a, ha, hap⟩, ⟨r, hr, hrp⟩⟩
      exact hSep a ha r hr (Or.inr (linkSharesPlaqZ4_iff.mpr ⟨p, hap, hrp⟩))
    have hSumZero : ∀ {T : Finset LinkZ4}, (¬ ∃ t ∈ T, t ∈ plaqEdgesZ4 p) → defectPlaqZ4 T p = 0 := fun hN =>
      Finset.sum_eq_zero fun e he => if_neg fun ht => hN ⟨e, ht, he⟩
    have hSumAdd : defectPlaqZ4 (A ∪ R) p = defectPlaqZ4 A p + defectPlaqZ4 R p := by
      unfold defectPlaqZ4; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases ha : e ∈ A
      · have hr : e ∉ R := Finset.disjoint_left.mp hDisj ha
        simp [ha, hr]
      · by_cases hr : e ∈ R <;> simp [ha, hr]
    rcases hNotBoth with hNA | hNR
    · have hA0 : defectPlaqZ4 A p = 0 := hSumZero hNA
      rw [hSumAdd, hA0, zero_add]; simp
    · have hR0 : defectPlaqZ4 R p = 0 := hSumZero hNR
      rw [hSumAdd, hR0, add_zero]; simp
  have hDisjF : Disjoint (frustPlaqsIn P A) (frustPlaqsIn P R) := Finset.disjoint_left.mpr fun p hpA hpR => by
    have h1A : defectPlaqZ4 A p = 1 := (Finset.mem_filter.mp hpA).2
    have h1R : defectPlaqZ4 R p = 1 := (Finset.mem_filter.mp hpR).2
    have hExA : ∃ a ∈ A, a ∈ plaqEdgesZ4 p := by
      by_contra hN; exact one_ne_zero (h1A.symm.trans (Finset.sum_eq_zero fun e he => if_neg fun h => hN ⟨e, h, he⟩))
    have hExR : ∃ r ∈ R, r ∈ plaqEdgesZ4 p := by
      by_contra hN; exact one_ne_zero (h1R.symm.trans (Finset.sum_eq_zero fun e he => if_neg fun h => hN ⟨e, h, he⟩))
    rcases hExA with ⟨a, ha, hap⟩; rcases hExR with ⟨r, hr, hrp⟩
    exact hSep a ha r hr (Or.inr (linkSharesPlaqZ4_iff.mpr ⟨p, hap, hrp⟩))
  unfold boxDefectWeight; rw [← Real.exp_add]; congr 1
  rw [Finset.card_union_of_disjoint hDisj, hFrust, Finset.card_union_of_disjoint hDisjF]
  push_cast; ring

lemma boxDefectWeight_eq_ambient_of_interior (P : Finset PlaqZ4) (β κ : ℝ) {A : Finset LinkZ4}
    (hInt : ∀ e ∈ A, incidentPlaqsZ4 e ⊆ P) :
    boxDefectWeight P β κ A = ambientDefectWeight β κ A := by
  have hSetEq : frustPlaqsIn P A = frustPlaqsZ4 A := by
    ext p; simp only [frustPlaqsIn, frustPlaqsZ4, Finset.mem_filter, Finset.mem_biUnion]; constructor
    · rintro ⟨_, h1⟩
      have hEx : ∃ e ∈ A, e ∈ plaqEdgesZ4 p := by
        by_contra hN; exact one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun e he => if_neg fun h => hN ⟨e, h, he⟩))
      rcases hEx with ⟨e, heA, hep⟩
      exact ⟨⟨e, heA, mem_incidentPlaqsZ4_iff.mpr hep⟩, h1⟩
    · rintro ⟨⟨e, heA, hep⟩, h1⟩
      exact ⟨hInt e heA hep, h1⟩
  unfold boxDefectWeight ambientDefectWeight; rw [hSetEq]

lemma boxDefectWeight_bc_split (P : Finset PlaqZ4) {β : ℝ} (hβ : 0 ≤ β) (κ : ℝ)
    {A R D_bdry : Finset LinkZ4} (hDisjAR : Disjoint A R) (hDisjAB : Disjoint A D_bdry) :
    boxDefectWeight P β κ ((A ∪ R) ∪ D_bdry) ≤
      (Real.exp (-2 * κ + 12 * β)) ^ A.card * boxDefectWeight P β κ (R ∪ D_bdry) := by
  have hCard : ((A ∪ R) ∪ D_bdry).card = A.card + (R ∪ D_bdry).card := by
    rw [Finset.union_assoc, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hDisjAR, hDisjAB⟩)]
  have hSubDiff : frustPlaqsIn P (R ∪ D_bdry) \ frustPlaqsIn P ((A ∪ R) ∪ D_bdry) ⊆ A.biUnion incidentPlaqsZ4 := fun p hp => by
    rcases Finset.mem_sdiff.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.mp hp1 with ⟨hpP, h1⟩
    have h2 : defectPlaqZ4 ((A ∪ R) ∪ D_bdry) p ≠ 1 := fun h => hp2 (Finset.mem_filter.mpr ⟨hpP, h⟩)
    by_contra hNotA
    have hEq : defectPlaqZ4 ((A ∪ R) ∪ D_bdry) p = defectPlaqZ4 (R ∪ D_bdry) p := Finset.sum_congr rfl fun e he => by
      have heNotA : e ∉ A := fun heA => hNotA (Finset.mem_biUnion.mpr ⟨e, heA, mem_incidentPlaqsZ4_iff.mpr he⟩)
      simp [heNotA]
    exact h2 (hEq.trans h1)
  have hCardF : (frustPlaqsIn P (R ∪ D_bdry)).card ≤ (frustPlaqsIn P ((A ∪ R) ∪ D_bdry)).card + 6 * A.card := by
    have h1 : (frustPlaqsIn P (R ∪ D_bdry)).card ≤
        (frustPlaqsIn P ((A ∪ R) ∪ D_bdry)).card + (frustPlaqsIn P (R ∪ D_bdry) \ frustPlaqsIn P ((A ∪ R) ∪ D_bdry)).card := by
      have hSub : frustPlaqsIn P (R ∪ D_bdry) ⊆ frustPlaqsIn P ((A ∪ R) ∪ D_bdry) ∪
          (frustPlaqsIn P (R ∪ D_bdry) \ frustPlaqsIn P ((A ∪ R) ∪ D_bdry)) := fun p hp => by
        by_cases h : p ∈ frustPlaqsIn P ((A ∪ R) ∪ D_bdry)
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
      exact (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
    have h2 : (frustPlaqsIn P (R ∪ D_bdry) \ frustPlaqsIn P ((A ∪ R) ∪ D_bdry)).card ≤ 6 * A.card :=
      (Finset.card_le_card hSubDiff).trans (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun e _ => card_incidentPlaqsZ4_le_six e).trans_eq (by simp [mul_comm])))
    omega
  unfold boxDefectWeight; rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hF_R : ((frustPlaqsIn P (R ∪ D_bdry)).card : ℝ) ≤ ((frustPlaqsIn P ((A ∪ R) ∪ D_bdry)).card : ℝ) + 6 * (A.card : ℝ) := by
    have : ((frustPlaqsIn P (R ∪ D_bdry)).card : ℝ) ≤
        (((frustPlaqsIn P ((A ∪ R) ∪ D_bdry)).card + 6 * A.card : ℕ) : ℝ) := by exact_mod_cast hCardF
    push_cast at this; linarith
  rw [hCard]; push_cast; nlinarith

/-! ### 2. Exact Finite-Box Representation & Interior Margin Geometry -/

private lemma sum_zmod2_sdiff_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Finset ι) (g : Finset ι → ℝ) :
    (∑ U : ι → ZMod 2, g ((Finset.univ.filter fun e => U e = 1) \ E)) =
      (2 : ℝ) ^ E.card * ∑ R ∈ (Finset.univ \ E).powerset, g R := by
  have hD : (∑ U : ι → ZMod 2, g ((Finset.univ.filter fun e => U e = 1) \ E)) =
      ∑ D : Finset ι, g (D \ E) :=
    Finset.sum_nbij' (fun U : ι → ZMod 2 => Finset.univ.filter fun e => U e = 1)
      (fun D : Finset ι => fun e => if e ∈ D then (1 : ZMod 2) else 0)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun U _ => funext fun e => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases z2_cases (U e) with h | h <;> simp [h])
      (fun D _ => by ext e; simp)
      (fun _ _ => rfl)
  rw [hD]
  have hFiber : (∑ D : Finset ι, g (D \ E)) =
      ∑ R ∈ (Finset.univ \ E).powerset, ∑ _A ∈ E.powerset, g R := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun D => (D \ E, D ∩ E)) (fun p => p.1 ∪ p.2)
      (fun D _ => Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl),
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun D _ => by rw [Finset.union_comm]; exact finset_inter_union_sdiff D E)
      (fun p hp => by
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        have h1s := Finset.mem_powerset.mp h1; have h2s := Finset.mem_powerset.mp h2
        apply Prod.ext <;> (ext e; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union])
        · exact ⟨fun ⟨h, hne⟩ => h.resolve_right (fun h2e => hne (h2s h2e)), fun h1e => ⟨Or.inl h1e, (Finset.mem_sdiff.mp (h1s h1e)).2⟩⟩
        · exact ⟨fun ⟨h, heE⟩ => h.resolve_left (fun h1e => (Finset.mem_sdiff.mp (h1s h1e)).2 heE), fun h2e => ⟨Or.inr h2e, h2s h2e⟩⟩)
      (fun _ _ => rfl)
  rw [hFiber]; simp_rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum]

/-- Exact ambient-defect-sum identity for free-BC expectations `expectProca4D`. -/
lemma expectProca4D_eq_ambient_defect (lo : SiteZ4) (L : Fin 4 → ℕ) (β κ : ℝ)
    (F : LocalLinkObsG (ZMod 2)) :
    expectProca4D L β κ (fun U => F.fn (extendBoxG lo U (fun _ => 0))) =
      (∑ D ∈ (shiftedBoxLinks lo L).powerset, evalObsOnDefects F D * boxDefectWeight (shiftedBoxPlaqs lo L) β κ D) /
      (∑ D ∈ (shiftedBoxLinks lo L).powerset, boxDefectWeight (shiftedBoxPlaqs lo L) β κ D) := by
  rw [expectProca4D_eq_defect_ratio]
  let embL : Link4D L ↪ LinkZ4 := shiftedEmbedLink4D lo
  let embP : Z2D4.Plaq4D L ↪ PlaqZ4 := embedPlaq4D.trans (shiftPlaqZ4 lo)
  have hExtEq : ∀ D : Finset (Link4D L),
      extendBoxG lo (configOfDefects4D D) (fun _ => 0) = fun x => if x ∈ D.map embL then (1 : ZMod 2) else 0 := fun D => by
    funext x
    by_cases hx : x ∈ D.map embL
    · rcases Finset.mem_map.mp hx with ⟨e, heD, rfl⟩
      rw [extendBoxG_apply_emb, if_pos hx]; exact if_pos heD
    · rw [if_neg hx]
      by_cases hBox : ∃ e : Link4D L, shiftedEmbedLink4D lo e = x
      · rcases hBox with ⟨e, rfl⟩
        rw [extendBoxG_apply_emb]; exact if_neg fun heD => hx (Finset.mem_map.mpr ⟨e, heD, rfl⟩)
      · unfold extendBoxG; simp [hBox]
  have hFrustEq : ∀ D : Finset (Link4D L),
      (frustPlaqsIn (shiftedBoxPlaqs lo L) (D.map embL)).card = (frustPlaqs4D D).card := fun D => by
    have hMap : frustPlaqsIn (shiftedBoxPlaqs lo L) (D.map embL) = (frustPlaqs4D D).map embP := by
      ext q; simp only [frustPlaqsIn, frustPlaqs4D, shiftedBoxPlaqs, boxPlaqs, Finset.mem_filter,
        Finset.mem_map, Finset.mem_univ, true_and, embP, Function.Embedding.trans_apply]
      constructor
      · rintro ⟨⟨_, ⟨p, rfl⟩, rfl⟩, h1⟩
        refine ⟨p, ?_, rfl⟩
        rw [← h1]; unfold plaqZ2_4D defectPlaqZ4 configOfDefects4D
        rw [shiftPlaqZ4_edges, embedPlaq4D_edges, Finset.map_map, Finset.sum_map]
        exact Finset.sum_congr rfl fun e _ => by
          have hE : (embedLink4D.trans (shiftLinkZ4 lo)) e = embL e := rfl
          rw [hE]; simp only [Finset.mem_map']
      · rintro ⟨p, h1, rfl⟩
        refine ⟨⟨embedPlaq4D p, ⟨p, rfl⟩, rfl⟩, ?_⟩
        rw [← h1]; unfold plaqZ2_4D defectPlaqZ4 configOfDefects4D
        rw [shiftPlaqZ4_edges, embedPlaq4D_edges, Finset.map_map, Finset.sum_map]
        exact Finset.sum_congr rfl fun e _ => by
          have hE : (embedLink4D.trans (shiftLinkZ4 lo)) e = embL e := rfl
          rw [hE]; simp only [Finset.mem_map']
    rw [hMap, Finset.card_map]
  have hW : ∀ D : Finset (Link4D L), boxDefectWeight (shiftedBoxPlaqs lo L) β κ (D.map embL) = defectWeight4D β κ D := fun D => by
    unfold boxDefectWeight defectWeight4D; rw [Finset.card_map, hFrustEq]
  have hSumEq : ∀ g : Finset LinkZ4 → ℝ,
      (∑ D : Finset (Link4D L), g (D.map embL)) = ∑ D ∈ (shiftedBoxLinks lo L).powerset, g D := fun g =>
    Finset.sum_nbij' (fun D : Finset (Link4D L) => D.map embL)
      (fun T : Finset LinkZ4 => Finset.univ.filter fun e : Link4D L => embL e ∈ T)
      (fun D _ => Finset.mem_powerset.mpr fun x hx => by
        rcases Finset.mem_map.mp hx with ⟨e, _, rfl⟩
        exact Finset.mem_map.mpr ⟨embedLink4D e, Finset.mem_map.mpr ⟨e, Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun D _ => by ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map'])
      (fun T hT => by
        ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨e, he, hEq⟩ => hEq ▸ he, fun hx => by
          rcases Finset.mem_map.mp (Finset.mem_powerset.mp hT hx) with ⟨_, hBox, rfl⟩
          rcases Finset.mem_map.mp hBox with ⟨e, _, rfl⟩; exact ⟨e, hx, rfl⟩⟩)
      (fun _ _ => rfl)
  congr 1
  · rw [← hSumEq (fun D => evalObsOnDefects F D * boxDefectWeight (shiftedBoxPlaqs lo L) β κ D)]
    exact Finset.sum_congr rfl fun D _ => by rw [hW, evalObsOnDefects, ← hExtEq]
  · rw [defectZ4D, ← hSumEq (boxDefectWeight (shiftedBoxPlaqs lo L) β κ)]
    exact Finset.sum_congr rfl fun D _ => (hW D).symm

/-- Exact ambient-defect-sum identity for fixed-BC expectations `expectProcaBC4D` whenever `F.supp`
has margin `≥ 1` inside `[lo, lo + L]`. -/
lemma expectProcaBC4D_eq_ambient_defect (lo : SiteZ4) (L : Fin 4 → ℕ)
    {E_bdry : Finset (Link4D L)} (hEsub : E_bdry ⊆ boxBoundaryLinks L)
    (U_bdry : Z2Config4D L) (ω_ext : LinkZ4 → ZMod 2) (β κ : ℝ)
    (F : LocalLinkObsG (ZMod 2)) (hM : BoxLinkMargin lo L F.supp 1) :
    let E_amb := E_bdry.map (shiftedEmbedLink4D lo)
    let Λ_int := shiftedBoxLinks lo L \ E_amb
    let D_bdry := (E_bdry.filter fun e => U_bdry e = 1).map (shiftedEmbedLink4D lo)
    expectProcaBC4D lo L E_bdry U_bdry ω_ext β κ F =
      (∑ D ∈ Λ_int.powerset, evalObsOnDefects F D * boxDefectWeight (shiftedBoxPlaqs lo L) β κ (D ∪ D_bdry)) /
      (∑ D ∈ Λ_int.powerset, boxDefectWeight (shiftedBoxPlaqs lo L) β κ (D ∪ D_bdry)) := by
  intro E_amb Λ_int D_bdry
  let embL : Link4D L ↪ LinkZ4 := shiftedEmbedLink4D lo
  let embP : Z2D4.Plaq4D L ↪ PlaqZ4 := embedPlaq4D.trans (shiftPlaqZ4 lo)
  have hDisjSupp : Disjoint F.supp E_amb := Finset.disjoint_left.mpr fun x hxS hxE => by
    rcases Finset.mem_map.mp hxE with ⟨e, heE, rfl⟩
    have hB := hEsub heE; rw [boxBoundaryLinks, Finset.mem_filter] at hB
    rcases hB.2 with ⟨ρ, hρ⟩
    have hMs := hM _ hxS ρ
    have hEmb : (shiftedEmbedLink4D lo e).2 ρ = ((e.2.1 ρ).val : ℤ) + lo ρ := by
      rw [shiftedEmbedLink4D_apply]; rfl
    rw [hEmb] at hMs; rcases hρ with h0 | hL | ⟨rfl, hL1⟩ <;> omega
  have hFrustEq : ∀ D : Finset (Link4D L),
      (frustPlaqsIn (shiftedBoxPlaqs lo L) (D.map embL)).card = (frustPlaqs4D D).card := fun D => by
    have hMap : frustPlaqsIn (shiftedBoxPlaqs lo L) (D.map embL) = (frustPlaqs4D D).map embP := by
      ext q; simp only [frustPlaqsIn, frustPlaqs4D, shiftedBoxPlaqs, boxPlaqs, Finset.mem_filter,
        Finset.mem_map, Finset.mem_univ, true_and, embP, Function.Embedding.trans_apply]
      constructor
      · rintro ⟨⟨_, ⟨p, rfl⟩, rfl⟩, h1⟩; refine ⟨p, ?_, rfl⟩
        rw [← h1]; unfold plaqZ2_4D defectPlaqZ4 configOfDefects4D
        rw [shiftPlaqZ4_edges, embedPlaq4D_edges, Finset.map_map, Finset.sum_map]
        exact Finset.sum_congr rfl fun e _ => by
          have hE : (embedLink4D.trans (shiftLinkZ4 lo)) e = embL e := rfl
          rw [hE]; simp only [Finset.mem_map']
      · rintro ⟨p, h1, rfl⟩; refine ⟨⟨embedPlaq4D p, ⟨p, rfl⟩, rfl⟩, ?_⟩
        rw [← h1]; unfold plaqZ2_4D defectPlaqZ4 configOfDefects4D
        rw [shiftPlaqZ4_edges, embedPlaq4D_edges, Finset.map_map, Finset.sum_map]
        exact Finset.sum_congr rfl fun e _ => by
          have hE : (embedLink4D.trans (shiftLinkZ4 lo)) e = embL e := rfl
          rw [hE]; simp only [Finset.mem_map']
    rw [hMap, Finset.card_map]
  set c : ℝ := Real.exp (β * (Fintype.card (Z2D4.Plaq4D L) : ℝ) + κ * (Fintype.card (Link4D L) : ℝ))
  let D_b_box : Finset (Link4D L) := E_bdry.filter fun e => U_bdry e = 1
  have hPinDef : ∀ U : Z2Config4D L,
      defectSet4D (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U) = (defectSet4D U \ E_bdry) ∪ D_b_box := fun U => by
    ext e; simp only [defectSet4D, D_b_box, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]; unfold pinLinks
    change (if e ∈ E_bdry then U_bdry e else U e) = 1 ↔ _
    by_cases he : e ∈ E_bdry <;> simp [he]
  have hPinWeight : ∀ U : Z2Config4D L,
      boltzmannWeightProca4D β κ (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U) =
        c * boxDefectWeight (shiftedBoxPlaqs lo L) β κ (((defectSet4D U \ E_bdry).map embL) ∪ D_bdry) := fun U => by
    have hU := (defectConfigEquiv4D L).left_inv (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U)
    conv_lhs => rw [← hU]
    change boltzmannWeightProca4D β κ (configOfDefects4D (defectSet4D (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U))) = _
    rw [boltzmannWeightProca4D_eq_vac_mul_defect, hPinDef U]
    congr 1; unfold defectWeight4D boxDefectWeight
    rw [← Finset.map_union, Finset.card_map, hFrustEq]
  have hPinObs : ∀ U : Z2Config4D L,
      F.fn (extendBoxG lo (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U) ω_ext) =
        evalObsOnDefects F ((defectSet4D U \ E_bdry).map embL) := fun U =>
    F.dep _ _ fun x hxS => by
      obtain ⟨e, rfl⟩ := liftLinkOfMargin hM hxS
      have heNotE : e ∉ E_bdry := fun he => Finset.disjoint_left.mp hDisjSupp hxS (Finset.mem_map.mpr ⟨e, he, rfl⟩)
      have h1 : extendBoxG lo (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U) ω_ext (shiftedEmbedLink4D lo e) =
          pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U e := extendBoxG_apply_emb lo _ ω_ext e
      rw [h1]; unfold pinLinks
      change (if e ∈ E_bdry then U_bdry e else U e) = if embL e ∈ (defectSet4D U \ E_bdry).map embL then 1 else 0
      rw [if_neg heNotE]; simp only [Finset.mem_map', Finset.mem_sdiff, defectSet4D, Finset.mem_filter,
        Finset.mem_univ, true_and, heNotE, not_false_eq_true, and_true]
      rcases z2_cases (U e) with h | h <;> simp [h]
  have hFiberSum : ∀ g : Finset LinkZ4 → ℝ,
      (∑ U : Z2Config4D L, g ((defectSet4D U \ E_bdry).map embL)) =
        (2 : ℝ) ^ E_bdry.card * ∑ D ∈ Λ_int.powerset, g D := fun g => by
    change (∑ U : Link4D L → ZMod 2, g (((Finset.univ.filter fun e => U e = 1) \ E_bdry).map embL)) = _
    rw [sum_zmod2_sdiff_fiber E_bdry (fun R => g (R.map embL))]; congr 1
    refine Finset.sum_nbij' (fun R : Finset (Link4D L) => R.map embL)
      (fun T : Finset LinkZ4 => Finset.univ.filter fun e : Link4D L => embL e ∈ T)
      (fun R hR => Finset.mem_powerset.mpr fun x hx => by
        rcases Finset.mem_map.mp hx with ⟨e, heR, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨embedLink4D e, Finset.mem_map.mpr ⟨e, Finset.mem_univ _, rfl⟩, rfl⟩,
          fun hE => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hR heR)).2 (by rwa [Finset.mem_map'] at hE)⟩)
      (fun T hT => Finset.mem_powerset.mpr fun e he => by
        have hx := Finset.mem_powerset.mp hT (Finset.mem_filter.mp he).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hE => (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨e, hE, rfl⟩)⟩)
      (fun R _ => by ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map'])
      (fun T hT => by
        ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨e, he, hEq⟩ => hEq ▸ he, fun hx => by
          rcases Finset.mem_map.mp (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hx)).1 with ⟨_, hBox, rfl⟩
          rcases Finset.mem_map.mp hBox with ⟨e, _, rfl⟩; exact ⟨e, hx, rfl⟩⟩)
      (fun _ _ => rfl)
  unfold expectProcaBC4D
  have hNum : (∑ U : Z2Config4D L,
      F.fn (extendBoxG lo (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U) ω_ext) *
        boltzmannWeightProca4D β κ (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U)) =
      (c * (2 : ℝ) ^ E_bdry.card) *
        ∑ D ∈ Λ_int.powerset, evalObsOnDefects F D * boxDefectWeight (shiftedBoxPlaqs lo L) β κ (D ∪ D_bdry) := by
    simp_rw [hPinObs, hPinWeight, show ∀ a b : ℝ, a * (c * b) = c * (a * b) by intros; ring, ← Finset.mul_sum]
    rw [hFiberSum (fun D => evalObsOnDefects F D * boxDefectWeight (shiftedBoxPlaqs lo L) β κ (D ∪ D_bdry))]; ring
  have hDen : (∑ U : Z2Config4D L,
      boltzmannWeightProca4D β κ (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U)) =
      (c * (2 : ℝ) ^ E_bdry.card) *
        ∑ D ∈ Λ_int.powerset, boxDefectWeight (shiftedBoxPlaqs lo L) β κ (D ∪ D_bdry) := by
    simp_rw [hPinWeight, ← Finset.mul_sum]
    rw [hFiberSum (fun D => boxDefectWeight (shiftedBoxPlaqs lo L) β κ (D ∪ D_bdry))]; ring
  rw [hNum, hDen]
  have hcPos : 0 < c := Real.exp_pos _
  exact mul_div_mul_left _ _ (by positivity)

/-- Deep interior links of `[lo, lo + L]` at distance `≥ 2` from every boundary face. -/
def boxInteriorLinks (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset LinkZ4 :=
  (shiftedBoxLinks lo L).filter fun e => ∀ ρ : Fin 4, lo ρ + 2 ≤ e.2 ρ ∧ e.2 ρ + 3 ≤ lo ρ + (L ρ : ℤ)

lemma boxInteriorLinks_props (lo : SiteZ4) (L : Fin 4 → ℕ) :
    (∀ e ∈ boxInteriorLinks lo L, incidentPlaqsZ4 e ⊆ shiftedBoxPlaqs lo L) ∧
    (∀ e ∈ boxInteriorLinks lo L, ∀ e' ∈ (boxBoundaryLinks L).map (shiftedEmbedLink4D lo), ¬ linkAdjZ4 e e') ∧
    (∀ {S : Finset LinkZ4} {d : ℕ}, BoxLinkMargin lo L S (d + 2) →
      S ⊆ boxInteriorLinks lo L ∧ ∀ e, e ∉ boxInteriorLinks lo L → ∀ s ∈ S, d ≤ linkDistZ4 s e) := by
  refine ⟨fun e he p hp => ?_, fun e he e' he' hAdj => ?_, fun {S d} hM => ?_⟩
  · have hI := (Finset.mem_filter.mp he).2
    have hPedge : e ∈ plaqEdgesZ4 p := mem_incidentPlaqsZ4_iff.mp hp
    rcases p with ⟨⟨⟨α, β⟩, hlt⟩, w⟩
    have hNear : ∀ ρ : Fin 4, e.2 ρ - 1 ≤ w ρ ∧ w ρ ≤ e.2 ρ := fun ρ => by
      simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at hPedge
      rcases hPedge with h | h | h | h <;> rw [h] <;>
        (simp only [stepZ4, Function.update_apply]; (try split_ifs with hEq) <;> (try subst hEq) <;> omega)
    let nw : SiteZ4 := fun ρ => -lo ρ
    have hShiftEq : ∀ (u : SiteZ4) (q : PlaqZ4), shiftPlaqZ4 u q = (q.1, shiftSiteZ4 u q.2) := fun _ _ => rfl
    have hShiftIn : shiftPlaqZ4 nw (⟨(α, β), hlt⟩, w) ∈ boxPlaqs L := by
      rw [mem_boxPlaqs_iff, hShiftEq]
      refine ⟨fun ρ => ?_, fun ρ => ?_, ?_, ?_⟩
      · have := hI ρ; have := hNear ρ; simp [shiftSiteZ4, nw]; omega
      · have := hI ρ; have := hNear ρ; simp [shiftSiteZ4, nw]; omega
      · have := hI α; have := hNear α; simp [shiftSiteZ4, nw]; omega
      · have := hI β; have := hNear β; simp [shiftSiteZ4, nw]; omega
    refine Finset.mem_map.mpr ⟨shiftPlaqZ4 nw (⟨(α, β), hlt⟩, w), hShiftIn, ?_⟩
    rw [hShiftEq, hShiftEq]; exact Prod.ext rfl (funext fun ρ => by simp [shiftSiteZ4, nw])
  · have hI := (Finset.mem_filter.mp he).2
    rcases Finset.mem_map.mp he' with ⟨e₀, he₀B, rfl⟩
    rw [boxBoundaryLinks, Finset.mem_filter] at he₀B
    rcases he₀B.2 with ⟨ρ, hρ⟩
    have hD1 := linkDistZ4_le_one_of_linkAdjZ4 hAdj
    have hCoord : (e.2 ρ - (shiftedEmbedLink4D lo e₀).2 ρ).natAbs ≤ 1 :=
      (Finset.le_sup (f := fun σ => (e.2 σ - (shiftedEmbedLink4D lo e₀).2 σ).natAbs) (Finset.mem_univ ρ)).trans hD1
    have hEmb : (shiftedEmbedLink4D lo e₀).2 ρ = ((e₀.2.1 ρ).val : ℤ) + lo ρ := by
      rw [shiftedEmbedLink4D_apply]; rfl
    have hIρ := hI ρ; rw [hEmb] at hCoord
    rcases hρ with h0 | hL | ⟨rfl, hL1⟩ <;> omega
  · refine ⟨fun s hs => Finset.mem_filter.mpr ⟨mem_shiftedBoxLinks_iff.mpr fun ρ => ?_, fun ρ => ?_⟩, fun e heNot s hs => ?_⟩
    · have hMs := hM s hs ρ; simp only [linkLoZ4, linkHiZ4]; split_ifs <;> omega
    · have hMs := hM s hs ρ; omega
    · have hNotCoord : ∃ ρ : Fin 4, e.2 ρ < lo ρ + 2 ∨ lo ρ + (L ρ : ℤ) < e.2 ρ + 3 := by
        by_contra hAll; push Not at hAll
        exact heNot (Finset.mem_filter.mpr ⟨mem_shiftedBoxLinks_iff.mpr fun ρ => by
          have := hAll ρ; simp only [linkLoZ4, linkHiZ4]; split_ifs <;> omega, hAll⟩)
      rcases hNotCoord with ⟨ρ, hρ⟩
      have hMs := hM s hs ρ
      have hSup : (s.2 ρ - e.2 ρ).natAbs ≤ linkDistZ4 s e :=
        Finset.le_sup (f := fun σ => (s.2 σ - e.2 σ).natAbs) (Finset.mem_univ ρ)
      omega

end
end SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
