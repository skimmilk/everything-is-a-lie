/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.HoppingLoop
import EverythingIsALie.LatticeGauge.AbelianAndCluster.PolymerFreeEnergyDensity

/-!
# Coupled 4D Lattice QCD Link-Cluster Polymer Algebra & Exact Partition Function Representation

Establishes the foundational combinatorics and exact finite-volume polymer representation for
coupled 4D `SU(N)` Lattice QCD with `N_f` dynamical Wilson quarks on arbitrary finite boxes
`[lo, lo + L] ⊂ ℤ⁴`:

1. `LinkClusterZ4`, vertex-overlap incompatibility `vertIncompat`, translations `shiftLinkClusterZ4`,
   and connected link-animal counting `card_linkClusters_containing_le` (`≤ 2 * (2^17)^m`).
2. `qcdPartitionFnCoupled`, resummed box-independent cluster integrand `qcdClusterIntegrand`,
   box-independent activity `qcdPolymerActivity`, and the exact identity
   `qcdPartitionFnCoupled_eq_polymerZR`.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.LatticeGauge.SUNTemporal EverythingIsALie.LatticeGauge.SUND4Coupled
open EverythingIsALie.LatticeGauge.SUND4Bulk EverythingIsALie.LatticeGauge.Z2D4
open EverythingIsALie.LatticeGauge.Z2D4Thermo EverythingIsALie.LatticeGauge.SU2D4Bulk
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.LatticeFreeEnergy
open EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Vertex-Connected Link Clusters on `ℤ⁴` & Link-Animal Counting -/

/-- Nonempty finite vertex-connected link cluster in `ℤ⁴`. -/
abbrev LinkClusterZ4 := { E : Finset LinkZ4 // E.Nonempty ∧ IsVertConnectedZ4 E }

lemma reflTransGen_linkAdj_mono {A B : Finset LinkZ4} (hAB : A ⊆ B) {x y : LinkZ4}
    (h : Relation.ReflTransGen (linkAdjInZ4 A) x y) : Relation.ReflTransGen (linkAdjInZ4 B) x y := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact ih.tail ⟨hAB hab.1, hAB hab.2.1, hab.2.2⟩

lemma reflTransGen_linkAdj_symm {A : Finset LinkZ4} {x y : LinkZ4}
    (h : Relation.ReflTransGen (linkAdjInZ4 A) x y) : Relation.ReflTransGen (linkAdjInZ4 A) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact (Relation.ReflTransGen.single ⟨hab.2.1, hab.1, fun hd => hab.2.2 hd.symm⟩).trans ih

/-- Vertex-overlap incompatibility on `LinkClusterZ4` (disjoint vertices ⇒ disjoint links). -/
def vertIncompat (F₁ F₂ : LinkClusterZ4) : Prop := ¬ Disjoint (linkVertsZ4 F₁.1) (linkVertsZ4 F₂.1)

instance instDecidableRelVertIncompat : DecidableRel vertIncompat :=
  fun _ _ => by unfold vertIncompat; infer_instance

lemma vertIncompat_refl (F : LinkClusterZ4) : vertIncompat F F := by
  rcases F.2.1 with ⟨e, he⟩; unfold vertIncompat; rw [Finset.not_disjoint_iff]
  exact ⟨e.2, Finset.mem_biUnion.mpr ⟨e, he, by simp [linkEndsZ4]⟩, Finset.mem_biUnion.mpr ⟨e, he, by simp [linkEndsZ4]⟩⟩

lemma vertIncompat_symm {F₁ F₂ : LinkClusterZ4} (h : vertIncompat F₁ F₂) : vertIncompat F₂ F₁ := fun hd => h hd.symm

lemma disjoint_of_not_vertIncompat {F₁ F₂ : LinkClusterZ4} (h : ¬ vertIncompat F₁ F₂) : Disjoint F₁.1 F₂.1 := by
  rw [Finset.disjoint_left]; intro e he₁ he₂; apply h; unfold vertIncompat; rw [Finset.not_disjoint_iff]
  exact ⟨e.2, Finset.mem_biUnion.mpr ⟨e, he₁, by simp [linkEndsZ4]⟩, Finset.mem_biUnion.mpr ⟨e, he₂, by simp [linkEndsZ4]⟩⟩

/-- All `LinkClusterZ4` supported inside a finite link set `U ⊂ LinkZ4`. -/
def linkPolymersIn (U : Finset LinkZ4) : Finset LinkClusterZ4 := by
  classical
  exact U.powerset.attach.filterMap
    (fun s => if h : s.1.Nonempty ∧ IsVertConnectedZ4 s.1 then some ⟨s.1, h⟩ else none)
    (fun a b c ha hb => by
      split_ifs at ha hb with h1 h2
      · simp only [Option.mem_def, Option.some.injEq] at ha hb
        exact Subtype.ext (congrArg (Subtype.val : LinkClusterZ4 → Finset LinkZ4) (ha.trans hb.symm))
      · cases hb
      · cases ha
      · cases ha)

lemma mem_linkPolymersIn_iff {U : Finset LinkZ4} {F : LinkClusterZ4} : F ∈ linkPolymersIn U ↔ F.1 ⊆ U := by
  classical
  simp only [linkPolymersIn, Finset.mem_filterMap, Finset.mem_attach, true_and]
  exact ⟨fun ⟨⟨s, hs⟩, hEq⟩ => by split_ifs at hEq with h; simp only [Option.some.injEq] at hEq; subst hEq; exact Finset.mem_powerset.mp hs,
    fun hsub => ⟨⟨F.1, Finset.mem_powerset.mpr hsub⟩, by rw [dif_pos F.2]⟩⟩

def boxLinkPolymers (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset LinkClusterZ4 := linkPolymersIn (boxLinksZ4 lo L)

lemma mem_boxLinkPolymers_iff {lo : SiteZ4} {L : Fin 4 → ℕ} {F : LinkClusterZ4} :
    F ∈ boxLinkPolymers lo L ↔ F.1 ⊆ boxLinksZ4 lo L := mem_linkPolymersIn_iff

/-- Translation of `LinkClusterZ4` by `w ∈ ℤ⁴`. -/
lemma shiftLinkZ4Emb_linkEndsZ4 (w : SiteZ4) (e : LinkZ4) :
    linkEndsZ4 (shiftLinkZ4Emb w e) = (linkEndsZ4 e).map ⟨shiftSiteZ4 w, shiftSiteZ4_injective w⟩ := by
  ext v; simp only [linkEndsZ4, Finset.mem_insert, Finset.mem_singleton, Finset.mem_map,
    Function.Embedding.coeFn_mk, shiftLinkZ4Emb_apply]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨e.2, Or.inl rfl, rfl⟩
    · refine ⟨stepZ4 e.2 e.1, Or.inr rfl, funext fun ρ => ?_⟩
      by_cases h : ρ = e.1 <;> (simp [shiftSiteZ4, stepZ4, h]; try ring)
  · rintro ⟨x, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr (funext fun ρ => ?_)
      by_cases h : ρ = e.1 <;> (simp [shiftSiteZ4, stepZ4, h]; try ring)

lemma isVertConnectedZ4_map_shift (w : SiteZ4) {E : Finset LinkZ4} (hE : IsVertConnectedZ4 E) :
    IsVertConnectedZ4 (E.map (shiftLinkZ4Emb w)) := by
  have hlift : ∀ {x y : LinkZ4}, Relation.ReflTransGen (linkAdjInZ4 E) x y →
      Relation.ReflTransGen (linkAdjInZ4 (E.map (shiftLinkZ4Emb w))) (shiftLinkZ4Emb w x) (shiftLinkZ4Emb w y) := by
    intro x y hp; induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih =>
      refine ih.tail ⟨Finset.mem_map_of_mem _ hxy.1, Finset.mem_map_of_mem _ hxy.2.1, ?_⟩
      rw [shiftLinkZ4Emb_linkEndsZ4, shiftLinkZ4Emb_linkEndsZ4, Finset.not_disjoint_iff]
      rcases Finset.not_disjoint_iff.mp hxy.2.2 with ⟨v, hv₁, hv₂⟩
      exact ⟨shiftSiteZ4 w v, Finset.mem_map_of_mem _ hv₁, Finset.mem_map_of_mem _ hv₂⟩
  intro e₁ h₁ e₂ h₂
  rcases Finset.mem_map.mp h₁ with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp h₂ with ⟨b, hb, rfl⟩
  exact hlift (hE a ha b hb)

def shiftLinkClusterZ4 (w : SiteZ4) : LinkClusterZ4 ↪ LinkClusterZ4 where
  toFun F := ⟨F.1.map (shiftLinkZ4Emb w), F.2.1.map, isVertConnectedZ4_map_shift w F.2.2⟩
  inj' _ _ h := Subtype.ext (Finset.map_injective (shiftLinkZ4Emb w) (congrArg Subtype.val h))

@[simp] lemma shiftLinkClusterZ4_val (w : SiteZ4) (F : LinkClusterZ4) :
    (shiftLinkClusterZ4 w F).1 = F.1.map (shiftLinkZ4Emb w) := rfl

lemma vertIncompat_shift_iff (w : SiteZ4) (F₁ F₂ : LinkClusterZ4) :
    vertIncompat (shiftLinkClusterZ4 w F₁) (shiftLinkClusterZ4 w F₂) ↔ vertIncompat F₁ F₂ := by
  have hV : ∀ E : Finset LinkZ4, linkVertsZ4 (E.map (shiftLinkZ4Emb w)) =
      (linkVertsZ4 E).map ⟨shiftSiteZ4 w, shiftSiteZ4_injective w⟩ := fun E => by
    ext v; simp only [linkVertsZ4, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩; rw [shiftLinkZ4Emb_linkEndsZ4, Finset.mem_map] at hv
      rcases hv with ⟨x, hx, rfl⟩; exact ⟨x, ⟨e, he, hx⟩, rfl⟩
    · rintro ⟨x, ⟨e, he, hx⟩, rfl⟩
      exact ⟨shiftLinkZ4Emb w e, ⟨e, he, rfl⟩, by rw [shiftLinkZ4Emb_linkEndsZ4]; exact Finset.mem_map_of_mem _ hx⟩
  simp only [vertIncompat, shiftLinkClusterZ4_val, hV, Finset.not_disjoint_iff, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, hEq⟩⟩; exact ⟨v₁, hv₁, shiftSiteZ4_injective w hEq ▸ hv₂⟩
  · rintro ⟨v, hv₁, hv₂⟩; exact ⟨shiftSiteZ4 w v, ⟨v, hv₁, rfl⟩, ⟨v, hv₂, rfl⟩⟩

/-- Links incident to a vertex `v ∈ ℤ⁴` (`≤ 8`) and links sharing a vertex with `e` (`≤ 16`). -/
def siteIncidentLinksZ4 (v : SiteZ4) : Finset LinkZ4 :=
  (Finset.univ : Finset DirStep).image (stepLinkZ4 v)

lemma card_siteIncidentLinksZ4_le (v : SiteZ4) : (siteIncidentLinksZ4 v).card ≤ 8 :=
  Finset.card_image_le.trans_eq (by simp [Fintype.card_prod])

lemma mem_siteIncidentLinksZ4_iff {v : SiteZ4} {e : LinkZ4} :
    e ∈ siteIncidentLinksZ4 v ↔ v ∈ linkEndsZ4 e := by
  simp only [siteIncidentLinksZ4, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨d, rfl⟩; exact (mem_linkEndsZ4_stepLinkZ4 v d).1
  · intro hv; simp only [linkEndsZ4, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨(e.1, false), by simp [stepLinkZ4]⟩
    · refine ⟨(e.1, true), Prod.ext rfl (funext fun ρ => ?_)⟩
      by_cases h : ρ = e.1 <;> simp [stepLinkZ4, stepZ4, unstepZ4, h]

def linkNeighborsZ4 (e : LinkZ4) : Finset LinkZ4 := (linkEndsZ4 e).biUnion siteIncidentLinksZ4

lemma card_linkNeighborsZ4_le (e : LinkZ4) : (linkNeighborsZ4 e).card ≤ 16 :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ => card_siteIncidentLinksZ4_le _).trans
    (by calc ∑ _v ∈ linkEndsZ4 e, 8 = (linkEndsZ4 e).card * 8 := by simp
      _ ≤ 2 * 8 := Nat.mul_le_mul_right 8 Finset.card_le_two
      _ = 16 := by norm_num))

lemma mem_linkNeighborsZ4_iff {e₁ e₂ : LinkZ4} :
    e₂ ∈ linkNeighborsZ4 e₁ ↔ ¬ Disjoint (linkEndsZ4 e₁) (linkEndsZ4 e₂) := by
  simp only [linkNeighborsZ4, Finset.mem_biUnion, mem_siteIncidentLinksZ4_iff, Finset.not_disjoint_iff]

/-- Frontier-exploration superset of vertex-connected link sets of size `n` touching `A`. -/
private def linkFrontierSetsAux (n : ℕ) (A : Finset LinkZ4) : Finset (Finset LinkZ4) :=
  match n with
  | 0 => {∅}
  | n + 1 =>
      (A.powerset.filter (fun B => B.Nonempty ∧ B.card ≤ n + 1)).attach.biUnion fun ⟨B, hB⟩ =>
        have hlt : n + 1 - B.card < n + 1 := by
          have := Finset.one_le_card.mpr (Finset.mem_filter.mp hB).2.1; omega
        (linkFrontierSetsAux (n + 1 - B.card) (B.biUnion linkNeighborsZ4)).image (B ∪ ·)
termination_by n
decreasing_by exact hlt

private lemma card_linkFrontierSetsAux_le :
    ∀ (n : ℕ) (A : Finset LinkZ4), (linkFrontierSetsAux n A).card ≤ 2 ^ A.card * (2 ^ 17) ^ n := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A; cases n with
    | zero => unfold linkFrontierSetsAux; simp [Nat.one_le_two_pow]
    | succ n =>
      unfold linkFrontierSetsAux
      calc ((A.powerset.filter (fun B => B.Nonempty ∧ B.card ≤ n + 1)).attach.biUnion _).card
          ≤ ∑ x ∈ (A.powerset.filter (fun B => B.Nonempty ∧ B.card ≤ n + 1)).attach,
              ((linkFrontierSetsAux (n + 1 - x.1.card) (x.1.biUnion linkNeighborsZ4)).image (x.1 ∪ ·)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ (A.powerset.filter (fun B => B.Nonempty ∧ B.card ≤ n + 1)).attach, (2 ^ 17) ^ (n + 1) := by
            refine Finset.sum_le_sum fun ⟨B, hB⟩ _ => ?_
            have hBpos : 1 ≤ B.card := Finset.one_le_card.mpr (Finset.mem_filter.mp hB).2.1
            have hBle : B.card ≤ n + 1 := (Finset.mem_filter.mp hB).2.2
            have hlt : n + 1 - B.card < n + 1 := by omega
            have hnb : (B.biUnion linkNeighborsZ4).card ≤ 16 * B.card :=
              Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ => card_linkNeighborsZ4_le _).trans_eq (by simp [mul_comm]))
            calc ((linkFrontierSetsAux (n + 1 - B.card) (B.biUnion linkNeighborsZ4)).image (B ∪ ·)).card
                ≤ (linkFrontierSetsAux (n + 1 - B.card) (B.biUnion linkNeighborsZ4)).card := Finset.card_image_le
              _ ≤ 2 ^ (B.biUnion linkNeighborsZ4).card * (2 ^ 17) ^ (n + 1 - B.card) := ih _ hlt _
              _ ≤ 2 ^ (16 * B.card) * (2 ^ 17) ^ (n + 1 - B.card) :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hnb)
              _ = (2 ^ 16) ^ B.card * (2 ^ 17) ^ (n + 1 - B.card) := by rw [pow_mul]
              _ ≤ (2 ^ 17) ^ B.card * (2 ^ 17) ^ (n + 1 - B.card) :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
              _ = (2 ^ 17) ^ (n + 1) := by rw [← pow_add, Nat.add_sub_of_le hBle]
        _ ≤ 2 ^ A.card * (2 ^ 17) ^ (n + 1) := by
            simp only [Finset.sum_const, Finset.card_attach, smul_eq_mul]
            exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_powerset A))

private lemma mem_linkFrontierSetsAux_of_connected :
    ∀ (n : ℕ) (E A : Finset LinkZ4), E.card = n → (E.Nonempty → (E ∩ A).Nonempty) →
      (∀ e ∈ E, ∃ a ∈ E ∩ A, Relation.ReflTransGen (linkAdjInZ4 E) a e) →
      E ∈ linkFrontierSetsAux n A := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E A hCard hHit hReach
    cases n with
    | zero => unfold linkFrontierSetsAux; rw [Finset.card_eq_zero.mp hCard]; simp
    | succ n =>
      let B := E ∩ A
      have hBne : B.Nonempty := hHit (Finset.card_pos.mp (by omega))
      have hBsub : B ⊆ E := Finset.inter_subset_left
      have hBcard_le : B.card ≤ n + 1 := (Finset.card_le_card hBsub).trans_eq hCard
      have hBmem : B ∈ A.powerset.filter (fun X => X.Nonempty ∧ X.card ≤ n + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hBne, hBcard_le⟩
      let E' := E \ B
      have hE'_card : E'.card = n + 1 - B.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBsub, hCard]
      have hlt : n + 1 - B.card < n + 1 := by have := Finset.one_le_card.mpr hBne; omega
      have hE'_reach : ∀ e ∈ E', ∃ b ∈ E' ∩ (B.biUnion linkNeighborsZ4),
          Relation.ReflTransGen (linkAdjInZ4 E') b e := fun e he => by
        obtain ⟨a, ha, hpath⟩ := hReach e (Finset.sdiff_subset he)
        have hstep : ∀ {y}, y ∈ E' → Relation.ReflTransGen (linkAdjInZ4 E) a y →
            ∃ b ∈ E' ∩ (B.biUnion linkNeighborsZ4), Relation.ReflTransGen (linkAdjInZ4 E') b y := by
          intro y hy hp; induction hp with
          | refl => exact absurd ha (Finset.mem_sdiff.mp hy).2
          | @tail u v _ huv ihp =>
            by_cases huB : u ∈ B
            · refine ⟨v, Finset.mem_inter.mpr ⟨hy, Finset.mem_biUnion.mpr ⟨u, huB, mem_linkNeighborsZ4_iff.mpr huv.2.2⟩⟩, Relation.ReflTransGen.refl⟩
            · obtain ⟨b, hb, hbp⟩ := ihp (Finset.mem_sdiff.mpr ⟨huv.1, huB⟩)
              exact ⟨b, hb, hbp.tail ⟨Finset.mem_sdiff.mpr ⟨huv.1, huB⟩, hy, huv.2.2⟩⟩
        exact hstep he hpath
      have hE'_mem := ih (n + 1 - B.card) hlt E' (B.biUnion linkNeighborsZ4) hE'_card
        (fun hne => let ⟨e, he⟩ := hne; let ⟨b, hb, _⟩ := hE'_reach e he; ⟨b, hb⟩) hE'_reach
      unfold linkFrontierSetsAux; rw [Finset.mem_biUnion]
      exact ⟨⟨B, hBmem⟩, Finset.mem_attach _ _, Finset.mem_image.mpr ⟨E', hE'_mem, Finset.union_sdiff_of_subset hBsub⟩⟩

/-- Connected link-animal bound: `#{F : LinkClusterZ4 | e₀ ∈ F ∧ |F| = m} ≤ 2 * (2^17)^m`. -/
theorem card_linkClusters_containing_le (U : Finset LinkZ4) (e₀ : LinkZ4) (m : ℕ) :
    ((linkPolymersIn U).filter (fun F => e₀ ∈ F.1 ∧ F.1.card = m)).card ≤ 2 * (2 ^ 17) ^ m := by
  have hsub : ((linkPolymersIn U).filter (fun F => e₀ ∈ F.1 ∧ F.1.card = m)).image Subtype.val ⊆
      linkFrontierSetsAux m {e₀} := by
    intro E hE; rcases Finset.mem_image.mp hE with ⟨F, hF, rfl⟩
    have ⟨he₀, hcard⟩ := (Finset.mem_filter.mp hF).2
    exact mem_linkFrontierSetsAux_of_connected m F.1 {e₀} hcard
      (fun _ => ⟨e₀, Finset.mem_inter.mpr ⟨he₀, Finset.mem_singleton_self _⟩⟩)
      (fun e he => ⟨e₀, Finset.mem_inter.mpr ⟨he₀, Finset.mem_singleton_self _⟩, F.2.2 e₀ he₀ e he⟩)
  calc ((linkPolymersIn U).filter (fun F => e₀ ∈ F.1 ∧ F.1.card = m)).card
      = (((linkPolymersIn U).filter (fun F => e₀ ∈ F.1 ∧ F.1.card = m)).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (linkFrontierSetsAux m {e₀}).card := Finset.card_le_card hsub
    _ ≤ 2 ^ ({e₀} : Finset LinkZ4).card * (2 ^ 17) ^ m := card_linkFrontierSetsAux_le m {e₀}
    _ = 2 * (2 ^ 17) ^ m := by simp

/-! ### 2. Coupled 4D Dynamical-Quark QCD Partition Function & Exact Polymer Representation -/

/-- Coupled 4D `SU(N)` Lattice QCD partition function with `N_f` dynamical Wilson quarks. -/
def qcdPartitionFnCoupled (N : ℕ) (L : Fin 4 → ℕ) (β κ : ℝ) (Nf : ℕ) : ℝ :=
  ∫ U, (∏ p : Z2D4.Plaq4D L, linkWeight N β (plaqHol4D N U p)) * (wilsonDirac U κ).det.re ^ Nf
    ∂(μConfig4D N L)

/-- Plaquettes and vertex-connected link clusters contained in `F : Finset LinkZ4`. -/
def plaqsInLinks (F : Finset LinkZ4) : Finset PlaqZ4 :=
  (F.biUnion incidentPlaqsZ4).filter (fun p => plaqEdgesZ4 p ⊆ F)

lemma mem_plaqsInLinks_iff {F : Finset LinkZ4} {p : PlaqZ4} :
    p ∈ plaqsInLinks F ↔ plaqEdgesZ4 p ⊆ F := by
  simp only [plaqsInLinks, Finset.mem_filter, Finset.mem_biUnion, and_iff_right_iff_imp]
  intro hpF
  exact ⟨(p.1.1.1, p.2), hpF (by simp [plaqEdgesZ4]), mem_incidentPlaqsZ4_of_mem_edges (by simp [plaqEdgesZ4])⟩

def clustersInLinks (F : Finset LinkZ4) : Finset (Finset LinkZ4) :=
  @Finset.filter _ (fun E => E.Nonempty ∧ IsVertConnectedZ4 E) (Classical.decPred _) F.powerset

lemma mem_clustersInLinks_iff {F E : Finset LinkZ4} :
    E ∈ clustersInLinks F ↔ E ⊆ F ∧ E.Nonempty ∧ IsVertConnectedZ4 E := by
  simp [clustersInLinks]

def coverPairs (F : Finset LinkZ4) : Finset (Finset PlaqZ4 × Finset (Finset LinkZ4)) :=
  ((plaqsInLinks F).powerset ×ˢ (clustersInLinks F).powerset).filter
    (fun s => (s.1.biUnion plaqEdgesZ4) ∪ (s.2.biUnion id) = F)

lemma mem_coverPairs_iff {F : Finset LinkZ4} {s : Finset PlaqZ4 × Finset (Finset LinkZ4)} :
    s ∈ coverPairs F ↔ s.1 ⊆ plaqsInLinks F ∧ s.2 ⊆ clustersInLinks F ∧
      (s.1.biUnion plaqEdgesZ4) ∪ (s.2.biUnion id) = F := by
  simp [coverPairs, and_assoc]

/-- Resummed gauge+quark cluster integrand supported strictly on `F.1`. -/
def qcdClusterIntegrand (N Nf : ℕ) (β κ : ℝ) (F : LinkClusterZ4) (U : LinkZ4 → CompactSU N) : ℝ :=
  ∑ s ∈ coverPairs F.1,
    (∏ p ∈ s.1, plaqPerturb N β (plaqHolSUNZ4 U p)) * (∏ E ∈ s.2, quarkLoopPerturb N Nf κ E U)

/-- Box-independent, `ℤ⁴`-translation-invariant coupled 4D QCD polymer activity. -/
def qcdPolymerActivity (N Nf : ℕ) (β κ : ℝ) (F : LinkClusterZ4) : ℝ :=
  ∫ u : { e : LinkZ4 // e ∈ F.1 } → CompactSU N,
    qcdClusterIntegrand N Nf β κ F (extendByOneSUN u) ∂(Measure.pi fun _ => suNHaarMeasure N)

lemma qcdClusterIntegrand_eq_of_eq_on {N Nf : ℕ} {β κ : ℝ} {F : LinkClusterZ4}
    {U V : LinkZ4 → CompactSU N} (hUV : ∀ e ∈ F.1, U e = V e) :
    qcdClusterIntegrand N Nf β κ F U = qcdClusterIntegrand N Nf β κ F V := by
  unfold qcdClusterIntegrand
  refine Finset.sum_congr rfl fun s hs => ?_
  have ⟨hs1, hs2, _⟩ := mem_coverPairs_iff.mp hs
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun p hp => congrArg (plaqPerturb N β)
      (plaqHolSUNZ4_eq_of_eq_on_edges fun e he => hUV e (mem_plaqsInLinks_iff.mp (hs1 hp) he)))
    (Finset.prod_congr rfl fun E hE =>
      quarkLoopPerturb_eq_of_eq_on fun e he => hUV e ((mem_clustersInLinks_iff.mp (hs2 hE)).1 he))

private lemma plaqEdgesZ4_vertConnected (p : PlaqZ4) : IsVertConnectedZ4 (plaqEdgesZ4 p) := by
  let e1 : LinkZ4 := (p.1.1.1, p.2); let e2 : LinkZ4 := (p.1.1.2, stepZ4 p.2 p.1.1.1)
  let e3 : LinkZ4 := (p.1.1.1, stepZ4 p.2 p.1.1.2); let e4 : LinkZ4 := (p.1.1.2, p.2)
  have hE : plaqEdgesZ4 p = {e1, e2, e3, e4} := rfl
  have hm1 : e1 ∈ plaqEdgesZ4 p := by rw [hE]; simp
  have hm2 : e2 ∈ plaqEdgesZ4 p := by rw [hE]; simp
  have hm3 : e3 ∈ plaqEdgesZ4 p := by rw [hE]; simp
  have hm4 : e4 ∈ plaqEdgesZ4 p := by rw [hE]; simp
  have ha12 : linkAdjInZ4 (plaqEdgesZ4 p) e1 e2 := ⟨hm1, hm2, Finset.not_disjoint_iff.mpr ⟨stepZ4 p.2 p.1.1.1, by simp [e1, linkEndsZ4], by simp [e2, linkEndsZ4]⟩⟩
  have ha14 : linkAdjInZ4 (plaqEdgesZ4 p) e1 e4 := ⟨hm1, hm4, Finset.not_disjoint_iff.mpr ⟨p.2, by simp [e1, linkEndsZ4], by simp [e4, linkEndsZ4]⟩⟩
  have ha43 : linkAdjInZ4 (plaqEdgesZ4 p) e4 e3 := ⟨hm4, hm3, Finset.not_disjoint_iff.mpr ⟨stepZ4 p.2 p.1.1.2, by simp [e4, linkEndsZ4], by simp [e3, linkEndsZ4]⟩⟩
  have hfrom1 : ∀ e ∈ plaqEdgesZ4 p, Relation.ReflTransGen (linkAdjInZ4 (plaqEdgesZ4 p)) e1 e := fun e he => by
    rw [hE] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ha12
    · exact (Relation.ReflTransGen.single ha14).trans (Relation.ReflTransGen.single ha43)
    · exact Relation.ReflTransGen.single ha14
  exact fun a ha b hb => (reflTransGen_linkAdj_symm (hfrom1 a ha)).trans (hfrom1 b hb)

/-- Vertex-connected component decomposition of any finite link set `E ⊂ LinkZ4`. -/
def vertComp (E : Finset LinkZ4) (e : LinkZ4) : Finset LinkZ4 := by
  classical exact E.filter (fun e' => Relation.ReflTransGen (linkAdjInZ4 E) e e')

private lemma vertComp_cluster {E : Finset LinkZ4} {e : LinkZ4} (he : e ∈ E) :
    (vertComp E e).Nonempty ∧ IsVertConnectedZ4 (vertComp E e) := by
  classical
  refine ⟨⟨e, Finset.mem_filter.mpr ⟨he, Relation.ReflTransGen.refl⟩⟩, fun a ha b hb => ?_⟩
  have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
  have hpath := (reflTransGen_linkAdj_symm ha'.2).trans hb'.2
  have hlift : ∀ {u v}, Relation.ReflTransGen (linkAdjInZ4 E) e u → Relation.ReflTransGen (linkAdjInZ4 E) u v →
      Relation.ReflTransGen (linkAdjInZ4 (vertComp E e)) u v := by
    intro u v heu huv; induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | tail hux hxy ih =>
      exact ih.tail ⟨Finset.mem_filter.mpr ⟨hxy.1, heu.trans hux⟩,
        Finset.mem_filter.mpr ⟨hxy.2.1, (heu.trans hux).tail hxy⟩, hxy.2.2⟩
  exact hlift ha'.2 hpath

def vertComponents (E : Finset LinkZ4) : Finset LinkClusterZ4 := by
  classical exact E.attach.image fun ⟨e, he⟩ => ⟨vertComp E e, vertComp_cluster he⟩

lemma vertComponents_compatible {U E : Finset LinkZ4} (hEU : E ⊆ U) :
    vertComponents E ⊆ linkPolymersIn U ∧ IsCompatible vertIncompat (vertComponents E) ∧
    (vertComponents E).biUnion Subtype.val = E := by
  classical
  refine ⟨fun F hF => ?_, fun F₁ h₁ F₂ h₂ hne => ?_, ?_⟩
  · rcases Finset.mem_image.mp hF with ⟨⟨e, _⟩, _, rfl⟩
    exact mem_linkPolymersIn_iff.mpr ((Finset.filter_subset _ E).trans hEU)
  · rcases Finset.mem_image.mp h₁ with ⟨⟨e₁, _⟩, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨⟨e₂, _⟩, _, rfl⟩
    intro hinc; apply hne; apply Subtype.ext
    rcases Finset.not_disjoint_iff.mp hinc with ⟨v, hv₁, hv₂⟩
    rcases Finset.mem_biUnion.mp hv₁ with ⟨a, ha, hva⟩
    rcases Finset.mem_biUnion.mp hv₂ with ⟨b, hb, hvb⟩
    have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
    have hab : linkAdjInZ4 E a b := ⟨ha'.1, hb'.1, Finset.not_disjoint_iff.mpr ⟨v, hva, hvb⟩⟩
    have h12 : Relation.ReflTransGen (linkAdjInZ4 E) e₁ e₂ := (ha'.2.tail hab).trans (reflTransGen_linkAdj_symm hb'.2)
    ext x; simp only [vertComp, Finset.mem_filter]
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, (reflTransGen_linkAdj_symm h12).trans h⟩, fun ⟨hx, h⟩ => ⟨hx, h12.trans h⟩⟩
  · ext e; constructor
    · intro h; rcases Finset.mem_biUnion.mp h with ⟨F, hF, heF⟩
      rcases Finset.mem_image.mp hF with ⟨⟨a, _⟩, _, rfl⟩
      exact (Finset.mem_filter.mp heF).1
    · intro he
      refine Finset.mem_biUnion.mpr ⟨⟨vertComp E e, vertComp_cluster he⟩,
        Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩,
        Finset.mem_filter.mpr ⟨he, Relation.ReflTransGen.refl⟩⟩

private lemma exists_comp_supset {E A : Finset LinkZ4} (hAne : A.Nonempty)
    (hAc : IsVertConnectedZ4 A) (hAE : A ⊆ E) :
    ∃ F ∈ vertComponents E, A ⊆ F.1 := by
  classical
  rcases hAne with ⟨e₀, he₀⟩
  refine ⟨⟨vertComp E e₀, vertComp_cluster (hAE he₀)⟩,
    Finset.mem_image.mpr ⟨⟨e₀, hAE he₀⟩, Finset.mem_attach _ _, rfl⟩, fun e he =>
    Finset.mem_filter.mpr ⟨hAE he, reflTransGen_linkAdj_mono hAE (hAc e₀ he₀ e he)⟩⟩

private lemma vertComp_eq_of_compatible {Γ : Finset LinkClusterZ4} (hΓ : IsCompatible vertIncompat Γ)
    {F : LinkClusterZ4} (hF : F ∈ Γ) {e : LinkZ4} (he : e ∈ F.1) :
    vertComp (Γ.biUnion Subtype.val) e = F.1 := by
  classical
  ext e'; simp only [vertComp, Finset.mem_filter]; constructor
  · rintro ⟨_, hpath⟩
    induction hpath with
    | refl => exact he
    | @tail u v _ huv ih =>
      rcases Finset.mem_biUnion.mp huv.2.1 with ⟨F₁, hF₁, hvF₁⟩
      by_cases h10 : F₁ = F
      · exact h10 ▸ hvF₁
      · exfalso; apply hΓ F hF F₁ hF₁ (Ne.symm h10)
        rcases Finset.not_disjoint_iff.mp huv.2.2 with ⟨w, hwu, hwv⟩
        exact Finset.not_disjoint_iff.mpr ⟨w, Finset.mem_biUnion.mpr ⟨u, ih huv.1, hwu⟩, Finset.mem_biUnion.mpr ⟨v, hvF₁, hwv⟩⟩
  · intro he'
    have hsub : F.1 ⊆ Γ.biUnion Subtype.val := Finset.subset_biUnion_of_mem Subtype.val hF
    exact ⟨hsub he', reflTransGen_linkAdj_mono hsub (F.2.2 e he e' he')⟩

private lemma vertComponents_biUnion_eq {Γ : Finset LinkClusterZ4} (hΓ : IsCompatible vertIncompat Γ) :
    vertComponents (Γ.biUnion Subtype.val) = Γ := by
  classical
  ext F; constructor
  · intro hF; rcases Finset.mem_image.mp hF with ⟨⟨e, he⟩, _, rfl⟩
    rcases Finset.mem_biUnion.mp he with ⟨F₀, hF₀, heF₀⟩
    have hEq : (⟨vertComp (Γ.biUnion Subtype.val) e, vertComp_cluster he⟩ : LinkClusterZ4) = F₀ :=
      Subtype.ext (vertComp_eq_of_compatible hΓ hF₀ heF₀)
    convert hF₀
  · intro hF; rcases F.2.1 with ⟨e, he⟩
    have heS : e ∈ Γ.biUnion Subtype.val := Finset.mem_biUnion.mpr ⟨F, hF, he⟩
    have hEq : (⟨vertComp (Γ.biUnion Subtype.val) e, vertComp_cluster heS⟩ : LinkClusterZ4) = F :=
      Subtype.ext (vertComp_eq_of_compatible hΓ hF he)
    rw [← hEq]; exact Finset.mem_image.mpr ⟨⟨e, heS⟩, Finset.mem_attach _ _, rfl⟩

private lemma sum_prod_cover_eq_compatible {S₁ : Finset PlaqZ4} {S₂ : Finset (Finset LinkZ4)}
    {U : Finset LinkZ4}
    (hS₁ : ∀ p ∈ S₁, plaqEdgesZ4 p ⊆ U) (hS₁_mem : ∀ p, plaqEdgesZ4 p ⊆ U → p ∈ S₁)
    (hS₂ : ∀ E ∈ S₂, E ⊆ U ∧ E.Nonempty ∧ IsVertConnectedZ4 E)
    (hS₂_mem : ∀ E, E ⊆ U → E.Nonempty → IsVertConnectedZ4 E → E ∈ S₂)
    (fP : PlaqZ4 → ℝ) (fE : Finset LinkZ4 → ℝ) :
    (∏ p ∈ S₁, (1 + fP p)) * (∏ E ∈ S₂, (1 + fE E)) =
      ∑ Γ ∈ (linkPolymersIn U).powerset.filter (IsCompatible vertIncompat),
        ∏ F ∈ Γ, ∑ s ∈ coverPairs F.1, (∏ p ∈ s.1, fP p) * (∏ E ∈ s.2, fE E) := by
  rw [Finset.prod_one_add, Finset.prod_one_add, Finset.sum_mul]
  simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
  let Dom := S₁.powerset ×ˢ S₂.powerset
  let supp : Finset PlaqZ4 × Finset (Finset LinkZ4) → Finset LinkZ4 := fun s => (s.1.biUnion plaqEdgesZ4) ∪ (s.2.biUnion id)
  have hsupp_sub : ∀ s ∈ Dom, supp s ⊆ U := fun s hs => by
    have ⟨h1, h2⟩ := Finset.mem_product.mp hs
    exact Finset.union_subset (Finset.biUnion_subset.mpr fun p hp => hS₁ p (Finset.mem_powerset.mp h1 hp))
      (Finset.biUnion_subset.mpr fun E hE => (hS₂ E (Finset.mem_powerset.mp h2 hE)).1)
  have hmaps : ∀ s ∈ Dom, vertComponents (supp s) ∈ (linkPolymersIn U).powerset.filter (IsCompatible vertIncompat) :=
    fun s hs => let ⟨hsub, hcomp, _⟩ := vertComponents_compatible (hsupp_sub s hs)
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hcomp⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun Γ hΓ => ?_
  have hΓsub : Γ ⊆ linkPolymersIn U := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1
  have hΓcomp : IsCompatible vertIncompat Γ := (Finset.mem_filter.mp hΓ).2
  have hrec : ∀ s ∈ Dom.filter (fun s => vertComponents (supp s) = Γ),
      s.1 = Γ.biUnion (fun F => s.1.filter (fun p => plaqEdgesZ4 p ⊆ F.1)) ∧
      s.2 = Γ.biUnion (fun F => s.2.filter (fun E => E ⊆ F.1)) := fun s hs => by
    have ⟨hsDom, hsΓ⟩ := Finset.mem_filter.mp hs; have ⟨_, hs2⟩ := Finset.mem_product.mp hsDom
    refine ⟨?_, ?_⟩
    · ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun hp => ?_, fun ⟨_, _, hp, _⟩ => hp⟩
      obtain ⟨F, hF, hpF⟩ := exists_comp_supset ⟨(p.1.1.1, p.2), by simp [plaqEdgesZ4]⟩ (plaqEdgesZ4_vertConnected p)
        ((Finset.subset_biUnion_of_mem plaqEdgesZ4 hp).trans Finset.subset_union_left)
      exact ⟨F, hsΓ ▸ hF, hp, hpF⟩
    · ext E; simp only [Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun hE => ?_, fun ⟨_, _, hE, _⟩ => hE⟩
      have hEc := hS₂ E (Finset.mem_powerset.mp hs2 hE)
      obtain ⟨F, hF, hEF⟩ := exists_comp_supset hEc.2.1 hEc.2.2
        ((Finset.subset_biUnion_of_mem id hE).trans Finset.subset_union_right)
      exact ⟨F, hsΓ ▸ hF, hE, hEF⟩
  rw [Finset.prod_sum]
  refine Finset.sum_bij (fun s _ F _ => (s.1.filter (fun p => plaqEdgesZ4 p ⊆ F.1), s.2.filter (fun E => E ⊆ F.1)))
    ?_ ?_ ?_ ?_
  · intro s hs
    have ⟨hsDom, hsΓ⟩ := Finset.mem_filter.mp hs; have ⟨_, hs2⟩ := Finset.mem_product.mp hsDom
    rw [Finset.mem_pi]; intro F hF
    refine mem_coverPairs_iff.mpr ⟨fun p hp => mem_plaqsInLinks_iff.mpr (Finset.mem_filter.mp hp).2,
      fun E hE => let ⟨hE1, hEF⟩ := Finset.mem_filter.mp hE
        let hEc := hS₂ E (Finset.mem_powerset.mp hs2 hE1)
        mem_clustersInLinks_iff.mpr ⟨hEF, hEc.2.1, hEc.2.2⟩, ?_⟩
    ext e; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, id_eq]
    constructor
    · rintro (⟨p, ⟨_, hpF⟩, hep⟩ | ⟨E, ⟨_, hEF⟩, heE⟩); exact hpF hep; exact hEF heE
    · intro heF
      have heS : e ∈ supp s := by
        rw [← (vertComponents_compatible (hsupp_sub s hsDom)).2.2]
        exact Finset.mem_biUnion.mpr ⟨F, hsΓ.symm ▸ hF, heF⟩
      rcases Finset.mem_union.mp heS with hpS | hES
      · rcases Finset.mem_biUnion.mp hpS with ⟨p, hp, hep⟩
        obtain ⟨F', hF', hpF'⟩ := exists_comp_supset ⟨e, hep⟩ (plaqEdgesZ4_vertConnected p)
          ((Finset.subset_biUnion_of_mem plaqEdgesZ4 hp).trans Finset.subset_union_left)
        have hFF' : F = F' := by
          by_contra hne; exact Finset.disjoint_left.mp (disjoint_of_not_vertIncompat (hΓcomp F hF F' (hsΓ ▸ hF') hne)) heF (hpF' hep)
        exact Or.inl ⟨p, ⟨hp, hFF' ▸ hpF'⟩, hep⟩
      · rcases Finset.mem_biUnion.mp hES with ⟨E, hE, heE⟩
        have hEc := hS₂ E (Finset.mem_powerset.mp hs2 hE)
        obtain ⟨F', hF', hEF'⟩ := exists_comp_supset hEc.2.1 hEc.2.2
          ((Finset.subset_biUnion_of_mem id hE).trans Finset.subset_union_right)
        have hFF' : F = F' := by
          by_contra hne; exact Finset.disjoint_left.mp (disjoint_of_not_vertIncompat (hΓcomp F hF F' (hsΓ ▸ hF') hne)) heF (hEF' heE)
        exact Or.inr ⟨E, ⟨hE, hFF' ▸ hEF'⟩, heE⟩
  · intro s₁ hs₁ s₂ hs₂ hEq
    have hr1 := hrec s₁ hs₁; have hr2 := hrec s₂ hs₂
    exact Prod.ext (by rw [hr1.1, hr2.1]; exact Finset.biUnion_congr rfl fun F hF => congrArg Prod.fst (congrFun (congrFun hEq F) hF))
      (by rw [hr1.2, hr2.2]; exact Finset.biUnion_congr rfl fun F hF => congrArg Prod.snd (congrFun (congrFun hEq F) hF))
  · intro g hg
    let s : Finset PlaqZ4 × Finset (Finset LinkZ4) :=
      (Γ.attach.biUnion fun F => (g F.1 F.2).1, Γ.attach.biUnion fun F => (g F.1 F.2).2)
    have hcov : ∀ F hF, (g F hF).1 ⊆ plaqsInLinks F.1 ∧ (g F hF).2 ⊆ clustersInLinks F.1 ∧
        ((g F hF).1.biUnion plaqEdgesZ4) ∪ ((g F hF).2.biUnion id) = F.1 :=
      fun F hF => mem_coverPairs_iff.mp (Finset.mem_pi.mp hg F hF)
    have hsupp_eq : supp s = Γ.biUnion Subtype.val := by
      ext e; simp only [supp, s, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach, true_and, id_eq]
      constructor
      · rintro (⟨p, ⟨⟨F, hF⟩, hp⟩, hep⟩ | ⟨E, ⟨⟨F, hF⟩, hE⟩, heE⟩)
        · exact ⟨F, hF, (hcov F hF).2.2 ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp, hep⟩)⟩
        · exact ⟨F, hF, (hcov F hF).2.2 ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E, hE, heE⟩)⟩
      · rintro ⟨F, hF, heF⟩
        rw [← (hcov F hF).2.2, Finset.mem_union] at heF
        rcases heF with hp | hE
        · rcases Finset.mem_biUnion.mp hp with ⟨p, hp, hep⟩; exact Or.inl ⟨p, ⟨⟨F, hF⟩, hp⟩, hep⟩
        · rcases Finset.mem_biUnion.mp hE with ⟨E, hE, heE⟩; exact Or.inr ⟨E, ⟨⟨F, hF⟩, hE⟩, heE⟩
    have hsDom : s ∈ Dom := Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr fun p hp => by
      rcases Finset.mem_biUnion.mp hp with ⟨⟨F, hF⟩, _, hpF⟩
      exact hS₁_mem p ((mem_plaqsInLinks_iff.mp ((hcov F hF).1 hpF)).trans (mem_linkPolymersIn_iff.mp (hΓsub hF))),
      Finset.mem_powerset.mpr fun E hE => by
        rcases Finset.mem_biUnion.mp hE with ⟨⟨F, hF⟩, _, hEF⟩
        have hEc := mem_clustersInLinks_iff.mp ((hcov F hF).2.1 hEF)
        exact hS₂_mem E (hEc.1.trans (mem_linkPolymersIn_iff.mp (hΓsub hF))) hEc.2.1 hEc.2.2⟩
    refine ⟨s, Finset.mem_filter.mpr ⟨hsDom, by rw [hsupp_eq, vertComponents_biUnion_eq hΓcomp]⟩, funext fun F => funext fun hF => ?_⟩
    refine Prod.ext (by ext p; simp only [s, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach, true_and]
                        constructor
                        · rintro ⟨⟨⟨F₁, hF₁⟩, hp₁⟩, hpF⟩
                          by_cases h1 : F₁ = F; exact h1 ▸ hp₁
                          exfalso; exact Finset.disjoint_left.mp (disjoint_of_not_vertIncompat (hΓcomp F₁ hF₁ F hF h1))
                            (mem_plaqsInLinks_iff.mp ((hcov F₁ hF₁).1 hp₁) (by simp [plaqEdgesZ4] : (p.1.1.1, p.2) ∈ plaqEdgesZ4 p))
                            (hpF (by simp [plaqEdgesZ4] : (p.1.1.1, p.2) ∈ plaqEdgesZ4 p))
                        · intro hp; exact ⟨⟨⟨F, hF⟩, hp⟩, mem_plaqsInLinks_iff.mp ((hcov F hF).1 hp)⟩)
      (by ext E; simp only [s, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨⟨⟨F₁, hF₁⟩, hE₁⟩, hEF⟩
            by_cases h1 : F₁ = F; exact h1 ▸ hE₁
            exfalso; have hEc := mem_clustersInLinks_iff.mp ((hcov F₁ hF₁).2.1 hE₁)
            rcases hEc.2.1 with ⟨e, he⟩
            exact Finset.disjoint_left.mp (disjoint_of_not_vertIncompat (hΓcomp F₁ hF₁ F hF h1)) (hEc.1 he) (hEF he)
          · intro hE; exact ⟨⟨⟨F, hF⟩, hE⟩, (mem_clustersInLinks_iff.mp ((hcov F hF).2.1 hE)).1⟩)
  · intro s hs
    have ⟨hsDom, _⟩ := Finset.mem_filter.mp hs; have ⟨_, hs2⟩ := Finset.mem_product.mp hsDom
    have hr := hrec s hs; rw [Finset.prod_mul_distrib]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [Finset.prod_attach Γ (fun F => ∏ p ∈ s.1.filter (fun p => plaqEdgesZ4 p ⊆ F.1), fP p),
        ← Finset.prod_biUnion, ← hr.1]
      intro F₁ h₁ F₂ h₂ hne; simp only [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
      exact Finset.disjoint_left.mp (disjoint_of_not_vertIncompat (hΓcomp F₁ h₁ F₂ h₂ hne))
        ((Finset.mem_filter.mp hp₁).2 (by simp [plaqEdgesZ4] : (p.1.1.1, p.2) ∈ plaqEdgesZ4 p))
        ((Finset.mem_filter.mp hp₂).2 (by simp [plaqEdgesZ4] : (p.1.1.1, p.2) ∈ plaqEdgesZ4 p))
    · rw [Finset.prod_attach Γ (fun F => ∏ E ∈ s.2.filter (fun E => E ⊆ F.1), fE E),
        ← Finset.prod_biUnion, ← hr.2]
      intro F₁ h₁ F₂ h₂ hne; simp only [Function.onFun, Finset.disjoint_left]; intro E hE₁ hE₂
      have hEc := hS₂ E (Finset.mem_powerset.mp hs2 (Finset.mem_filter.mp hE₁).1)
      rcases hEc.2.1 with ⟨e, he⟩
      exact Finset.disjoint_left.mp (disjoint_of_not_vertIncompat (hΓcomp F₁ h₁ F₂ h₂ hne))
        ((Finset.mem_filter.mp hE₁).2 he) ((Finset.mem_filter.mp hE₂).2 he)

/-- Exact coupled 4D QCD integrand expansion into compatible `LinkClusterZ4` polymers. -/
theorem qcd_integrand_eq_sum_compatible {N Nf : ℕ} {L : Fin 4 → ℕ}
    (lo : SiteZ4) (β : ℝ) {κ : ℝ} (hκ : |κ| ≤ 1 / 32) (U : Config4D N L) :
    (∏ p : Z2D4.Plaq4D L, (linkWeight N β (plaqHol4D N U p) / linkPartition N β)) * (wilsonDirac U κ).det.re ^ Nf =
      ∑ Γ ∈ (boxLinkPolymers lo L).powerset.filter (IsCompatible vertIncompat),
        ∏ F ∈ Γ, qcdClusterIntegrand N Nf β κ F (extendBoxSUN lo U) := by
  have hP : ∏ p : Z2D4.Plaq4D L, (linkWeight N β (plaqHol4D N U p) / linkPartition N β) =
      ∏ p ∈ boxPlaqsZ4 lo L, (1 + plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo U) p)) := by
    rw [boxPlaqsZ4, Finset.prod_map]; exact Finset.prod_congr rfl fun p _ => by rw [plaqHolSUNZ4_extendBoxSUN lo U p, plaqPerturb]; ring
  rw [hP, wilsonDirac_det_re_pow_eq_prod_one_add lo U hκ Nf]
  exact sum_prod_cover_eq_compatible
    (fun p hp => by rcases Finset.mem_map.mp hp with ⟨p4, _, rfl⟩; rw [embedPlaqZ4_edges]; intro e he; rcases Finset.mem_map.mp he with ⟨e4, _, rfl⟩; exact mem_boxLinksZ4_iff.mpr ⟨e4, rfl⟩)
    (fun p hpE => by
      have h1 := (exists_embedLinkZ4_iff (lo := lo) (L := L) (p.1.1.1, p.2)).mp (mem_boxLinksZ4_iff.mp (hpE (by simp [plaqEdgesZ4] : (p.1.1.1, p.2) ∈ plaqEdgesZ4 p)))
      have h2 := (exists_embedLinkZ4_iff (lo := lo) (L := L) (p.1.1.2, p.2)).mp (mem_boxLinksZ4_iff.mp (hpE (by simp [plaqEdgesZ4] : (p.1.1.2, p.2) ∈ plaqEdgesZ4 p)))
      exact mem_boxPlaqsZ4_iff.mpr ⟨fun ρ => (h1.1 ρ).1, fun ρ => (h1.1 ρ).2, h1.2, h2.2⟩)
    (fun E hE => mem_boxLinkClusters_iff.mp hE) (fun E hsub hne hc => mem_boxLinkClusters_iff.mpr ⟨hsub, hne, hc⟩)
    (fun p => plaqPerturb N β (plaqHolSUNZ4 (extendBoxSUN lo U) p)) (fun E => quarkLoopPerturb N Nf κ E (extendBoxSUN lo U))

end
end EverythingIsALie.LatticeGauge.WilsonFermions4D
