/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.AbelianAndCluster.PolymerClusterExpansion
import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2SpatialCouplingGap

/-!
# 4D `ℤ₂` Lattice Gauge Theory: Ambient Closed-Surface Polymers & Kotecký–Preiss Decay

Embeds the coupled 4D Euclidean `ℤ₂` Wegner lattice gauge theory (`LatticeZ2D4AreaLaw.lean`) on
arbitrary finite open-boundary boxes `L : Fin 4 → ℕ` into a single ambient `ℤ⁴` plaquette lattice
so that nested boxes form a monotone sequence of `Finset Polymer4D` inside one fixed polymer type:
- Closed, link-connected 2-surface polymers `Polymer4D` with shared-link incompatibility
  `incompat4D` (`incompat4D_refl`, `incompat4D_symm`).
- Exact connected-component bijection (`closedSurfacesIn_sum_eq_polymerZ`) and high-temperature
  polymer partition function identity (`Z4D_eq_cosh_mul_polymerZ`).
- Exact minimal closed-surface area `6 ≤ γ.plaqs.card` (`card_polymer4D_ge_six`), Klarner–Peierls
  counting on `PlaqZ4`, and volume-uniform two-weight Kotecký–Preiss decay
  (`koteckyPreissDecayCond_4d`) with explicit witness (`kp4D_window_inhabited`).
-/

namespace EverythingIsALie.LatticeGauge.Z2D4Thermo
open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.Z2D4 EverythingIsALie.LatticeGauge.PolymerCluster
open scoped BigOperators

/-! ### 1. Ambient 4D Lattice `ℤ⁴`, Plaquette Incidence & Max Coordinate -/

abbrev SiteZ4 := Fin 4 → ℤ
abbrev LinkZ4 := Fin 4 × SiteZ4
abbrev DirPair4 := { μν : Fin 4 × Fin 4 // μν.1 < μν.2 }
abbrev PlaqZ4 := DirPair4 × SiteZ4

def stepZ4 (v : SiteZ4) (μ : Fin 4) : SiteZ4 := Function.update v μ (v μ + 1)
def unstepZ4 (v : SiteZ4) (μ : Fin 4) : SiteZ4 := Function.update v μ (v μ - 1)
lemma stepZ4_unstepZ4 (v : SiteZ4) (μ : Fin 4) : stepZ4 (unstepZ4 v μ) μ = v := by funext ρ; by_cases h : ρ = μ <;> simp [stepZ4, unstepZ4, h]
lemma unstepZ4_stepZ4 (v : SiteZ4) (μ : Fin 4) : unstepZ4 (stepZ4 v μ) μ = v := by funext ρ; by_cases h : ρ = μ <;> simp [stepZ4, unstepZ4, h]
lemma stepZ4_ne_self (v : SiteZ4) (μ : Fin 4) : stepZ4 v μ ≠ v := fun h => by have := congrFun h μ; simp [stepZ4] at this

/-- The 4 boundary links of an elementary 4D plaquette in `ℤ⁴`. -/
def plaqEdgesZ4 (p : PlaqZ4) : Finset LinkZ4 :=
  {(p.1.1.1, p.2), (p.1.1.2, stepZ4 p.2 p.1.1.1), (p.1.1.1, stepZ4 p.2 p.1.1.2), (p.1.1.2, p.2)}

lemma card_plaqEdgesZ4 (p : PlaqZ4) : (plaqEdgesZ4 p).card = 4 := by
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩; have hne : μ ≠ ν := ne_of_lt hlt
  have h13 : (μ, v) ≠ (μ, stepZ4 v ν) := fun h => (stepZ4_ne_self v ν).symm (congrArg Prod.snd h)
  have h24 : (ν, stepZ4 v μ) ≠ (ν, v) := fun h => stepZ4_ne_self v μ (congrArg Prod.snd h)
  have hD : ∀ {a b : Fin 4} {u w : SiteZ4}, a ≠ b → (a, u) ≠ (b, w) := fun h hEq => h (congrArg Prod.fst hEq)
  simp [plaqEdgesZ4, h13, h24, hD hne, hD hne.symm]

private def mkPlaqZ4 (μ ν : Fin 4) (hne : μ ≠ ν) (v : SiteZ4) : PlaqZ4 :=
  if h : μ < ν then (⟨(μ, ν), h⟩, v) else (⟨(ν, μ), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩, v)
def incidentPlaqsZ4 (e : LinkZ4) : Finset PlaqZ4 :=
  ((Finset.univ : Finset (Fin 4)).erase e.1).biUnion fun ν =>
    if hne : e.1 ≠ ν then {mkPlaqZ4 e.1 ν hne e.2, mkPlaqZ4 e.1 ν hne (unstepZ4 e.2 ν)} else ∅

lemma card_incidentPlaqsZ4_le_six (e : LinkZ4) : (incidentPlaqsZ4 e).card ≤ 6 := by
  have hE : ((Finset.univ : Finset (Fin 4)).erase e.1).card = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
  calc (incidentPlaqsZ4 e).card
      ≤ ∑ ν ∈ (Finset.univ : Finset (Fin 4)).erase e.1,
          (if hne : e.1 ≠ ν then ({mkPlaqZ4 e.1 ν hne e.2, mkPlaqZ4 e.1 ν hne (unstepZ4 e.2 ν)} : Finset PlaqZ4) else ∅).card := Finset.card_biUnion_le
    _ ≤ ∑ _ν ∈ (Finset.univ : Finset (Fin 4)).erase e.1, 2 := Finset.sum_le_sum fun ν _ => by split_ifs; exact Finset.card_le_two; simp
    _ = 6 := by simp [hE]

lemma mem_incidentPlaqsZ4_of_mem_edges {e : LinkZ4} {p : PlaqZ4} (h : e ∈ plaqEdgesZ4 p) : p ∈ incidentPlaqsZ4 e := by
  rcases p with ⟨⟨⟨α, β⟩, hlt⟩, w⟩; simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact Finset.mem_biUnion.mpr ⟨β, Finset.mem_erase.mpr ⟨ne_of_gt hlt, Finset.mem_univ _⟩, by simp [ne_of_lt hlt, mkPlaqZ4, hlt]⟩
  · exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_erase.mpr ⟨ne_of_lt hlt, Finset.mem_univ _⟩, by simp [ne_of_gt hlt, mkPlaqZ4, not_lt.mpr (le_of_lt hlt), unstepZ4_stepZ4]⟩
  · exact Finset.mem_biUnion.mpr ⟨β, Finset.mem_erase.mpr ⟨ne_of_gt hlt, Finset.mem_univ _⟩, by simp [ne_of_lt hlt, mkPlaqZ4, hlt, unstepZ4_stepZ4]⟩
  · exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_erase.mpr ⟨ne_of_lt hlt, Finset.mem_univ _⟩, by simp [ne_of_gt hlt, mkPlaqZ4, not_lt.mpr (le_of_lt hlt)]⟩

lemma mem_edges_of_mem_incidentPlaqsZ4 {e : LinkZ4} {p : PlaqZ4} (h : p ∈ incidentPlaqsZ4 e) : e ∈ plaqEdgesZ4 p := by
  rcases Finset.mem_biUnion.mp h with ⟨ν, _, hp⟩; split_ifs at hp with hne
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> unfold mkPlaqZ4 <;> split_ifs <;> simp [plaqEdgesZ4, stepZ4_unstepZ4]
  · exact absurd hp (Finset.notMem_empty _)

def sharesLinkZ4 (p q : PlaqZ4) : Prop := ∃ e ∈ plaqEdgesZ4 p, e ∈ plaqEdgesZ4 q
instance instDecidableRelSharesLinkZ4 : DecidableRel sharesLinkZ4 := fun _ _ => by unfold sharesLinkZ4; infer_instance
lemma sharesLinkZ4_refl (p : PlaqZ4) : sharesLinkZ4 p p := ⟨(p.1.1.1, p.2), Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
lemma sharesLinkZ4_symm {p q : PlaqZ4} (h : sharesLinkZ4 p q) : sharesLinkZ4 q p := let ⟨e, h1, h2⟩ := h; ⟨e, h2, h1⟩

def plaqNeighborsZ4 (p : PlaqZ4) : Finset PlaqZ4 := ((plaqEdgesZ4 p).biUnion incidentPlaqsZ4).erase p
lemma mem_plaqNeighborsZ4_iff {p q : PlaqZ4} : q ∈ plaqNeighborsZ4 p ↔ q ≠ p ∧ sharesLinkZ4 p q := by
  simp only [plaqNeighborsZ4, Finset.mem_erase, Finset.mem_biUnion, sharesLinkZ4]
  exact ⟨fun ⟨hne, e, hep, heq⟩ => ⟨hne, e, hep, mem_edges_of_mem_incidentPlaqsZ4 heq⟩,
    fun ⟨hne, e, hep, heq⟩ => ⟨hne, e, hep, mem_incidentPlaqsZ4_of_mem_edges heq⟩⟩
lemma card_plaqNeighborsZ4_le_twenty (p : PlaqZ4) : (plaqNeighborsZ4 p).card ≤ 20 := by
  have hSub : plaqNeighborsZ4 p ⊆ (plaqEdgesZ4 p).biUnion (fun e => (incidentPlaqsZ4 e).erase p) := fun q hq => by
    rcases Finset.mem_erase.mp hq with ⟨hne, hB⟩; rcases Finset.mem_biUnion.mp hB with ⟨e, hep, heq⟩
    exact Finset.mem_biUnion.mpr ⟨e, hep, Finset.mem_erase.mpr ⟨hne, heq⟩⟩
  calc (plaqNeighborsZ4 p).card ≤ ((plaqEdgesZ4 p).biUnion (fun e => (incidentPlaqsZ4 e).erase p)).card := Finset.card_le_card hSub
    _ ≤ ∑ e ∈ plaqEdgesZ4 p, ((incidentPlaqsZ4 e).erase p).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ plaqEdgesZ4 p, 5 := Finset.sum_le_sum fun e he => by rw [Finset.card_erase_of_mem (mem_incidentPlaqsZ4_of_mem_edges he)]; have := card_incidentPlaqsZ4_le_six e; omega
    _ = 20 := by simp [card_plaqEdgesZ4]

/-- Maximum vertex coordinate of a plaquette `p` (and link `e`) in `ℤ⁴`. -/
def plaqMaxZ4 (p : PlaqZ4) : ℤ := (Finset.univ : Finset (Fin 4)).sup' Finset.univ_nonempty (fun ρ => p.2 ρ + if ρ = p.1.1.1 ∨ ρ = p.1.1.2 then 1 else 0)
def linkMaxZ4 (e : LinkZ4) : ℤ := (Finset.univ : Finset (Fin 4)).sup' Finset.univ_nonempty (fun ρ => e.2 ρ + if ρ = e.1 then 1 else 0)
lemma plaqMaxZ4_le_iff {p : PlaqZ4} {M : ℤ} :
    plaqMaxZ4 p ≤ M ↔ ∀ ρ : Fin 4, p.2 ρ + (if ρ = p.1.1.1 ∨ ρ = p.1.1.2 then 1 else 0) ≤ M := by simp [plaqMaxZ4, Finset.sup'_le_iff]
lemma linkMaxZ4_bounds_of_mem_edges {e : LinkZ4} {p : PlaqZ4} (he : e ∈ plaqEdgesZ4 p) :
    plaqMaxZ4 p - 1 ≤ linkMaxZ4 e ∧ linkMaxZ4 e ≤ plaqMaxZ4 p := by
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩; have hne : μ ≠ ν := ne_of_lt hlt
  simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at he
  have hBound : ∀ (a b : Fin 4 → ℤ), (∀ ρ, a ρ - 1 ≤ b ρ ∧ b ρ ≤ a ρ) →
      (Finset.univ.sup' Finset.univ_nonempty a) - 1 ≤ Finset.univ.sup' Finset.univ_nonempty b ∧
      Finset.univ.sup' Finset.univ_nonempty b ≤ Finset.univ.sup' Finset.univ_nonempty a := fun a b hab =>
    ⟨by rw [sub_le_iff_le_add, Finset.sup'_le_iff]; intro ρ _; have := (hab ρ).1; have := Finset.le_sup' b (Finset.mem_univ ρ); omega,
     by rw [Finset.sup'_le_iff]; intro ρ _; exact (hab ρ).2.trans (Finset.le_sup' a (Finset.mem_univ ρ))⟩
  rcases he with rfl | rfl | rfl | rfl <;> exact hBound _ _ fun ρ => by by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν <;> simp [stepZ4, h1, h2, hne, hne.symm]
lemma plaqMaxZ4_le_add_one_of_sharesLink {p q : PlaqZ4} (h : sharesLinkZ4 p q) : plaqMaxZ4 q ≤ plaqMaxZ4 p + 1 := by
  rcases h with ⟨e, hep, heq⟩; have := (linkMaxZ4_bounds_of_mem_edges hep).2; have := (linkMaxZ4_bounds_of_mem_edges heq).1; omega

/-! ### 2. Finite Boxes & Embedding from `LatticeZ2D4AreaLaw` -/

abbrev isoBox (n : ℕ) : Fin 4 → ℕ := fun _ => n
def embedSite4D {L : Fin 4 → ℕ} (v : Site4D L) : SiteZ4 := fun μ => ((v μ).1 : ℤ)
def embedLink4D {L : Fin 4 → ℕ} : Link4D L ↪ LinkZ4 :=
  ⟨fun e => (e.1, embedSite4D e.2.1), fun ⟨μ₁, ⟨v₁, _⟩⟩ ⟨μ₂, ⟨v₂, _⟩⟩ h => by
    have hμ : μ₁ = μ₂ := congrArg Prod.fst h; subst hμ
    have hv : v₁ = v₂ := funext fun ρ => Fin.ext (Int.ofNat.inj (congrFun (congrArg Prod.snd h) ρ)); subst hv; rfl⟩
def embedPlaq4D {L : Fin 4 → ℕ} : Plaq4D L ↪ PlaqZ4 :=
  ⟨fun p => (⟨(p.1, p.2.1), p.2.2.2.1⟩, embedSite4D p.2.2.1),
   fun ⟨μ₁, ν₁, ⟨v₁, _, _, _⟩⟩ ⟨μ₂, ν₂, ⟨v₂, _, _, _⟩⟩ h => by
    have h1 := congrArg (fun p : PlaqZ4 => p.1.1.1) h; dsimp at h1; subst h1
    have h2 := congrArg (fun p : PlaqZ4 => p.1.1.2) h; dsimp at h2; subst h2
    have hv : v₁ = v₂ := funext fun ρ => Fin.ext (Int.ofNat.inj (congrFun (congrArg Prod.snd h) ρ)); subst hv; rfl⟩
@[simp] lemma embedLink4D_eq {L : Fin 4 → ℕ} (e : Link4D L) : embedLink4D e = (e.1, embedSite4D e.2.1) := rfl
@[simp] lemma embedPlaq4D_fst {L : Fin 4 → ℕ} (p : Plaq4D L) : (embedPlaq4D p).1 = ⟨(p.1, p.2.1), p.2.2.2.1⟩ := rfl
@[simp] lemma embedPlaq4D_snd {L : Fin 4 → ℕ} (p : Plaq4D L) : (embedPlaq4D p).2 = embedSite4D p.2.2.1 := rfl

def boxPlaqs (L : Fin 4 → ℕ) : Finset PlaqZ4 := (Finset.univ : Finset (Plaq4D L)).map (embedPlaq4D (L := L))
lemma card_boxPlaqs (L : Fin 4 → ℕ) : (boxPlaqs L).card = Fintype.card (Plaq4D L) := by simp [boxPlaqs]
lemma mem_boxPlaqs_iff {L : Fin 4 → ℕ} {p : PlaqZ4} :
    p ∈ boxPlaqs L ↔ (∀ ρ : Fin 4, 0 ≤ p.2 ρ) ∧ (∀ ρ : Fin 4, p.2 ρ ≤ (L ρ : ℤ)) ∧ p.2 p.1.1.1 < (L p.1.1.1 : ℤ) ∧ p.2 p.1.1.2 < (L p.1.1.2 : ℤ) := by
  simp only [boxPlaqs, Finset.mem_map, Finset.mem_univ, true_and]; constructor
  · rintro ⟨⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩, rfl⟩
    refine ⟨fun _ => Int.natCast_nonneg _, fun ρ => ?_, ?_, ?_⟩
    · simp only [embedPlaq4D_snd, embedSite4D]; have := (v ρ).2; omega
    · simp only [embedPlaq4D_fst, embedPlaq4D_snd, embedSite4D]; omega
    · simp only [embedPlaq4D_fst, embedPlaq4D_snd, embedSite4D]; omega
  · rintro ⟨h0, hle, hμ, hν⟩; rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩; dsimp only at h0 hle hμ hν
    refine ⟨⟨μ, ν, ⟨fun ρ => ⟨(v ρ).toNat, by have := h0 ρ; have := hle ρ; omega⟩,
      hlt, by dsimp only; have := h0 μ; omega, by dsimp only; have := h0 ν; omega⟩⟩, ?_⟩
    exact Prod.ext (Subtype.ext rfl) (funext fun ρ => by simp [embedSite4D, Int.toNat_of_nonneg (h0 ρ)])
lemma boxPlaqs_mono {L₁ L₂ : Fin 4 → ℕ} (h : ∀ ρ, L₁ ρ ≤ L₂ ρ) : boxPlaqs L₁ ⊆ boxPlaqs L₂ := fun _ hp => by
  rw [mem_boxPlaqs_iff] at hp ⊢
  exact ⟨hp.1, fun ρ => (hp.2.1 ρ).trans (by exact_mod_cast h ρ), lt_of_lt_of_le hp.2.2.1 (by exact_mod_cast h _), lt_of_lt_of_le hp.2.2.2 (by exact_mod_cast h _)⟩
lemma mem_boxPlaqs_isoBox_iff {n : ℕ} {p : PlaqZ4} :
    p ∈ boxPlaqs (isoBox n) ↔ (∀ ρ : Fin 4, 0 ≤ p.2 ρ) ∧ plaqMaxZ4 p ≤ (n : ℤ) := by
  rw [mem_boxPlaqs_iff, plaqMaxZ4_le_iff]; simp only [isoBox]; constructor
  · rintro ⟨h0, hle, h1, h2⟩; refine ⟨h0, fun ρ => ?_⟩
    by_cases h : ρ = p.1.1.1 ∨ ρ = p.1.1.2
    · rw [if_pos h]; rcases h with rfl | rfl <;> omega
    · rw [if_neg h]; have := hle ρ; omega
  · rintro ⟨h0, hmax⟩
    exact ⟨h0, fun ρ => by have := hmax ρ; split_ifs at this <;> omega,
      by have := hmax p.1.1.1; simp at this; omega, by have := hmax p.1.1.2; simp at this; omega⟩
lemma embedPlaq4D_edges {L : Fin 4 → ℕ} (p : Plaq4D L) : plaqEdgesZ4 (embedPlaq4D p) = (plaq4DEdges p).map embedLink4D := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  have hStep : ∀ (α : Fin 4) (h : (v α).1 < L α), embedSite4D (stepSite v α h) = stepZ4 (embedSite4D v) α := fun α h => by
    funext ρ; by_cases hρ : ρ = α; (subst hρ; simp [embedSite4D, stepSite, stepZ4]); simp [embedSite4D, stepSite, stepZ4, hρ]
  ext e; simp [plaqEdgesZ4, plaq4DEdges, hStep]

/-! ### 3. Closed 2-Surface Polymers `Polymer4D`, Connected Components & Partition Function -/

def boundaryZ4 (S : Finset PlaqZ4) (e : LinkZ4) : ZMod 2 := ∑ p ∈ S, if e ∈ plaqEdgesZ4 p then (1 : ZMod 2) else 0
lemma boundaryZ4_disjoint_union {A B : Finset PlaqZ4} (h : Disjoint A B) (e : LinkZ4) :
    boundaryZ4 (A ∪ B) e = boundaryZ4 A e + boundaryZ4 B e := by simp only [boundaryZ4, Finset.sum_union h]
def adjInZ4 (S : Finset PlaqZ4) (p q : PlaqZ4) : Prop := p ∈ S ∧ q ∈ S ∧ sharesLinkZ4 p q
def IsLinkConnectedZ4 (S : Finset PlaqZ4) : Prop := ∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (adjInZ4 S) p q
def IsClosedSurfaceZ4 (S : Finset PlaqZ4) : Prop := ∀ e : LinkZ4, boundaryZ4 S e = 0

lemma boundaryZ4_map_embedLink4D {L : Fin 4 → ℕ} (S : Finset (Plaq4D L)) (e : Link4D L) :
    boundaryZ4 (S.map embedPlaq4D) (embedLink4D e) = boundary4D S e := by
  simp only [boundaryZ4, boundary4D, Finset.sum_map]
  exact Finset.sum_congr rfl fun p _ => by simp only [embedPlaq4D_edges, Finset.mem_map']
lemma boundaryZ4_map_eq_zero_of_not_range {L : Fin 4 → ℕ} (S : Finset (Plaq4D L)) {e : LinkZ4}
    (he : ∀ e' : Link4D L, embedLink4D e' ≠ e) : boundaryZ4 (S.map embedPlaq4D) e = 0 := by
  rw [boundaryZ4, Finset.sum_map]; refine Finset.sum_eq_zero fun p _ => ?_
  have hNot : e ∉ plaqEdgesZ4 (embedPlaq4D p) := by rw [embedPlaq4D_edges, Finset.mem_map]; rintro ⟨e', _, he'⟩; exact he e' he'
  simp [hNot]
lemma isClosedSurfaceZ4_map_iff {L : Fin 4 → ℕ} (S : Finset (Plaq4D L)) :
    IsClosedSurfaceZ4 (S.map embedPlaq4D) ↔ S ∈ closedSurfaces4D L := by
  simp only [IsClosedSurfaceZ4, closedSurfaces4D, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h e => by rw [← boundaryZ4_map_embedLink4D]; exact h _, fun h e => by
    by_cases hr : ∃ e' : Link4D L, embedLink4D e' = e
    · rcases hr with ⟨e', rfl⟩; rw [boundaryZ4_map_embedLink4D]; exact h e'
    · exact boundaryZ4_map_eq_zero_of_not_range S (fun e' hEq => hr ⟨e', hEq⟩)⟩

/-- A 4D `ℤ₂` closed 2-surface polymer: nonempty, closed mod 2, and link-connected in `ℤ⁴`. -/
structure Polymer4D where
  plaqs : Finset PlaqZ4
  nonempty : plaqs.Nonempty
  closed : IsClosedSurfaceZ4 plaqs
  connected : IsLinkConnectedZ4 plaqs
@[ext] lemma Polymer4D.ext {γ₁ γ₂ : Polymer4D} (h : γ₁.plaqs = γ₂.plaqs) : γ₁ = γ₂ := by cases γ₁; cases γ₂; congr
instance instDecidableEqPolymer4D : DecidableEq Polymer4D := fun γ₁ γ₂ =>
  decidable_of_iff (γ₁.plaqs = γ₂.plaqs) ⟨Polymer4D.ext, congrArg Polymer4D.plaqs⟩

/-- Two 4D closed-surface polymers are incompatible iff they share a lattice link. -/
def incompat4D (γ₁ γ₂ : Polymer4D) : Prop := ∃ p ∈ γ₁.plaqs, ∃ q ∈ γ₂.plaqs, sharesLinkZ4 p q
instance instDecidableRelIncompat4D : DecidableRel incompat4D := fun _ _ => by unfold incompat4D; infer_instance
lemma incompat4D_refl (γ : Polymer4D) : incompat4D γ γ := let ⟨p, hp⟩ := γ.nonempty; ⟨p, hp, p, hp, sharesLinkZ4_refl p⟩
lemma incompat4D_symm (γ₁ γ₂ : Polymer4D) (h : incompat4D γ₁ γ₂) : incompat4D γ₂ γ₁ := let ⟨p, hp, q, hq, hs⟩ := h; ⟨q, hq, p, hp, sharesLinkZ4_symm hs⟩

/-- All `Polymer4D`s supported inside a finite plaquette set `U`. -/
noncomputable def polymersIn (U : Finset PlaqZ4) : Finset Polymer4D := by
  classical
  exact U.powerset.filterMap (fun S => if h : S.Nonempty ∧ IsClosedSurfaceZ4 S ∧ IsLinkConnectedZ4 S then some ⟨S, h.1, h.2.1, h.2.2⟩ else none)
    (fun S₁ S₂ γ h₁ h₂ => by
      by_cases c1 : S₁.Nonempty ∧ IsClosedSurfaceZ4 S₁ ∧ IsLinkConnectedZ4 S₁ <;>
        by_cases c2 : S₂.Nonempty ∧ IsClosedSurfaceZ4 S₂ ∧ IsLinkConnectedZ4 S₂ <;> simp [c1, c2] at h₁ h₂
      exact (congrArg Polymer4D.plaqs h₁).trans (congrArg Polymer4D.plaqs h₂).symm)
lemma mem_polymersIn_iff {U : Finset PlaqZ4} {γ : Polymer4D} : γ ∈ polymersIn U ↔ γ.plaqs ⊆ U := by
  classical simp only [polymersIn, Finset.mem_filterMap, Finset.mem_powerset]; constructor
  · rintro ⟨S, hSU, hEq⟩; by_cases h : S.Nonempty ∧ IsClosedSurfaceZ4 S ∧ IsLinkConnectedZ4 S
    · simp only [dif_pos h, Option.some.injEq] at hEq; rw [← hEq]; exact hSU
    · simp [dif_neg h] at hEq
  · intro hSub; exact ⟨γ.plaqs, hSub, by rw [dif_pos ⟨γ.nonempty, γ.closed, γ.connected⟩]⟩

noncomputable def boxPolymers (L : Fin 4 → ℕ) : Finset Polymer4D := polymersIn (boxPlaqs L)
lemma mem_boxPolymers_iff {L : Fin 4 → ℕ} {γ : Polymer4D} : γ ∈ boxPolymers L ↔ γ.plaqs ⊆ boxPlaqs L := mem_polymersIn_iff
lemma boxPolymers_mono {L₁ L₂ : Fin 4 → ℕ} (h : ∀ ρ, L₁ ρ ≤ L₂ ρ) : boxPolymers L₁ ⊆ boxPolymers L₂ :=
  fun _ hγ => mem_boxPolymers_iff.mpr ((mem_boxPolymers_iff.mp hγ).trans (boxPlaqs_mono h))
theorem monotone_isoBoxPolymers : Monotone (fun n => boxPolymers (isoBox n)) := fun _ _ h => boxPolymers_mono (fun _ => h)

noncomputable def closedSurfacesIn (U : Finset PlaqZ4) : Finset (Finset PlaqZ4) := by classical exact U.powerset.filter IsClosedSurfaceZ4
noncomputable def z4D (β : ℝ) (γ : Polymer4D) : ℂ := ((Real.tanh β : ℂ) ^ γ.plaqs.card)
lemma norm_z4D {β : ℝ} (hβ : 0 ≤ β) (γ : Polymer4D) : ‖z4D β γ‖ = (Real.tanh β) ^ γ.plaqs.card := by
  have ht : 0 ≤ Real.tanh β := Or.elim (eq_or_lt_of_le hβ) (fun h => by rw [← h]; simp) (fun h => le_of_lt (tanh_pos_of_pos h))
  rw [z4D, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht]

lemma adjInZ4_symm {S : Finset PlaqZ4} {p q : PlaqZ4} (h : adjInZ4 S p q) : adjInZ4 S q p := ⟨h.2.1, h.1, sharesLinkZ4_symm h.2.2⟩
lemma reach_symm {S : Finset PlaqZ4} {p q : PlaqZ4} (h : Relation.ReflTransGen (adjInZ4 S) p q) :
    Relation.ReflTransGen (adjInZ4 S) q p := by induction h with | refl => exact .refl | @tail _ _ _ hab ih => exact .head (adjInZ4_symm hab) ih

private lemma compatible_biUnion_inj {Γ₁ Γ₂ : Finset Polymer4D} (h₁ : IsCompatible incompat4D Γ₁) (h₂ : IsCompatible incompat4D Γ₂)
    (hEq : Γ₁.biUnion Polymer4D.plaqs = Γ₂.biUnion Polymer4D.plaqs) : Γ₁ = Γ₂ := by
  have hSub : ∀ {A B : Finset Polymer4D}, IsCompatible incompat4D A → IsCompatible incompat4D B →
      A.biUnion Polymer4D.plaqs = B.biUnion Polymer4D.plaqs → A ⊆ B := fun {A B} hA hB hAB γ₁ hγ₁ => by
    rcases γ₁.nonempty with ⟨p₀, hp₀⟩
    rcases Finset.mem_biUnion.mp (hAB ▸ Finset.mem_biUnion.mpr ⟨γ₁, hγ₁, hp₀⟩) with ⟨γ₂, hγ₂, hp₀γ₂⟩
    have hWalk : ∀ {C D : Finset Polymer4D} {a b : Polymer4D}, IsCompatible incompat4D D →
        C.biUnion Polymer4D.plaqs = D.biUnion Polymer4D.plaqs → a ∈ C → b ∈ D → p₀ ∈ b.plaqs →
        ∀ {q}, Relation.ReflTransGen (adjInZ4 a.plaqs) p₀ q → q ∈ b.plaqs := by
      intro C D a b hD hCD ha hb hp0b q hP; induction hP with
      | refl => exact hp0b
      | @tail x y _ hxy ih =>
        rcases Finset.mem_biUnion.mp (hCD ▸ Finset.mem_biUnion.mpr ⟨a, ha, hxy.2.1⟩) with ⟨b', hb', hyb'⟩
        exact (Classical.byContradiction fun hne => hD b hb b' hb' hne ⟨x, ih, y, hyb', hxy.2.2⟩ : b = b') ▸ hyb'
    exact Polymer4D.ext (Finset.Subset.antisymm (fun q hq => hWalk hB hAB hγ₁ hγ₂ hp₀γ₂ (γ₁.connected p₀ hp₀ q hq))
      (fun q hq => hWalk hA hAB.symm hγ₂ hγ₁ hp₀ (γ₂.connected p₀ hp₀γ₂ q hq))) ▸ hγ₂
  exact Finset.Subset.antisymm (hSub h₁ h₂ hEq) (hSub h₂ h₁ hEq.symm)

private lemma pairwiseDisjoint_of_compatible {Γ : Finset Polymer4D} (h : IsCompatible incompat4D Γ) :
    (Γ : Set Polymer4D).PairwiseDisjoint Polymer4D.plaqs := fun γ₁ h₁ γ₂ h₂ hne =>
  Finset.disjoint_left.mpr fun p hp1 hp2 => h γ₁ h₁ γ₂ h₂ hne ⟨p, hp1, p, hp2, sharesLinkZ4_refl p⟩

private lemma exists_compatible_decomp {U C : Finset PlaqZ4} (hCU : C ⊆ U) (hCl : IsClosedSurfaceZ4 C) :
    ∃ Γ, ∃ (_ : Γ ∈ (polymersIn U).powerset.filter (IsCompatible incompat4D)), Γ.biUnion Polymer4D.plaqs = C := by
  classical
  let comp (p : PlaqZ4) : Finset PlaqZ4 := C.filter (fun q => Relation.ReflTransGen (adjInZ4 C) p q)
  have hCompMem : ∀ p ∈ C, p ∈ comp p := fun p hp => Finset.mem_filter.mpr ⟨hp, .refl⟩
  have hCompConn : ∀ p ∈ C, IsLinkConnectedZ4 (comp p) := fun p _ a ha b hb => by
    have hLift : ∀ {x y}, x ∈ comp p → Relation.ReflTransGen (adjInZ4 C) x y → Relation.ReflTransGen (adjInZ4 (comp p)) x y := by
      intro x y hx hxy; induction hxy with
      | refl => exact .refl
      | @tail u v huv hstep ih =>
        exact ih.tail ⟨Finset.mem_filter.mpr ⟨hstep.1, (Finset.mem_filter.mp hx).2.trans huv⟩,
          Finset.mem_filter.mpr ⟨hstep.2.1, (Finset.mem_filter.mp hx).2.trans (huv.tail hstep)⟩, hstep.2.2⟩
    exact hLift ha ((reach_symm (Finset.mem_filter.mp ha).2).trans (Finset.mem_filter.mp hb).2)
  have hCompClosed : ∀ p ∈ C, IsClosedSurfaceZ4 (comp p) := fun p _ e => by
    by_cases hHit : ∃ a ∈ comp p, e ∈ plaqEdgesZ4 a
    · rcases hHit with ⟨a, ha, hea⟩
      have hRest : boundaryZ4 (C \ comp p) e = 0 := Finset.sum_eq_zero fun b hb => by
        simp [show e ∉ plaqEdgesZ4 b from fun heb => (Finset.mem_sdiff.mp hb).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, (Finset.mem_filter.mp ha).2.tail ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_sdiff.mp hb).1, ⟨e, hea, heb⟩⟩⟩)]
      have hC0 := hCl e; rw [← Finset.union_sdiff_of_subset (Finset.filter_subset (fun q => Relation.ReflTransGen (adjInZ4 C) p q) C), boundaryZ4_disjoint_union disjoint_sdiff_self_right, hRest, add_zero] at hC0; exact hC0
    · exact Finset.sum_eq_zero fun a ha => by simp [show e ∉ plaqEdgesZ4 a from fun hea => hHit ⟨a, ha, hea⟩]
  let mkPoly : {p : PlaqZ4 // p ∈ C} → Polymer4D := fun x => ⟨comp x.1, ⟨x.1, hCompMem x.1 x.2⟩, hCompClosed x.1 x.2, hCompConn x.1 x.2⟩
  let Γ : Finset Polymer4D := C.attach.image mkPoly
  refine ⟨Γ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => ?_, fun γ₁ h₁ γ₂ h₂ hne hInc => ?_⟩, ?_⟩
  · rcases Finset.mem_image.mp hγ with ⟨⟨p, _⟩, _, rfl⟩; exact mem_polymersIn_iff.mpr ((Finset.filter_subset (fun q => Relation.ReflTransGen (adjInZ4 C) p q) C).trans hCU)
  · rcases Finset.mem_image.mp h₁ with ⟨⟨p₁, _⟩, _, rfl⟩; rcases Finset.mem_image.mp h₂ with ⟨⟨p₂, _⟩, _, rfl⟩
    rcases hInc with ⟨a, ha, b, hb, hs⟩
    have hp12 : Relation.ReflTransGen (adjInZ4 C) p₁ p₂ :=
      ((Finset.mem_filter.mp ha).2.tail ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1, hs⟩).trans (reach_symm (Finset.mem_filter.mp hb).2)
    have hEqC : comp p₁ = comp p₂ := by
      ext q; simp only [comp, Finset.mem_filter]
      exact ⟨fun ⟨hq, h1q⟩ => ⟨hq, (reach_symm hp12).trans h1q⟩, fun ⟨hq, h2q⟩ => ⟨hq, hp12.trans h2q⟩⟩
    exact hne (Polymer4D.ext hEqC)
  · ext q; simp only [Γ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨_, ⟨p, _, rfl⟩, hq⟩ => (Finset.mem_filter.mp hq).1, fun hq => ⟨mkPoly ⟨q, hq⟩, ⟨q, hq, rfl⟩, hCompMem q hq⟩⟩

/-- **Exact Closed-Surface Polymer Identity:** For any finite `U ⊆ PlaqZ4`, the closed-surface sum
equals `PolymerCluster.polymerZ` on `polymersIn U`. -/
theorem closedSurfacesIn_sum_eq_polymerZ (U : Finset PlaqZ4) (β : ℝ) :
    ((∑ C ∈ closedSurfacesIn U, (Real.tanh β) ^ C.card : ℝ) : ℂ) = polymerZ incompat4D (z4D β) (polymersIn U) := by
  classical
  unfold polymerZ; simp only [Complex.ofReal_sum, Complex.ofReal_pow]
  refine (Finset.sum_bij (fun Γ _ => Γ.biUnion Polymer4D.plaqs) ?_ ?_ ?_ ?_).symm
  · intro Γ hΓ; rcases Finset.mem_filter.mp hΓ with ⟨hSub, hComp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun p hp => ?_, fun e => ?_⟩
    · rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact mem_polymersIn_iff.mp (Finset.mem_powerset.mp hSub hγ) hpγ
    · rw [boundaryZ4, Finset.sum_biUnion (pairwiseDisjoint_of_compatible hComp)]; exact Finset.sum_eq_zero fun γ _ => γ.closed e
  · intro Γ₁ h₁ Γ₂ h₂ hEq; exact compatible_biUnion_inj (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 hEq
  · intro C hC; rcases Finset.mem_filter.mp hC with ⟨hCU, hCl⟩; exact exists_compatible_decomp (Finset.mem_powerset.mp hCU) hCl
  · intro Γ hΓ; rw [Finset.card_biUnion (pairwiseDisjoint_of_compatible (Finset.mem_filter.mp hΓ).2)]; simp only [z4D, Finset.prod_pow_eq_pow_sum]

/-- Normalized coupled 4D `ℤ₂` partition function `2^{-|links|} ∑_U exp(β ∑_p σ_p)` on box `L`. -/
noncomputable def Z4D (L : Fin 4 → ℕ) (β : ℝ) : ℝ := partitionFn4D L β / (Fintype.card (Z2Config4D L) : ℝ)
lemma closedSurfaces4D_sum_eq_closedSurfacesIn (L : Fin 4 → ℕ) (β : ℝ) :
    (∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ C.card) = ∑ C ∈ closedSurfacesIn (boxPlaqs L), (Real.tanh β) ^ C.card := by
  classical
  refine Finset.sum_bij (fun C _ => C.map embedPlaq4D) ?_ ?_ ?_ (fun C _ => by rw [Finset.card_map])
  · intro C hC; exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ C)), (isClosedSurfaceZ4_map_iff C).mpr hC⟩
  · intro C₁ _ C₂ _ hEq; ext p; simpa [Finset.mem_map] using congrArg (fun S : Finset PlaqZ4 => embedPlaq4D p ∈ S) hEq
  · intro C hC; rcases Finset.mem_filter.mp hC with ⟨hSub, hCl⟩
    let S : Finset (Plaq4D L) := Finset.univ.filter (fun p => embedPlaq4D p ∈ C)
    have hMap : S.map embedPlaq4D = C := by
      ext q; simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨p, hp, hEq⟩ => hEq ▸ hp, fun hq => by rcases Finset.mem_map.mp (Finset.mem_powerset.mp hSub hq) with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩
    exact ⟨S, (isClosedSurfaceZ4_map_iff S).mp (hMap.symm ▸ hCl), hMap⟩

/-- **Exact Coupled 4D `ℤ₂` High-Temperature Polymer Identity:**
`Z4D L β = (cosh β)^|boxPlaqs L| * polymerZ(incompat4D, tanh^|γ|, boxPolymers L)`. -/
theorem Z4D_eq_cosh_mul_polymerZ (L : Fin 4 → ℕ) (β : ℝ) :
    (Z4D L β : ℂ) = ((Real.cosh β : ℂ) ^ (boxPlaqs L).card) * polymerZ incompat4D (z4D β) (boxPolymers L) := by
  have hCardPos : (Fintype.card (Z2Config4D L) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩))
  have hReal : Z4D L β = (Real.cosh β) ^ (boxPlaqs L).card * ∑ C ∈ closedSurfacesIn (boxPlaqs L), (Real.tanh β) ^ C.card := by
    rw [Z4D, partitionFn4D_character_expansion, card_boxPlaqs, closedSurfaces4D_sum_eq_closedSurfacesIn]; field_simp [hCardPos]
  rw [hReal, Complex.ofReal_mul, Complex.ofReal_pow, boxPolymers, closedSurfacesIn_sum_eq_polymerZ]

/-! ### 4. Minimal Closed-Surface Area (`6 ≤ γ.plaqs.card`) -/

private lemma plaq_determined_by_two_edges {p : PlaqZ4} {e₁ e₂ : LinkZ4} (hene : e₁ ≠ e₂)
    (h1 : e₁ ∈ plaqEdgesZ4 p) (h2 : e₂ ∈ plaqEdgesZ4 p) :
    (∀ ρ : Fin 4, p.2 ρ = min (e₁.2 ρ) (e₂.2 ρ)) ∧
      (∀ ρ : Fin 4, (ρ = p.1.1.1 ∨ ρ = p.1.1.2) ↔ (ρ = e₁.1 ∨ ρ = e₂.1 ∨ e₁.2 ρ ≠ e₂.2 ρ)) := by
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩; have hμν : μ ≠ ν := ne_of_lt hlt
  simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
  all_goals first | exact absurd rfl hene | skip
  all_goals exact ⟨fun ρ => by by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν <;> simp [stepZ4, h1, h2, hμν, hμν.symm],
    fun ρ => by by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν <;> simp [stepZ4, h1, h2, hμν, hμν.symm]⟩

private lemma two_plaqs_share_at_most_one_link {p q : PlaqZ4} (hne : p ≠ q) {e₁ e₂ : LinkZ4}
    (h1p : e₁ ∈ plaqEdgesZ4 p) (h1q : e₁ ∈ plaqEdgesZ4 q) (h2p : e₂ ∈ plaqEdgesZ4 p) (h2q : e₂ ∈ plaqEdgesZ4 q) : e₁ = e₂ := by
  by_contra hene
  have hp := plaq_determined_by_two_edges hene h1p h2p; have hq := plaq_determined_by_two_edges hene h1q h2q
  have hv : p.2 = q.2 := funext fun ρ => (hp.1 ρ).trans (hq.1 ρ).symm
  have hd : ∀ ρ, (ρ = p.1.1.1 ∨ ρ = p.1.1.2) ↔ (ρ = q.1.1.1 ∨ ρ = q.1.1.2) := fun ρ => (hp.2 ρ).trans (hq.2 ρ).symm
  have h1 : p.1.1.1 = q.1.1.1 ∧ p.1.1.2 = q.1.1.2 := by
    rcases (hd p.1.1.1).mp (Or.inl rfl) with h1 | h1 <;> rcases (hd p.1.1.2).mp (Or.inr rfl) with h2 | h2
    · exact absurd (h1.trans h2.symm) (ne_of_lt p.1.2)
    · exact ⟨h1, h2⟩
    · exact absurd (lt_trans (h2 ▸ p.1.2) (h1 ▸ q.1.2)) (lt_irrefl _)
    · exact absurd (h1.trans h2.symm) (ne_of_lt p.1.2)
  exact hne (Prod.ext (Subtype.ext (Prod.ext h1.1 h1.2)) hv)

private lemma closed_exists_other_plaq {S : Finset PlaqZ4} (hCl : IsClosedSurfaceZ4 S)
    {p : PlaqZ4} (hp : p ∈ S) {e : LinkZ4} (he : e ∈ plaqEdgesZ4 p) : ∃ q ∈ S, q ≠ p ∧ e ∈ plaqEdgesZ4 q := by
  by_contra hNone; push Not at hNone
  have h1 : boundaryZ4 S e = 1 := by
    rw [boundaryZ4, Finset.sum_eq_single p]; simp [he]; (intro q hq hne; simp [hNone q hq hne]); exact fun h => absurd hp h
  have h0 := hCl e; rw [h1] at h0; exact one_ne_zero h0

private lemma edge_coord_bounds {q : PlaqZ4} {e : LinkZ4} (he : e ∈ plaqEdgesZ4 q) (ρ : Fin 4) :
    q.2 ρ ≤ e.2 ρ ∧ e.2 ρ ≤ q.2 ρ + if ρ = q.1.1.1 ∨ ρ = q.1.1.2 then 1 else 0 := by
  rcases q with ⟨⟨⟨α, β⟩, hlt⟩, w⟩; have hne := ne_of_lt hlt
  simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> by_cases h1 : ρ = α <;> by_cases h2 : ρ = β <;> simp [stepZ4, h1, h2, hne, hne.symm]

private lemma opposite_edge_plaqs_not_sharesLink {p₀ q₁ q₃ : PlaqZ4} (hne1 : q₁ ≠ p₀) (hne3 : q₃ ≠ p₀)
    (h1 : (p₀.1.1.1, p₀.2) ∈ plaqEdgesZ4 q₁) (h3 : (p₀.1.1.1, stepZ4 p₀.2 p₀.1.1.2) ∈ plaqEdgesZ4 q₃) :
    ¬ sharesLinkZ4 q₁ q₃ := by
  rcases p₀ with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩; have hμν : μ ≠ ν := ne_of_lt hlt
  have hLow : q₁.2 ν + (if ν = q₁.1.1.1 ∨ ν = q₁.1.1.2 then 1 else 0) ≤ v ν := by
    rcases q₁ with ⟨⟨⟨α, β⟩, hlt1⟩, w⟩; simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h1 | h1 | h1 | h1 <;> simp only [Prod.mk.injEq] at h1 <;> rcases h1 with ⟨hd, hs⟩
    · subst hd; by_cases hνβ : ν = β
      · subst hνβ; exact absurd (Prod.ext (Subtype.ext rfl) hs.symm : (⟨(μ, ν), hlt1⟩, w) = (⟨(μ, ν), hlt⟩, v)) hne1
      · have := congrFun hs ν; simp [hμν.symm, hνβ]; omega
    · subst hd; have hνα : ν ≠ α := fun h => by subst h; exact lt_irrefl _ (hlt.trans hlt1)
      have := congrFun hs ν; simp [stepZ4, hνα] at this; simp [hνα, hμν.symm]; omega
    · subst hd; by_cases hνβ : ν = β
      · subst hνβ; have := congrFun hs ν; simp [stepZ4] at this ⊢; omega
      · have := congrFun hs ν; simp [stepZ4, hνβ] at this; simp [hνβ, hμν.symm]; omega
    · subst hd; have hνα : ν ≠ α := fun h => by subst h; exact lt_irrefl _ (hlt.trans hlt1)
      have := congrFun hs ν; simp [hνα, hμν.symm]; omega
  have hHigh : v ν + 1 ≤ q₃.2 ν := by
    rcases q₃ with ⟨⟨⟨α, β⟩, hlt3⟩, w⟩; simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at h3
    rcases h3 with h3 | h3 | h3 | h3 <;> simp only [Prod.mk.injEq] at h3 <;> rcases h3 with ⟨hd, hs⟩
    · subst hd; have := congrFun hs ν; simp [stepZ4] at this; dsimp; omega
    · subst hd; have hνα : ν ≠ α := fun h => by subst h; exact lt_irrefl _ (hlt.trans hlt3)
      have := congrFun hs ν; simp [stepZ4, hνα] at this; dsimp; omega
    · subst hd; by_cases hνβ : ν = β
      · subst hνβ; exfalso; exact hne3 (Prod.ext (Subtype.ext rfl) (funext fun ρ => by
          have := congrFun hs ρ; dsimp only
          rcases eq_or_ne ρ ν with rfl | hρ
          · simp [stepZ4] at this; omega
          · simp [stepZ4, hρ] at this; omega))
      · have := congrFun hs ν; simp [stepZ4, hνβ] at this; dsimp; omega
    · subst hd; have := congrFun hs ν; simp [stepZ4] at this; dsimp; omega
  rintro ⟨e, he1, he3⟩; have := (edge_coord_bounds he1 ν).2; have := (edge_coord_bounds he3 ν).1; omega

/-- **Exact Minimal Closed-Surface Area in 4D:** Every nonempty closed 2-surface polymer has
at least 6 plaquettes (sharp: achieved by the 6-face boundary of an elementary 3-cube). -/
theorem card_polymer4D_ge_six (γ : Polymer4D) : 6 ≤ γ.plaqs.card := by
  classical
  rcases γ.nonempty with ⟨p₀, hp₀⟩
  rcases closed_exists_other_plaq γ.closed hp₀ (Finset.mem_insert_self _ _) with ⟨q₁, hq₁, hne1, h1⟩
  rcases closed_exists_other_plaq γ.closed hp₀ (by simp [plaqEdgesZ4] : (p₀.1.1.1, stepZ4 p₀.2 p₀.1.1.2) ∈ plaqEdgesZ4 p₀) with ⟨q₃, hq₃, hne3, h3⟩
  have hNoSh : ¬ sharesLinkZ4 q₁ q₃ := opposite_edge_plaqs_not_sharesLink hne1 hne3 h1 h3
  have hq13 : q₁ ≠ q₃ := fun h => hNoSh (h ▸ sharesLinkZ4_refl q₁)
  have hEx : ∀ e ∈ plaqEdgesZ4 q₁, ∃ r ∈ γ.plaqs, r ≠ q₁ ∧ e ∈ plaqEdgesZ4 r := fun e he => closed_exists_other_plaq γ.closed hq₁ he
  let f : LinkZ4 → PlaqZ4 := fun e => if h : e ∈ plaqEdgesZ4 q₁ then Classical.choose (hEx e h) else q₁
  have hfSpec : ∀ e (he : e ∈ plaqEdgesZ4 q₁), f e ∈ γ.plaqs ∧ f e ≠ q₁ ∧ e ∈ plaqEdgesZ4 (f e) :=
    fun e he => by simp only [f, dif_pos he]; exact Classical.choose_spec (hEx e he)
  have hfInj : Set.InjOn f (plaqEdgesZ4 q₁) := fun e₁ he1 e₂ he2 hEq => by
    have s1 := hfSpec e₁ he1; have s2 := hfSpec e₂ he2; rw [← hEq] at s2
    exact two_plaqs_share_at_most_one_link s1.2.1.symm he1 s1.2.2 he2 s2.2.2
  have hDisj : Disjoint ({q₁, q₃} : Finset PlaqZ4) ((plaqEdgesZ4 q₁).image f) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => by
      rcases Finset.mem_image.mp hx2 with ⟨e, he, rfl⟩; have s := hfSpec e he
      rcases Finset.mem_insert.mp hx1 with hq | hq
      · exact s.2.1 hq
      · rw [Finset.mem_singleton] at hq; exact hNoSh ⟨e, he, hq ▸ s.2.2⟩
  have hSub : ({q₁, q₃} : Finset PlaqZ4) ∪ (plaqEdgesZ4 q₁).image f ⊆ γ.plaqs :=
    Finset.union_subset (Finset.insert_subset hq₁ (Finset.singleton_subset_iff.mpr hq₃)) (Finset.image_subset_iff.mpr fun e he => (hfSpec e he).1)
  calc 6 = ({q₁, q₃} : Finset PlaqZ4).card + ((plaqEdgesZ4 q₁).image f).card := by rw [Finset.card_pair hq13, Finset.card_image_of_injOn hfInj, card_plaqEdgesZ4]
    _ = (({q₁, q₃} : Finset PlaqZ4) ∪ (plaqEdgesZ4 q₁).image f).card := (Finset.card_union_of_disjoint hDisj).symm
    _ ≤ γ.plaqs.card := Finset.card_le_card hSub

/-! ### 5. Klarner–Peierls Counting & Uniform `KoteckyPreissDecayCond` -/

noncomputable def frontierClustersZ4 (U F : Finset PlaqZ4) (m : ℕ) : Finset (Finset PlaqZ4) := by
  classical exact U.powerset.filter fun S => S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (adjInZ4 S) p q
lemma mem_frontierClustersZ4_iff {U F S : Finset PlaqZ4} {m : ℕ} :
    S ∈ frontierClustersZ4 U F m ↔ S ⊆ U ∧ S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (adjInZ4 S) p q := by classical simp [frontierClustersZ4]

/-- Uniform 4D Klarner–Peierls frontier counting bound on any finite subset `U ⊆ PlaqZ4`. -/
theorem card_frontierClustersZ4_le (U : Finset PlaqZ4) :
    ∀ (m : ℕ) (F : Finset PlaqZ4), (frontierClustersZ4 U F m).card ≤ 2 ^ F.card * (2 ^ 20) ^ m
  | 0, F => by
    classical
    calc (frontierClustersZ4 U F 0).card ≤ ({∅} : Finset (Finset PlaqZ4)).card :=
            Finset.card_le_card fun S hS => Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (mem_frontierClustersZ4_iff.mp hS).2.1)
      _ ≤ 2 ^ F.card * (2 ^ 20) ^ 0 := by simp; exact Nat.one_le_pow _ _ (by omega)
  | m + 1, F => by
    classical
    suffices hRec : ∀ (k : ℕ) (G : Finset PlaqZ4), G.card = k → (frontierClustersZ4 U G (m + 1)).card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) from hRec F.card F rfl
    intro k; induction k with
    | zero =>
      intro G hG; have hEmp : frontierClustersZ4 U G (m + 1) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS => by
        rcases mem_frontierClustersZ4_iff.mp hS with ⟨_, hCardS, hReach⟩; rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨q, hq⟩
        rcases hReach q hq with ⟨p, _, hpG, _⟩; rw [Finset.card_eq_zero.mp hG] at hpG; exact Finset.notMem_empty p hpG
      rw [hEmp]; simp
    | succ k ihK =>
      intro G hG; rcases Finset.card_pos.mp (by omega : 0 < G.card) with ⟨r, hrG⟩
      set G' := G.erase r; have hG'Card : G'.card = k := by rw [Finset.card_erase_of_mem hrG, hG]; omega
      set C1 := (frontierClustersZ4 U G (m + 1)).filter (fun S => r ∈ S); set C0 := (frontierClustersZ4 U G (m + 1)).filter (fun S => r ∉ S)
      have hSplit : (frontierClustersZ4 U G (m + 1)).card = C1.card + C0.card := by
        simp only [C1, C0, Finset.card_filter, ← Finset.sum_add_distrib]
        calc (frontierClustersZ4 U G (m + 1)).card = ∑ _S ∈ frontierClustersZ4 U G (m + 1), 1 := by simp
          _ = ∑ S ∈ frontierClustersZ4 U G (m + 1), ((if r ∈ S then 1 else 0) + if r ∉ S then 1 else 0) :=
            Finset.sum_congr rfl fun S _ => by by_cases h : r ∈ S <;> simp [h]
      have hC0 : C0.card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) := le_trans (Finset.card_le_card fun S hS => by
        rcases Finset.mem_filter.mp hS with ⟨hFC, hrNot⟩; rcases mem_frontierClustersZ4_iff.mp hFC with ⟨hSubU, hCard, hReach⟩
        refine mem_frontierClustersZ4_iff.mpr ⟨hSubU, hCard, fun q hq => ?_⟩
        rcases hReach q hq with ⟨p, hpS, hpG, hpq⟩; exact ⟨p, hpS, Finset.mem_erase.mpr ⟨fun hEq => hrNot (hEq ▸ hpS), hpG⟩, hpq⟩) (ihK G' hG'Card)
      have hC1 : C1.card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) := by
        have hMaps : ∀ S ∈ C1, S.erase r ∈ frontierClustersZ4 U (G' ∪ plaqNeighborsZ4 r) m := fun S hS => by
          rcases Finset.mem_filter.mp hS with ⟨hFC, hrS⟩; rcases mem_frontierClustersZ4_iff.mp hFC with ⟨hSubU, hCard, hReach⟩
          refine mem_frontierClustersZ4_iff.mpr ⟨(Finset.erase_subset r S).trans hSubU, by rw [Finset.card_erase_of_mem hrS, hCard]; omega, fun q hq => ?_⟩
          rcases Finset.mem_erase.mp hq with ⟨hqr, hqS⟩; rcases hReach q hqS with ⟨p₀, hp₀S, hp₀G, hPath⟩
          have hLift : ∀ {b}, Relation.ReflTransGen (adjInZ4 S) p₀ b → b ≠ r →
              ∃ p ∈ S.erase r, p ∈ G' ∪ plaqNeighborsZ4 r ∧ Relation.ReflTransGen (adjInZ4 (S.erase r)) p b := by
            intro b hP; induction hP with
            | refl => intro hne; exact ⟨p₀, Finset.mem_erase.mpr ⟨hne, hp₀S⟩, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hp₀G⟩), .refl⟩
            | @tail a c _ hac ih =>
              intro hcr; by_cases har : a = r
              · subst har; exact ⟨c, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, Finset.mem_union_right _ (mem_plaqNeighborsZ4_iff.mpr ⟨hcr, hac.2.2⟩), .refl⟩
              · rcases ih har with ⟨p, hp, hpF, hpa⟩; exact ⟨p, hp, hpF, hpa.tail ⟨Finset.mem_erase.mpr ⟨har, hac.1⟩, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, hac.2.2⟩⟩
          exact hLift hPath hqr
        have hInj : Set.InjOn (fun S : Finset PlaqZ4 => S.erase r) C1 := fun S₁ hS₁ S₂ hS₂ hEq => by
          dsimp only at hEq; rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2, ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, hEq]
        have hCardU : (G' ∪ plaqNeighborsZ4 r).card ≤ k + 20 := by have := Finset.card_union_le G' (plaqNeighborsZ4 r); have := card_plaqNeighborsZ4_le_twenty r; omega
        calc C1.card ≤ (frontierClustersZ4 U (G' ∪ plaqNeighborsZ4 r) m).card := Finset.card_le_card_of_injOn _ hMaps hInj
          _ ≤ 2 ^ (G' ∪ plaqNeighborsZ4 r).card * (2 ^ 20) ^ m := card_frontierClustersZ4_le U m _
          _ ≤ 2 ^ (k + 20) * (2 ^ 20) ^ m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hCardU)
          _ = 2 ^ k * (2 ^ 20) ^ (m + 1) := by rw [pow_add, mul_assoc, ← pow_succ']
      rw [hSplit, pow_succ]; linarith

def plaqTouchingPolymers (Λ : Finset Polymer4D) (p₀ : PlaqZ4) : Finset Polymer4D := Λ.filter (fun γ => ∃ q ∈ γ.plaqs, sharesLinkZ4 p₀ q)
lemma card_plaqTouchingPolymers_of_card_le (U : Finset PlaqZ4) (p₀ : PlaqZ4) (m : ℕ) :
    ((plaqTouchingPolymers (polymersIn U) p₀).filter (fun γ => γ.plaqs.card = m)).card ≤ 42 * (2 ^ 20) ^ m := by
  classical
  let R := insert p₀ (plaqNeighborsZ4 p₀)
  have hRcard : R.card ≤ 21 := (Finset.card_insert_le p₀ _).trans (by have := card_plaqNeighborsZ4_le_twenty p₀; omega)
  have hMaps : ∀ γ ∈ (plaqTouchingPolymers (polymersIn U) p₀).filter (fun γ => γ.plaqs.card = m),
      γ.plaqs ∈ R.biUnion (fun p => frontierClustersZ4 U {p} m) := fun γ hγ => by
    rcases Finset.mem_filter.mp hγ with ⟨hT, hCard⟩; rcases Finset.mem_filter.mp hT with ⟨hIn, q, hqγ, hSh⟩
    have hqR : q ∈ R := by
      by_cases hqp : q = p₀
      · exact hqp ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem_plaqNeighborsZ4_iff.mpr ⟨hqp, hSh⟩)
    exact Finset.mem_biUnion.mpr ⟨q, hqR, mem_frontierClustersZ4_iff.mpr ⟨mem_polymersIn_iff.mp hIn, hCard, fun r hr => ⟨q, hqγ, Finset.mem_singleton_self q, γ.connected q hqγ r hr⟩⟩⟩
  calc ((plaqTouchingPolymers (polymersIn U) p₀).filter (fun γ => γ.plaqs.card = m)).card
      ≤ (R.biUnion (fun p => frontierClustersZ4 U {p} m)).card := Finset.card_le_card_of_injOn Polymer4D.plaqs hMaps (fun _ _ _ _ h => Polymer4D.ext h)
    _ ≤ ∑ p ∈ R, (frontierClustersZ4 U {p} m).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ R, 2 * (2 ^ 20) ^ m := Finset.sum_le_sum fun p _ => by simpa using card_frontierClustersZ4_le U m {p}
    _ ≤ 21 * (2 * (2 ^ 20) ^ m) := by simp only [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hRcard
    _ = 42 * (2 ^ 20) ^ m := by ring

/-- Kotecký–Preiss weights `a(γ) = |γ|` and `b(γ) = 2 |γ|` (decay margin `δ = 1` per plaquette). -/
def a4D (γ : Polymer4D) : ℝ := (γ.plaqs.card : ℝ)
def b4D (γ : Polymer4D) : ℝ := 2 * (γ.plaqs.card : ℝ)

lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hHalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hInv : Real.exp (1 / 2 : ℝ) ≤ 2 := by have : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := (by rw [← Real.exp_add]; simp); nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [show Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) by rw [← Real.exp_add]; norm_num]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
private lemma exp_three_le_64 : Real.exp 3 ≤ 64 := by
  have h1 := exp_one_le_four; rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]
lemma geom_sum_Icc_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (d N : ℕ) : (∑ m ∈ Finset.Icc d N, q ^ m) ≤ q ^ d / (1 - q) := by
  by_cases hLe : d ≤ N
  · have hId : (1 - q) * (∑ k ∈ Finset.range (N + 1 - d), q ^ k) = 1 - q ^ (N + 1 - d) := by
      induction (N + 1 - d) with | zero => simp | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    have hR : (∑ m ∈ Finset.Icc d N, q ^ m) = q ^ d * ∑ k ∈ Finset.range (N + 1 - d), q ^ k := by
      rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => d + k) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
        (fun _ _ _ _ h => by omega) (fun m hm => ⟨m - d, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_add])).symm
    rw [hR, div_eq_mul_one_div]; refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 d)
    rw [le_div_iff₀' (by linarith : 0 < 1 - q), hId]; linarith [pow_nonneg hq0 (N + 1 - d)]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg (pow_nonneg hq0 d) (by linarith)

/-- Uniform per-plaquette Kotecký–Preiss decay sum bound: `≤ 1` whenever `2^28 * tanh β < 1`. -/
theorem sum_plaqTouchingPolymers_le_one (U : Finset PlaqZ4) (p₀ : PlaqZ4) {β : ℝ} (hβ : 0 ≤ β) (hHighT : (2 : ℝ) ^ 28 * Real.tanh β < 1) :
    ∑ γ ∈ plaqTouchingPolymers (polymersIn U) p₀, ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) ≤ 1 := by
  classical
  have ht0 : 0 ≤ Real.tanh β := Or.elim (eq_or_lt_of_le hβ) (fun h => by rw [← h]; simp) (fun h => le_of_lt (tanh_pos_of_pos h))
  set t := Real.tanh β; set q := (2 : ℝ) ^ 20 * Real.exp 3 * t; have hq0 : 0 ≤ q := by positivity
  have hqQuarter : q < 1 / 4 := by have : (2 : ℝ) ^ 20 * Real.exp 3 * t ≤ (2 : ℝ) ^ 20 * 64 * t := (by nlinarith [exp_three_le_64]); linarith
  have hTerm : ∀ γ : Polymer4D, ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) = (Real.exp 3 * t) ^ γ.plaqs.card := fun γ => by
    rw [norm_z4D hβ, a4D, b4D, show (γ.plaqs.card : ℝ) + 2 * (γ.plaqs.card : ℝ) = (γ.plaqs.card : ℝ) * 3 by ring, Real.exp_nat_mul, mul_comm, mul_pow]
  have hGroup : (∑ γ ∈ plaqTouchingPolymers (polymersIn U) p₀, (Real.exp 3 * t) ^ γ.plaqs.card) =
      ∑ m ∈ Finset.Icc 6 U.card, (((plaqTouchingPolymers (polymersIn U) p₀).filter (fun γ => γ.plaqs.card = m)).card : ℝ) * (Real.exp 3 * t) ^ m := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : Polymer4D => γ.plaqs.card) (t := Finset.Icc 6 U.card)]
    · exact Finset.sum_congr rfl fun m _ => by rw [Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2], Finset.sum_const, nsmul_eq_mul]
    · intro γ hγ; exact Finset.mem_Icc.mpr ⟨card_polymer4D_ge_six γ, Finset.card_le_card (mem_polymersIn_iff.mp (Finset.mem_filter.mp hγ).1)⟩
  calc ∑ γ ∈ plaqTouchingPolymers (polymersIn U) p₀, ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ)
      = ∑ m ∈ Finset.Icc 6 U.card, (((plaqTouchingPolymers (polymersIn U) p₀).filter (fun γ => γ.plaqs.card = m)).card : ℝ) * (Real.exp 3 * t) ^ m := by simp_rw [hTerm]; exact hGroup
    _ ≤ ∑ m ∈ Finset.Icc 6 U.card, 42 * q ^ m := Finset.sum_le_sum fun m _ => by
        have hC : (((plaqTouchingPolymers (polymersIn U) p₀).filter (fun γ => γ.plaqs.card = m)).card : ℝ) ≤ 42 * ((2 : ℝ) ^ 20) ^ m := by exact_mod_cast card_plaqTouchingPolymers_of_card_le U p₀ m
        calc _ ≤ (42 * ((2 : ℝ) ^ 20) ^ m) * (Real.exp 3 * t) ^ m := mul_le_mul_of_nonneg_right hC (pow_nonneg (by positivity) m)
          _ = 42 * q ^ m := by rw [mul_assoc, ← mul_pow]; simp only [q, mul_assoc]
    _ = 42 * ∑ m ∈ Finset.Icc 6 U.card, q ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ 42 * (q ^ 6 / (1 - q)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le hq0 (by linarith) 6 U.card) (by norm_num)
    _ ≤ 1 := by have hq6 : q ^ 6 ≤ (1 / 4 : ℝ) ^ 6 := pow_le_pow_left₀ hq0 (le_of_lt hqQuarter) 6; rw [mul_div_assoc', div_le_one (by linarith : 0 < 1 - q)]; nlinarith

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (g : β → ℝ) (hg : ∀ x, 0 ≤ g x) : (∑ x ∈ s.biUnion f, g x) ≤ ∑ a ∈ s, ∑ x ∈ f a, g x := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hU := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := g)
    linarith [Finset.sum_nonneg (s := f a ∩ s.biUnion f) fun x _ => hg x]

/-- **Volume-Uniform 4D Kotecký–Preiss Decay Condition:** Holds uniformly over ALL 4D boxes `L`
for every `β ≥ 0` with `2^28 * tanh β < 1`. -/
theorem koteckyPreissDecayCond_4d (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 ≤ β) (hHighT : (2 : ℝ) ^ 28 * Real.tanh β < 1) :
    KoteckyPreissDecayCond incompat4D (z4D β) a4D b4D (boxPolymers L) := by
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => by unfold b4D; positivity, fun γ _ => ?_⟩
  have hSub : closedNbhd incompat4D (boxPolymers L) γ ⊆ γ.plaqs.biUnion (fun p₀ => plaqTouchingPolymers (boxPolymers L) p₀) := fun γ' hγ' => by
    rcases Finset.mem_filter.mp hγ' with ⟨hBox, p₀, hp₀, q, hq, hSh⟩; exact Finset.mem_biUnion.mpr ⟨p₀, hp₀, Finset.mem_filter.mpr ⟨hBox, q, hq, hSh⟩⟩
  calc ∑ γ' ∈ closedNbhd incompat4D (boxPolymers L) γ, ‖z4D β γ'‖ * Real.exp (a4D γ' + b4D γ')
      ≤ ∑ γ' ∈ γ.plaqs.biUnion (fun p₀ => plaqTouchingPolymers (boxPolymers L) p₀), ‖z4D β γ'‖ * Real.exp (a4D γ' + b4D γ') :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p₀ ∈ γ.plaqs, ∑ γ' ∈ plaqTouchingPolymers (boxPolymers L) p₀, ‖z4D β γ'‖ * Real.exp (a4D γ' + b4D γ') :=
        sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ _p₀ ∈ γ.plaqs, (1 : ℝ) := Finset.sum_le_sum fun p₀ _ => sum_plaqTouchingPolymers_le_one (boxPlaqs L) p₀ hβ hHighT
    _ = a4D γ := by simp [a4D]

lemma tanh_le_two_mul_of_nonneg {β : ℝ} (hβ : 0 ≤ β) : Real.tanh β ≤ 2 * β := by
  have hE1 : Real.exp β * Real.exp (-β) = 1 := by rw [← Real.exp_add]; simp
  have hE2 : Real.exp (-β) * Real.exp (-β) = Real.exp (-2 * β) := by rw [← Real.exp_add]; congr 1; ring
  have hDen : 0 < 1 + Real.exp (-2 * β) := by positivity
  have hEq : Real.tanh β = (1 - Real.exp (-2 * β)) / (1 + Real.exp (-2 * β)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_div_iff (by positivity) (ne_of_gt hDen)]
    calc (Real.exp β - Real.exp (-β)) * (1 + Real.exp (-2 * β)) = Real.exp β + (Real.exp β * Real.exp (-β)) * Real.exp (-β) - Real.exp (-β) - Real.exp (-β) * Real.exp (-2 * β) := by rw [← hE2]; ring
      _ = Real.exp β - (Real.exp β * Real.exp (-β)) * Real.exp (-β) + Real.exp (-β) - Real.exp (-β) * Real.exp (-2 * β) := by rw [hE1]; ring
      _ = (1 - Real.exp (-2 * β)) * (Real.exp β + Real.exp (-β)) := by rw [← hE2]; ring
  rw [hEq, div_le_iff₀ hDen]; have := Real.add_one_le_exp (-2 * β); nlinarith [Real.exp_pos (-2 * β)]

/-- Non-vacuity witness for the 4D Kotecký–Preiss strong-coupling window. -/
theorem kp4D_window_inhabited : 0 < (1 : ℝ) / 2 ^ 30 ∧ (2 : ℝ) ^ 28 * Real.tanh ((1 : ℝ) / 2 ^ 30) < 1 :=
  ⟨by positivity, by nlinarith [tanh_le_two_mul_of_nonneg (β := (1 : ℝ) / 2 ^ 30) (by positivity)]⟩

end EverythingIsALie.LatticeGauge.Z2D4Thermo
