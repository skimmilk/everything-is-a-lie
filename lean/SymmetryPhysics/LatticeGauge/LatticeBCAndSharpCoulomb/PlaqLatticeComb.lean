/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.LatticeAnimal
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.Z2D4ThermodynamicAreaLaw

/-!
# Abstract Finite Plaquette-Lattice Combinatorics for Box and Periodic-Torus Cluster Expansions

Defines `PlaqLattice`, an abstract finite 4D-type plaquette hypergraph `(Link, Plaq, edges, dist)`
with at most 4 links per plaquette and at most 6 plaquettes per link (covering both open/fixed-BC
cubical boxes `Λ_L` and periodic 4-tori `T⁴(L)`), and establishes all finite-combinatorial
ingredients needed by the unified small-`β` boundary-condition comparison engine:

1. Edge-sharing adjacency `sharesEdge`, connected polymers `polymers`, incompatibility `incompat`,
   and exact connected-component bijection `components` (`components_mem_valid`,
   `biUnion_components`, `components_biUnion`).
2. Boundary clusters `bdryClusters B` and forbidden polymers `forbiddenPolymers B C`, with
   exact rooted lattice-animal bounds via `U1Coulomb.card_frontierSets_le` (`D = 20`).
3. Metric set-distance `plaqSetDist` and triangle-inequality bounds for boundary clusters and
   forbidden polymers touching `P_bad`.
-/

open scoped Real BigOperators

namespace SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

/-- Abstract finite plaquette hypergraph with bounded local degrees (`≤ 4` edges per plaquette,
`≤ 6` plaquettes per link) and an integer metric `dist` stepping by at most `1` across shared links. -/
structure PlaqLattice where
  Link : Type
  Plaq : Type
  [fintypeLink : Fintype Link]
  [decEqLink : DecidableEq Link]
  [fintypePlaq : Fintype Plaq]
  [decEqPlaq : DecidableEq Plaq]
  edges : Plaq → Finset Link
  dist : Plaq → Plaq → ℕ
  dist_self : ∀ p, dist p p = 0
  dist_symm : ∀ p q, dist p q = dist q p
  dist_triangle : ∀ p q r, dist p r ≤ dist p q + dist q r
  dist_le_one_of_share : ∀ {p q : Plaq}, (∃ e, e ∈ edges p ∧ e ∈ edges q) → dist p q ≤ 1
  card_edges_le : ∀ p, (edges p).card ≤ 4
  edges_nonempty : ∀ p, (edges p).Nonempty
  card_incident_le : ∀ e, (Finset.univ.filter fun p => e ∈ edges p).card ≤ 6

attribute [instance] PlaqLattice.fintypeLink PlaqLattice.decEqLink
  PlaqLattice.fintypePlaq PlaqLattice.decEqPlaq

namespace PlaqLattice

variable (ℒ : PlaqLattice)

/-- Union of all links belonging to a finite set of plaquettes. -/
def plaqSetEdges (P : Finset ℒ.Plaq) : Finset ℒ.Link := P.biUnion ℒ.edges

/-- Plaquettes incident to link `e`. -/
def incidentPlaqs (e : ℒ.Link) : Finset ℒ.Plaq := Finset.univ.filter fun p => e ∈ ℒ.edges p

/-- Two plaquettes share at least one link. -/
def sharesEdge (p q : ℒ.Plaq) : Prop := ∃ e, e ∈ ℒ.edges p ∧ e ∈ ℒ.edges q

instance : DecidableRel ℒ.sharesEdge := fun p q =>
  decidable_of_iff (∃ e ∈ ℒ.edges p, e ∈ ℒ.edges q) ⟨fun ⟨e, h1, h2⟩ => ⟨e, h1, h2⟩, fun ⟨e, h1, h2⟩ => ⟨e, h1, h2⟩⟩

lemma sharesEdge_refl (p : ℒ.Plaq) : ℒ.sharesEdge p p :=
  let ⟨e, he⟩ := ℒ.edges_nonempty p; ⟨e, he, he⟩

lemma sharesEdge_symm {p q : ℒ.Plaq} (h : ℒ.sharesEdge p q) : ℒ.sharesEdge q p :=
  let ⟨e, h1, h2⟩ := h; ⟨e, h2, h1⟩

/-- Distinct edge-sharing neighbors of `p`. -/
def neighbors (p : ℒ.Plaq) : Finset ℒ.Plaq := (Finset.univ.filter (ℒ.sharesEdge p)).erase p

/-- Edge-sharing adjacency restricted to a subset `S ⊆ ℒ.Plaq`. -/
def adjIn (S : Finset ℒ.Plaq) (p q : ℒ.Plaq) : Prop := p ∈ S ∧ q ∈ S ∧ ℒ.sharesEdge p q

lemma card_plaqSetEdges_le (P : Finset ℒ.Plaq) : (ℒ.plaqSetEdges P).card ≤ 4 * P.card :=
  (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => ℒ.card_edges_le p)).trans (by simp; omega)

lemma card_biUnion_incidentPlaqs_le (B : Finset ℒ.Link) : (B.biUnion ℒ.incidentPlaqs).card ≤ 6 * B.card :=
  (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => ℒ.card_incident_le e)).trans (by simp; omega)

lemma card_neighbors_le_twenty (p : ℒ.Plaq) : (ℒ.neighbors p).card ≤ 20 := by
  have hSub : ℒ.neighbors p ⊆ (ℒ.edges p).biUnion fun e => (ℒ.incidentPlaqs e).erase p := fun q hq => by
    rcases Finset.mem_erase.mp hq with ⟨hqp, hSh⟩
    rcases (Finset.mem_filter.mp hSh).2 with ⟨e, hep, heq⟩
    exact Finset.mem_biUnion.mpr ⟨e, hep, Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩⟩
  have hEach : ∀ e ∈ ℒ.edges p, ((ℒ.incidentPlaqs e).erase p).card ≤ 5 := fun e he => by
    have hMem : p ∈ ℒ.incidentPlaqs e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    have hCard : (ℒ.incidentPlaqs e).card ≤ 6 := ℒ.card_incident_le e
    have hEr := Finset.card_erase_of_mem hMem
    have hPos : 1 ≤ (ℒ.incidentPlaqs e).card := Finset.card_pos.mpr ⟨p, hMem⟩
    omega
  calc (ℒ.neighbors p).card ≤ ((ℒ.edges p).biUnion fun e => (ℒ.incidentPlaqs e).erase p).card := Finset.card_le_card hSub
    _ ≤ ∑ e ∈ ℒ.edges p, ((ℒ.incidentPlaqs e).erase p).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ ℒ.edges p, 5 := Finset.sum_le_sum hEach
    _ = (ℒ.edges p).card * 5 := by simp
    _ ≤ 4 * 5 := Nat.mul_le_mul_right 5 (ℒ.card_edges_le p)
    _ = 20 := rfl

lemma card_adj_filter_le_twenty (p : ℒ.Plaq) :
    (Finset.univ.filter fun q => q ≠ p ∧ ℒ.sharesEdge p q).card ≤ 20 := by
  have hEq : (Finset.univ.filter fun q => q ≠ p ∧ ℒ.sharesEdge p q) = ℒ.neighbors p := by
    ext q; simp [neighbors, Finset.mem_erase, Finset.mem_filter]
  rw [hEq]; exact ℒ.card_neighbors_le_twenty p

/-- Connected nonempty plaquette sets (polymers) on `ℒ`. -/
def polymers : Finset (Finset ℒ.Plaq) := by
  classical
  exact (Finset.univ : Finset (Finset ℒ.Plaq)).filter fun γ =>
    γ.Nonempty ∧ ∀ p ∈ γ, ∀ q ∈ γ, Relation.ReflTransGen (ℒ.adjIn γ) p q

lemma mem_polymers_iff {γ : Finset ℒ.Plaq} :
    γ ∈ ℒ.polymers ↔ γ.Nonempty ∧ ∀ p ∈ γ, ∀ q ∈ γ, Relation.ReflTransGen (ℒ.adjIn γ) p q := by
  classical simp [polymers]

/-- Polymer incompatibility: equality or sharing at least one link. -/
def incompat (γ₁ γ₂ : Finset ℒ.Plaq) : Prop :=
  γ₁ = γ₂ ∨ ∃ p ∈ γ₁, ∃ q ∈ γ₂, ℒ.sharesEdge p q

instance : DecidableRel ℒ.incompat := fun γ₁ γ₂ => by
  unfold incompat; infer_instance

lemma incompat_refl (γ : Finset ℒ.Plaq) : ℒ.incompat γ γ := Or.inl rfl

lemma incompat_symm {γ₁ γ₂ : Finset ℒ.Plaq} (h : ℒ.incompat γ₁ γ₂) : ℒ.incompat γ₂ γ₁ :=
  h.elim (fun hEq => Or.inl hEq.symm) fun ⟨p, hp, q, hq, hSh⟩ => Or.inr ⟨q, hq, p, hp, ℒ.sharesEdge_symm hSh⟩

/-- Connected component of `p` inside `S`. -/
def compOf (S : Finset ℒ.Plaq) (p : ℒ.Plaq) : Finset ℒ.Plaq := by
  classical exact S.filter fun q => Relation.ReflTransGen (ℒ.adjIn S) p q

/-- Set of connected components of `S`. -/
def components (S : Finset ℒ.Plaq) : Finset (Finset ℒ.Plaq) := S.image (ℒ.compOf S)

private lemma reflTransGen_adjIn_symm {S : Finset ℒ.Plaq} {p q : ℒ.Plaq}
    (h : Relation.ReflTransGen (ℒ.adjIn S) p q) : Relation.ReflTransGen (ℒ.adjIn S) q p := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih => exact Relation.ReflTransGen.head ⟨hab.2.1, hab.1, ℒ.sharesEdge_symm hab.2.2⟩ ih

private lemma mem_compOf_iff {S : Finset ℒ.Plaq} {p q : ℒ.Plaq} :
    q ∈ ℒ.compOf S p ↔ q ∈ S ∧ Relation.ReflTransGen (ℒ.adjIn S) p q := by
  classical simp [compOf]

lemma components_mem_valid (S : Finset ℒ.Plaq) :
    ℒ.components S ∈ ℒ.polymers.powerset.filter (IsCompatible ℒ.incompat) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => ?_, fun γ₁ h₁ γ₂ h₂ hne hInc => ?_⟩
  · rcases Finset.mem_image.mp hγ with ⟨p, hpS, rfl⟩
    refine ℒ.mem_polymers_iff.mpr ⟨⟨p, ℒ.mem_compOf_iff.mpr ⟨hpS, .refl⟩⟩, fun a ha b hb => ?_⟩
    rcases ℒ.mem_compOf_iff.mp ha with ⟨haS, hpa⟩; rcases ℒ.mem_compOf_iff.mp hb with ⟨hbS, hpb⟩
    have hab : Relation.ReflTransGen (ℒ.adjIn S) a b := (ℒ.reflTransGen_adjIn_symm hpa).trans hpb
    clear ha hb haS hbS hpb
    induction hab with
    | refl => exact .refl
    | @tail x y hax hxy ih =>
      exact ih.tail ⟨ℒ.mem_compOf_iff.mpr ⟨hxy.1, hpa.trans hax⟩,
        ℒ.mem_compOf_iff.mpr ⟨hxy.2.1, (hpa.trans hax).tail hxy⟩, hxy.2.2⟩
  · rcases Finset.mem_image.mp h₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨p₂, hp₂, rfl⟩
    rcases hInc with hEq | ⟨a, ha, b, hb, hSh⟩
    · exact hne hEq
    · rcases ℒ.mem_compOf_iff.mp ha with ⟨haS, hp1a⟩
      rcases ℒ.mem_compOf_iff.mp hb with ⟨hbS, hp2b⟩
      have h12 : Relation.ReflTransGen (ℒ.adjIn S) p₁ p₂ :=
        (hp1a.tail ⟨haS, hbS, hSh⟩).trans (ℒ.reflTransGen_adjIn_symm hp2b)
      apply hne; ext x; simp only [ℒ.mem_compOf_iff]
      exact ⟨fun ⟨hxS, h1x⟩ => ⟨hxS, (ℒ.reflTransGen_adjIn_symm h12).trans h1x⟩,
        fun ⟨hxS, h2x⟩ => ⟨hxS, h12.trans h2x⟩⟩

lemma biUnion_components (S : Finset ℒ.Plaq) : (ℒ.components S).biUnion id = S := by
  ext q; simp only [components, Finset.mem_biUnion, Finset.mem_image, id_eq]
  exact ⟨by rintro ⟨_, ⟨p, _, rfl⟩, hq⟩; exact (ℒ.mem_compOf_iff.mp hq).1,
    fun hq => ⟨ℒ.compOf S q, ⟨q, hq, rfl⟩, ℒ.mem_compOf_iff.mpr ⟨hq, .refl⟩⟩⟩

lemma components_biUnion {Γ : Finset (Finset ℒ.Plaq)}
    (hΓ : Γ ∈ ℒ.polymers.powerset.filter (IsCompatible ℒ.incompat)) :
    ℒ.components (Γ.biUnion id) = Γ := by
  rcases Finset.mem_filter.mp hΓ with ⟨hSub, hComp⟩
  rw [Finset.mem_powerset] at hSub
  have hCompEq : ∀ γ ∈ Γ, ∀ p ∈ γ, ℒ.compOf (Γ.biUnion id) p = γ := fun γ hγ p hp => by
    ext q; rw [ℒ.mem_compOf_iff]; constructor
    · rintro ⟨hqU, hpq⟩
      clear hqU
      induction hpq with
      | refl => exact hp
      | @tail a b _ hab ih =>
        rcases Finset.mem_biUnion.mp hab.2.1 with ⟨δ, hδΓ, hbδ⟩
        by_cases hEq : δ = γ
        · exact hEq ▸ hbδ
        · exact absurd (Or.inr ⟨a, ih, b, hbδ, hab.2.2⟩) (hComp γ hγ δ hδΓ (Ne.symm hEq))
    · intro hq
      have hConn := (ℒ.mem_polymers_iff.mp (hSub hγ)).2 p hp q hq
      exact ⟨Finset.mem_biUnion.mpr ⟨γ, hγ, hq⟩,
        Relation.ReflTransGen.mono (fun _ _ h => ⟨Finset.mem_biUnion.mpr ⟨γ, hγ, h.1⟩,
          Finset.mem_biUnion.mpr ⟨γ, hγ, h.2.1⟩, h.2.2⟩) p q hConn⟩
  ext γ; simp only [components, Finset.mem_image, Finset.mem_biUnion, id_eq]; constructor
  · rintro ⟨p, ⟨δ, hδ, hpδ⟩, rfl⟩; rwa [hCompEq δ hδ p hpδ]
  · intro hγ; obtain ⟨p, hp⟩ := (ℒ.mem_polymers_iff.mp (hSub hγ)).1
    exact ⟨p, ⟨γ, hγ, hp⟩, hCompEq γ hγ p hp⟩

/-- Plaquettes in `S` reachable inside `S` from some plaquette touching link set `B`. -/
def bdryComp (B : Finset ℒ.Link) (S : Finset ℒ.Plaq) : Finset ℒ.Plaq := by
  classical
  exact S.filter fun q => ∃ r ∈ S, (∃ e ∈ B, e ∈ ℒ.edges r) ∧ Relation.ReflTransGen (ℒ.adjIn S) r q

lemma mem_bdryComp_iff {B : Finset ℒ.Link} {S : Finset ℒ.Plaq} {q : ℒ.Plaq} :
    q ∈ ℒ.bdryComp B S ↔ q ∈ S ∧ ∃ r ∈ S, (∃ e ∈ B, e ∈ ℒ.edges r) ∧ Relation.ReflTransGen (ℒ.adjIn S) r q := by
  classical simp [bdryComp]

/-- Boundary clusters anchored at link set `B`. -/
def bdryClusters (B : Finset ℒ.Link) : Finset (Finset ℒ.Plaq) := by
  classical
  exact (Finset.univ : Finset (Finset ℒ.Plaq)).filter fun C =>
    ∀ q ∈ C, ∃ r ∈ C, (∃ e ∈ B, e ∈ ℒ.edges r) ∧ Relation.ReflTransGen (ℒ.adjIn C) r q

lemma mem_bdryClusters_iff {B : Finset ℒ.Link} {C : Finset ℒ.Plaq} :
    C ∈ ℒ.bdryClusters B ↔ ∀ q ∈ C, ∃ r ∈ C, (∃ e ∈ B, e ∈ ℒ.edges r) ∧ Relation.ReflTransGen (ℒ.adjIn C) r q := by
  classical simp [bdryClusters]

/-- Polymers forbidden by link set `B` and boundary cluster `C`. -/
def forbiddenPolymers (B : Finset ℒ.Link) (C : Finset ℒ.Plaq) : Finset (Finset ℒ.Plaq) := by
  classical
  exact ℒ.polymers.filter fun γ =>
    ∃ p ∈ γ, (∃ e ∈ B, e ∈ ℒ.edges p) ∨ ∃ q ∈ C, ℒ.sharesEdge p q

lemma mem_forbiddenPolymers_iff {B : Finset ℒ.Link} {C γ : Finset ℒ.Plaq} :
    γ ∈ ℒ.forbiddenPolymers B C ↔
      γ ∈ ℒ.polymers ∧ ∃ p ∈ γ, (∃ e ∈ B, e ∈ ℒ.edges p) ∨ ∃ q ∈ C, ℒ.sharesEdge p q := by
  classical simp [forbiddenPolymers]

/-- Metric distance between two plaquette sets (`0` if either is empty). -/
def plaqSetDist (P₁ P₂ : Finset ℒ.Plaq) : ℕ :=
  if h : P₁.Nonempty ∧ P₂.Nonempty then
    (P₁ ×ˢ P₂).inf' (h.1.product h.2) fun x => ℒ.dist x.1 x.2
  else 0

lemma plaqSetDist_le_of_mem {P₁ P₂ : Finset ℒ.Plaq} {p₁ p₂ : ℒ.Plaq}
    (h1 : p₁ ∈ P₁) (h2 : p₂ ∈ P₂) : ℒ.plaqSetDist P₁ P₂ ≤ ℒ.dist p₁ p₂ := by
  unfold plaqSetDist; rw [dif_pos ⟨⟨p₁, h1⟩, ⟨p₂, h2⟩⟩]
  have hMem : (p₁, p₂) ∈ P₁ ×ˢ P₂ := Finset.mem_product.mpr ⟨h1, h2⟩
  exact Finset.inf'_le (fun x : ℒ.Plaq × ℒ.Plaq => ℒ.dist x.1 x.2) hMem

lemma exists_mem_eq_plaqSetDist {P₁ P₂ : Finset ℒ.Plaq} (h1 : P₁.Nonempty) (h2 : P₂.Nonempty) :
    ∃ p₁ ∈ P₁, ∃ p₂ ∈ P₂, ℒ.dist p₁ p₂ = ℒ.plaqSetDist P₁ P₂ := by
  obtain ⟨⟨p₁, p₂⟩, hmem, hmin⟩ := Finset.exists_min_image (P₁ ×ˢ P₂) (fun x => ℒ.dist x.1 x.2) (h1.product h2)
  rcases Finset.mem_product.mp hmem with ⟨hp₁, hp₂⟩
  refine ⟨p₁, hp₁, p₂, hp₂, le_antisymm ?_ (ℒ.plaqSetDist_le_of_mem hp₁ hp₂)⟩
  unfold plaqSetDist; rw [dif_pos ⟨h1, h2⟩]; exact Finset.le_inf' (h1.product h2) _ fun x hx => hmin x hx

lemma dist_le_card_sub_one_of_reach :
    ∀ (n : ℕ) (S : Finset ℒ.Plaq) {p q : ℒ.Plaq},
      S.card = n → p ∈ S → Relation.ReflTransGen (ℒ.adjIn S) p q → ℒ.dist p q ≤ n - 1 := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S p q hCard hp hPath; by_cases hqp : q = p; (subst hqp; rw [ℒ.dist_self]; omega)
    have hLift : ∀ {b}, Relation.ReflTransGen (ℒ.adjIn S) p b → b ≠ p →
        ∃ r ∈ S.erase p, ℒ.sharesEdge p r ∧ Relation.ReflTransGen (ℒ.adjIn (S.erase p)) r b := by
      intro b hP; induction hP with
      | refl => intro hne; exact absurd rfl hne
      | @tail a c _ hac ihP =>
        intro hcp; by_cases hap : a = p
        · subst hap; exact ⟨c, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2, .refl⟩
        · rcases ihP hap with ⟨r, hr, hpr, hra⟩
          exact ⟨r, hr, hpr, hra.tail ⟨Finset.mem_erase.mpr ⟨hap, hac.1⟩, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2⟩⟩
    rcases hLift hPath hqp with ⟨r, hr, hpr, hrq⟩
    have hn2 : 2 ≤ n := by have := Finset.card_pos.mpr ⟨r, hr⟩; have := Finset.card_erase_lt_of_mem hp; omega
    have h1 := ih (n - 1) (by omega) (S.erase p) (by rw [Finset.card_erase_of_mem hp, hCard]) hr hrq
    have h2 := ℒ.dist_le_one_of_share hpr
    have h3 := ℒ.dist_triangle p r q; omega

lemma exists_mem_dist_le_card_of_bdryCluster {P C : Finset ℒ.Plaq}
    (hC : C ∈ ℒ.bdryClusters (ℒ.plaqSetEdges P)) {q : ℒ.Plaq} (hq : q ∈ C) :
    ∃ p ∈ P, ℒ.dist q p ≤ C.card := by
  rcases ℒ.mem_bdryClusters_iff.mp hC q hq with ⟨r, hrC, ⟨e, heP, her⟩, hrq⟩
  rcases Finset.mem_biUnion.mp heP with ⟨p, hpP, hep⟩
  have h1 := ℒ.dist_le_card_sub_one_of_reach C.card C rfl hrC hrq
  have h2 := ℒ.dist_le_one_of_share ⟨e, her, hep⟩
  have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨q, hq⟩
  have htri := ℒ.dist_triangle q r p; rw [ℒ.dist_symm q r] at htri; exact ⟨p, hpP, by omega⟩

lemma plaqSetDist_tri_of_incompat {P_bad : Finset ℒ.Plaq} (hBad : P_bad.Nonempty)
    {γ γ' : Finset ℒ.Plaq} (hγ : γ ∈ ℒ.polymers) (hγ' : γ' ∈ ℒ.polymers) (hInc : ℒ.incompat γ γ') :
    ℒ.plaqSetDist γ P_bad ≤ ℒ.plaqSetDist γ' P_bad + γ'.card := by
  rcases ℒ.mem_polymers_iff.mp hγ with ⟨hNe, _⟩
  rcases ℒ.mem_polymers_iff.mp hγ' with ⟨hNe', hConn'⟩
  rcases hInc with rfl | ⟨p, hp, q', hq', hSh⟩
  · omega
  · obtain ⟨r', hr', b, hb, hMin⟩ := ℒ.exists_mem_eq_plaqSetDist hNe' hBad
    have h1 := ℒ.plaqSetDist_le_of_mem hp hb
    have h2 := ℒ.dist_le_one_of_share hSh
    have h3 := ℒ.dist_le_card_sub_one_of_reach γ'.card γ' rfl hq' (hConn' q' hq' r' hr')
    have hpos : 1 ≤ γ'.card := Finset.card_pos.mpr hNe'
    have ht1 := ℒ.dist_triangle p q' b; have ht2 := ℒ.dist_triangle q' r' b; omega

lemma plaqSetDist_le_of_mem_forbidden {P P_bad C γ : Finset ℒ.Plaq} (hBad : P_bad.Nonempty)
    (hC : C ∈ ℒ.bdryClusters (ℒ.plaqSetEdges P)) (hγ : γ ∈ ℒ.forbiddenPolymers (ℒ.plaqSetEdges P) C) :
    ℒ.plaqSetDist P P_bad ≤ C.card + γ.card + ℒ.plaqSetDist γ P_bad := by
  rcases ℒ.mem_forbiddenPolymers_iff.mp hγ with ⟨hPoly, q, hqγ, hTouch⟩
  rcases ℒ.mem_polymers_iff.mp hPoly with ⟨hNe, hConn⟩
  obtain ⟨r, hr, b, hb, hMin⟩ := ℒ.exists_mem_eq_plaqSetDist hNe hBad
  have hqp : ∃ p ∈ P, ℒ.dist p q ≤ C.card + 1 := by
    rcases hTouch with ⟨e, heB, heq⟩ | ⟨q₀, hq₀, hSh⟩
    · rcases Finset.mem_biUnion.mp heB with ⟨p, hp, hep⟩
      exact ⟨p, hp, by have := ℒ.dist_le_one_of_share ⟨e, hep, heq⟩; omega⟩
    · obtain ⟨p, hp, h1⟩ := ℒ.exists_mem_dist_le_card_of_bdryCluster hC hq₀
      have h2 := ℒ.dist_le_one_of_share (ℒ.sharesEdge_symm hSh)
      have ht := ℒ.dist_triangle p q₀ q; rw [ℒ.dist_symm p q₀] at ht; exact ⟨p, hp, by omega⟩
  rcases hqp with ⟨p, hp, _⟩
  have h1 := ℒ.plaqSetDist_le_of_mem hp hb
  have h2 := ℒ.dist_le_card_sub_one_of_reach γ.card γ rfl hqγ (hConn q hqγ r hr)
  have hpos : 1 ≤ γ.card := Finset.card_pos.mpr hNe
  have ht1 := ℒ.dist_triangle p q b; have ht2 := ℒ.dist_triangle q r b; omega

/-- Distinct-neighbor adjacency for `U1Coulomb.frontierSets` (`degree ≤ 20`). -/
def neAdj (p q : ℒ.Plaq) : Prop := q ≠ p ∧ ℒ.sharesEdge p q

instance : DecidableRel ℒ.neAdj := fun p q => by unfold neAdj; infer_instance

lemma reachIn_neAdj_of_adjIn {S : Finset ℒ.Plaq} {r x : ℒ.Plaq} (_hr : r ∈ S)
    (h : Relation.ReflTransGen (ℒ.adjIn S) r x) :
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ ℒ.neAdj a b) r x := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    by_cases hba : b = a
    · exact hba ▸ ih
    · exact ih.tail ⟨hab.1, hab.2.1, hba, hab.2.2⟩

lemma card_frontierSets_neAdj_le (R₀ : Finset ℒ.Plaq) (m : ℕ) :
    (frontierSets ℒ.neAdj R₀ m).card ≤ 2 ^ R₀.card * (2 ^ 20) ^ m :=
  card_frontierSets_le ℒ.neAdj ℒ.card_adj_filter_le_twenty m R₀

end PlaqLattice
end
end SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
