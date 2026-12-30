/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.PolydiscAnalyticity
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.PolymerFreeEnergyDensity

/-!
# Ambient 4D `ℤ⁴` Link Geometry, Link Clusters & Klarner–Peierls Counting

Provides the ambient 4D link-cluster geometry and Kotecký–Preiss counting infrastructure on `ℤ⁴`
used by the deep-Higgs (large-`κ`) Fradkin–Shenker expansion:

1. **Link–Plaquette Incidence (`incidentPlaqsZ4`, `linkAdjZ4`, `linkNeighborsZ4`):**
   Every link `e : LinkZ4` belongs to at most `6` plaquettes (`card_incidentPlaqsZ4_le_six`) and
   has at most `18` plaquette-adjacent neighbors (`card_linkNeighborsZ4_le_eighteen`).
2. **Plaquette-Connected Link Clusters (`LinkClusterZ4`, `incompatLink`, `linkClustersIn`,
   `shiftLinkClusterZ4`, `linkAnchor`):** Translation-invariant cluster type with lexicographic
   anchor and decidable incompatibility.
3. **Link Klarner–Peierls Counting & Unified Complex KP Bound (`card_linkFrontierClustersZ4_le`,
   `link_kpDecay_and_origin`):** Any complex activity with `‖zC δ‖ ≤ t ^ |δ|` and `2^34 * t < 1`
   satisfies `KoteckyPreissDecayCond` (weights `a(δ) = |δ|`, `b(δ) = 2 |δ|`) and origin-anchor
   sum `≤ 1 / 4`.
-/

open scoped BigOperators Real Topology NNReal ENNReal
open Set Metric Filter Complex

namespace SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy

noncomputable section

/-! ### 1. Ambient 4D Link–Plaquette Incidence & Link Adjacency Graph -/

/-- Backward unit step along axis `ν` in `ℤ⁴`. -/
def stepBackZ4 (v : SiteZ4) (ν : Fin 4) : SiteZ4 := fun ρ => if ρ = ν then v ρ - 1 else v ρ

lemma stepZ4_stepBackZ4 (v : SiteZ4) (ν : Fin 4) : stepZ4 (stepBackZ4 v ν) ν = v := by
  funext ρ; by_cases h : ρ = ν <;> simp [stepZ4, stepBackZ4, h]

lemma stepBackZ4_stepZ4 (v : SiteZ4) (ν : Fin 4) : stepBackZ4 (stepZ4 v ν) ν = v := by
  funext ρ; by_cases h : ρ = ν <;> simp [stepZ4, stepBackZ4, h]

/-- Canonical ordered direction pair from two distinct axes `μ ≠ ν`. -/
def mkDirPair4 {μ ν : Fin 4} (hne : μ ≠ ν) : DirPair4 :=
  if h : μ < ν then ⟨(μ, ν), h⟩ else ⟨(ν, μ), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩

/-- All `6` plaquettes in `ℤ⁴` incident to a link `e : LinkZ4`. -/
def incidentPlaqsZ4 (e : LinkZ4) : Finset PlaqZ4 :=
  ((Finset.univ : Finset (Fin 4)).erase e.1).attach.biUnion fun ⟨ν, hν⟩ =>
    let d := mkDirPair4 (Finset.mem_erase.mp hν).1.symm
    {(d, e.2), (d, stepBackZ4 e.2 ν)}

lemma mem_incidentPlaqsZ4_iff {e : LinkZ4} {p : PlaqZ4} :
    p ∈ incidentPlaqsZ4 e ↔ e ∈ plaqEdgesZ4 p := by
  rcases e with ⟨μ, v⟩; rcases p with ⟨⟨⟨α, β⟩, hlt⟩, w⟩
  have hαβ : α ≠ β := ne_of_lt hlt
  simp only [incidentPlaqsZ4, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_insert, Finset.mem_singleton, plaqEdgesZ4]
  constructor
  · rintro ⟨ν, hν, hEq | hEq⟩
    · have hμν : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
      rcases Prod.mk.injEq .. ▸ hEq with ⟨hd, rfl⟩
      unfold mkDirPair4 at hd; split_ifs at hd with h
      · rcases Prod.mk.injEq .. ▸ (Subtype.ext_iff.mp hd) with ⟨rfl, rfl⟩; exact Or.inl rfl
      · rcases Prod.mk.injEq .. ▸ (Subtype.ext_iff.mp hd) with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr rfl))
    · have hμν : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
      rcases Prod.mk.injEq .. ▸ hEq with ⟨hd, rfl⟩
      unfold mkDirPair4 at hd; split_ifs at hd with h
      · rcases Prod.mk.injEq .. ▸ (Subtype.ext_iff.mp hd) with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inl (Prod.ext rfl (stepZ4_stepBackZ4 v β).symm)))
      · rcases Prod.mk.injEq .. ▸ (Subtype.ext_iff.mp hd) with ⟨rfl, rfl⟩
        exact Or.inr (Or.inl (Prod.ext rfl (stepZ4_stepBackZ4 v α).symm))
  · intro hMem
    rcases hMem with h | h | h | h <;> rcases Prod.mk.injEq .. ▸ h with ⟨hdir, hsite⟩ <;> subst hdir
    · refine ⟨β, Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ _⟩, Or.inl ?_⟩
      exact Prod.ext (by simp [mkDirPair4, hlt]) hsite.symm
    · refine ⟨α, Finset.mem_erase.mpr ⟨hαβ, Finset.mem_univ _⟩, Or.inr ?_⟩
      refine Prod.ext (by simp [mkDirPair4, not_lt.mpr hlt.le]) ?_
      rw [hsite, stepBackZ4_stepZ4]
    · refine ⟨β, Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ _⟩, Or.inr ?_⟩
      refine Prod.ext (by simp [mkDirPair4, hlt]) ?_
      rw [hsite, stepBackZ4_stepZ4]
    · refine ⟨α, Finset.mem_erase.mpr ⟨hαβ, Finset.mem_univ _⟩, Or.inl ?_⟩
      exact Prod.ext (by simp [mkDirPair4, not_lt.mpr hlt.le]) hsite.symm

lemma card_incidentPlaqsZ4_le_six (e : LinkZ4) : (incidentPlaqsZ4 e).card ≤ 6 := by
  unfold incidentPlaqsZ4
  calc _ ≤ ∑ _x ∈ ((Finset.univ : Finset (Fin 4)).erase e.1).attach, (2 : ℕ) :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => (Finset.card_insert_le _ _).trans (by simp))
    _ = ((Finset.univ : Finset (Fin 4)).erase e.1).card * 2 := by simp
    _ = 6 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Two ambient `ℤ⁴` links share a plaquette if there exists `p ∈ incidentPlaqsZ4 e₁` containing `e₂`. -/
def linkSharesPlaqZ4 (e₁ e₂ : LinkZ4) : Prop := ∃ p ∈ incidentPlaqsZ4 e₁, e₂ ∈ plaqEdgesZ4 p

/-- Ambient `ℤ⁴` link plaquette-adjacency relation (`e₁ = e₂` or sharing a common 4D plaquette). -/
def linkAdjZ4 (e₁ e₂ : LinkZ4) : Prop := e₁ = e₂ ∨ linkSharesPlaqZ4 e₁ e₂

instance instDecidableLinkSharesPlaqZ4 (e₁ e₂ : LinkZ4) : Decidable (linkSharesPlaqZ4 e₁ e₂) := by
  unfold linkSharesPlaqZ4; infer_instance
instance instDecidableLinkAdjZ4 (e₁ e₂ : LinkZ4) : Decidable (linkAdjZ4 e₁ e₂) := by
  unfold linkAdjZ4; infer_instance

lemma linkSharesPlaqZ4_iff {e₁ e₂ : LinkZ4} :
    linkSharesPlaqZ4 e₁ e₂ ↔ ∃ p : PlaqZ4, e₁ ∈ plaqEdgesZ4 p ∧ e₂ ∈ plaqEdgesZ4 p := by
  simp only [linkSharesPlaqZ4, mem_incidentPlaqsZ4_iff]

lemma linkAdjZ4_refl (e : LinkZ4) : linkAdjZ4 e e := Or.inl rfl
lemma linkAdjZ4_symm {e₁ e₂ : LinkZ4} (h : linkAdjZ4 e₁ e₂) : linkAdjZ4 e₂ e₁ :=
  h.elim (fun h => Or.inl h.symm) fun hSh => Or.inr (linkSharesPlaqZ4_iff.mpr
    (let ⟨p, h1, h2⟩ := linkSharesPlaqZ4_iff.mp hSh; ⟨p, h2, h1⟩))

lemma linkAdjZ4_shift_iff (w : SiteZ4) (e₁ e₂ : LinkZ4) :
    linkAdjZ4 (shiftLinkZ4 w e₁) (shiftLinkZ4 w e₂) ↔ linkAdjZ4 e₁ e₂ := by
  simp only [linkAdjZ4, linkSharesPlaqZ4_iff, (shiftLinkZ4 w).injective.eq_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨p, h1, h2⟩
    let nw : SiteZ4 := fun ρ => -w ρ
    refine ⟨shiftPlaqZ4 nw p, ?_, ?_⟩
    · rw [shiftPlaqZ4_edges, Finset.mem_map]
      exact ⟨shiftLinkZ4 w e₁, h1, Prod.ext rfl (funext fun ρ => by simp [shiftSiteZ4, nw])⟩
    · rw [shiftPlaqZ4_edges, Finset.mem_map]
      exact ⟨shiftLinkZ4 w e₂, h2, Prod.ext rfl (funext fun ρ => by simp [shiftSiteZ4, nw])⟩
  · rintro ⟨p, h1, h2⟩
    exact ⟨shiftPlaqZ4 w p, by rw [shiftPlaqZ4_edges]; exact Finset.mem_map.mpr ⟨e₁, h1, rfl⟩,
      by rw [shiftPlaqZ4_edges]; exact Finset.mem_map.mpr ⟨e₂, h2, rfl⟩⟩

/-- Finite neighborhood of distinct plaquette-adjacent links around `e : LinkZ4`. -/
def linkNeighborsZ4 (e : LinkZ4) : Finset LinkZ4 :=
  (incidentPlaqsZ4 e).biUnion fun p => (plaqEdgesZ4 p).erase e

lemma mem_linkNeighborsZ4_iff {e e' : LinkZ4} :
    e' ∈ linkNeighborsZ4 e ↔ e' ≠ e ∧ linkAdjZ4 e e' := by
  simp only [linkNeighborsZ4, Finset.mem_biUnion, Finset.mem_erase, linkAdjZ4, linkSharesPlaqZ4]
  constructor
  · rintro ⟨p, hp, hne, he'⟩; exact ⟨hne, Or.inr ⟨p, hp, he'⟩⟩
  · rintro ⟨hne, rfl | ⟨p, hp, he'⟩⟩
    · exact absurd rfl hne
    · exact ⟨p, hp, hne, he'⟩

/-- **Uniform 4D Ambient Link Degree Bound:** Every `e : LinkZ4` has at most `6 × 3 = 18` neighbors. -/
theorem card_linkNeighborsZ4_le_eighteen (e : LinkZ4) : (linkNeighborsZ4 e).card ≤ 18 := by
  unfold linkNeighborsZ4
  calc _ ≤ ∑ p ∈ incidentPlaqsZ4 e, ((plaqEdgesZ4 p).erase e).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ incidentPlaqsZ4 e, (3 : ℕ) := Finset.sum_le_sum fun p hp => by
        rw [Finset.card_erase_of_mem (mem_incidentPlaqsZ4_iff.mp hp), card_plaqEdgesZ4]
    _ = (incidentPlaqsZ4 e).card * 3 := by simp
    _ ≤ 18 := by have := card_incidentPlaqsZ4_le_six e; omega

/-! ### 2. Link Clusters, Incompatibility, Shifts & Klarner–Peierls Counting -/

def linkAdjInZ4 (S : Finset LinkZ4) (e₁ e₂ : LinkZ4) : Prop := e₁ ∈ S ∧ e₂ ∈ S ∧ linkAdjZ4 e₁ e₂
def IsPlaqConnectedLinkZ4 (S : Finset LinkZ4) : Prop :=
  ∀ e₁ ∈ S, ∀ e₂ ∈ S, Relation.ReflTransGen (linkAdjInZ4 S) e₁ e₂

/-- A nonempty plaquette-connected finite link cluster in `ℤ⁴`. -/
structure LinkClusterZ4 where
  links : Finset LinkZ4
  nonempty : links.Nonempty
  connected : IsPlaqConnectedLinkZ4 links

@[ext] lemma LinkClusterZ4.ext {δ₁ δ₂ : LinkClusterZ4} (h : δ₁.links = δ₂.links) : δ₁ = δ₂ := by
  cases δ₁; cases δ₂; congr

instance instDecidableEqLinkClusterZ4 : DecidableEq LinkClusterZ4 := fun δ₁ δ₂ =>
  decidable_of_iff (δ₁.links = δ₂.links) ⟨LinkClusterZ4.ext, congrArg LinkClusterZ4.links⟩

/-- Two link clusters are incompatible iff some link of one is plaquette-adjacent to a link of the other. -/
def incompatLink (δ₁ δ₂ : LinkClusterZ4) : Prop :=
  ∃ e₁ ∈ δ₁.links, ∃ e₂ ∈ δ₂.links, linkAdjZ4 e₁ e₂

instance instDecidableRelIncompatLink : DecidableRel incompatLink := fun _ _ => by unfold incompatLink; infer_instance
lemma incompatLink_refl (δ : LinkClusterZ4) : incompatLink δ δ :=
  let ⟨e, he⟩ := δ.nonempty; ⟨e, he, e, he, linkAdjZ4_refl e⟩
lemma incompatLink_symm (δ₁ δ₂ : LinkClusterZ4) (h : incompatLink δ₁ δ₂) : incompatLink δ₂ δ₁ :=
  let ⟨e₁, h1, e₂, h2, hAdj⟩ := h; ⟨e₂, h2, e₁, h1, linkAdjZ4_symm hAdj⟩

def aLink (δ : LinkClusterZ4) : ℝ := (δ.links.card : ℝ)
def bLink (δ : LinkClusterZ4) : ℝ := 2 * (δ.links.card : ℝ)

def linkClustersIn (U : Finset LinkZ4) : Finset LinkClusterZ4 := by
  classical
  exact U.powerset.filterMap (fun S => if h : S.Nonempty ∧ IsPlaqConnectedLinkZ4 S then some ⟨S, h.1, h.2⟩ else none)
    (fun S₁ S₂ δ h₁ h₂ => by
      by_cases c1 : S₁.Nonempty ∧ IsPlaqConnectedLinkZ4 S₁ <;>
        by_cases c2 : S₂.Nonempty ∧ IsPlaqConnectedLinkZ4 S₂ <;> simp [c1, c2] at h₁ h₂
      exact (congrArg LinkClusterZ4.links h₁).trans (congrArg LinkClusterZ4.links h₂).symm)

lemma mem_linkClustersIn_iff {U : Finset LinkZ4} {δ : LinkClusterZ4} :
    δ ∈ linkClustersIn U ↔ δ.links ⊆ U := by
  classical simp only [linkClustersIn, Finset.mem_filterMap, Finset.mem_powerset]; constructor
  · rintro ⟨S, hSU, hEq⟩; by_cases h : S.Nonempty ∧ IsPlaqConnectedLinkZ4 S
    · simp only [dif_pos h, Option.some.injEq] at hEq; rw [← hEq]; exact hSU
    · simp [dif_neg h] at hEq
  · intro hSub; exact ⟨δ.links, hSub, by rw [dif_pos ⟨δ.nonempty, δ.connected⟩]⟩

def shiftLinkClusterZ4 (w : SiteZ4) (δ : LinkClusterZ4) : LinkClusterZ4 where
  links := δ.links.map (shiftLinkZ4 w)
  nonempty := δ.nonempty.map
  connected e₁ h1 e₂ h2 := by
    rw [Finset.mem_map] at h1 h2; rcases h1 with ⟨a, ha, rfl⟩; rcases h2 with ⟨b, hb, rfl⟩
    have hLift : ∀ {x}, Relation.ReflTransGen (linkAdjInZ4 δ.links) a x →
        Relation.ReflTransGen (linkAdjInZ4 (δ.links.map (shiftLinkZ4 w))) (shiftLinkZ4 w a) (shiftLinkZ4 w x) := by
      intro x hP; induction hP with
      | refl => exact .refl
      | @tail u v _ huv ih =>
        exact ih.tail ⟨Finset.mem_map.mpr ⟨u, huv.1, rfl⟩, Finset.mem_map.mpr ⟨v, huv.2.1, rfl⟩,
          (linkAdjZ4_shift_iff w u v).mpr huv.2.2⟩
    exact hLift (δ.connected a ha b hb)

def shiftLinkClusterEmb (w : SiteZ4) : LinkClusterZ4 ↪ LinkClusterZ4 :=
  ⟨shiftLinkClusterZ4 w, fun _ _ h => LinkClusterZ4.ext (Finset.map_injective (shiftLinkZ4 w) (congrArg LinkClusterZ4.links h))⟩

lemma incompatLink_shift_iff (w : SiteZ4) (δ₁ δ₂ : LinkClusterZ4) :
    incompatLink (shiftLinkClusterZ4 w δ₁) (shiftLinkClusterZ4 w δ₂) ↔ incompatLink δ₁ δ₂ := by
  simp only [incompatLink, shiftLinkClusterZ4, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨e₁, h1, rfl⟩, _, ⟨e₂, h2, rfl⟩, hAdj⟩; exact ⟨e₁, h1, e₂, h2, (linkAdjZ4_shift_iff w e₁ e₂).mp hAdj⟩
  · rintro ⟨e₁, h1, e₂, h2, hAdj⟩; exact ⟨_, ⟨e₁, h1, rfl⟩, _, ⟨e₂, h2, rfl⟩, (linkAdjZ4_shift_iff w e₁ e₂).mpr hAdj⟩

/-- Lexicographic anchor of a link cluster (lex-maximal base site among its links). -/
def linkAnchor (δ : LinkClusterZ4) : SiteZ4 :=
  (δ.links.sup' δ.nonempty (fun e => toSiteLex e.2)).val

lemma exists_link_base_eq_anchor (δ : LinkClusterZ4) : ∃ e ∈ δ.links, e.2 = linkAnchor δ := by
  obtain ⟨e, he, hEq⟩ := Finset.exists_mem_eq_sup' δ.nonempty (fun e : LinkZ4 => toSiteLex e.2)
  exact ⟨e, he, by rw [linkAnchor, hEq]; rfl⟩

lemma linkAnchor_shift (w : SiteZ4) (δ : LinkClusterZ4) :
    linkAnchor (shiftLinkClusterZ4 w δ) = shiftSiteZ4 w (linkAnchor δ) := by
  apply toSiteLex_injective
  have h1 : ∀ e ∈ (shiftLinkClusterZ4 w δ).links, toSiteLex e.2 ≤ toSiteLex (shiftSiteZ4 w (linkAnchor δ)) := fun e he => by
    rw [shiftLinkClusterZ4, Finset.mem_map] at he; rcases he with ⟨e₀, he₀, rfl⟩
    rw [shiftLinkZ4_apply, toSiteLex_shiftSiteZ4_le_iff]; exact Finset.le_sup' (fun r : LinkZ4 => toSiteLex r.2) he₀
  obtain ⟨e₀, he₀, he₀Eq⟩ := exists_link_base_eq_anchor δ
  have h2 : toSiteLex (shiftSiteZ4 w (linkAnchor δ)) ≤ toSiteLex (linkAnchor (shiftLinkClusterZ4 w δ)) := by
    have hMem : shiftLinkZ4 w e₀ ∈ (shiftLinkClusterZ4 w δ).links := Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩
    simpa only [linkAnchor, toSiteLex, shiftLinkZ4_apply, he₀Eq] using Finset.le_sup' (fun r : LinkZ4 => toSiteLex r.2) hMem
  exact le_antisymm (by simpa only [linkAnchor, toSiteLex] using Finset.sup'_le _ _ h1) h2

/-- Klarner–Peierls link frontier clusters of size `m` inside `U` rooted at frontier `F`. -/
def linkFrontierClustersZ4 (U F : Finset LinkZ4) (m : ℕ) : Finset (Finset LinkZ4) := by
  classical
  exact U.powerset.filter fun S =>
    S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (linkAdjInZ4 S) p q

lemma mem_linkFrontierClustersZ4_iff {U F S : Finset LinkZ4} {m : ℕ} :
    S ∈ linkFrontierClustersZ4 U F m ↔
      S ⊆ U ∧ S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (linkAdjInZ4 S) p q := by
  classical simp [linkFrontierClustersZ4]

/-- **Ambient 4D Link Klarner–Peierls Counting Bound:** `|linkFrontierClustersZ4 U F m| ≤ 2^|F| * (2^18)^m`. -/
theorem card_linkFrontierClustersZ4_le (U : Finset LinkZ4) :
    ∀ (m : ℕ) (F : Finset LinkZ4), (linkFrontierClustersZ4 U F m).card ≤ 2 ^ F.card * (2 ^ 18) ^ m
  | 0, F => by
    classical
    calc (linkFrontierClustersZ4 U F 0).card ≤ ({∅} : Finset (Finset LinkZ4)).card :=
            Finset.card_le_card fun S hS => Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (mem_linkFrontierClustersZ4_iff.mp hS).2.1)
      _ ≤ 2 ^ F.card * (2 ^ 18) ^ 0 := by simp; exact Nat.one_le_pow _ _ (by omega)
  | m + 1, F => by
    classical
    suffices hRec : ∀ (k : ℕ) (G : Finset LinkZ4), G.card = k → (linkFrontierClustersZ4 U G (m + 1)).card ≤ 2 ^ k * (2 ^ 18) ^ (m + 1)
      from hRec F.card F rfl
    intro k; induction k with
    | zero =>
      intro G hG; have hEmp : linkFrontierClustersZ4 U G (m + 1) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS => by
        rcases mem_linkFrontierClustersZ4_iff.mp hS with ⟨_, hCardS, hReach⟩
        rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨q, hq⟩
        rcases hReach q hq with ⟨p, _, hpG, _⟩; rw [Finset.card_eq_zero.mp hG] at hpG; exact Finset.notMem_empty p hpG
      rw [hEmp]; simp
    | succ k ihK =>
      intro G hG; rcases Finset.card_pos.mp (by omega : 0 < G.card) with ⟨r, hrG⟩
      set G' := G.erase r; have hG'Card : G'.card = k := by rw [Finset.card_erase_of_mem hrG, hG]; omega
      set C1 := (linkFrontierClustersZ4 U G (m + 1)).filter (fun S => r ∈ S)
      set C0 := (linkFrontierClustersZ4 U G (m + 1)).filter (fun S => r ∉ S)
      have hSplit : (linkFrontierClustersZ4 U G (m + 1)).card = C1.card + C0.card := by
        simp only [C1, C0, Finset.card_filter, ← Finset.sum_add_distrib]
        calc (linkFrontierClustersZ4 U G (m + 1)).card = ∑ _S ∈ linkFrontierClustersZ4 U G (m + 1), 1 := by simp
          _ = ∑ S ∈ linkFrontierClustersZ4 U G (m + 1), ((if r ∈ S then 1 else 0) + if r ∉ S then 1 else 0) :=
            Finset.sum_congr rfl fun S _ => by by_cases h : r ∈ S <;> simp [h]
      have hC0 : C0.card ≤ 2 ^ k * (2 ^ 18) ^ (m + 1) := le_trans (Finset.card_le_card fun S hS => by
        rcases Finset.mem_filter.mp hS with ⟨hFC, hrNot⟩; rcases mem_linkFrontierClustersZ4_iff.mp hFC with ⟨hSub, hCard, hReach⟩
        refine mem_linkFrontierClustersZ4_iff.mpr ⟨hSub, hCard, fun q hq => ?_⟩
        rcases hReach q hq with ⟨p, hpS, hpG, hpq⟩
        exact ⟨p, hpS, Finset.mem_erase.mpr ⟨fun hEq => hrNot (hEq ▸ hpS), hpG⟩, hpq⟩) (ihK G' hG'Card)
      have hC1 : C1.card ≤ 2 ^ k * (2 ^ 18) ^ (m + 1) := by
        have hMaps : ∀ S ∈ C1, S.erase r ∈ linkFrontierClustersZ4 U (G' ∪ linkNeighborsZ4 r) m := fun S hS => by
          rcases Finset.mem_filter.mp hS with ⟨hFC, hrS⟩; rcases mem_linkFrontierClustersZ4_iff.mp hFC with ⟨hSub, hCard, hReach⟩
          refine mem_linkFrontierClustersZ4_iff.mpr ⟨(Finset.erase_subset r S).trans hSub,
            by rw [Finset.card_erase_of_mem hrS, hCard]; omega, fun q hq => ?_⟩
          rcases Finset.mem_erase.mp hq with ⟨hqr, hqS⟩; rcases hReach q hqS with ⟨p₀, hp₀S, hp₀G, hPath⟩
          have hLift : ∀ {b}, Relation.ReflTransGen (linkAdjInZ4 S) p₀ b → b ≠ r →
              ∃ p ∈ S.erase r, p ∈ G' ∪ linkNeighborsZ4 r ∧ Relation.ReflTransGen (linkAdjInZ4 (S.erase r)) p b := by
            intro b hP; induction hP with
            | refl => intro hne; exact ⟨p₀, Finset.mem_erase.mpr ⟨hne, hp₀S⟩,
                Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hp₀G⟩), .refl⟩
            | @tail a c _ hac ih =>
              intro hcr; by_cases har : a = r
              · subst har; exact ⟨c, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩,
                  Finset.mem_union_right _ (mem_linkNeighborsZ4_iff.mpr ⟨hcr, hac.2.2⟩), .refl⟩
              · rcases ih har with ⟨p, hp, hpF, hpa⟩
                exact ⟨p, hp, hpF, hpa.tail ⟨Finset.mem_erase.mpr ⟨har, hac.1⟩, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, hac.2.2⟩⟩
          exact hLift hPath hqr
        have hInj : Set.InjOn (fun S : Finset LinkZ4 => S.erase r) C1 := fun S₁ hS₁ S₂ hS₂ hEq => by
          dsimp only at hEq; rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, hEq]
        have hCardU : (G' ∪ linkNeighborsZ4 r).card ≤ k + 18 := by
          have := Finset.card_union_le G' (linkNeighborsZ4 r); have := card_linkNeighborsZ4_le_eighteen r; omega
        calc C1.card ≤ (linkFrontierClustersZ4 U (G' ∪ linkNeighborsZ4 r) m).card := Finset.card_le_card_of_injOn _ hMaps hInj
          _ ≤ 2 ^ (G' ∪ linkNeighborsZ4 r).card * (2 ^ 18) ^ m := card_linkFrontierClustersZ4_le U m _
          _ ≤ 2 ^ (k + 18) * (2 ^ 18) ^ m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hCardU)
          _ = 2 ^ k * (2 ^ 18) ^ (m + 1) := by rw [pow_add, mul_assoc, ← pow_succ']
      rw [hSplit, pow_succ]; linarith

/-- The 4 elementary links anchored at the origin `0 ∈ ℤ⁴`. -/
def originLinksZ4 : Finset LinkZ4 := Finset.univ.image fun μ : Fin 4 => (μ, (0 : SiteZ4))
lemma card_originLinksZ4 : originLinksZ4.card = 4 := by
  rw [originLinksZ4, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Finset.card_univ, Fintype.card_fin]

/-- **Unified Link-Cluster Complex Kotecký–Preiss & Origin-Anchor Bound:** For ANY complex activity
`zC` with `‖zC δ‖ ≤ t ^ |δ|` and `0 ≤ t`, `2^34 * t < 1`, BOTH `KoteckyPreissDecayCond` (with
`aLink`, `bLink`) AND the origin-anchor sum `≤ 1 / 4` hold on every finite `U : Finset LinkZ4`. -/
theorem link_kpDecay_and_origin {zC : LinkClusterZ4 → ℂ} {t : ℝ} (ht0 : 0 ≤ t) (htSmall : (2 : ℝ) ^ 34 * t < 1)
    (hAct : ∀ δ : LinkClusterZ4, ‖zC δ‖ ≤ t ^ δ.links.card) :
    (∀ U : Finset LinkZ4, KoteckyPreissDecayCond incompatLink zC aLink bLink (linkClustersIn U)) ∧
    (∀ U : Finset LinkZ4, ∑ δ ∈ lexEq linkAnchor (linkClustersIn U) 0,
      ‖zC δ‖ * Real.exp (aLink δ + bLink δ) ≤ 1 / 4) := by
  classical
  set q : ℝ := (2 : ℝ) ^ 18 * Real.exp 3 * t
  have hq0 : 0 ≤ q := by positivity
  have hqSmall : q < 1 / 1024 := by
    have h1 : q ≤ (2 : ℝ) ^ 18 * 64 * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left exp_three_le_64' (by positivity)) ht0
    linarith
  have hLink : ∀ (U : Finset LinkZ4) (e₀ : LinkZ4),
      ∑ δ ∈ (linkClustersIn U).filter (fun δ => ∃ r ∈ δ.links, linkAdjZ4 e₀ r),
        ‖zC δ‖ * Real.exp (aLink δ + bLink δ) ≤ 1 / 16 := fun U e₀ => by
    set T := (linkClustersIn U).filter (fun δ => ∃ r ∈ δ.links, linkAdjZ4 e₀ r)
    have hCard : ∀ m : ℕ, (T.filter (fun δ => δ.links.card = m)).card ≤ 38 * (2 ^ 18) ^ m := fun m => by
      let R := insert e₀ (linkNeighborsZ4 e₀)
      have hRcard : R.card ≤ 19 := (Finset.card_insert_le e₀ _).trans (by have := card_linkNeighborsZ4_le_eighteen e₀; omega)
      have hMaps : ∀ δ ∈ T.filter (fun δ => δ.links.card = m),
          δ.links ∈ R.biUnion (fun r => linkFrontierClustersZ4 U {r} m) := fun δ hδ => by
        rcases Finset.mem_filter.mp hδ with ⟨hT, hC⟩; rcases Finset.mem_filter.mp hT with ⟨hIn, r, hrδ, hAdj⟩
        exact Finset.mem_biUnion.mpr ⟨r,
          if hre : r = e₀ then hre ▸ Finset.mem_insert_self _ _ else Finset.mem_insert_of_mem (mem_linkNeighborsZ4_iff.mpr ⟨hre, hAdj⟩),
          mem_linkFrontierClustersZ4_iff.mpr ⟨mem_linkClustersIn_iff.mp hIn, hC,
            fun x hx => ⟨r, hrδ, Finset.mem_singleton_self r, δ.connected r hrδ x hx⟩⟩⟩
      calc (T.filter (fun δ => δ.links.card = m)).card ≤ (R.biUnion (fun r => linkFrontierClustersZ4 U {r} m)).card :=
            Finset.card_le_card_of_injOn LinkClusterZ4.links hMaps (fun _ _ _ _ h => LinkClusterZ4.ext h)
        _ ≤ ∑ r ∈ R, (linkFrontierClustersZ4 U {r} m).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ R, 2 * (2 ^ 18) ^ m := Finset.sum_le_sum fun r _ => by simpa using card_linkFrontierClustersZ4_le U m {r}
        _ ≤ 19 * (2 * (2 ^ 18) ^ m) := by simp only [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hRcard
        _ = 38 * (2 ^ 18) ^ m := by ring
    have hTerm : ∀ δ : LinkClusterZ4, ‖zC δ‖ * Real.exp (aLink δ + bLink δ) ≤ (Real.exp 3 * t) ^ δ.links.card := fun δ => by
      unfold aLink bLink
      rw [show (δ.links.card : ℝ) + 2 * (δ.links.card : ℝ) = (δ.links.card : ℝ) * 3 by ring,
        Real.exp_nat_mul, mul_comm (Real.exp 3), mul_pow]
      exact mul_le_mul_of_nonneg_right (hAct δ) (pow_nonneg (Real.exp_nonneg 3) _)
    calc _ ≤ ∑ δ ∈ T, (Real.exp 3 * t) ^ δ.links.card := Finset.sum_le_sum fun δ _ => hTerm δ
      _ = ∑ m ∈ Finset.Icc 1 U.card, ((T.filter (fun δ => δ.links.card = m)).card : ℝ) * (Real.exp 3 * t) ^ m := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun δ : LinkClusterZ4 => δ.links.card) (t := Finset.Icc 1 U.card)]
            · exact Finset.sum_congr rfl fun m _ => by
                rw [Finset.sum_congr rfl fun δ hδ => by rw [(Finset.mem_filter.mp hδ).2], Finset.sum_const, nsmul_eq_mul]
            · intro δ hδ
              exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr δ.nonempty,
                Finset.card_le_card (mem_linkClustersIn_iff.mp (Finset.mem_filter.mp hδ).1)⟩
      _ ≤ ∑ m ∈ Finset.Icc 1 U.card, 38 * q ^ m := Finset.sum_le_sum fun m _ => by
            have hC : ((T.filter (fun δ => δ.links.card = m)).card : ℝ) ≤ 38 * ((2 : ℝ) ^ 18) ^ m := by exact_mod_cast hCard m
            exact (mul_le_mul_of_nonneg_right hC (pow_nonneg (by positivity) m)).trans_eq
              (by rw [mul_assoc, ← mul_pow]; simp only [q, mul_assoc])
      _ = 38 * ∑ m ∈ Finset.Icc 1 U.card, q ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 38 * (q ^ 1 / (1 - q)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le hq0 (by linarith) 1 U.card) (by norm_num)
      _ ≤ 1 / 16 := by rw [pow_one, mul_div_assoc', div_le_iff₀ (by linarith : 0 < 1 - q)]; linarith
  refine ⟨fun U => ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => by unfold bLink; positivity, fun δ _ => ?_⟩, fun U => ?_⟩
  · have hSub : closedNbhd incompatLink (linkClustersIn U) δ ⊆
        δ.links.biUnion (fun e₀ => (linkClustersIn U).filter (fun δ' => ∃ r ∈ δ'.links, linkAdjZ4 e₀ r)) := fun δ' hδ' => by
      rcases Finset.mem_filter.mp hδ' with ⟨hIn, e₀, he₀, r, hr, hAdj⟩
      exact Finset.mem_biUnion.mpr ⟨e₀, he₀, Finset.mem_filter.mpr ⟨hIn, r, hr, hAdj⟩⟩
    calc _ ≤ ∑ δ' ∈ δ.links.biUnion _, ‖zC δ'‖ * Real.exp (aLink δ' + bLink δ') :=
            Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ ∑ e₀ ∈ δ.links, ∑ δ' ∈ (linkClustersIn U).filter (fun δ' => ∃ r ∈ δ'.links, linkAdjZ4 e₀ r),
            ‖zC δ'‖ * Real.exp (aLink δ' + bLink δ') :=
            sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ ∑ _e₀ ∈ δ.links, (1 : ℝ) := Finset.sum_le_sum fun e₀ _ => (hLink U e₀).trans (by norm_num)
      _ = aLink δ := by simp [aLink]
  · have hSub : lexEq linkAnchor (linkClustersIn U) 0 ⊆
        originLinksZ4.biUnion (fun e₀ => (linkClustersIn U).filter (fun δ => ∃ r ∈ δ.links, linkAdjZ4 e₀ r)) := fun δ hδ => by
      rcases Finset.mem_filter.mp hδ with ⟨hIn, hAnc⟩
      obtain ⟨e₀, he₀, he₀Eq⟩ := exists_link_base_eq_anchor δ; rw [hAnc] at he₀Eq
      exact Finset.mem_biUnion.mpr ⟨e₀, Finset.mem_image.mpr ⟨e₀.1, Finset.mem_univ _, Prod.ext rfl he₀Eq.symm⟩,
        Finset.mem_filter.mpr ⟨hIn, e₀, he₀, linkAdjZ4_refl e₀⟩⟩
    calc _ ≤ ∑ δ ∈ originLinksZ4.biUnion _, ‖zC δ‖ * Real.exp (aLink δ + bLink δ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ ∑ e₀ ∈ originLinksZ4, ∑ δ ∈ (linkClustersIn U).filter (fun δ => ∃ r ∈ δ.links, linkAdjZ4 e₀ r),
            ‖zC δ‖ * Real.exp (aLink δ + bLink δ) :=
            sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ ∑ _e₀ ∈ originLinksZ4, (1 / 16 : ℝ) := Finset.sum_le_sum fun e₀ _ => hLink U e₀
      _ = 1 / 4 := by rw [Finset.sum_const, card_originLinksZ4, nsmul_eq_mul]; norm_num

end
end SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
