/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.BoxPlaqLatticeBC

/-!
# Periodic 4-Torus `T⁴(L)` `PlaqLattice`, Box Embedding & Torus-vs-Free-Box Comparison

Instantiates the unified `PlaqLattice` cluster engine on the periodic 4D hypercubic torus
`T⁴(L) = (ZMod L)^4` (`[NeZero L]`), embeds the open-boundary cube `Λ_{L - 2}` (`4 ≤ L`) into
`T⁴(L)`, and proves exponential convergence of periodic-BC expectations to free-BC box
expectations:

1. `torusPlaqLattice L`: `PlaqLattice` structure on `(TorusLink4D L, TorusPlaq4D L,
   torusPlaqEdges, torusPlaqDist)` with Lee `ℓ∞` metric (`zmodLeeDist`).
2. `embBoxLinkTorus L hL` & `embBoxPlaqTorus L hL`: canonical embeddings `Λ_{L - 2} ↪ T⁴(L)`
   preserving all 4 plaquette edges identically.
3. `glExpect_torus_cut_eq_box`: turning off the wrap-around plaquettes `torusWrapPlaqs L hL`
   recovers the exact free-BC box expectation on `Λ_{L - 2}`.
4. `glExpect_torus_diff_box_le` & `glExpectC_torus_diff_box_le`: in the small-`β` Kotecký–Preiss
   window, `|⟨f⟩_{T⁴(L)} - ⟨f⟩_{Λ_{L - 2}, free}| ≤ M * bcDiffPrefactor |P| * exp (-d)` whenever
   the embedded support has margin `≥ d` from the wrap-around seam.
5. `glExpect_torus_translate`: exact `T⁴(L)` translation invariance of periodic expectations.
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

open MeasureTheory SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SU2D4Coupled (plaq4DEdges_eq_four plaqEdge1 plaqEdge2 plaqEdge3 plaqEdge4)

noncomputable section

/-! ### 1. Periodic 4-Torus Sites, Links, Plaquettes & Lee Metric -/

abbrev TorusSite4D (L : ℕ) := Fin 4 → ZMod L
abbrev TorusLink4D (L : ℕ) := Fin 4 × TorusSite4D L
abbrev TorusPlaq4D (L : ℕ) := { p : Fin 4 × Fin 4 // p.1 < p.2 } × TorusSite4D L

/-- Unit step along coordinate `μ` on `T⁴(L)`. -/
def torusStep (L : ℕ) (v : TorusSite4D L) (μ : Fin 4) : TorusSite4D L :=
  fun ρ => v ρ + if ρ = μ then 1 else 0

/-- Unit backward step along coordinate `μ` on `T⁴(L)`. -/
def torusStepBack (L : ℕ) (v : TorusSite4D L) (μ : Fin 4) : TorusSite4D L :=
  fun ρ => v ρ - if ρ = μ then 1 else 0

def torusPlaqEdge1 {L : ℕ} (p : TorusPlaq4D L) : TorusLink4D L := (p.1.1.1, p.2)
def torusPlaqEdge2 {L : ℕ} (p : TorusPlaq4D L) : TorusLink4D L := (p.1.1.2, torusStep L p.2 p.1.1.1)
def torusPlaqEdge3 {L : ℕ} (p : TorusPlaq4D L) : TorusLink4D L := (p.1.1.1, torusStep L p.2 p.1.1.2)
def torusPlaqEdge4 {L : ℕ} (p : TorusPlaq4D L) : TorusLink4D L := (p.1.1.2, p.2)

def torusPlaqEdges {L : ℕ} (p : TorusPlaq4D L) : Finset (TorusLink4D L) :=
  {torusPlaqEdge1 p, torusPlaqEdge2 p, torusPlaqEdge3 p, torusPlaqEdge4 p}

lemma card_torusPlaqEdges_le {L : ℕ} (p : TorusPlaq4D L) : (torusPlaqEdges p).card ≤ 4 := by
  unfold torusPlaqEdges
  calc ({torusPlaqEdge1 p, torusPlaqEdge2 p, torusPlaqEdge3 p, torusPlaqEdge4 p} : Finset _).card
      ≤ ({torusPlaqEdge2 p, torusPlaqEdge3 p, torusPlaqEdge4 p} : Finset _).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({torusPlaqEdge3 p, torusPlaqEdge4 p} : Finset _).card + 1 + 1 := by
        linarith [Finset.card_insert_le (torusPlaqEdge2 p) {torusPlaqEdge3 p, torusPlaqEdge4 p}]
    _ ≤ ({torusPlaqEdge4 p} : Finset _).card + 1 + 1 + 1 := by
        linarith [Finset.card_insert_le (torusPlaqEdge3 p) {torusPlaqEdge4 p}]
    _ = 4 := by simp

lemma card_incident_torusPlaqs_le {L : ℕ} [NeZero L] (e : TorusLink4D L) :
    (Finset.univ.filter fun p : TorusPlaq4D L => e ∈ torusPlaqEdges p).card ≤ 6 := by
  classical
  rcases e with ⟨ρ, w⟩
  let mkPair : (σ : Fin 4) → σ ≠ ρ → { q : Fin 4 × Fin 4 // q.1 < q.2 } := fun σ hne =>
    if h : ρ < σ then ⟨(ρ, σ), h⟩ else ⟨(σ, ρ), lt_of_le_of_ne (le_of_not_gt h) hne⟩
  let cand : Fin 4 → Finset (TorusPlaq4D L) := fun σ =>
    if h : σ = ρ then ∅ else {(mkPair σ h, w), (mkPair σ h, torusStepBack L w σ)}
  have hSub : (Finset.univ.filter fun p : TorusPlaq4D L => (ρ, w) ∈ torusPlaqEdges p) ⊆
      (Finset.univ.erase ρ).biUnion cand := fun p hp => by
    have he := (Finset.mem_filter.mp hp).2
    rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩
    simp only [torusPlaqEdges, Finset.mem_insert, Finset.mem_singleton] at he
    have hstepInv : ∀ (τ : Fin 4), torusStep L v τ = w → v = torusStepBack L w τ := fun τ hEq =>
      funext fun α => by
        have hα := congrFun hEq α; dsimp only [torusStep, torusStepBack] at hα ⊢; rw [← hα]; ring
    rcases he with h1 | h2 | h3 | h4
    · rcases Prod.mk.inj h1 with ⟨hμ, hv⟩; subst hμ; subst hv
      have hne : ν ≠ ρ := ne_of_gt hlt
      refine Finset.mem_biUnion.mpr ⟨ν, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
      simp [cand, dif_neg hne, mkPair, dif_pos hlt]
    · rcases Prod.mk.inj h2 with ⟨hν, hv⟩; subst hν
      have hne : μ ≠ ρ := ne_of_lt hlt
      have hv' := hstepInv μ hv.symm; subst hv'
      refine Finset.mem_biUnion.mpr ⟨μ, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
      simp [cand, dif_neg hne, mkPair, dif_neg (not_lt.mpr hlt.le)]
    · rcases Prod.mk.inj h3 with ⟨hμ, hv⟩; subst hμ
      have hne : ν ≠ ρ := ne_of_gt hlt
      have hv' := hstepInv ν hv.symm; subst hv'
      refine Finset.mem_biUnion.mpr ⟨ν, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
      simp [cand, dif_neg hne, mkPair, dif_pos hlt]
    · rcases Prod.mk.inj h4 with ⟨hν, hv⟩; subst hν; subst hv
      have hne : μ ≠ ρ := ne_of_lt hlt
      refine Finset.mem_biUnion.mpr ⟨μ, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
      simp [cand, dif_neg hne, mkPair, dif_neg (not_lt.mpr hlt.le)]
  calc _ ≤ ((Finset.univ.erase ρ).biUnion cand).card := Finset.card_le_card hSub
    _ ≤ ∑ σ ∈ Finset.univ.erase ρ, (cand σ).card := Finset.card_biUnion_le
    _ ≤ ∑ _σ ∈ Finset.univ.erase ρ, 2 := Finset.sum_le_sum fun σ _ => by
        dsimp only [cand]; split_ifs
        · simp
        · exact (Finset.card_insert_le _ _).trans (by simp)
    _ = 6 := by simp [Finset.card_erase_of_mem]

/-- Cyclic Lee distance on `ZMod L`. -/
def zmodLeeDist (L : ℕ) [NeZero L] (a b : ZMod L) : ℕ :=
  min (a - b).val (b - a).val

lemma zmodLeeDist_self {L : ℕ} [NeZero L] (a : ZMod L) : zmodLeeDist L a a = 0 := by
  simp [zmodLeeDist]

lemma zmodLeeDist_symm {L : ℕ} [NeZero L] (a b : ZMod L) : zmodLeeDist L a b = zmodLeeDist L b a :=
  min_comm _ _

private lemma zmod_val_sub_le_sub_of_le {L : ℕ} [NeZero L] {x y : ZMod L} (h : y.val ≤ x.val) :
    (x - y).val = x.val - y.val := by
  have hlt : x.val - y.val < L := lt_of_le_of_lt (Nat.sub_le _ _) x.val_lt
  have hCast : ((x.val - y.val : ℕ) : ZMod L) = x - y := by
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hCast, ZMod.val_natCast_of_lt hlt]

lemma zmodLeeDist_triangle {L : ℕ} [NeZero L] (a b c : ZMod L) :
    zmodLeeDist L a c ≤ zmodLeeDist L a b + zmodLeeDist L b c := by
  unfold zmodLeeDist
  rcases le_total (a - b).val (b - a).val with h1 | h1 <;>
    rcases le_total (b - c).val (c - b).val with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
    exact (min_le_left _ _).trans (by rw [show a - c = (a - b) + (b - c) by ring]; exact ZMod.val_add_le _ _)
  · rw [min_eq_left h1, min_eq_right h2]
    rcases le_total (c - b).val (a - b).val with h3 | h3
    · have hEq : a - c = (a - b) - (c - b) := by ring
      exact (min_le_left _ _).trans (by rw [hEq, zmod_val_sub_le_sub_of_le h3]; omega)
    · have hEq : c - a = (c - b) - (a - b) := by ring
      exact (min_le_right _ _).trans (by rw [hEq, zmod_val_sub_le_sub_of_le h3]; omega)
  · rw [min_eq_right h1, min_eq_left h2]
    rcases le_total (b - c).val (b - a).val with h3 | h3
    · have hEq : c - a = (b - a) - (b - c) := by ring
      exact (min_le_right _ _).trans (by rw [hEq, zmod_val_sub_le_sub_of_le h3]; omega)
    · have hEq : a - c = (b - c) - (b - a) := by ring
      exact (min_le_left _ _).trans (by rw [hEq, zmod_val_sub_le_sub_of_le h3]; omega)
  · rw [min_eq_right h1, min_eq_right h2]
    exact (min_le_right _ _).trans (by rw [show c - a = (c - b) + (b - a) by ring]; exact (ZMod.val_add_le _ _).trans (by omega))

lemma zmodLeeDist_add_one_le {L : ℕ} [NeZero L] (a : ZMod L) : zmodLeeDist L a (a + 1) ≤ 1 := by
  unfold zmodLeeDist
  refine (min_le_right _ _).trans ?_
  rw [add_sub_cancel_left]
  cases L with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k =>
    cases k with
    | zero => exact Nat.le_of_lt ((1 : ZMod 1).val_lt)
    | succ m =>
      have : Fact (1 < m + 2) := ⟨by omega⟩
      exact le_of_eq (ZMod.val_one _)

/-- 4D `ℓ∞` Lee distance between two plaquettes on `T⁴(L)`. -/
def torusPlaqDist (L : ℕ) [NeZero L] (p q : TorusPlaq4D L) : ℕ :=
  (Finset.univ : Finset (Fin 4)).sup fun ρ => zmodLeeDist L (p.2 ρ) (q.2 ρ)

lemma torusPlaqDist_le_one_of_share {L : ℕ} [NeZero L] {p q : TorusPlaq4D L}
    (h : ∃ e, e ∈ torusPlaqEdges p ∧ e ∈ torusPlaqEdges q) : torusPlaqDist L p q ≤ 1 := by
  rcases h with ⟨e, hep, heq⟩
  refine Finset.sup_le fun ρ _ => ?_
  have hCoord : ∀ {r : TorusPlaq4D L}, e ∈ torusPlaqEdges r →
      e.2 ρ = r.2 ρ ∨ e.2 ρ = r.2 ρ + 1 := fun {r} her => by
    simp only [torusPlaqEdges, Finset.mem_insert, Finset.mem_singleton] at her
    rcases her with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · dsimp only [torusPlaqEdge2, torusStep]; split_ifs <;> simp
    · dsimp only [torusPlaqEdge3, torusStep]; split_ifs <;> simp
    · exact Or.inl rfl
  rcases hCoord hep with hp | hp <;> rcases hCoord heq with hq | hq
  · rw [← hp, hq, zmodLeeDist_self]; omega
  · rw [zmodLeeDist_symm, ← hp, hq]; exact zmodLeeDist_add_one_le (L := L) (q.2 ρ)
  · rw [← hq, hp]; exact zmodLeeDist_add_one_le (L := L) (p.2 ρ)
  · have hEq : p.2 ρ = q.2 ρ := add_right_cancel (hp.symm.trans hq)
    rw [hEq, zmodLeeDist_self]; omega

/-- The periodic 4-torus `T⁴(L)` (`[NeZero L]`) as an abstract `PlaqLattice`. -/
def torusPlaqLattice (L : ℕ) [NeZero L] : PlaqLattice where
  Link := TorusLink4D L
  Plaq := TorusPlaq4D L
  edges := torusPlaqEdges
  edges_nonempty p := ⟨torusPlaqEdge1 p, by simp [torusPlaqEdges]⟩
  card_edges_le := card_torusPlaqEdges_le
  card_incident_le := card_incident_torusPlaqs_le
  dist := torusPlaqDist L
  dist_self p := by simp [torusPlaqDist, zmodLeeDist_self]
  dist_symm p q := Finset.sup_congr rfl fun _ _ => zmodLeeDist_symm _ _
  dist_triangle p r q := Finset.sup_le fun ρ _ =>
    (zmodLeeDist_triangle (p.2 ρ) (r.2 ρ) (q.2 ρ)).trans
      (Nat.add_le_add (Finset.le_sup (f := fun σ => zmodLeeDist L (p.2 σ) (r.2 σ)) (Finset.mem_univ ρ))
        (Finset.le_sup (f := fun σ => zmodLeeDist L (r.2 σ) (q.2 σ)) (Finset.mem_univ ρ)))
  dist_le_one_of_share := torusPlaqDist_le_one_of_share

/-! ### 2. Canonical Embedding `Λ_{L - 2} ↪ T⁴(L)` (`4 ≤ L`) & Wrap-Around Distance Bound -/

/-- Canonical isotropic cube size `L - 2` embedded inside `T⁴(L)`. -/
def torusInnerBoxL (L : ℕ) : Fin 4 → ℕ := fun _ => L - 2

/-- Embed a site of `Λ_{L - 2}` into `T⁴(L)`. -/
def embBoxSiteTorus (L : ℕ) (v : Site4D (torusInnerBoxL L)) : TorusSite4D L :=
  fun ρ => ((v ρ).val : ZMod L)

/-- Canonical link embedding `Link4D (torusInnerBoxL L) ↪ TorusLink4D L` (`4 ≤ L`). -/
def embBoxLinkTorus (L : ℕ) [NeZero L] (hL : 4 ≤ L) : Link4D (torusInnerBoxL L) ↪ TorusLink4D L where
  toFun e := (e.1, embBoxSiteTorus L e.2.1)
  inj' := by
    intro ⟨μ₁, ⟨v₁, hv₁⟩⟩ ⟨μ₂, ⟨v₂, hv₂⟩⟩ hEq
    rcases Prod.mk.inj hEq with ⟨hμ, hv⟩; subst hμ
    have hvEq : v₁ = v₂ := funext fun ρ => Fin.ext (by
      have hρ := congrFun hv ρ; dsimp only [embBoxSiteTorus] at hρ
      have h1 : (v₁ ρ).val < L := by have := (v₁ ρ).isLt; dsimp only [torusInnerBoxL] at this; omega
      have h2 : (v₂ ρ).val < L := by have := (v₂ ρ).isLt; dsimp only [torusInnerBoxL] at this; omega
      have hV := congrArg ZMod.val hρ
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hV)
    subst hvEq; rfl

/-- Canonical plaquette embedding `Plaq4D' (torusInnerBoxL L) ↪ TorusPlaq4D L` (`4 ≤ L`). -/
def embBoxPlaqTorus (L : ℕ) [NeZero L] (hL : 4 ≤ L) : Plaq4D' (torusInnerBoxL L) ↪ TorusPlaq4D L where
  toFun p := (⟨(p.1, p.2.1), p.2.2.2.1⟩, embBoxSiteTorus L p.2.2.1)
  inj' := by
    intro ⟨μ₁, ν₁, ⟨v₁, hlt₁, hμ₁, hν₁⟩⟩ ⟨μ₂, ν₂, ⟨v₂, hlt₂, hμ₂, hν₂⟩⟩ hEq
    rcases Prod.mk.inj hEq with ⟨hPair, hv⟩
    have hP : (μ₁, ν₁) = (μ₂, ν₂) := congrArg Subtype.val hPair
    rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
    have hvEq : v₁ = v₂ := funext fun ρ => Fin.ext (by
      have hρ := congrFun hv ρ; dsimp only [embBoxSiteTorus] at hρ
      have h1 : (v₁ ρ).val < L := by have := (v₁ ρ).isLt; dsimp only [torusInnerBoxL] at this; omega
      have h2 : (v₂ ρ).val < L := by have := (v₂ ρ).isLt; dsimp only [torusInnerBoxL] at this; omega
      have hV := congrArg ZMod.val hρ
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hV)
    subst hvEq; rfl

lemma embBoxSiteTorus_stepSite {L : ℕ} (v : Site4D (torusInnerBoxL L)) (μ : Fin 4)
    (hμ : (v μ).val < torusInnerBoxL L μ) :
    embBoxSiteTorus L (stepSite v μ hμ) = torusStep L (embBoxSiteTorus L v) μ := by
  funext ρ; dsimp only [embBoxSiteTorus, torusStep, stepSite]
  by_cases h : ρ = μ
  · subst h; simp
  · simp [h]

lemma torusPlaqEdges_embBoxPlaqTorus (L : ℕ) [NeZero L] (hL : 4 ≤ L) (p : Plaq4D' (torusInnerBoxL L)) :
    torusPlaqEdges (embBoxPlaqTorus L hL p) = (plaq4DEdges p).map (embBoxLinkTorus L hL) := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  rw [plaq4DEdges_eq_four]
  simp only [torusPlaqEdges, Finset.map_insert, Finset.map_singleton]
  have h1 : torusPlaqEdge1 (embBoxPlaqTorus L hL ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      embBoxLinkTorus L hL (plaqEdge1 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) := rfl
  have h2 : torusPlaqEdge2 (embBoxPlaqTorus L hL ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      embBoxLinkTorus L hL (plaqEdge2 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) := by
    apply Prod.ext; (rfl); exact (embBoxSiteTorus_stepSite v μ hμ).symm
  have h3 : torusPlaqEdge3 (embBoxPlaqTorus L hL ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      embBoxLinkTorus L hL (plaqEdge3 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) := by
    apply Prod.ext; (rfl); exact (embBoxSiteTorus_stepSite v ν hν).symm
  have h4 : torusPlaqEdge4 (embBoxPlaqTorus L hL ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      embBoxLinkTorus L hL (plaqEdge4 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) := rfl
  rw [h1, h2, h3, h4]

/-- Embedded box plaquettes inside `T⁴(L)` and their wrap-around complement. -/
def torusEmbPlaqs (L : ℕ) [NeZero L] (hL : 4 ≤ L) : Finset (TorusPlaq4D L) :=
  Finset.univ.map (embBoxPlaqTorus L hL)

def torusWrapPlaqs (L : ℕ) [NeZero L] (hL : 4 ≤ L) : Finset (TorusPlaq4D L) :=
  Finset.univ \ torusEmbPlaqs L hL

lemma torusWrapPlaq_coord {L : ℕ} [NeZero L] (hL : 4 ≤ L) {q : TorusPlaq4D L}
    (hq : q ∈ torusWrapPlaqs L hL) :
    ∃ ρ : Fin 4, (q.2 ρ).val = L - 2 ∨ (q.2 ρ).val = L - 1 := by
  by_contra hNot; push Not at hNot
  rcases q with ⟨⟨⟨μ, ν⟩, hlt⟩, w⟩
  have hAll : ∀ ρ : Fin 4, (w ρ).val < L - 2 := fun ρ => by
    have hltW := (w ρ).val_lt; have hρ := hNot ρ; dsimp only at hρ; omega
  let v : Site4D (torusInnerBoxL L) := fun ρ => ⟨(w ρ).val, by dsimp only [torusInnerBoxL]; have := hAll ρ; omega⟩
  let p : Plaq4D' (torusInnerBoxL L) := ⟨μ, ν, ⟨v, hlt, hAll μ, hAll ν⟩⟩
  have hEq : embBoxPlaqTorus L hL p = (⟨(μ, ν), hlt⟩, w) := by
    apply Prod.ext; (rfl)
    funext ρ; dsimp only [embBoxPlaqTorus, embBoxSiteTorus, p, v]; exact ZMod.natCast_zmod_val _
  exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_map.mpr ⟨p, Finset.mem_univ _, hEq⟩)

lemma torusPlaqDist_to_wrap_ge {L : ℕ} [NeZero L] (hL : 4 ≤ L) {p : Plaq4D' (torusInnerBoxL L)} {d : ℕ}
    (hp : ∀ ρ : Fin 4, d ≤ (p.2.2.1 ρ).val ∧ (p.2.2.1 ρ).val + d + 2 ≤ L)
    {q : TorusPlaq4D L} (hq : q ∈ torusWrapPlaqs L hL) :
    d ≤ torusPlaqDist L (embBoxPlaqTorus L hL p) q := by
  by_cases hd0 : d = 0; (subst hd0; exact Nat.zero_le _)
  obtain ⟨ρ, hqρ⟩ := torusWrapPlaq_coord hL hq
  refine le_trans ?_ (Finset.le_sup (f := fun σ => zmodLeeDist L ((embBoxPlaqTorus L hL p).2 σ) (q.2 σ)) (Finset.mem_univ ρ))
  set a := (p.2.2.1 ρ).val; set b := (q.2 ρ).val
  have ha := hp ρ
  have haLt : a < L := by omega
  have hbLt : b < L := (q.2 ρ).val_lt
  have hValA : ((embBoxPlaqTorus L hL p).2 ρ).val = a := ZMod.val_natCast_of_lt haLt
  have hBA : (q.2 ρ - (embBoxPlaqTorus L hL p).2 ρ).val = b - a := by
    have hle : ((embBoxPlaqTorus L hL p).2 ρ).val ≤ (q.2 ρ).val := by rw [hValA]; omega
    rw [zmod_val_sub_le_sub_of_le hle, hValA]
  have hAB : ((embBoxPlaqTorus L hL p).2 ρ - q.2 ρ).val = L - (b - a) := by
    have hSub : (embBoxPlaqTorus L hL p).2 ρ - q.2 ρ = ((L - (b - a) : ℕ) : ZMod L) := by
      have hle : b - a ≤ L := by omega
      rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, Nat.cast_sub (by omega : a ≤ b),
        show (b : ZMod L) = q.2 ρ from ZMod.natCast_zmod_val _,
        show (a : ZMod L) = (embBoxPlaqTorus L hL p).2 ρ from rfl]; ring
    have hLtSub : L - (b - a) < L := by
      have hpos : 0 < b - a := by dsimp only [a, b] at *; omega
      omega
    rw [hSub, ZMod.val_natCast_of_lt hLtSub]
  unfold zmodLeeDist; rw [hBA, hAB]; dsimp only [a, b] at *; omega

/-! ### 3. Turning Off Wrap Plaquettes Recovers the Free Box & Exponential Comparison -/

/-- Exact marginalization identity: turning off all wrap-around plaquettes on `T⁴(L)` recovers
the exact free-BC expectation on the embedded cube `Λ_{L - 2}`. -/
theorem glExpect_torus_cut_eq_box {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ₀ : Measure G) [IsProbabilityMeasure μ₀] {L : ℕ} [NeZero L] (hL : 4 ≤ L)
    {η_per : TorusPlaq4D L → (TorusLink4D L → G) → ℝ}
    {η_box : Plaq4D' (torusInnerBoxL L) → LinkCfg G (torusInnerBoxL L) → ℝ}
    (hMatch : ∀ (p : Plaq4D' (torusInnerBoxL L)) (U : TorusLink4D L → G),
      η_per (embBoxPlaqTorus L hL p) U = η_box p (U ∘ embBoxLinkTorus L hL))
    {f_box : LinkCfg G (torusInnerBoxL L) → ℝ} :
    let η_cut : TorusPlaq4D L → (TorusLink4D L → G) → ℝ :=
      fun p U => if p ∈ torusEmbPlaqs L hL then η_per p U else 0
    glExpect (torusPlaqLattice L) μ₀ η_cut (fun U => f_box (U ∘ embBoxLinkTorus L hL)) =
      glExpect (boxPlaqLattice (torusInnerBoxL L)) μ₀ η_box f_box := by
  intro η_cut
  let ℒT := torusPlaqLattice L; let ℒB := boxPlaqLattice (torusInnerBoxL L)
  have hW : ∀ U : TorusLink4D L → G,
      glWeight ℒT η_cut U = glWeight ℒB η_box (U ∘ embBoxLinkTorus L hL) := fun U => by
    unfold glWeight
    change (∏ p : TorusPlaq4D L, (1 + η_cut p U)) = ∏ q : Plaq4D' (torusInnerBoxL L), (1 + η_box q (U ∘ embBoxLinkTorus L hL))
    have hProd : (∏ p : TorusPlaq4D L, (1 + η_cut p U)) =
        ∏ p ∈ torusEmbPlaqs L hL, (1 + η_per p U) := by
      rw [← Finset.prod_subset (Finset.subset_univ (torusEmbPlaqs L hL))
        (fun p _ hp => by simp [η_cut, hp])]
      exact Finset.prod_congr rfl fun p hp => by simp [η_cut, hp]
    rw [hProd, torusEmbPlaqs, Finset.prod_map]
    exact Finset.prod_congr rfl fun q _ => by rw [hMatch q U]
  have hMarg : ∀ (g : LinkCfg G (torusInnerBoxL L) → ℝ),
      ∫ U : TorusLink4D L → G, g (U ∘ embBoxLinkTorus L hL) ∂(μGLCfg ℒT μ₀) =
      ∫ V : LinkCfg G (torusInnerBoxL L), g V ∂(μGLCfg ℒB μ₀) := fun g => by
    let S : Finset (TorusLink4D L) := Finset.univ.map (embBoxLinkTorus L hL)
    let p : TorusLink4D L → Prop := fun e => decide (e ∈ S) = true
    have hp : ∀ e, p e ↔ e ∈ S := fun e => decide_eq_true_iff
    let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : TorusLink4D L => G) p
    have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : TorusLink4D L => μ₀) p
    let linkEqv : Link4D (torusInnerBoxL L) ≃ {e : TorusLink4D L // p e} :=
      { toFun := fun e => ⟨embBoxLinkTorus L hL e, (hp _).mpr (Finset.mem_map.mpr ⟨e, Finset.mem_univ _, rfl⟩)⟩
        invFun := fun x => Classical.choose (Finset.mem_map.mp ((hp x.1).mp x.2))
        left_inv := fun e => by
          have hSpec := Classical.choose_spec (Finset.mem_map.mp ((hp (embBoxLinkTorus L hL e)).mp
            ((hp _).mpr (Finset.mem_map.mpr ⟨e, Finset.mem_univ _, rfl⟩))))
          exact (embBoxLinkTorus L hL).injective hSpec.2
        right_inv := fun x => Subtype.ext (Classical.choose_spec (Finset.mem_map.mp ((hp x.1).mp x.2))).2 }
    let gSub : ({e : TorusLink4D L // p e} → G) → ℝ := fun W => g (W ∘ linkEqv)
    have hEq : (fun U : TorusLink4D L → G => g (U ∘ embBoxLinkTorus L hL)) = fun U => gSub (eqv U).1 :=
      funext fun U => rfl
    have hProdInt : ∫ z : ({e // p e} → G) × ({e // ¬ p e} → G), gSub z.1
        ∂((Measure.pi fun _ : {e // p e} => μ₀).prod (Measure.pi fun _ : {e // ¬ p e} => μ₀)) =
        ∫ W : {e // p e} → G, gSub W ∂(Measure.pi fun _ => μ₀) := by
      have hM := MeasureTheory.integral_prod_mul (μ := Measure.pi fun _ : {e // p e} => μ₀)
        (ν := Measure.pi fun _ : {e // ¬ p e} => μ₀) (f := gSub) (g := fun _ => (1 : ℝ))
      simp only [mul_one, integral_const, probReal_univ, one_smul] at hM; exact hM
    let eqv2 : ({e : TorusLink4D L // p e} → G) ≃ᵐ LinkCfg G (torusInnerBoxL L) :=
      MeasurableEquiv.piCongrLeft (fun _ => G) linkEqv.symm
    have hmp2 : MeasurePreserving eqv2 (Measure.pi fun _ => μ₀) (Measure.pi fun _ => μ₀) :=
      measurePreserving_piCongrLeft (fun _ => μ₀) linkEqv.symm
    have hLhs : ∫ U : TorusLink4D L → G, g (U ∘ embBoxLinkTorus L hL) ∂(μGLCfg ℒT μ₀) =
        ∫ W : {e // p e} → G, gSub W ∂(Measure.pi fun _ => μ₀) := by
      unfold μGLCfg; rw [hEq, ← hProdInt, ← hmp.integral_comp' (g := fun z => gSub z.1)]; rfl
    rw [hLhs]
    change (∫ W : {e : TorusLink4D L // p e} → G, gSub W ∂(Measure.pi fun _ => μ₀)) =
      ∫ V : LinkCfg G (torusInnerBoxL L), g V ∂(Measure.pi fun _ => μ₀)
    rw [← hmp2.integral_comp' (g := g)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    dsimp only [gSub, eqv2, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    congr 1; funext e; simp
  unfold glExpect glZ
  have hNum : (∫ U : TorusLink4D L → G, f_box (U ∘ embBoxLinkTorus L hL) * glWeight ℒT η_cut U ∂(μGLCfg ℒT μ₀)) =
      ∫ V : LinkCfg G (torusInnerBoxL L), f_box V * glWeight ℒB η_box V ∂(μGLCfg ℒB μ₀) := by
    have hF : (fun U : TorusLink4D L → G => f_box (U ∘ embBoxLinkTorus L hL) * glWeight ℒT η_cut U) =
        fun U => f_box (U ∘ embBoxLinkTorus L hL) * glWeight ℒB η_box (U ∘ embBoxLinkTorus L hL) :=
      funext fun U => congrArg (_ * ·) (hW U)
    rw [hF]; exact hMarg (fun V => f_box V * glWeight ℒB η_box V)
  have hDen : (∫ U : TorusLink4D L → G, glWeight ℒT η_cut U ∂(μGLCfg ℒT μ₀)) =
      ∫ V : LinkCfg G (torusInnerBoxL L), glWeight ℒB η_box V ∂(μGLCfg ℒB μ₀) := by
    have hF : (fun U : TorusLink4D L → G => glWeight ℒT η_cut U) =
        fun U => glWeight ℒB η_box (U ∘ embBoxLinkTorus L hL) := funext hW
    rw [hF]; exact hMarg (fun V => glWeight ℒB η_box V)
  exact congrArg₂ (· / ·) hNum hDen

/-- **Unified Exponential Torus-vs-Free-Box Comparison Bound (Real-Valued):**
In the small-`β` Kotecký–Preiss window, for any bounded continuous observable `f_box` (`|f_box| ≤ M`)
supported on `plaqSetEdges P` inside `Λ_{L - 2}` at margin `≥ d` from the wrap-around seam,
`|⟨f_box ∘ emb⟩_{T⁴(L)} - ⟨f_box⟩_{Λ_{L - 2}, free}| ≤ M * bcDiffPrefactor P.card * exp (-d)`. -/
theorem glExpect_torus_diff_box_le {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ₀ : Measure G) [IsProbabilityMeasure μ₀] {L : ℕ} [NeZero L] (hL : 4 ≤ L)
    {η_per : TorusPlaq4D L → (TorusLink4D L → G) → ℝ}
    {η_box : Plaq4D' (torusInnerBoxL L) → LinkCfg G (torusInnerBoxL L) → ℝ}
    (hCont : ∀ p, Continuous (η_per p))
    (hDep : ∀ p U V, (∀ e ∈ torusPlaqEdges p, U e = V e) → η_per p U = η_per p V)
    (hMatch : ∀ (p : Plaq4D' (torusInnerBoxL L)) (U : TorusLink4D L → G),
      η_per (embBoxPlaqTorus L hL p) U = η_box p (U ∘ embBoxLinkTorus L hL))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hB : ∀ p U, |η_per p U| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {P : Finset (Plaq4D' (torusInnerBoxL L))} {d : ℕ}
    (hMargin : ∀ p ∈ P, ∀ ρ : Fin 4, d ≤ (p.2.2.1 ρ).val ∧ (p.2.2.1 ρ).val + d + 2 ≤ L)
    {f_box : LinkCfg G (torusInnerBoxL L) → ℝ} (hfCont : Continuous f_box) {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ V, |f_box V| ≤ M)
    (hfDep : ∀ U V, (∀ e ∈ (boxPlaqLattice (torusInnerBoxL L)).plaqSetEdges P, U e = V e) → f_box U = f_box V) :
    |glExpect (torusPlaqLattice L) μ₀ η_per (fun U => f_box (U ∘ embBoxLinkTorus L hL)) -
      glExpect (boxPlaqLattice (torusInnerBoxL L)) μ₀ η_box f_box| ≤
      M * bcDiffPrefactor P.card * Real.exp (-(d : ℝ)) := by
  classical
  let ℒ := torusPlaqLattice L
  let η_cut : TorusPlaq4D L → (TorusLink4D L → G) → ℝ := fun p U => if p ∈ torusEmbPlaqs L hL then η_per p U else 0
  have hCutEq : glExpect ℒ μ₀ η_cut (fun U => f_box (U ∘ embBoxLinkTorus L hL)) =
      glExpect (boxPlaqLattice (torusInnerBoxL L)) μ₀ η_box f_box :=
    glExpect_torus_cut_eq_box μ₀ hL hMatch
  rw [← hCutEq]
  let P_tor : Finset (TorusPlaq4D L) := P.map (embBoxPlaqTorus L hL)
  have hPcard : P_tor.card = P.card := Finset.card_map _
  have hContCut : ∀ p : TorusPlaq4D L, Continuous (η_cut p) := fun p => by
    dsimp only [η_cut]; split_ifs
    · exact hCont p
    · exact continuous_const
  have hDepCut : ∀ p U V, (∀ e ∈ ℒ.edges p, U e = V e) → η_cut p U = η_cut p V := fun p U V hUV => by
    dsimp only [η_cut]; split_ifs
    · exact hDep p U V hUV
    · rfl
  have hBCut : ∀ p U, |η_cut p U| ≤ ε := fun p U => by
    dsimp only [η_cut]; split_ifs
    · exact hB p U
    · simpa using hε0
  have hAgree : ∀ p : TorusPlaq4D L, p ∉ torusWrapPlaqs L hL → ∀ U, η_per p U = η_cut p U := fun p hp U => by
    have hMem : p ∈ torusEmbPlaqs L hL := by
      by_contra hNot; exact hp (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNot⟩)
    dsimp only [η_cut]; rw [if_pos hMem]
  have hfTorCont : Continuous (fun U : GLCfg ℒ G => f_box (U ∘ embBoxLinkTorus L hL)) :=
    hfCont.comp (continuous_pi fun e => continuous_apply (embBoxLinkTorus L hL e))
  have hfTorDep : ∀ U V : GLCfg ℒ G, (∀ e ∈ ℒ.plaqSetEdges P_tor, U e = V e) →
      f_box (U ∘ embBoxLinkTorus L hL) = f_box (V ∘ embBoxLinkTorus L hL) := fun U V hUV =>
    hfDep _ _ fun e he => by
      rcases Finset.mem_biUnion.mp he with ⟨p, hpP, hep⟩
      exact hUV (embBoxLinkTorus L hL e) (Finset.mem_biUnion.mpr
        ⟨embBoxPlaqTorus L hL p, Finset.mem_map.mpr ⟨p, hpP, rfl⟩,
          by change embBoxLinkTorus L hL e ∈ torusPlaqEdges (embBoxPlaqTorus L hL p)
             rw [torusPlaqEdges_embBoxPlaqTorus L hL p]; exact Finset.mem_map.mpr ⟨e, hep, rfl⟩⟩)
  by_cases hBad : (torusWrapPlaqs L hL).Nonempty
  · by_cases hP : P.Nonempty
    · have hBase := glExpect_diff_le_of_agree_outside_bounded ℒ μ₀ hCont hContCut hDep hDepCut
        hε0 hB hBCut hSmall hAgree hfTorCont hM (fun U => hfM _) hfTorDep
      have hPtor : P_tor.Nonempty := hP.map
      have hdLe : d ≤ ℒ.plaqSetDist P_tor (torusWrapPlaqs L hL) := by
        obtain ⟨pT, hpT, q, hqW, hEq⟩ := ℒ.exists_mem_eq_plaqSetDist hPtor hBad
        rcases Finset.mem_map.mp hpT with ⟨p, hpP, rfl⟩
        rw [← hEq]; exact torusPlaqDist_to_wrap_ge hL (hMargin p hpP) hqW
      have hExpLe : Real.exp (-(ℒ.plaqSetDist P_tor (torusWrapPlaqs L hL) : ℝ)) ≤
          Real.exp (-(d : ℝ)) := Real.exp_le_exp.mpr (by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hdLe))
      exact hBase.trans (by
        have hC : P_tor.card = P.card := hPcard
        change M * bcDiffPrefactor P_tor.card * Real.exp (-(ℒ.plaqSetDist P_tor (torusWrapPlaqs L hL) : ℝ)) ≤
          M * bcDiffPrefactor P.card * Real.exp (-(d : ℝ))
        rw [hC]
        exact mul_le_mul_of_nonneg_left hExpLe (mul_nonneg hM (bcDiffPrefactor_nonneg _)))
    · have hPE : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
      obtain ⟨g₀⟩ : Nonempty G := by
        by_contra h; rw [not_nonempty_iff] at h
        have h1 : μ₀ Set.univ = 1 := measure_univ; rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1; exact zero_ne_one h1
      have hεLt1 : ε < 1 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ 20 * Real.exp 3 := by nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3)]
        nlinarith
      have hfConst : ∀ V : LinkCfg G (torusInnerBoxL L), f_box V = f_box (fun _ => g₀) := fun V =>
        hfDep V _ fun e he => by
          rcases Finset.mem_biUnion.mp he with ⟨p, hp, _⟩; exact (Finset.notMem_empty p (hPE ▸ hp)).elim
      have hE : ∀ η' : ℒ.Plaq → GLCfg ℒ G → ℝ, (∀ p, Continuous (η' p)) → (∀ p U, |η' p U| ≤ ε) →
          glExpect ℒ μ₀ η' (fun U => f_box (U ∘ embBoxLinkTorus L hL)) = f_box (fun _ => g₀) := fun η' hC' hB' => by
        unfold glExpect
        have hInt : (∫ U : GLCfg ℒ G, f_box (U ∘ embBoxLinkTorus L hL) * glWeight ℒ η' U ∂(μGLCfg ℒ μ₀)) =
            ∫ U : GLCfg ℒ G, f_box (fun _ => g₀) * glWeight ℒ η' U ∂(μGLCfg ℒ μ₀) :=
          integral_congr_ae (Filter.Eventually.of_forall fun U => congrArg (· * _) (hfConst _))
        rw [hInt, integral_const_mul]
        exact mul_div_cancel_right₀ _ (glZ_pos ℒ μ₀ η' hC' hεLt1 hB').ne'
      rw [hE η_per hCont hB, hE η_cut hContCut hBCut, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hM (bcDiffPrefactor_nonneg _)) (Real.exp_nonneg _)
  · have hBadE : torusWrapPlaqs L hL = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBad
    have hEq : η_per = η_cut := funext fun p => funext fun U =>
      hAgree p (by rw [hBadE]; exact Finset.notMem_empty p) U
    rw [hEq, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hM (bcDiffPrefactor_nonneg _)) (Real.exp_nonneg _)

/-- Complex-valued torus-vs-free-box exponential comparison bound. -/
theorem glExpectC_torus_diff_box_le {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ₀ : Measure G) [IsProbabilityMeasure μ₀] {L : ℕ} [NeZero L] (hL : 4 ≤ L)
    {η_per : TorusPlaq4D L → (TorusLink4D L → G) → ℝ}
    {η_box : Plaq4D' (torusInnerBoxL L) → LinkCfg G (torusInnerBoxL L) → ℝ}
    (hCont : ∀ p, Continuous (η_per p))
    (hDep : ∀ p U V, (∀ e ∈ torusPlaqEdges p, U e = V e) → η_per p U = η_per p V)
    (hMatch : ∀ (p : Plaq4D' (torusInnerBoxL L)) (U : TorusLink4D L → G),
      η_per (embBoxPlaqTorus L hL p) U = η_box p (U ∘ embBoxLinkTorus L hL))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hB : ∀ p U, |η_per p U| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {P : Finset (Plaq4D' (torusInnerBoxL L))} {d : ℕ}
    (hMargin : ∀ p ∈ P, ∀ ρ : Fin 4, d ≤ (p.2.2.1 ρ).val ∧ (p.2.2.1 ρ).val + d + 2 ≤ L)
    {f_box : LinkCfg G (torusInnerBoxL L) → ℂ} (hfCont : Continuous f_box) {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ V, ‖f_box V‖ ≤ M)
    (hfDep : ∀ U V, (∀ e ∈ (boxPlaqLattice (torusInnerBoxL L)).plaqSetEdges P, U e = V e) → f_box U = f_box V) :
    ‖glExpectC (torusPlaqLattice L) μ₀ η_per (fun U => f_box (U ∘ embBoxLinkTorus L hL)) -
      glExpectC (boxPlaqLattice (torusInnerBoxL L)) μ₀ η_box f_box‖ ≤
      2 * M * bcDiffPrefactor P.card * Real.exp (-(d : ℝ)) := by
  have hRe := glExpect_torus_diff_box_le μ₀ hL hCont hDep hMatch hε0 hB hSmall hMargin
    (Complex.continuous_re.comp hfCont) hM (fun V => (Complex.abs_re_le_norm (f_box V)).trans (hfM V))
    (fun U V hUV => congrArg Complex.re (hfDep U V hUV))
  have hIm := glExpect_torus_diff_box_le μ₀ hL hCont hDep hMatch hε0 hB hSmall hMargin
    (Complex.continuous_im.comp hfCont) hM (fun V => (Complex.abs_im_le_norm (f_box V)).trans (hfM V))
    (fun U V hUV => congrArg Complex.im (hfDep U V hUV))
  have hEq : glExpectC (torusPlaqLattice L) μ₀ η_per (fun U => f_box (U ∘ embBoxLinkTorus L hL)) -
      glExpectC (boxPlaqLattice (torusInnerBoxL L)) μ₀ η_box f_box =
      ((glExpect (torusPlaqLattice L) μ₀ η_per (fun U => (f_box (U ∘ embBoxLinkTorus L hL)).re) -
        glExpect (boxPlaqLattice (torusInnerBoxL L)) μ₀ η_box (fun V => (f_box V).re) : ℝ) : ℂ) +
      Complex.I * ((glExpect (torusPlaqLattice L) μ₀ η_per (fun U => (f_box (U ∘ embBoxLinkTorus L hL)).im) -
        glExpect (boxPlaqLattice (torusInnerBoxL L)) μ₀ η_box (fun V => (f_box V).im) : ℝ) : ℂ) := by
    unfold glExpectC; push_cast; ring
  rw [hEq]
  calc _ ≤ ‖((glExpect (torusPlaqLattice L) μ₀ η_per (fun U => (f_box (U ∘ embBoxLinkTorus L hL)).re) -
              glExpect (boxPlaqLattice (torusInnerBoxL L)) μ₀ η_box (fun V => (f_box V).re) : ℝ) : ℂ)‖ +
            ‖Complex.I * ((glExpect (torusPlaqLattice L) μ₀ η_per (fun U => (f_box (U ∘ embBoxLinkTorus L hL)).im) -
              glExpect (boxPlaqLattice (torusInnerBoxL L)) μ₀ η_box (fun V => (f_box V).im) : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |glExpect (torusPlaqLattice L) μ₀ η_per (fun U => (f_box (U ∘ embBoxLinkTorus L hL)).re) -
          glExpect (boxPlaqLattice (torusInnerBoxL L)) μ₀ η_box (fun V => (f_box V).re)| +
        |glExpect (torusPlaqLattice L) μ₀ η_per (fun U => (f_box (U ∘ embBoxLinkTorus L hL)).im) -
          glExpect (boxPlaqLattice (torusInnerBoxL L)) μ₀ η_box (fun V => (f_box V).im)| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ M * bcDiffPrefactor P.card * Real.exp (-(d : ℝ)) +
        M * bcDiffPrefactor P.card * Real.exp (-(d : ℝ)) := add_le_add hRe hIm
    _ = _ := by ring

/-! ### 4. Exact `T⁴(L)` Translation Invariance of Periodic Expectations -/

/-- Translation equivalence on `T⁴(L)` links (`v ↦ v + a`). -/
def torusShiftLinkEquiv (L : ℕ) (a : TorusSite4D L) : TorusLink4D L ≃ TorusLink4D L where
  toFun e := (e.1, fun ρ => e.2 ρ + a ρ)
  invFun e := (e.1, fun ρ => e.2 ρ - a ρ)
  left_inv e := by rcases e with ⟨μ, v⟩; apply Prod.ext; (rfl); funext ρ; simp
  right_inv e := by rcases e with ⟨μ, v⟩; apply Prod.ext; (rfl); funext ρ; simp

/-- Translation equivalence on `T⁴(L)` plaquettes (`v ↦ v + a`). -/
def torusShiftPlaqEquiv (L : ℕ) (a : TorusSite4D L) : TorusPlaq4D L ≃ TorusPlaq4D L where
  toFun p := (p.1, fun ρ => p.2 ρ + a ρ)
  invFun p := (p.1, fun ρ => p.2 ρ - a ρ)
  left_inv p := by rcases p with ⟨d, v⟩; apply Prod.ext; (rfl); funext ρ; simp
  right_inv p := by rcases p with ⟨d, v⟩; apply Prod.ext; (rfl); funext ρ; simp

/-- Exact `T⁴(L)` translation invariance of `glExpect` for any translation-covariant perturbation `η`. -/
theorem glExpect_torus_translate {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ₀ : Measure G) [IsProbabilityMeasure μ₀] {L : ℕ} [NeZero L] (a : TorusSite4D L)
    {η : TorusPlaq4D L → (TorusLink4D L → G) → ℝ}
    (hCov : ∀ p U, η p (U ∘ torusShiftLinkEquiv L a) = η (torusShiftPlaqEquiv L a p) U)
    (f : (TorusLink4D L → G) → ℝ) :
    glExpect (torusPlaqLattice L) μ₀ η (fun U => f (U ∘ torusShiftLinkEquiv L a)) =
      glExpect (torusPlaqLattice L) μ₀ η f := by
  let ℒ := torusPlaqLattice L
  let eqv : (TorusLink4D L → G) ≃ᵐ (TorusLink4D L → G) :=
    MeasurableEquiv.piCongrLeft (fun _ => G) (torusShiftLinkEquiv L a).symm
  have hmp : MeasurePreserving eqv (Measure.pi fun _ : TorusLink4D L => μ₀) (Measure.pi fun _ : TorusLink4D L => μ₀) :=
    measurePreserving_piCongrLeft (fun _ => μ₀) (torusShiftLinkEquiv L a).symm
  have hEqvApp : ∀ U, eqv U = U ∘ torusShiftLinkEquiv L a := fun U =>
    funext fun e => by simp [eqv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hW : ∀ U : TorusLink4D L → G, glWeight ℒ η (U ∘ torusShiftLinkEquiv L a) = glWeight ℒ η U := fun U => by
    unfold glWeight; change (∏ p : TorusPlaq4D L, (1 + η p (U ∘ torusShiftLinkEquiv L a))) = _
    simp_rw [hCov]
    exact Fintype.prod_equiv (torusShiftPlaqEquiv L a) _ _ fun _ => rfl
  unfold glExpect
  have hNum : (∫ U : TorusLink4D L → G, f (U ∘ torusShiftLinkEquiv L a) * glWeight ℒ η U ∂(Measure.pi fun _ => μ₀)) =
      ∫ U : TorusLink4D L → G, f U * glWeight ℒ η U ∂(Measure.pi fun _ => μ₀) := by
    rw [← hmp.integral_comp' (g := fun U : TorusLink4D L → G => f U * glWeight ℒ η U)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; rw [hEqvApp U]; exact congrArg (_ * ·) (hW U).symm
  exact congrArg (· / _) hNum

end
end SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
