/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D4ThermodynamicAreaLaw

/-!
# Coupled 4D `ℤ₂` Lattice Gauge Theory: Arbitrary `ℤ⁴` Boxes, Interior Wilson Loops & Area Law

Extends the coupled 4D Euclidean `ℤ₂` Wegner lattice gauge theory (`LatticeZ2D4AreaLaw.lean`,
`LatticeZ2D4Polymer.lean`, `LatticeZ2D4ThermodynamicAreaLaw.lean`) to arbitrary finite integer
boxes `[lo, lo + L] ⊂ ℤ⁴` and interior rectangular Wilson loops:
- General 4D integer boxes `BoxZ4` (`lo : SiteZ4`, `L : Fin 4 → ℕ`), centered cubes
  `centeredBox n` representing `[-n, n]⁴`, and `ℤ⁴` site/link/plaquette translations.
- Direct finite-volume gauge-theoretic expectation `wilsonRectBulkExpect` on `[lo, lo + L]`
  (summing over all link configurations `Z2Config4D L` with the standard Wilson Boltzmann weight
  `exp (β ∑_p σ_p)` and the boundary link product around the shifted rectangle at `v₀ - lo`),
  exact finite-volume translation invariance (`wilsonRectBulkExpect_translate`), and the exact
  ambient `ℤ⁴` polymer-ratio identity (`wilsonRectBulkExpect_eq_polymer_sum`).
- Volume-uniform Kotecký–Preiss decay on arbitrary finite plaquette subsets
  (`koteckyPreissDecayCond_polymersIn`), perimeter-bounded boundary-connected span counting,
  discrete minimal-surface bound, and the volume-uniform two-sided bulk area law
  (`wilsonRectBulkExpect_area_law`).
-/

namespace EverythingIsALie.LatticeGauge.Z2D4Bulk
open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.Z2D4 EverythingIsALie.LatticeGauge.Z2D4Thermo
open EverythingIsALie.LatticeGauge.PolymerCluster
open scoped BigOperators

/-! ### 1. `ℤ⁴` Translations, Arbitrary Boxes `BoxZ4` & Ambient Interior Rectangles -/

/-- A general finite 4D integer box `[lo, lo + L] ⊂ ℤ⁴`. -/
structure BoxZ4 where
  lo : SiteZ4
  L : Fin 4 → ℕ

/-- Upper corner `lo + L` of a 4D box. -/
def BoxZ4.hi (B : BoxZ4) : SiteZ4 := fun μ => B.lo μ + (B.L μ : ℤ)

/-- Centered hypercube `[-n, n]⁴` in `ℤ⁴`. -/
def centeredBox (n : ℕ) : BoxZ4 := ⟨fun _ => -(n : ℤ), fun _ => 2 * n⟩

/-- `ℤ⁴` site, link, and plaquette translations by `w : SiteZ4`. -/
def shiftSiteZ4 (w v : SiteZ4) : SiteZ4 := fun μ => v μ + w μ
def shiftLinkZ4 (w : SiteZ4) : LinkZ4 ↪ LinkZ4 :=
  ⟨fun e => (e.1, shiftSiteZ4 w e.2), fun ⟨μ₁, v₁⟩ ⟨μ₂, v₂⟩ h => by
    have hμ : μ₁ = μ₂ := congrArg Prod.fst h; subst hμ
    exact Prod.ext rfl (funext fun ρ => by have := congrFun (congrArg Prod.snd h) ρ; simp [shiftSiteZ4] at this; omega)⟩
def shiftPlaqZ4 (w : SiteZ4) : PlaqZ4 ↪ PlaqZ4 :=
  ⟨fun p => (p.1, shiftSiteZ4 w p.2), fun ⟨d₁, v₁⟩ ⟨d₂, v₂⟩ h => by
    have hd : d₁ = d₂ := congrArg Prod.fst h; subst hd
    exact Prod.ext rfl (funext fun ρ => by have := congrFun (congrArg Prod.snd h) ρ; simp [shiftSiteZ4] at this; omega)⟩

@[simp] lemma shiftLinkZ4_apply (w : SiteZ4) (e : LinkZ4) : shiftLinkZ4 w e = (e.1, shiftSiteZ4 w e.2) := rfl
@[simp] lemma shiftPlaqZ4_apply (w : SiteZ4) (p : PlaqZ4) : shiftPlaqZ4 w p = (p.1, shiftSiteZ4 w p.2) := rfl

def shiftedEmbedLink4D (lo : SiteZ4) {L : Fin 4 → ℕ} : Link4D L ↪ LinkZ4 := embedLink4D.trans (shiftLinkZ4 lo)
def shiftedEmbedPlaq4D (lo : SiteZ4) {L : Fin 4 → ℕ} : Plaq4D L ↪ PlaqZ4 := embedPlaq4D.trans (shiftPlaqZ4 lo)

lemma shiftedEmbedLink4D_apply (lo : SiteZ4) {L : Fin 4 → ℕ} (e : Link4D L) :
    shiftedEmbedLink4D lo e = (e.1, shiftSiteZ4 lo (embedSite4D e.2.1)) := rfl
lemma shiftedEmbedPlaq4D_apply (lo : SiteZ4) {L : Fin 4 → ℕ} (p : Plaq4D L) :
    shiftedEmbedPlaq4D lo p = (⟨(p.1, p.2.1), p.2.2.2.1⟩, shiftSiteZ4 lo (embedSite4D p.2.2.1)) := rfl

/-- Lower and upper vertex coordinates of a plaquette `p` along axis `ρ : Fin 4`. -/
def plaqLoZ4 (p : PlaqZ4) (ρ : Fin 4) : ℤ := p.2 ρ
def plaqHiZ4 (p : PlaqZ4) (ρ : Fin 4) : ℤ := p.2 ρ + if ρ = p.1.1.1 ∨ ρ = p.1.1.2 then 1 else 0

/-- All plaquettes lying in the shifted 4D box `[lo, lo + L]`. -/
def shiftedBoxPlaqs (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset PlaqZ4 := (boxPlaqs L).map (shiftPlaqZ4 lo)
/-- All closed 2-surface polymers supported in `[lo, lo + L]`. -/
noncomputable def shiftedBoxPolymers (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset Polymer4D := polymersIn (shiftedBoxPlaqs lo L)

/-- Box inclusion `[lo₁, lo₁ + L₁] ⊆ [lo₂, lo₂ + L₂]`. -/
def BoxLe (lo₁ : SiteZ4) (L₁ : Fin 4 → ℕ) (lo₂ : SiteZ4) (L₂ : Fin 4 → ℕ) : Prop :=
  ∀ ρ : Fin 4, lo₂ ρ ≤ lo₁ ρ ∧ lo₁ ρ + (L₁ ρ : ℤ) ≤ lo₂ ρ + (L₂ ρ : ℤ)

/-- Two-sided margin `d` separating `[lo₀, lo₀ + L₀]` from all 8 faces of `[lo₁, lo₁ + L₁]`. -/
def BoxMargin (lo₀ : SiteZ4) (L₀ : Fin 4 → ℕ) (lo₁ : SiteZ4) (L₁ : Fin 4 → ℕ) (d : ℕ) : Prop :=
  ∀ ρ : Fin 4, lo₁ ρ + (d : ℤ) ≤ lo₀ ρ ∧ lo₀ ρ + (L₀ ρ : ℤ) + (d : ℤ) ≤ lo₁ ρ + (L₁ ρ : ℤ)

/-- Containment of the `R × T` rectangular Wilson loop at `v₀` inside `[lo, lo + L]`. -/
def RectInBox (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ) : Prop :=
  lo 0 ≤ v₀ 0 ∧ v₀ 0 + (R : ℤ) ≤ lo 0 + (L 0 : ℤ) ∧
  lo 1 ≤ v₀ 1 ∧ v₀ 1 + (T : ℤ) ≤ lo 1 + (L 1 : ℤ) ∧
  lo 2 ≤ v₀ 2 ∧ v₀ 2 ≤ lo 2 + (L 2 : ℤ) ∧
  lo 3 ≤ v₀ 3 ∧ v₀ 3 ≤ lo 3 + (L 3 : ℤ)

instance instDecidableRectInBox (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ) :
    Decidable (RectInBox lo L v₀ R T) := by unfold RectInBox; infer_instance

/-- Ambient `R × T` rectangle of plaquettes in the `(0, 1)` plane anchored at `v₀ : SiteZ4`. -/
def rectSiteZ4 (v₀ : SiteZ4) (a b : ℕ) : SiteZ4
  | ⟨0, _⟩ => v₀ 0 + (a : ℤ)
  | ⟨1, _⟩ => v₀ 1 + (b : ℤ)
  | ⟨2, _⟩ => v₀ 2
  | ⟨3, _⟩ => v₀ 3

def rectPlaqAtZ4 (v₀ : SiteZ4) (R T : ℕ) : Finset PlaqZ4 :=
  (Finset.univ : Finset (Fin R × Fin T)).image fun xy => (⟨(0, 1), by decide⟩, rectSiteZ4 v₀ xy.1.1 xy.2.1)

/-- Boundary-connected spanning surfaces of `rect` inside an arbitrary finite plaquette set `U`. -/
noncomputable def boundaryConnectedSpansIn (U rect : Finset PlaqZ4) : Finset (Finset PlaqZ4) := by
  classical exact (spanningSurfacesIn U rect).filter (fun S₀ => ∀ q ∈ S₀, reachInZ4 (boundaryLinksZ4 rect) S₀ q)

lemma mem_boundaryConnectedSpansIn_iff {U rect S : Finset PlaqZ4} :
    S ∈ boundaryConnectedSpansIn U rect ↔
      (S ⊆ U ∧ ∀ e : LinkZ4, boundaryZ4 S e = boundaryZ4 rect e) ∧
        ∀ q ∈ S, reachInZ4 (boundaryLinksZ4 rect) S q := by
  classical simp [boundaryConnectedSpansIn, spanningSurfacesIn]

lemma shiftedBoxPlaqs_eq_map (lo : SiteZ4) (L : Fin 4 → ℕ) :
    shiftedBoxPlaqs lo L = (Finset.univ : Finset (Plaq4D L)).map (shiftedEmbedPlaq4D lo) := by
  simp [shiftedBoxPlaqs, boxPlaqs, shiftedEmbedPlaq4D, Finset.map_map]

lemma mem_shiftedBoxPlaqs_iff {lo : SiteZ4} {L : Fin 4 → ℕ} {p : PlaqZ4} :
    p ∈ shiftedBoxPlaqs lo L ↔ ∀ ρ : Fin 4, lo ρ ≤ plaqLoZ4 p ρ ∧ plaqHiZ4 p ρ ≤ lo ρ + (L ρ : ℤ) := by
  simp only [shiftedBoxPlaqs, Finset.mem_map, mem_boxPlaqs_iff, shiftPlaqZ4_apply]
  constructor
  · rintro ⟨q, ⟨h0, hle, h1, h2⟩, rfl⟩ ρ
    refine ⟨by simp only [plaqLoZ4, shiftSiteZ4]; have := h0 ρ; omega, ?_⟩
    simp only [plaqHiZ4, shiftSiteZ4]; split_ifs with h
    · rcases h with rfl | rfl <;> omega
    · have := hle ρ; omega
  · intro h; refine ⟨(p.1, fun ρ => p.2 ρ - lo ρ), ⟨fun ρ => ?_, fun ρ => ?_, ?_, ?_⟩, ?_⟩
    · have := (h ρ).1; simp only [plaqLoZ4] at this; dsimp only; omega
    · have := (h ρ).2; simp only [plaqHiZ4] at this; dsimp only; split_ifs at this <;> omega
    · have := (h p.1.1.1).2; simp only [plaqHiZ4, true_or, ↓reduceIte] at this; dsimp only; omega
    · have := (h p.1.1.2).2; simp only [plaqHiZ4, or_true, ↓reduceIte] at this; dsimp only; omega
    · exact Prod.ext rfl (funext fun ρ => by simp [shiftSiteZ4])

lemma shiftedBoxPlaqs_mono {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h : BoxLe lo₁ L₁ lo₂ L₂) :
    shiftedBoxPlaqs lo₁ L₁ ⊆ shiftedBoxPlaqs lo₂ L₂ := fun _ hp => by
  rw [mem_shiftedBoxPlaqs_iff] at hp ⊢; intro ρ; have := h ρ; have := hp ρ; omega

lemma shiftedBoxPolymers_mono {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h : BoxLe lo₁ L₁ lo₂ L₂) :
    shiftedBoxPolymers lo₁ L₁ ⊆ shiftedBoxPolymers lo₂ L₂ := fun _ hγ =>
  mem_polymersIn_iff.mpr ((mem_polymersIn_iff.mp hγ).trans (shiftedBoxPlaqs_mono h))

lemma shiftPlaqZ4_edges (w : SiteZ4) (p : PlaqZ4) :
    plaqEdgesZ4 (shiftPlaqZ4 w p) = (plaqEdgesZ4 p).map (shiftLinkZ4 w) := by
  have hStep : ∀ (v : SiteZ4) (α : Fin 4), stepZ4 (shiftSiteZ4 w v) α = shiftSiteZ4 w (stepZ4 v α) := fun v α => by
    funext ρ; by_cases h : ρ = α <;> simp [stepZ4, shiftSiteZ4, h]; ring
  ext e; simp [plaqEdgesZ4, shiftPlaqZ4_apply, shiftLinkZ4_apply, hStep]

lemma shiftedEmbedPlaq4D_edges (lo : SiteZ4) {L : Fin 4 → ℕ} (p : Plaq4D L) :
    plaqEdgesZ4 (shiftedEmbedPlaq4D lo p) = (plaq4DEdges p).map (shiftedEmbedLink4D lo) := by
  rw [shiftedEmbedPlaq4D, Function.Embedding.trans_apply, shiftPlaqZ4_edges, embedPlaq4D_edges, Finset.map_map]; rfl

lemma boundaryZ4_shiftedMap_embedLink (lo : SiteZ4) {L : Fin 4 → ℕ} (S : Finset (Plaq4D L)) (e : Link4D L) :
    boundaryZ4 (S.map (shiftedEmbedPlaq4D lo)) (shiftedEmbedLink4D lo e) = boundary4D S e := by
  simp only [boundaryZ4, boundary4D, Finset.sum_map]
  exact Finset.sum_congr rfl fun p _ => by simp only [shiftedEmbedPlaq4D_edges, Finset.mem_map']

lemma boundaryZ4_shiftedMap_eq_zero_of_not_range (lo : SiteZ4) {L : Fin 4 → ℕ} (S : Finset (Plaq4D L))
    {e : LinkZ4} (he : ∀ e' : Link4D L, shiftedEmbedLink4D lo e' ≠ e) :
    boundaryZ4 (S.map (shiftedEmbedPlaq4D lo)) e = 0 := by
  rw [boundaryZ4, Finset.sum_map]; refine Finset.sum_eq_zero fun p _ => ?_
  have hNot : e ∉ plaqEdgesZ4 (shiftedEmbedPlaq4D lo p) := by
    rw [shiftedEmbedPlaq4D_edges, Finset.mem_map]; rintro ⟨e', _, he'⟩; exact he e' he'
  simp [hNot]

/-! ### 2. Finite-Volume Gauge Theory on `[lo, lo + L]` & Exact Polymer-Ratio Identity -/

/-- Shifted `R × T` rectangle of plaquettes inside `[0, L]` at local offset `(x₀, y₀, z₀, t₀)`. -/
def shiftedRectPlaqEmb4D {L : Fin 4 → ℕ} (x₀ y₀ R T : ℕ) (hX : x₀ + R ≤ L 0) (hY : y₀ + T ≤ L 1)
    (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) : Fin R × Fin T ↪ Plaq4D L :=
  ⟨fun xy => ⟨0, 1, ⟨rectSite4D ⟨x₀ + xy.1.1, by omega⟩ ⟨y₀ + xy.2.1, by omega⟩ z₀ t₀,
      by decide, by dsimp [rectSite4D]; omega, by dsimp [rectSite4D]; omega⟩⟩,
   fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
    have hv := congrArg (fun p : Plaq4D L => p.2.2.1) h
    have h0 : x₀ + a₁.1 = x₀ + a₂.1 := by simpa [rectSite4D] using congrArg (fun s : Site4D L => (s 0).1) hv
    have h1 : y₀ + b₁.1 = y₀ + b₂.1 := by simpa [rectSite4D] using congrArg (fun s : Site4D L => (s 1).1) hv
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h0)) (Fin.ext (Nat.add_left_cancel h1))⟩

lemma shiftedRectPlaqEmb4D_apply {L : Fin 4 → ℕ} (x₀ y₀ R T : ℕ) (hX : x₀ + R ≤ L 0) (hY : y₀ + T ≤ L 1)
    (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) (xy : Fin R × Fin T) :
    shiftedRectPlaqEmb4D x₀ y₀ R T hX hY z₀ t₀ xy =
      ⟨0, 1, ⟨rectSite4D ⟨x₀ + xy.1.1, by omega⟩ ⟨y₀ + xy.2.1, by omega⟩ z₀ t₀,
        by decide, by dsimp [rectSite4D]; omega, by dsimp [rectSite4D]; omega⟩⟩ := rfl

def shiftedRectPlaq4D {L : Fin 4 → ℕ} (x₀ y₀ R T : ℕ) (hX : x₀ + R ≤ L 0) (hY : y₀ + T ≤ L 1)
    (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) : Finset (Plaq4D L) :=
  (Finset.univ : Finset (Fin R × Fin T)).map (shiftedRectPlaqEmb4D x₀ y₀ R T hX hY z₀ t₀)

/-- Gauge-invariant `ℤ₂` Wilson loop observable defined as the product of boundary link spins. -/
def wilsonSurface4D {L : Fin 4 → ℕ} (A : Finset (Plaq4D L)) (U : Z2Config4D L) : ℝ :=
  ∏ e ∈ boundaryLinks4D A, z2Spin (U e)

lemma wilsonSurface4D_eq_plaq_prod {L : Fin 4 → ℕ} (A : Finset (Plaq4D L)) (U : Z2Config4D L) :
    wilsonSurface4D A U = ∏ p ∈ A, z2Spin (plaqZ2_4D U p) := by
  rw [wilsonSurface4D, ← z2Spin_sum, ← z2Spin_sum, sum_plaqZ2_4D_eq_sum_boundary4D]; congr 1
  rw [boundaryLinks4D, Finset.sum_filter]
  exact (Finset.sum_congr rfl fun e _ => by rcases z2_cases (boundary4D A e) with h | h <;> simp [h]).symm

theorem wilsonSurface4D_gauge_invariant {L : Fin 4 → ℕ} (A : Finset (Plaq4D L))
    (g : Z2GaugeTransform4D L) (U : Z2Config4D L) :
    wilsonSurface4D A (z2GaugeAct4D g U) = wilsonSurface4D A U := by
  simp only [wilsonSurface4D_eq_plaq_prod, plaqZ2_4D_gauge_invariant]

/-- Finite-volume 4D `ℤ₂` gauge-theory expectation of `wilsonSurface4D A`. -/
noncomputable def wilsonSurfaceExpect4D (L : Fin 4 → ℕ) (A : Finset (Plaq4D L)) (β : ℝ) : ℝ :=
  (∑ U : Z2Config4D L, wilsonSurface4D A U * boltzmannWeight4D β U) / partitionFn4D L β

private lemma boltzmannWeight4D_expand' {L : Fin 4 → ℕ} (β : ℝ) (U : Z2Config4D L) :
    boltzmannWeight4D β U = (Real.cosh β) ^ (Fintype.card (Plaq4D L)) *
      ∑ S : Finset (Plaq4D L), (Real.tanh β) ^ S.card * ∏ p ∈ S, z2Spin (plaqZ2_4D U p) := by
  have hE : ∀ a : ZMod 2, Real.exp (β * z2Spin a) = Real.cosh β * (1 + Real.tanh β * z2Spin a) := fun a => by
    rw [exp_mul_z2Spin, Real.tanh_eq_sinh_div_cosh]; have hC := ne_of_gt (Real.cosh_pos β); field_simp [hC]
  rw [boltzmannWeight4D, Finset.mul_sum, Real.exp_sum]; simp_rw [hE, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; congr 1
  simp_rw [show ∀ p : Plaq4D L, 1 + Real.tanh β * z2Spin (plaqZ2_4D U p) = Real.tanh β * z2Spin (plaqZ2_4D U p) + 1 from fun _ => add_comm _ _]
  rw [Finset.prod_add, show (Finset.univ : Finset (Plaq4D L)).powerset = Finset.univ by ext S; simp]
  exact Finset.sum_congr rfl fun S _ => by simp [Finset.prod_mul_distrib, Finset.prod_const]

private lemma sum_z2Spin_eq_zero_of_open {L : Fin 4 → ℕ} (S : Finset (Plaq4D L)) (hOpen : ∃ e₀ : Link4D L, boundary4D S e₀ ≠ 0) :
    (∑ U : Z2Config4D L, ∏ p ∈ S, z2Spin (plaqZ2_4D U p)) = 0 := by
  rcases hOpen with ⟨e₀, he₀⟩; have hOne : boundary4D S e₀ = 1 := (z2_cases _).resolve_left he₀
  let flip : Z2Config4D L → Z2Config4D L := fun U e => U e + if e = e₀ then 1 else 0
  have hInv : Function.Involutive flip := fun U => by funext e; simp only [flip, add_assoc]; split_ifs <;> simp [z2_add_self]
  have hNeg : ∀ U : Z2Config4D L, (∏ p ∈ S, z2Spin (plaqZ2_4D (flip U) p)) = -(∏ p ∈ S, z2Spin (plaqZ2_4D U p)) := fun U => by
    rw [← z2Spin_sum, ← z2Spin_sum, sum_plaqZ2_4D_eq_sum_boundary4D, sum_plaqZ2_4D_eq_sum_boundary4D]
    have hFl : (∑ e : Link4D L, boundary4D S e * flip U e) = (∑ e : Link4D L, boundary4D S e * U e) + boundary4D S e₀ := by
      simp_rw [flip, mul_add, Finset.sum_add_distrib]; congr 1; simp [mul_ite]
    rw [hFl, hOne, z2Spin_add, z2Spin_one]; ring
  linarith [(Fintype.sum_equiv hInv.toPerm (fun U => ∏ p ∈ S, z2Spin (plaqZ2_4D (flip U) p))
    (fun U => ∏ p ∈ S, z2Spin (plaqZ2_4D U p)) (fun _ => rfl)).symm.trans
    ((Finset.sum_congr rfl fun U _ => hNeg U).trans (Finset.sum_neg_distrib _))]

theorem wilsonSurfaceExpect4D_eq_ratio (L : Fin 4 → ℕ) (A : Finset (Plaq4D L)) (β : ℝ) :
    wilsonSurfaceExpect4D L A β =
      (∑ S ∈ spanningSurfaces4D A, (Real.tanh β) ^ S.card) / (∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ C.card) := by
  have hMul : ∀ (f : Plaq4D L → ZMod 2) (X Y : Finset (Plaq4D L)),
      (∏ p ∈ X, z2Spin (f p)) * (∏ p ∈ Y, z2Spin (f p)) = ∏ p ∈ symmDiff X Y, z2Spin (f p) := fun f X Y => by
    rw [← z2Spin_sum, ← z2Spin_sum, ← z2Spin_sum, ← z2Spin_add]; congr 1
    have hR : ∀ S : Finset (Plaq4D L), (∑ p ∈ S, f p) = ∑ p : Plaq4D L, if p ∈ S then f p else 0 := fun S => by rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hR X, hR Y, hR (symmDiff X Y), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by by_cases hX : p ∈ X <;> by_cases hY : p ∈ Y <;> simp [Finset.mem_symmDiff, hX, hY, z2_add_self]
  have hSel : (∑ S : Finset (Plaq4D L), (Real.tanh β) ^ S.card * ∑ U : Z2Config4D L, ∏ p ∈ symmDiff A S, z2Spin (plaqZ2_4D U p)) =
      (Fintype.card (Z2Config4D L) : ℝ) * ∑ S ∈ spanningSurfaces4D A, (Real.tanh β) ^ S.card := by
    rw [Finset.mul_sum, spanningSurfaces4D, Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hSpan : ∀ e : Link4D L, boundary4D S e = boundary4D A e
    · have hOne : ∀ U : Z2Config4D L, (∏ p ∈ symmDiff A S, z2Spin (plaqZ2_4D U p)) = 1 := fun U => by
        rw [← z2Spin_sum, sum_plaqZ2_4D_eq_sum_boundary4D]; simp [boundary4D_symmDiff, hSpan, z2_add_self, z2Spin_zero]
      rw [if_pos hSpan]; simp [hOne, mul_comm]
    · have hOp : ∃ e : Link4D L, boundary4D (symmDiff A S) e ≠ 0 := by
        rcases not_forall.mp hSpan with ⟨e, he⟩; refine ⟨e, fun h0 => he ?_⟩; rw [boundary4D_symmDiff] at h0
        calc boundary4D S e = boundary4D A e + (boundary4D A e + boundary4D S e) := by rw [← add_assoc, z2_add_self, zero_add]
          _ = boundary4D A e := by rw [h0, add_zero]
      rw [if_neg hSpan, sum_z2Spin_eq_zero_of_open _ hOp, mul_zero]
  have hNum : (∑ U : Z2Config4D L, wilsonSurface4D A U * boltzmannWeight4D β U) =
      (Fintype.card (Z2Config4D L) : ℝ) * (Real.cosh β) ^ (Fintype.card (Plaq4D L)) * ∑ S ∈ spanningSurfaces4D A, (Real.tanh β) ^ S.card := by
    have hTerm : ∀ U : Z2Config4D L, wilsonSurface4D A U * boltzmannWeight4D β U =
        (Real.cosh β) ^ (Fintype.card (Plaq4D L)) * ∑ S : Finset (Plaq4D L), (Real.tanh β) ^ S.card * ∏ p ∈ symmDiff A S, z2Spin (plaqZ2_4D U p) := fun U => by
      rw [boltzmannWeight4D_expand', mul_left_comm, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun S _ => by rw [mul_left_comm, wilsonSurface4D_eq_plaq_prod, hMul]
    simp_rw [hTerm]; rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum, hSel]; ring
  rw [wilsonSurfaceExpect4D, hNum, partitionFn4D_character_expansion]
  exact mul_div_mul_left _ _ (ne_of_gt (mul_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩)) (pow_pos (Real.cosh_pos β) _)))

theorem wilsonSurfaceExpect4D_ge_tanh_pow (L : Fin 4 → ℕ) (A : Finset (Plaq4D L)) {β : ℝ} (hβ : 0 ≤ β) :
    (Real.tanh β) ^ A.card ≤ wilsonSurfaceExpect4D L A β := by
  have ht0 : 0 ≤ Real.tanh β := Or.elim (eq_or_lt_of_le hβ) (fun h => by rw [← h]; simp) (fun h => le_of_lt (tanh_pos_of_pos h))
  rw [wilsonSurfaceExpect4D_eq_ratio, le_div_iff₀ (closedSurfaces4D_sum_pos L β), Finset.mul_sum]
  have hBij : (∑ S ∈ spanningSurfaces4D A, (Real.tanh β) ^ S.card) = ∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ (symmDiff A C).card := by
    refine (Finset.sum_bij (fun C _ => symmDiff A C) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro C hC; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => by rw [boundary4D_symmDiff, (Finset.mem_filter.mp hC).2 e, add_zero]⟩
    · intro _ _ _ _ hEq; simpa [symmDiff_symmDiff_cancel_left] using congrArg (symmDiff A) hEq
    · intro S hS; exact ⟨symmDiff A S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => by rw [boundary4D_symmDiff, (Finset.mem_filter.mp hS).2 e, z2_add_self]⟩, symmDiff_symmDiff_cancel_left A S⟩
  rw [hBij]; refine Finset.sum_le_sum fun C _ => ?_; rw [← pow_add]
  have hCard : (symmDiff A C).card ≤ A.card + C.card :=
    (Finset.card_le_card fun x hx => by rcases Finset.mem_symmDiff.mp hx with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]).trans (Finset.card_union_le A C)
  exact pow_le_pow_of_le_one ht0 (le_of_lt (tanh_lt_one β)) hCard

/-- Genuine finite-volume 4D `ℤ₂` gauge-theory rectangular Wilson-loop expectation on `[lo, lo + L]`
for an interior rectangle `[v₀ 0, v₀ 0 + R) × [v₀ 1, v₀ 1 + T) × {v₀ 2} × {v₀ 3}`. -/
noncomputable def wilsonRectBulkExpect (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ) (β : ℝ) : ℝ :=
  if h : RectInBox lo L v₀ R T then
    wilsonSurfaceExpect4D L
      (shiftedRectPlaq4D (v₀ 0 - lo 0).toNat (v₀ 1 - lo 1).toNat R T
        (by have := h.1; have := h.2.1; omega)
        (by have := h.2.2.1; have := h.2.2.2.1; omega)
        ⟨(v₀ 2 - lo 2).toNat, by have := h.2.2.2.2.1; have := h.2.2.2.2.2.1; omega⟩
        ⟨(v₀ 3 - lo 3).toNat, by have := h.2.2.2.2.2.2.1; have := h.2.2.2.2.2.2.2; omega⟩) β
  else 0

/-- Exact finite-volume `ℤ⁴` translation invariance: shifting both box `lo` and loop `v₀` by `w`
leaves `wilsonRectBulkExpect` strictly unchanged. -/
theorem wilsonRectBulkExpect_translate (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ w : SiteZ4) (R T : ℕ) (β : ℝ) :
    wilsonRectBulkExpect (shiftSiteZ4 w lo) L (shiftSiteZ4 w v₀) R T β = wilsonRectBulkExpect lo L v₀ R T β := by
  have hIff : RectInBox (shiftSiteZ4 w lo) L (shiftSiteZ4 w v₀) R T ↔ RectInBox lo L v₀ R T := by
    simp only [RectInBox, shiftSiteZ4]; omega
  unfold wilsonRectBulkExpect
  by_cases h : RectInBox lo L v₀ R T
  · rw [dif_pos (hIff.mpr h), dif_pos h]; congr 1
    have hs : ∀ ρ : Fin 4, shiftSiteZ4 w v₀ ρ - shiftSiteZ4 w lo ρ = v₀ ρ - lo ρ := fun ρ => by simp [shiftSiteZ4]
    ext p; simp only [shiftedRectPlaq4D, Finset.mem_map, Finset.mem_univ, true_and, shiftedRectPlaqEmb4D_apply, hs]
  · rw [dif_neg (mt hIff.mp h), dif_neg h]

lemma shiftedRectPlaq4D_map_eq (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ) (h : RectInBox lo L v₀ R T) :
    (shiftedRectPlaq4D (L := L) (v₀ 0 - lo 0).toNat (v₀ 1 - lo 1).toNat R T
      (by have := h.1; have := h.2.1; omega) (by have := h.2.2.1; have := h.2.2.2.1; omega)
      ⟨(v₀ 2 - lo 2).toNat, by have := h.2.2.2.2.1; have := h.2.2.2.2.2.1; omega⟩
      ⟨(v₀ 3 - lo 3).toNat, by have := h.2.2.2.2.2.2.1; have := h.2.2.2.2.2.2.2; omega⟩).map (shiftedEmbedPlaq4D lo) =
      rectPlaqAtZ4 v₀ R T := by
  ext p; simp only [shiftedRectPlaq4D, rectPlaqAtZ4, Finset.map_map, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
  have hPt : ∀ xy : Fin R × Fin T,
      ((shiftedRectPlaqEmb4D (L := L) (v₀ 0 - lo 0).toNat (v₀ 1 - lo 1).toNat R T
        (by have := h.1; have := h.2.1; omega) (by have := h.2.2.1; have := h.2.2.2.1; omega)
        ⟨(v₀ 2 - lo 2).toNat, by have := h.2.2.2.2.1; have := h.2.2.2.2.2.1; omega⟩
        ⟨(v₀ 3 - lo 3).toNat, by have := h.2.2.2.2.2.2.1; have := h.2.2.2.2.2.2.2; omega⟩).trans (shiftedEmbedPlaq4D lo)) xy =
        (⟨(0, 1), by decide⟩, rectSiteZ4 v₀ xy.1.1 xy.2.1) := fun xy => by
    rw [Function.Embedding.trans_apply, shiftedEmbedPlaq4D_apply]
    apply Prod.ext
    · exact Subtype.ext rfl
    · funext ρ; fin_cases ρ <;>
        simp only [shiftedRectPlaqEmb4D_apply, embedSite4D, shiftSiteZ4, rectSite4D, rectSiteZ4]
      · change (((v₀ 0 - lo 0).toNat + xy.1.1 : ℕ) : ℤ) + lo 0 = v₀ 0 + (xy.1.1 : ℤ); have := h.1; omega
      · change (((v₀ 1 - lo 1).toNat + xy.2.1 : ℕ) : ℤ) + lo 1 = v₀ 1 + (xy.2.1 : ℤ); have := h.2.2.1; omega
      · change ((v₀ 2 - lo 2).toNat : ℤ) + lo 2 = v₀ 2; have := h.2.2.2.2.1; omega
      · change ((v₀ 3 - lo 3).toNat : ℤ) + lo 3 = v₀ 3; have := h.2.2.2.2.2.2.1; omega
  exact ⟨fun ⟨xy, hEq⟩ => ⟨xy, (hPt xy).symm.trans hEq⟩, fun ⟨xy, hEq⟩ => ⟨xy, (hPt xy).trans hEq⟩⟩

private lemma bdryComponentZ4_decomp' {U rect S : Finset PlaqZ4} (hS : S ∈ spanningSurfacesIn U rect) :
    let B := boundaryLinksZ4 rect; let S₀ := bdryComponentZ4 B S; let C := S \ S₀
    S₀ ∈ boundaryConnectedSpansIn U rect ∧
    C ∈ closedSurfacesIn (U.filter (fun q => ∀ p ∈ S₀, ¬ sharesLinkZ4 p q)) ∧ S₀ ∪ C = S ∧ S.card = S₀.card + C.card := by
  classical
  set B := boundaryLinksZ4 rect; set S₀ := bdryComponentZ4 B S; set C := S \ S₀
  rcases Finset.mem_filter.mp hS with ⟨hSU, hBdryS⟩; rw [Finset.mem_powerset] at hSU
  have hS₀Sub : S₀ ⊆ S := Finset.filter_subset _ S
  have hUnion : S₀ ∪ C = S := Finset.union_sdiff_of_subset hS₀Sub; have hDisj : Disjoint S₀ C := disjoint_sdiff_self_right
  have hNoSh : ∀ p ∈ S₀, ∀ q ∈ C, ¬ sharesLinkZ4 p q := fun p hp q hq hSh => by
    rcases (Finset.mem_filter.mp hp).2 with ⟨r, hrS, hrB, hrp⟩
    exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1, r, hrS, hrB, hrp.tail ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_sdiff.mp hq).1, hSh⟩⟩)
  have hCCl : IsClosedSurfaceZ4 C := fun e => by
    by_cases hHit : ∃ q ∈ C, e ∈ plaqEdgesZ4 q
    · rcases hHit with ⟨q, hqC, heq⟩
      have heNotB : e ∉ B := fun heB => (Finset.mem_sdiff.mp hqC).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hqC).1, q, (Finset.mem_sdiff.mp hqC).1, ⟨e, heB, heq⟩, .refl⟩)
      have hRect0 : boundaryZ4 rect e = 0 := Or.elim (z2_cases (boundaryZ4 rect e)) id fun h1 => absurd (mem_boundaryLinksZ4_iff.mpr h1) heNotB
      have hS0z : boundaryZ4 S₀ e = 0 := Finset.sum_eq_zero fun p hp => by simp [show e ∉ plaqEdgesZ4 p from fun hep => hNoSh p hp q hqC ⟨e, hep, heq⟩]
      have hSe := hBdryS e; rw [← hUnion, boundaryZ4_disjoint_union hDisj, hS0z, zero_add, hRect0] at hSe; exact hSe
    · exact Finset.sum_eq_zero fun q hq => by simp [show e ∉ plaqEdgesZ4 q from fun heq => hHit ⟨q, hq, heq⟩]
  have hS₀Bdry : ∀ e, boundaryZ4 S₀ e = boundaryZ4 rect e := fun e => by have := hBdryS e; rw [← hUnion, boundaryZ4_disjoint_union hDisj, hCCl e, add_zero] at this; exact this
  have hS₀Conn : ∀ q ∈ S₀, reachInZ4 B S₀ q := fun q hq => by
    rcases (Finset.mem_filter.mp hq).2 with ⟨r, hrS, hrB, hrq⟩; clear hq; refine ⟨r, Finset.mem_filter.mpr ⟨hrS, r, hrS, hrB, .refl⟩, hrB, ?_⟩
    induction hrq with | refl => exact .refl | @tail a b hra hab ih => exact ih.tail ⟨Finset.mem_filter.mpr ⟨hab.1, r, hrS, hrB, hra⟩, Finset.mem_filter.mpr ⟨hab.2.1, r, hrS, hrB, hra.tail hab⟩, hab.2.2⟩
  exact ⟨mem_boundaryConnectedSpansIn_iff.mpr ⟨⟨hS₀Sub.trans hSU, hS₀Bdry⟩, hS₀Conn⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun q hq => Finset.mem_filter.mpr ⟨hSU (Finset.mem_sdiff.mp hq).1, fun p hp => hNoSh p hp q hq⟩, hCCl⟩,
    hUnion, by conv_lhs => rw [← hUnion]; exact Finset.card_union_of_disjoint hDisj⟩

private lemma bdryComponentZ4_union_eq' {rect γ₀ C : Finset PlaqZ4} (hBdry : ∀ e, boundaryZ4 γ₀ e = boundaryZ4 rect e)
    (hConn : ∀ q ∈ γ₀, reachInZ4 (boundaryLinksZ4 rect) γ₀ q) (hNoSh : ∀ p ∈ γ₀, ∀ q ∈ C, ¬ sharesLinkZ4 p q) :
    bdryComponentZ4 (boundaryLinksZ4 rect) (γ₀ ∪ C) = γ₀ := by
  classical set B := boundaryLinksZ4 rect
  have hNoHitB : ∀ q ∈ C, ∀ e ∈ B, e ∉ plaqEdgesZ4 q := fun q hq e heB heq => by
    have h1 : boundaryZ4 γ₀ e = 1 := (hBdry e).trans (mem_boundaryLinksZ4_iff.mp heB)
    have hEx : ∃ p ∈ γ₀, e ∈ plaqEdgesZ4 p := by by_contra hNone; push Not at hNone; exact one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun p hp => by simp [hNone p hp]))
    rcases hEx with ⟨p, hp, hep⟩; exact hNoSh p hp q hq ⟨e, hep, heq⟩
  ext x; simp only [bdryComponentZ4, Finset.mem_filter, Finset.mem_union]; constructor
  · rintro ⟨hxU, r, hrU, ⟨e, heB, her⟩, hPath⟩; clear hxU
    have hrγ₀ : r ∈ γ₀ := by rcases Finset.mem_union.mp hrU with h | h; exact h; exact absurd her (hNoHitB r h e heB)
    induction hPath with | refl => exact hrγ₀ | @tail a b _ hab ih => rcases Finset.mem_union.mp hab.2.1 with h | h; exact h; exact absurd hab.2.2 (hNoSh a ih b h)
  · intro hx; refine ⟨Or.inl hx, ?_⟩; rcases hConn x hx with ⟨r, hr, hrB, hrPath⟩; clear hx
    refine ⟨r, Finset.mem_union_left _ hr, hrB, ?_⟩
    induction hrPath with | refl => exact .refl | @tail a b _ hab ih => exact ih.tail ⟨Finset.mem_union_left _ hab.1, Finset.mem_union_left _ hab.2.1, hab.2.2⟩

private lemma spanning_sum_decomp_in (U rect : Finset PlaqZ4) (β : ℝ) :
    (∑ S ∈ spanningSurfacesIn U rect, (Real.tanh β) ^ S.card) =
      ∑ γ₀ ∈ boundaryConnectedSpansIn U rect, (Real.tanh β) ^ γ₀.card *
        ∑ C ∈ closedSurfacesIn (U.filter (fun q => ∀ p ∈ γ₀, ¬ sharesLinkZ4 p q)), (Real.tanh β) ^ C.card := by
  classical
  simp_rw [Finset.mul_sum]
  let allowed (γ₀ : Finset PlaqZ4) : Finset PlaqZ4 := U.filter (fun q => ∀ p ∈ γ₀, ¬ sharesLinkZ4 p q)
  rw [show (∑ γ₀ ∈ boundaryConnectedSpansIn U rect, ∑ C ∈ closedSurfacesIn (allowed γ₀), (Real.tanh β) ^ γ₀.card * (Real.tanh β) ^ C.card) =
      ∑ x ∈ (boundaryConnectedSpansIn U rect).sigma (fun γ₀ => closedSurfacesIn (allowed γ₀)), (Real.tanh β) ^ x.1.card * (Real.tanh β) ^ x.2.card from
    (Finset.sum_sigma (boundaryConnectedSpansIn U rect) (fun γ₀ => closedSurfacesIn (allowed γ₀)) (fun x => (Real.tanh β) ^ x.1.card * (Real.tanh β) ^ x.2.card)).symm]
  refine Finset.sum_bij (fun S _ => ⟨bdryComponentZ4 (boundaryLinksZ4 rect) S, S \ bdryComponentZ4 (boundaryLinksZ4 rect) S⟩) ?_ ?_ ?_ ?_
  · intro S hS; rcases bdryComponentZ4_decomp' hS with ⟨h1, h2, _, _⟩; exact Finset.mem_sigma.mpr ⟨h1, h2⟩
  · intro S₁ hS₁ S₂ hS₂ hEq
    have h1 : bdryComponentZ4 (boundaryLinksZ4 rect) S₁ = bdryComponentZ4 (boundaryLinksZ4 rect) S₂ := congrArg Sigma.fst hEq
    have h2 : S₁ \ bdryComponentZ4 (boundaryLinksZ4 rect) S₁ = S₂ \ bdryComponentZ4 (boundaryLinksZ4 rect) S₂ := eq_of_heq (Sigma.ext_iff.mp hEq).2
    rcases bdryComponentZ4_decomp' hS₁ with ⟨_, _, hU1, _⟩; rcases bdryComponentZ4_decomp' hS₂ with ⟨_, _, hU2, _⟩; rw [← hU1, ← hU2, h2, h1]
  · intro ⟨γ₀, C⟩ hMem; rcases Finset.mem_sigma.mp hMem with ⟨hγ₀, hC⟩
    rcases mem_boundaryConnectedSpansIn_iff.mp hγ₀ with ⟨⟨hγ₀Sub, hγ₀Bdry⟩, hγ₀Conn⟩
    rcases Finset.mem_filter.mp hC with ⟨hCSub, hCCl⟩
    have hNoSh : ∀ p ∈ γ₀, ∀ q ∈ C, ¬ sharesLinkZ4 p q := fun p hp q hq => (Finset.mem_filter.mp (Finset.mem_powerset.mp hCSub hq)).2 p hp
    have hDisj : Disjoint γ₀ C := Finset.disjoint_left.mpr fun p hp1 hp2 => hNoSh p hp1 p hp2 (sharesLinkZ4_refl p)
    have hSpan : γ₀ ∪ C ∈ spanningSurfacesIn U rect := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset hγ₀Sub ((Finset.mem_powerset.mp hCSub).trans (Finset.filter_subset _ _))),
      fun e => by rw [boundaryZ4_disjoint_union hDisj, hγ₀Bdry e, hCCl e, add_zero]⟩
    have hCompEq := bdryComponentZ4_union_eq' hγ₀Bdry hγ₀Conn hNoSh
    exact ⟨γ₀ ∪ C, hSpan, Sigma.ext hCompEq (heq_of_eq (by rw [hCompEq]; exact Finset.union_sdiff_cancel_left hDisj))⟩
  · intro S hS; rcases bdryComponentZ4_decomp' hS with ⟨_, _, _, hCard⟩; dsimp only; rw [← pow_add, hCard]

private lemma spanning4D_sum_eq_shifted (lo : SiteZ4) (L : Fin 4 → ℕ) (A : Finset (Plaq4D L)) (β : ℝ) :
    (∑ S ∈ spanningSurfaces4D A, (Real.tanh β) ^ S.card) =
      ∑ S ∈ spanningSurfacesIn (shiftedBoxPlaqs lo L) (A.map (shiftedEmbedPlaq4D lo)), (Real.tanh β) ^ S.card := by
  classical
  refine Finset.sum_bij (fun S _ => S.map (shiftedEmbedPlaq4D lo)) ?_ ?_ ?_ (fun S _ => by rw [Finset.card_map])
  · intro S hS; refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rw [shiftedBoxPlaqs_eq_map]; exact Finset.map_subset_map.mpr (Finset.subset_univ S)), fun e => ?_⟩
    by_cases hr : ∃ e' : Link4D L, shiftedEmbedLink4D lo e' = e
    · rcases hr with ⟨e', rfl⟩; rw [boundaryZ4_shiftedMap_embedLink, boundaryZ4_shiftedMap_embedLink]; exact (Finset.mem_filter.mp hS).2 e'
    · rw [boundaryZ4_shiftedMap_eq_zero_of_not_range lo S (fun e' h => hr ⟨e', h⟩), boundaryZ4_shiftedMap_eq_zero_of_not_range lo A (fun e' h => hr ⟨e', h⟩)]
  · intro S₁ _ S₂ _ hEq; ext p; simpa [Finset.mem_map] using congrArg (fun X : Finset PlaqZ4 => shiftedEmbedPlaq4D lo p ∈ X) hEq
  · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hSub, hBdry⟩
    let X : Finset (Plaq4D L) := Finset.univ.filter (fun p => shiftedEmbedPlaq4D lo p ∈ S)
    have hMap : X.map (shiftedEmbedPlaq4D lo) = S := by
      ext q; simp only [X, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨p, hp, hEq⟩ => hEq ▸ hp, fun hq => by
        have hq' := Finset.mem_powerset.mp hSub hq; rw [shiftedBoxPlaqs_eq_map] at hq'
        rcases Finset.mem_map.mp hq' with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩
    exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => by
      rw [← boundaryZ4_shiftedMap_embedLink lo X, ← boundaryZ4_shiftedMap_embedLink lo A, hMap]; exact hBdry _⟩, hMap⟩

/-- **Exact Ambient `ℤ⁴` Polymer-Ratio Identity for Interior Rectangular Wilson Loops:**
Expresses `wilsonRectBulkExpect lo L v₀ R T β` as the exact sum over boundary-connected spanning
cores `γ₀` in `[lo, lo + L]` times the `PolymerCluster` ratio `Z(Λ \ N(γ₀)) / Z(Λ)`. -/
theorem wilsonRectBulkExpect_eq_polymer_sum (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ)
    (hIn : RectInBox lo L v₀ R T) (β : ℝ) :
    (wilsonRectBulkExpect lo L v₀ R T β : ℂ) =
      ∑ γ₀ ∈ boundaryConnectedSpansIn (shiftedBoxPlaqs lo L) (rectPlaqAtZ4 v₀ R T),
        ((Real.tanh β : ℂ) ^ γ₀.card) *
          (polymerZ incompat4D (z4D β) (shiftedBoxPolymers lo L \ surfNbhd (shiftedBoxPolymers lo L) γ₀) /
           polymerZ incompat4D (z4D β) (shiftedBoxPolymers lo L)) := by
  have hClosed : (∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ C.card) =
      ∑ C ∈ closedSurfacesIn (shiftedBoxPlaqs lo L), (Real.tanh β) ^ C.card := by
    have hCEq : closedSurfaces4D L = spanningSurfaces4D (∅ : Finset (Plaq4D L)) := by ext S; simp [closedSurfaces4D, spanningSurfaces4D, boundary4D]
    have hCEqZ : closedSurfacesIn (shiftedBoxPlaqs lo L) = spanningSurfacesIn (shiftedBoxPlaqs lo L) ∅ := by
      classical ext S; simp [closedSurfacesIn, spanningSurfacesIn, IsClosedSurfaceZ4, boundaryZ4]
    rw [hCEq, hCEqZ, spanning4D_sum_eq_shifted lo L ∅ β]; simp
  have hPolEq : ∀ γ₀ : Finset PlaqZ4, polymersIn ((shiftedBoxPlaqs lo L).filter (fun q => ∀ p ∈ γ₀, ¬ sharesLinkZ4 p q)) =
      shiftedBoxPolymers lo L \ surfNbhd (shiftedBoxPolymers lo L) γ₀ := fun γ₀ => by
    ext γ; simp only [mem_polymersIn_iff, Finset.mem_sdiff, shiftedBoxPolymers, surfNbhd, Finset.mem_filter]
    exact ⟨fun h => ⟨fun q hq => (Finset.mem_filter.mp (h hq)).1, fun ⟨_, p, hp, q, hq, hs⟩ => (Finset.mem_filter.mp (h hq)).2 p hp hs⟩,
      fun ⟨hBox, hNot⟩ q hq => Finset.mem_filter.mpr ⟨hBox hq, fun p hp hs => hNot ⟨hBox, p, hp, q, hq, hs⟩⟩⟩
  rw [wilsonRectBulkExpect, dif_pos hIn, wilsonSurfaceExpect4D_eq_ratio, Complex.ofReal_div,
    spanning4D_sum_eq_shifted lo L _ β, shiftedRectPlaq4D_map_eq lo L v₀ R T hIn,
    spanning_sum_decomp_in (shiftedBoxPlaqs lo L) (rectPlaqAtZ4 v₀ R T) β, hClosed,
    closedSurfacesIn_sum_eq_polymerZ, ← shiftedBoxPolymers, Complex.ofReal_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun γ₀ _ => by rw [Complex.ofReal_mul, Complex.ofReal_pow, closedSurfacesIn_sum_eq_polymerZ, hPolEq γ₀, mul_div_assoc]

/-! ### 3. Kotecký–Preiss Decay on Arbitrary Boxes & Volume-Uniform Area Law -/

/-- **Volume-Uniform Kotecký–Preiss Decay on Any Finite `U ⊆ PlaqZ4`:** Holds uniformly for all
shifted boxes `[lo, lo + L]` whenever `2^28 * tanh β < 1`. -/
theorem koteckyPreissDecayCond_polymersIn (U : Finset PlaqZ4) {β : ℝ} (hβ : 0 ≤ β) (hHighT : (2 : ℝ) ^ 28 * Real.tanh β < 1) :
    KoteckyPreissDecayCond incompat4D (z4D β) a4D b4D (polymersIn U) := by
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => by unfold b4D; positivity, fun γ _ => ?_⟩
  have hSub : closedNbhd incompat4D (polymersIn U) γ ⊆ γ.plaqs.biUnion (fun p₀ => plaqTouchingPolymers (polymersIn U) p₀) := fun γ' hγ' => by
    rcases Finset.mem_filter.mp hγ' with ⟨hU, p₀, hp₀, q, hq, hSh⟩; exact Finset.mem_biUnion.mpr ⟨p₀, hp₀, Finset.mem_filter.mpr ⟨hU, q, hq, hSh⟩⟩
  calc ∑ γ' ∈ closedNbhd incompat4D (polymersIn U) γ, ‖z4D β γ'‖ * Real.exp (a4D γ' + b4D γ')
      ≤ ∑ γ' ∈ γ.plaqs.biUnion (fun p₀ => plaqTouchingPolymers (polymersIn U) p₀), ‖z4D β γ'‖ * Real.exp (a4D γ' + b4D γ') :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p₀ ∈ γ.plaqs, ∑ γ' ∈ plaqTouchingPolymers (polymersIn U) p₀, ‖z4D β γ'‖ * Real.exp (a4D γ' + b4D γ') :=
        sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ _p₀ ∈ γ.plaqs, (1 : ℝ) := Finset.sum_le_sum fun p₀ _ => sum_plaqTouchingPolymers_le_one U p₀ hβ hHighT
    _ = a4D γ := by simp [a4D]

lemma sum_surfNbhd_polymersIn_le (U γ₀ : Finset PlaqZ4) {β : ℝ} (hβ : 0 ≤ β) (hHighT : (2 : ℝ) ^ 28 * Real.tanh β < 1) :
    ∑ γ ∈ surfNbhd (polymersIn U) γ₀, ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) ≤ (γ₀.card : ℝ) := by
  have hSub : surfNbhd (polymersIn U) γ₀ ⊆ γ₀.biUnion (fun p => plaqTouchingPolymers (polymersIn U) p) := fun γ hγ => by
    rcases Finset.mem_filter.mp hγ with ⟨hU, p, hp, q, hq, hs⟩; exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hU, q, hq, hs⟩⟩
  calc _ ≤ ∑ γ ∈ γ₀.biUnion (fun p => plaqTouchingPolymers (polymersIn U) p), ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ₀, ∑ γ ∈ plaqTouchingPolymers (polymersIn U) p, ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) :=
        sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ _p ∈ γ₀, (1 : ℝ) := Finset.sum_le_sum fun p _ => sum_plaqTouchingPolymers_le_one U p hβ hHighT
    _ = (γ₀.card : ℝ) := by simp

lemma polymerZ_surfNbhd_ratio_le_in (U γ₀ : Finset PlaqZ4) {β : ℝ} (hβ : 0 ≤ β) (hHighT : (2 : ℝ) ^ 28 * Real.tanh β < 1) :
    ‖polymerZ incompat4D (z4D β) (polymersIn U \ surfNbhd (polymersIn U) γ₀) / polymerZ incompat4D (z4D β) (polymersIn U)‖ ≤ Real.exp (γ₀.card : ℝ) := by
  have h1 := polymerZ_sdiff_ratio_le incompat4D_refl incompat4D_symm (koteckyPreissDecayCond_polymersIn U hβ hHighT).toKoteckyPreissCond (surfNbhd_subset (polymersIn U) γ₀)
  exact h1.trans (Real.exp_le_exp.mpr ((Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by unfold b4D; linarith [Nat.cast_nonneg (α := ℝ) γ.plaqs.card])) (norm_nonneg _)).trans (sum_surfNbhd_polymersIn_le U γ₀ hβ hHighT)))

private lemma card_boundaryLinksZ4_rectPlaqAtZ4_le (v₀ : SiteZ4) (R T : ℕ) :
    (boundaryLinksZ4 (rectPlaqAtZ4 v₀ R T)).card ≤ 2 * (R + T) := by
  classical
  set rect := rectPlaqAtZ4 v₀ R T
  let B0 := (Finset.univ : Finset (Fin R)).image fun a => ((0 : Fin 4), rectSiteZ4 v₀ a.1 0)
  let B1 := (Finset.univ : Finset (Fin R)).image fun a => ((0 : Fin 4), rectSiteZ4 v₀ a.1 T)
  let L0 := (Finset.univ : Finset (Fin T)).image fun b => ((1 : Fin 4), rectSiteZ4 v₀ 0 b.1)
  let L1 := (Finset.univ : Finset (Fin T)).image fun b => ((1 : Fin 4), rectSiteZ4 v₀ R b.1)
  have hMk : ∀ (a b : ℕ), a < R → b < T → (⟨(0, 1), by decide⟩, rectSiteZ4 v₀ a b) ∈ rect := fun a b ha hb =>
    Finset.mem_image.mpr ⟨(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_univ _, rfl⟩
  have hStep0 : ∀ a b : ℕ, stepZ4 (rectSiteZ4 v₀ a b) 0 = rectSiteZ4 v₀ (a + 1) b := fun a b => by
    funext ρ; fin_cases ρ <;> simp [stepZ4, rectSiteZ4]; omega
  have hStep1 : ∀ a b : ℕ, stepZ4 (rectSiteZ4 v₀ a b) 1 = rectSiteZ4 v₀ a (b + 1) := fun a b => by
    funext ρ; fin_cases ρ <;> simp [stepZ4, rectSiteZ4]; omega
  have hSiteInj : ∀ {a₁ b₁ a₂ b₂ : ℕ}, rectSiteZ4 v₀ a₁ b₁ = rectSiteZ4 v₀ a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := fun h =>
    ⟨by have := congrFun h 0; simp [rectSiteZ4] at this; omega, by have := congrFun h 1; simp [rectSiteZ4] at this; omega⟩
  have hCancel : ∀ (e : LinkZ4) (p₁ p₂ : PlaqZ4), p₁ ∈ rect → p₂ ∈ rect → p₁ ≠ p₂ →
      (∀ p ∈ rect, e ∈ plaqEdgesZ4 p ↔ p = p₁ ∨ p = p₂) → boundaryZ4 rect e = 0 := fun e p₁ p₂ hp1 hp2 hne hIff => by
    rw [boundaryZ4, ← Finset.sum_filter]
    have hF : rect.filter (fun p => e ∈ plaqEdgesZ4 p) = {p₁, p₂} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hp, he⟩ => (hIff p hp).mp he, fun h => h.elim (fun h => h ▸ ⟨hp1, (hIff p₁ hp1).mpr (Or.inl rfl)⟩)
        (fun h => h ▸ ⟨hp2, (hIff p₂ hp2).mpr (Or.inr rfl)⟩)⟩
    rw [hF, Finset.sum_pair hne]; exact z2_add_self 1
  have hSub : boundaryLinksZ4 rect ⊆ (B0 ∪ B1) ∪ (L0 ∪ L1) := fun e he => by
    have h1 := mem_boundaryLinksZ4_iff.mp he
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1 with ⟨p, hp, hep⟩
    rcases Finset.mem_image.mp hp with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, _, rfl⟩
    simp only [plaqEdgesZ4, hStep0, hStep1, Finset.mem_insert, Finset.mem_singleton] at hep
    have hCase0 : ∀ (a' b' : ℕ), a' < R → b' ≤ T → e = ((0 : Fin 4), rectSiteZ4 v₀ a' b') → e ∈ (B0 ∪ B1) ∪ (L0 ∪ L1) := by
      intro a' b' ha' hb' heq; subst heq
      by_cases hb0 : b' = 0
      · subst hb0; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨a', ha'⟩, Finset.mem_univ _, rfl⟩))
      · by_cases hbT : b' = T
        · subst hbT; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨a', ha'⟩, Finset.mem_univ _, rfl⟩))
        · exfalso; refine one_ne_zero (h1.symm.trans (hCancel ((0 : Fin 4), rectSiteZ4 v₀ a' b')
            (⟨(0, 1), by decide⟩, rectSiteZ4 v₀ a' b') (⟨(0, 1), by decide⟩, rectSiteZ4 v₀ a' (b' - 1))
            (hMk a' b' ha' (by omega)) (hMk a' (b' - 1) ha' (by omega))
            (fun h => by have := (hSiteInj (congrArg Prod.snd h)).2; omega) fun q hq => ?_))
          rcases Finset.mem_image.mp hq with ⟨⟨⟨c, _⟩, ⟨d, _⟩⟩, _, rfl⟩
          simp only [plaqEdgesZ4, hStep0, hStep1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
            show (0 : Fin 4) ≠ 1 by decide, false_and, or_false, false_or, true_and]
          constructor
          · rintro (h | h)
            · rcases hSiteInj h.symm with ⟨rfl, rfl⟩; exact Or.inl rfl
            · rcases hSiteInj h.symm with ⟨rfl, hd'⟩; exact Or.inr (congrArg (rectSiteZ4 v₀ c) (by omega))
          · rintro (h | h)
            · rcases hSiteInj h with ⟨hc', hd'⟩; exact Or.inl (by rw [hc', hd'])
            · rcases hSiteInj h with ⟨hc', hd'⟩; exact Or.inr (by rw [hc', hd']; congr 1; omega)
    have hCase1 : ∀ (a' b' : ℕ), a' ≤ R → b' < T → e = ((1 : Fin 4), rectSiteZ4 v₀ a' b') → e ∈ (B0 ∪ B1) ∪ (L0 ∪ L1) := by
      intro a' b' ha' hb' heq; subst heq
      by_cases ha0 : a' = 0
      · subst ha0; exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨b', hb'⟩, Finset.mem_univ _, rfl⟩))
      · by_cases haR : a' = R
        · subst haR; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨b', hb'⟩, Finset.mem_univ _, rfl⟩))
        · exfalso; refine one_ne_zero (h1.symm.trans (hCancel ((1 : Fin 4), rectSiteZ4 v₀ a' b')
            (⟨(0, 1), by decide⟩, rectSiteZ4 v₀ a' b') (⟨(0, 1), by decide⟩, rectSiteZ4 v₀ (a' - 1) b')
            (hMk a' b' (by omega) hb') (hMk (a' - 1) b' (by omega) hb')
            (fun h => by have := (hSiteInj (congrArg Prod.snd h)).1; omega) fun q hq => ?_))
          rcases Finset.mem_image.mp hq with ⟨⟨⟨c, _⟩, ⟨d, _⟩⟩, _, rfl⟩
          simp only [plaqEdgesZ4, hStep0, hStep1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
            show (1 : Fin 4) ≠ 0 by decide, false_and, false_or, true_and]
          constructor
          · rintro (h | h)
            · rcases hSiteInj h.symm with ⟨hc', rfl⟩; exact Or.inr (congrArg (fun x => rectSiteZ4 v₀ x d) (by omega))
            · rcases hSiteInj h.symm with ⟨rfl, rfl⟩; exact Or.inl rfl
          · rintro (h | h)
            · rcases hSiteInj h with ⟨hc', hd'⟩; exact Or.inr (by rw [hc', hd'])
            · rcases hSiteInj h with ⟨hc', hd'⟩; exact Or.inl (by rw [hc', hd']; congr 1; omega)
    rcases hep with rfl | rfl | rfl | rfl
    · exact hCase0 a b ha (by omega) rfl
    · exact hCase1 (a + 1) b (by omega) hb rfl
    · exact hCase0 a (b + 1) ha (by omega) rfl
    · exact hCase1 a b (by omega) hb rfl
  have hB0 : B0.card ≤ R := (Finset.card_image_le).trans (by simp)
  have hB1 : B1.card ≤ R := (Finset.card_image_le).trans (by simp)
  have hL0 : L0.card ≤ T := (Finset.card_image_le).trans (by simp)
  have hL1 : L1.card ≤ T := (Finset.card_image_le).trans (by simp)
  have h1 := Finset.card_le_card hSub; have h2 := Finset.card_union_le (B0 ∪ B1) (L0 ∪ L1)
  have h3 := Finset.card_union_le B0 B1; have h4 := Finset.card_union_le L0 L1; omega

lemma card_boundaryConnectedSpansIn_le (U : Finset PlaqZ4) (v₀ : SiteZ4) (R T m : ℕ) :
    ((boundaryConnectedSpansIn U (rectPlaqAtZ4 v₀ R T)).filter (fun S => S.card = m)).card ≤ 2 ^ (12 * (R + T)) * (2 ^ 20) ^ m := by
  classical
  set rect := rectPlaqAtZ4 v₀ R T; set F := (boundaryLinksZ4 rect).biUnion incidentPlaqsZ4
  have hFcard : F.card ≤ 12 * (R + T) := calc
    F.card ≤ ∑ e ∈ boundaryLinksZ4 rect, (incidentPlaqsZ4 e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ boundaryLinksZ4 rect, 6 := Finset.sum_le_sum fun e _ => card_incidentPlaqsZ4_le_six e
    _ = (boundaryLinksZ4 rect).card * 6 := by simp
    _ ≤ 2 * (R + T) * 6 := Nat.mul_le_mul_right 6 (card_boundaryLinksZ4_rectPlaqAtZ4_le v₀ R T)
    _ = 12 * (R + T) := by ring
  have hSub : (boundaryConnectedSpansIn U rect).filter (fun S => S.card = m) ⊆ frontierClustersZ4 U F m := fun S hS => by
    rcases Finset.mem_filter.mp hS with ⟨hB, hCard⟩; rcases mem_boundaryConnectedSpansIn_iff.mp hB with ⟨⟨hSubU, _⟩, hConn⟩
    refine mem_frontierClustersZ4_iff.mpr ⟨hSubU, hCard, fun q hq => ?_⟩
    rcases hConn q hq with ⟨p, hp, ⟨e, heB, hep⟩, hPath⟩
    exact ⟨p, hp, Finset.mem_biUnion.mpr ⟨e, heB, mem_incidentPlaqsZ4_of_mem_edges hep⟩, hPath⟩
  exact (Finset.card_le_card hSub).trans ((card_frontierClustersZ4_le U m F).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hFcard)))

theorem spansIn_tail_sum_le (U : Finset PlaqZ4) (v₀ : SiteZ4) (R T d : ℕ)
    {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 46 * Real.tanh β < 1) :
    ∑ γ₀ ∈ (boundaryConnectedSpansIn U (rectPlaqAtZ4 v₀ R T)).filter (fun S => d ≤ S.card),
      ‖((Real.tanh β : ℂ) ^ γ₀.card) * (polymerZ incompat4D (z4D β) (polymersIn U \ surfNbhd (polymersIn U) γ₀) / polymerZ incompat4D (z4D β) (polymersIn U))‖ ≤
      (2 : ℝ) ^ (12 * (R + T)) / (1 - (2 : ℝ) ^ 20 * Real.exp 1 * Real.tanh β) * ((2 : ℝ) ^ 20 * Real.exp 1 * Real.tanh β) ^ d := by
  have ⟨h28, hq1, _⟩ := thermo_window_bounds hβ hHighT; set t := Real.tanh β; set q := (2 : ℝ) ^ 20 * Real.exp 1 * t
  have ht0 : 0 < t := tanh_pos_of_pos hβ; have hq0 : 0 ≤ q := by positivity
  set ℬ := (boundaryConnectedSpansIn U (rectPlaqAtZ4 v₀ R T)).filter (fun S => d ≤ S.card)
  have hEach : ∀ γ₀ ∈ ℬ, ‖((t : ℂ) ^ γ₀.card) * (polymerZ incompat4D (z4D β) (polymersIn U \ surfNbhd (polymersIn U) γ₀) / polymerZ incompat4D (z4D β) (polymersIn U))‖ ≤ (Real.exp 1 * t) ^ γ₀.card := fun γ₀ _ => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, mul_pow, ← Real.exp_nat_mul, mul_one, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (polymerZ_surfNbhd_ratio_le_in U γ₀ hβ.le h28) (pow_nonneg ht0.le _)
  have hGroup : (∑ γ₀ ∈ ℬ, (Real.exp 1 * t) ^ γ₀.card) = ∑ m ∈ Finset.Icc d U.card, ((ℬ.filter (fun S => S.card = m)).card : ℝ) * (Real.exp 1 * t) ^ m := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc d U.card)]
    · exact Finset.sum_congr rfl fun m _ => by rw [Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2], Finset.sum_const, nsmul_eq_mul]
    · intro S hS; exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hS).2, Finset.card_le_card (mem_boundaryConnectedSpansIn_iff.mp (Finset.mem_filter.mp hS).1).1.1⟩
  calc _ ≤ ∑ γ₀ ∈ ℬ, (Real.exp 1 * t) ^ γ₀.card := Finset.sum_le_sum hEach
    _ = ∑ m ∈ Finset.Icc d U.card, ((ℬ.filter (fun S => S.card = m)).card : ℝ) * (Real.exp 1 * t) ^ m := hGroup
    _ ≤ ∑ m ∈ Finset.Icc d U.card, (2 : ℝ) ^ (12 * (R + T)) * q ^ m := Finset.sum_le_sum fun m _ => by
        have hSub : ℬ.filter (fun S => S.card = m) ⊆ (boundaryConnectedSpansIn U (rectPlaqAtZ4 v₀ R T)).filter (fun S => S.card = m) :=
          fun S hS => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1, (Finset.mem_filter.mp hS).2⟩
        have hC : ((ℬ.filter (fun S => S.card = m)).card : ℝ) ≤ (2 : ℝ) ^ (12 * (R + T)) * ((2 : ℝ) ^ 20) ^ m := by
          exact_mod_cast (Finset.card_le_card hSub).trans (card_boundaryConnectedSpansIn_le U v₀ R T m)
        calc _ ≤ ((2 : ℝ) ^ (12 * (R + T)) * ((2 : ℝ) ^ 20) ^ m) * (Real.exp 1 * t) ^ m := mul_le_mul_of_nonneg_right hC (pow_nonneg (by positivity) m)
          _ = (2 : ℝ) ^ (12 * (R + T)) * q ^ m := by rw [mul_assoc, ← mul_pow]; simp only [q, mul_assoc]
    _ = (2 : ℝ) ^ (12 * (R + T)) * ∑ m ∈ Finset.Icc d U.card, q ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ (12 * (R + T)) * (q ^ d / (1 - q)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le hq0 hq1 d U.card) (by positivity)
    _ = (2 : ℝ) ^ (12 * (R + T)) / (1 - q) * q ^ d := by ring

end EverythingIsALie.LatticeGauge.Z2D4Bulk
