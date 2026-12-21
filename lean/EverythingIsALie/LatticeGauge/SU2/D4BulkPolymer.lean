/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SU2.D4CoupledAreaLaw
import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D4ThermodynamicAreaLaw

/-!
# Coupled 4D `SU(2)` Bulk Lattice Gauge Theory: Ambient `ℤ⁴` Polymers and Kotecký–Preiss Decay

Embeds coupled 4D non-Abelian `SU(2)` Wilson lattice gauge theory on arbitrary finite integer boxes
`[lo, lo + L] ⊂ ℤ⁴` with free boundary conditions into a single ambient `ℤ⁴` polymer type:
1. Arbitrary shifted integer boxes `BoxZ4`, centered cubes `centeredBox n` (`[-n, n]⁴`), coordinatewise
   box inclusion `BoxSubset`, shifted embeddings `embedSiteZ4`, `embedLinkZ4`, `embedPlaqZ4`, and
   configuration extension `extendBox`.
2. Common ambient polymer type `PolymerSU2Z4` (nonempty link-connected `Finset PlaqZ4`),
   box-independent finite-support Haar polymer activities `polymerActivityZ4`, and exact partition
   function identity `partitionFn4D_eq_polymerZ_z4`.
3. Volume-uniform two-weight Kotecký–Preiss decay `koteckyPreissDecayCond_su2_z4` with weights
   `a(γ) = |γ|` and `b(γ) = 2|γ|` (margin `δ = 1` per plaquette) whenever
   `84 · 2²⁰ · e³ · (e^{2β} - 1) ≤ 1` (in particular throughout the bulk strong-coupling window
   `2⁴⁵ · e⁵ · (e^{2β} - 1) < 1`).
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

/-! ### 1. Shifted `ℤ⁴` Boxes, Centered Cubes, and Ambient Embeddings -/

/-- Finite 4D integer box `[lo, lo + L] ⊂ ℤ⁴`. -/
structure BoxZ4 where
  lo : SiteZ4
  L : Fin 4 → ℕ

/-- Centered 4D cube `[-n, n]⁴ ⊂ ℤ⁴`. -/
def centeredBox (n : ℕ) : BoxZ4 := ⟨fun _ => -(n : ℤ), fun _ => 2 * n⟩

/-- Coordinatewise box inclusion `[lo₁, lo₁ + L₁] ⊆ [lo₂, lo₂ + L₂]`. -/
def BoxSubset (lo₁ : SiteZ4) (L₁ : Fin 4 → ℕ) (lo₂ : SiteZ4) (L₂ : Fin 4 → ℕ) : Prop :=
  ∀ ρ : Fin 4, lo₂ ρ ≤ lo₁ ρ ∧ lo₁ ρ + (L₁ ρ : ℤ) ≤ lo₂ ρ + (L₂ ρ : ℤ)

lemma boxSubset_refl (lo : SiteZ4) (L : Fin 4 → ℕ) : BoxSubset lo L lo L := fun _ => ⟨le_rfl, le_rfl⟩
lemma boxSubset_trans {lo₁ lo₂ lo₃ : SiteZ4} {L₁ L₂ L₃ : Fin 4 → ℕ}
    (h12 : BoxSubset lo₁ L₁ lo₂ L₂) (h23 : BoxSubset lo₂ L₂ lo₃ L₃) : BoxSubset lo₁ L₁ lo₃ L₃ :=
  fun ρ => ⟨(h23 ρ).1.trans (h12 ρ).1, (h12 ρ).2.trans (h23 ρ).2⟩
lemma centeredBox_subset {n m : ℕ} (hnm : n ≤ m) :
    BoxSubset (centeredBox n).lo (centeredBox n).L (centeredBox m).lo (centeredBox m).L :=
  fun _ => by simp only [centeredBox]; omega

def shiftSiteZ4 (w v : SiteZ4) : SiteZ4 := fun μ => v μ + w μ
def embedSiteZ4 {L : Fin 4 → ℕ} (lo : SiteZ4) (v : Site4D L) : SiteZ4 := fun μ => lo μ + ((v μ).1 : ℤ)

def embedLinkZ4 {L : Fin 4 → ℕ} (lo : SiteZ4) : Link4D L ↪ LinkZ4 :=
  ⟨fun e => (e.1, embedSiteZ4 lo e.2.1), fun ⟨μ₁, ⟨v₁, _⟩⟩ ⟨μ₂, ⟨v₂, _⟩⟩ h => by
    have hμ : μ₁ = μ₂ := congrArg Prod.fst h; subst hμ
    have hv : v₁ = v₂ := funext fun ρ => Fin.ext (by have := congrFun (congrArg Prod.snd h) ρ; simp only [embedSiteZ4] at this; omega)
    subst hv; rfl⟩

def embedPlaqZ4 {L : Fin 4 → ℕ} (lo : SiteZ4) : Plaq4D L ↪ PlaqZ4 :=
  ⟨fun p => (⟨(p.1, p.2.1), p.2.2.2.1⟩, embedSiteZ4 lo p.2.2.1),
   fun ⟨μ₁, ν₁, ⟨v₁, _, _, _⟩⟩ ⟨μ₂, ν₂, ⟨v₂, _, _, _⟩⟩ h => by
    have h1 := congrArg (fun p : PlaqZ4 => p.1.1.1) h; dsimp at h1; subst h1
    have h2 := congrArg (fun p : PlaqZ4 => p.1.1.2) h; dsimp at h2; subst h2
    have hv : v₁ = v₂ := funext fun ρ => Fin.ext (by have := congrFun (congrArg Prod.snd h) ρ; simp only [embedSiteZ4] at this; omega)
    subst hv; rfl⟩

@[simp] lemma embedLinkZ4_eq {L : Fin 4 → ℕ} (lo : SiteZ4) (e : Link4D L) :
    embedLinkZ4 lo e = (e.1, embedSiteZ4 lo e.2.1) := rfl
@[simp] lemma embedPlaqZ4_fst {L : Fin 4 → ℕ} (lo : SiteZ4) (p : Plaq4D L) :
    (embedPlaqZ4 lo p).1 = ⟨(p.1, p.2.1), p.2.2.2.1⟩ := rfl
@[simp] lemma embedPlaqZ4_snd {L : Fin 4 → ℕ} (lo : SiteZ4) (p : Plaq4D L) :
    (embedPlaqZ4 lo p).2 = embedSiteZ4 lo p.2.2.1 := rfl

lemma embedSiteZ4_injective {L : Fin 4 → ℕ} (lo : SiteZ4) : Function.Injective (embedSiteZ4 (L := L) lo) :=
  fun v₁ v₂ h => funext fun ρ => Fin.ext (by have := congrFun h ρ; simp only [embedSiteZ4] at this; omega)

lemma embedSiteZ4_stepSite {L : Fin 4 → ℕ} (lo : SiteZ4) (v : Site4D L) (α : Fin 4) (h : (v α).1 < L α) :
    embedSiteZ4 lo (stepSite v α h) = stepZ4 (embedSiteZ4 lo v) α := by
  funext ρ; by_cases hρ : ρ = α
  · subst hρ; simp [embedSiteZ4, stepSite, stepZ4]; ring
  · simp [embedSiteZ4, stepSite, stepZ4, hρ]

lemma embedPlaqZ4_edges {L : Fin 4 → ℕ} (lo : SiteZ4) (p : Plaq4D L) :
    plaqEdgesZ4 (embedPlaqZ4 lo p) = (plaq4DEdges p).map (embedLinkZ4 lo) := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; ext e; simp [plaqEdgesZ4, plaq4DEdges, embedSiteZ4_stepSite]

lemma plaqSharesEdge4D_iff_sharesLinkZ4 {L : Fin 4 → ℕ} (lo : SiteZ4) {p q : Plaq4D L} :
    plaqSharesEdge4D p q ↔ sharesLinkZ4 (embedPlaqZ4 lo p) (embedPlaqZ4 lo q) := by
  unfold plaqSharesEdge4D sharesLinkZ4; simp only [embedPlaqZ4_edges, Finset.mem_map]
  exact ⟨fun ⟨e, hp, hq⟩ => ⟨embedLinkZ4 lo e, ⟨e, hp, rfl⟩, ⟨e, hq, rfl⟩⟩,
    fun ⟨_, ⟨e₁, hp, rfl⟩, ⟨e₂, hq, hEq⟩⟩ => ⟨e₁, hp, (embedLinkZ4 lo).injective hEq ▸ hq⟩⟩

def boxPlaqsZ4 (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset PlaqZ4 := (Finset.univ : Finset (Plaq4D L)).map (embedPlaqZ4 lo)
lemma card_boxPlaqsZ4 (lo : SiteZ4) (L : Fin 4 → ℕ) : (boxPlaqsZ4 lo L).card = Fintype.card (Plaq4D L) := by simp [boxPlaqsZ4]

lemma mem_boxPlaqsZ4_iff {lo : SiteZ4} {L : Fin 4 → ℕ} {p : PlaqZ4} :
    p ∈ boxPlaqsZ4 lo L ↔
      (∀ ρ : Fin 4, lo ρ ≤ p.2 ρ) ∧ (∀ ρ : Fin 4, p.2 ρ ≤ lo ρ + (L ρ : ℤ)) ∧
        p.2 p.1.1.1 < lo p.1.1.1 + (L p.1.1.1 : ℤ) ∧ p.2 p.1.1.2 < lo p.1.1.2 + (L p.1.1.2 : ℤ) := by
  simp only [boxPlaqsZ4, Finset.mem_map, Finset.mem_univ, true_and]; constructor
  · rintro ⟨⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩, rfl⟩
    refine ⟨fun ρ => by simp [embedSiteZ4], fun ρ => by simp only [embedPlaqZ4_snd, embedSiteZ4]; have := (v ρ).2; omega,
      by simp only [embedPlaqZ4_fst, embedPlaqZ4_snd, embedSiteZ4]; omega,
      by simp only [embedPlaqZ4_fst, embedPlaqZ4_snd, embedSiteZ4]; omega⟩
  · rintro ⟨hlo, hhi, hμ, hν⟩; rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩; dsimp only at hlo hhi hμ hν
    refine ⟨⟨μ, ν, ⟨fun ρ => ⟨(v ρ - lo ρ).toNat, by have := hlo ρ; have := hhi ρ; omega⟩,
      hlt, by dsimp; have := hlo μ; omega, by dsimp; have := hlo ν; omega⟩⟩,
      Prod.ext (Subtype.ext rfl) (funext fun ρ => by simp [embedSiteZ4]; have := hlo ρ; omega)⟩

lemma boxPlaqsZ4_mono {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h : BoxSubset lo₁ L₁ lo₂ L₂) :
    boxPlaqsZ4 lo₁ L₁ ⊆ boxPlaqsZ4 lo₂ L₂ := fun _ hp => by
  rw [mem_boxPlaqsZ4_iff] at hp ⊢
  exact ⟨fun ρ => (h ρ).1.trans (hp.1 ρ), fun ρ => (hp.2.1 ρ).trans (h ρ).2,
    lt_of_lt_of_le hp.2.2.1 (h _).2, lt_of_lt_of_le hp.2.2.2 (h _).2⟩

/-- Extend a finite-box `SU(2)` configuration `U : Config4D L` to ambient `LinkZ4` by `1` outside `[lo, lo + L]`. -/
def extendBox {L : Fin 4 → ℕ} (lo : SiteZ4) (U : Config4D L) (e : LinkZ4) : CompactSU 2 := by
  classical exact if h : ∃ e4 : Link4D L, embedLinkZ4 lo e4 = e then U (Classical.choose h) else 1

lemma extendBox_embedLinkZ4 {L : Fin 4 → ℕ} (lo : SiteZ4) (U : Config4D L) (e4 : Link4D L) :
    extendBox lo U (embedLinkZ4 lo e4) = U e4 := by
  classical
  have h : ∃ e' : Link4D L, embedLinkZ4 lo e' = embedLinkZ4 lo e4 := ⟨e4, rfl⟩
  rw [extendBox, dif_pos h, (embedLinkZ4 lo).injective (Classical.choose_spec h)]

lemma exists_embedLinkZ4_iff {L : Fin 4 → ℕ} (lo : SiteZ4) (e : LinkZ4) :
    (∃ e4 : Link4D L, embedLinkZ4 lo e4 = e) ↔
      (∀ ρ : Fin 4, lo ρ ≤ e.2 ρ ∧ e.2 ρ ≤ lo ρ + (L ρ : ℤ)) ∧ e.2 e.1 < lo e.1 + (L e.1 : ℤ) := by
  constructor
  · rintro ⟨⟨μ, ⟨v, hμ⟩⟩, rfl⟩
    exact ⟨fun ρ => ⟨by simp [embedSiteZ4], by simp [embedSiteZ4]; have := (v ρ).2; omega⟩, by simp [embedSiteZ4]; omega⟩
  · rintro ⟨hB, hlt⟩; rcases e with ⟨μ, v⟩; dsimp only at hB hlt
    refine ⟨⟨μ, ⟨fun ρ => ⟨(v ρ - lo ρ).toNat, by have := (hB ρ).1; have := (hB ρ).2; omega⟩,
      by dsimp; have := (hB μ).1; omega⟩⟩, Prod.ext rfl (funext fun ρ => by simp [embedSiteZ4]; have := (hB ρ).1; omega)⟩

lemma extendBox_shift {L : Fin 4 → ℕ} (lo w : SiteZ4) (U : Config4D L) (e : LinkZ4) :
    extendBox (shiftSiteZ4 w lo) U (e.1, shiftSiteZ4 w e.2) = extendBox lo U e := by
  classical
  have hiff : (∃ e4 : Link4D L, embedLinkZ4 (shiftSiteZ4 w lo) e4 = (e.1, shiftSiteZ4 w e.2)) ↔
      (∃ e4 : Link4D L, embedLinkZ4 lo e4 = e) := by
    simp only [exists_embedLinkZ4_iff, shiftSiteZ4]; constructor <;> (intro h; refine ⟨fun ρ => ?_, ?_⟩ <;> [have := h.1 ρ; have := h.2] <;> omega)
  by_cases h : ∃ e4 : Link4D L, embedLinkZ4 lo e4 = e
  · rcases h with ⟨e4, rfl⟩
    have heq : ((embedLinkZ4 lo e4).1, shiftSiteZ4 w (embedLinkZ4 lo e4).2) = embedLinkZ4 (shiftSiteZ4 w lo) e4 :=
      Prod.ext rfl (funext fun ρ => by simp [shiftSiteZ4, embedSiteZ4]; ring)
    rw [heq, extendBox_embedLinkZ4, extendBox_embedLinkZ4]
  · rw [extendBox, dif_neg (fun h' => h (hiff.mp h')), extendBox, dif_neg h]

lemma continuous_extendBox_apply {L : Fin 4 → ℕ} (lo : SiteZ4) (e : LinkZ4) :
    Continuous (fun U : Config4D L => extendBox lo U e) := by
  classical unfold extendBox; split_ifs; exact continuous_apply _; exact continuous_const

/-! ### 2. Ambient `SU(2)` Polymers, Box-Independent Haar Activities, and KP Decay -/

/-- An ambient 4D `SU(2)` polymer: a nonempty link-connected finite set of plaquettes in `ℤ⁴`. -/
structure PolymerSU2Z4 where
  plaqs : Finset PlaqZ4
  nonempty : plaqs.Nonempty
  connected : IsLinkConnectedZ4 plaqs

@[ext] lemma PolymerSU2Z4.ext {γ₁ γ₂ : PolymerSU2Z4} (h : γ₁.plaqs = γ₂.plaqs) : γ₁ = γ₂ := by cases γ₁; cases γ₂; congr
instance instDecidableEqPolymerSU2Z4 : DecidableEq PolymerSU2Z4 := fun γ₁ γ₂ =>
  decidable_of_iff (γ₁.plaqs = γ₂.plaqs) ⟨PolymerSU2Z4.ext, congrArg PolymerSU2Z4.plaqs⟩

def incompatSU2Z4 (γ₁ γ₂ : PolymerSU2Z4) : Prop := ∃ p ∈ γ₁.plaqs, ∃ q ∈ γ₂.plaqs, sharesLinkZ4 p q
instance instDecidableRelIncompatSU2Z4 : DecidableRel incompatSU2Z4 := fun _ _ => by unfold incompatSU2Z4; infer_instance
lemma incompatSU2Z4_refl (γ : PolymerSU2Z4) : incompatSU2Z4 γ γ := let ⟨p, hp⟩ := γ.nonempty; ⟨p, hp, p, hp, sharesLinkZ4_refl p⟩
lemma incompatSU2Z4_symm (γ₁ γ₂ : PolymerSU2Z4) (h : incompatSU2Z4 γ₁ γ₂) : incompatSU2Z4 γ₂ γ₁ := let ⟨p, hp, q, hq, hs⟩ := h; ⟨q, hq, p, hp, sharesLinkZ4_symm hs⟩

def polymersSU2In (U : Finset PlaqZ4) : Finset PolymerSU2Z4 := by
  classical
  exact U.powerset.filterMap (fun S => if h : S.Nonempty ∧ IsLinkConnectedZ4 S then some ⟨S, h.1, h.2⟩ else none)
    (fun S₁ S₂ γ h₁ h₂ => by
      by_cases c1 : S₁.Nonempty ∧ IsLinkConnectedZ4 S₁ <;> by_cases c2 : S₂.Nonempty ∧ IsLinkConnectedZ4 S₂ <;> simp [c1, c2] at h₁ h₂
      exact (congrArg PolymerSU2Z4.plaqs h₁).trans (congrArg PolymerSU2Z4.plaqs h₂).symm)

lemma mem_polymersSU2In_iff {U : Finset PlaqZ4} {γ : PolymerSU2Z4} : γ ∈ polymersSU2In U ↔ γ.plaqs ⊆ U := by
  classical simp only [polymersSU2In, Finset.mem_filterMap, Finset.mem_powerset]; constructor
  · rintro ⟨S, hSU, hEq⟩; by_cases h : S.Nonempty ∧ IsLinkConnectedZ4 S
    · simp only [dif_pos h, Option.some.injEq] at hEq; rw [← hEq]; exact hSU
    · simp [dif_neg h] at hEq
  · intro hSub; exact ⟨γ.plaqs, hSub, by rw [dif_pos ⟨γ.nonempty, γ.connected⟩]⟩

def boxPolymersSU2 (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset PolymerSU2Z4 := polymersSU2In (boxPlaqsZ4 lo L)
lemma mem_boxPolymersSU2_iff {lo : SiteZ4} {L : Fin 4 → ℕ} {γ : PolymerSU2Z4} : γ ∈ boxPolymersSU2 lo L ↔ γ.plaqs ⊆ boxPlaqsZ4 lo L := mem_polymersSU2In_iff
lemma boxPolymersSU2_mono {lo₁ lo₂ : SiteZ4} {L₁ L₂ : Fin 4 → ℕ} (h : BoxSubset lo₁ L₁ lo₂ L₂) :
    boxPolymersSU2 lo₁ L₁ ⊆ boxPolymersSU2 lo₂ L₂ := fun _ hγ => mem_boxPolymersSU2_iff.mpr ((mem_boxPolymersSU2_iff.mp hγ).trans (boxPlaqsZ4_mono h))

def plaqSetEdgesZ4 (S : Finset PlaqZ4) : Finset LinkZ4 := S.biUnion plaqEdgesZ4
def extendByOne {E : Finset LinkZ4} (u : { e : LinkZ4 // e ∈ E } → CompactSU 2) (e : LinkZ4) : CompactSU 2 :=
  if h : e ∈ E then u ⟨e, h⟩ else 1

def plaqHolZ4 (U : LinkZ4 → CompactSU 2) (p : PlaqZ4) : CompactSU 2 :=
  U (p.1.1.1, p.2) * U (p.1.1.2, stepZ4 p.2 p.1.1.1) * (U (p.1.1.1, stepZ4 p.2 p.1.1.2))⁻¹ * (U (p.1.1.2, p.2))⁻¹

lemma plaqHolZ4_extendBox {L : Fin 4 → ℕ} (lo : SiteZ4) (U : Config4D L) (p : Plaq4D L) :
    plaqHolZ4 (extendBox lo U) (embedPlaqZ4 lo p) = plaqHol4D U p := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  have h1 : (μ, embedSiteZ4 lo v) = embedLinkZ4 lo ⟨μ, ⟨v, hμ⟩⟩ := rfl
  have h2 : (ν, stepZ4 (embedSiteZ4 lo v) μ) = embedLinkZ4 lo ⟨ν, ⟨stepSite v μ hμ, by simpa [stepSite, ne_of_gt hlt] using hν⟩⟩ :=
    Prod.ext rfl (embedSiteZ4_stepSite lo v μ hμ).symm
  have h3 : (μ, stepZ4 (embedSiteZ4 lo v) ν) = embedLinkZ4 lo ⟨μ, ⟨stepSite v ν hν, by simpa [stepSite, ne_of_lt hlt] using hμ⟩⟩ :=
    Prod.ext rfl (embedSiteZ4_stepSite lo v ν hν).symm
  have h4 : (ν, embedSiteZ4 lo v) = embedLinkZ4 lo ⟨ν, ⟨v, hν⟩⟩ := rfl
  simp only [plaqHolZ4, plaqHol4D, plaqEdge1, plaqEdge2, plaqEdge3, plaqEdge4, embedPlaqZ4_fst, embedPlaqZ4_snd,
    h1, h2, h3, h4, extendBox_embedLinkZ4]

lemma continuous_plaqHolZ4_extendBox {L : Fin 4 → ℕ} (lo : SiteZ4) (p : PlaqZ4) :
    Continuous (fun U : Config4D L => plaqHolZ4 (extendBox lo U) p) :=
  (((continuous_extendBox_apply lo _).mul (continuous_extendBox_apply lo _)).mul (continuous_extendBox_apply lo _).inv).mul
    (continuous_extendBox_apply lo _).inv

lemma continuous_plaqHolZ4_extend {E : Finset LinkZ4} {p : PlaqZ4} (hp : plaqEdgesZ4 p ⊆ E) :
    Continuous (fun u : { e : LinkZ4 // e ∈ E } → CompactSU 2 => plaqHolZ4 (extendByOne u) p) := by
  have hc : ∀ e ∈ plaqEdgesZ4 p, Continuous (fun u : { e : LinkZ4 // e ∈ E } → CompactSU 2 => extendByOne u e) := fun e he => by
    rw [show (fun u : { e : LinkZ4 // e ∈ E } → CompactSU 2 => extendByOne u e) = fun u => u ⟨e, hp he⟩ from funext fun _ => dif_pos (hp he)]
    exact continuous_apply _
  have hm : (p.1.1.1, p.2) ∈ plaqEdgesZ4 p ∧ (p.1.1.2, stepZ4 p.2 p.1.1.1) ∈ plaqEdgesZ4 p ∧
      (p.1.1.1, stepZ4 p.2 p.1.1.2) ∈ plaqEdgesZ4 p ∧ (p.1.1.2, p.2) ∈ plaqEdgesZ4 p := by simp [plaqEdgesZ4]
  exact (((hc _ hm.1).mul (hc _ hm.2.1)).mul (hc _ hm.2.2.1).inv).mul (hc _ hm.2.2.2).inv

/-- Box-independent ambient `SU(2)` polymer activity on `ℤ⁴`. -/
def polymerActivityZ4 (β : ℝ) (S : Finset PlaqZ4) : ℝ :=
  ∫ u : { e : LinkZ4 // e ∈ plaqSetEdgesZ4 S } → CompactSU 2,
    (∏ p ∈ S, plaqPerturb β (plaqHolZ4 (extendByOne u) p)) ∂(Measure.pi fun _ => su2HaarMeasure)
def polymerActivitySU2Z4C (β : ℝ) (γ : PolymerSU2Z4) : ℂ := (polymerActivityZ4 β γ.plaqs : ℂ)

lemma integrable_of_continuous_finsetLinks {E : Finset LinkZ4} {f : ({ e : LinkZ4 // e ∈ E } → CompactSU 2) → ℝ} (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : { e : LinkZ4 // e ∈ E } => su2HaarMeasure) := by
  have : SecondCountableTopology (CompactSU 2) := secondCountable_compactSU2
  have : BorelSpace ({ e : LinkZ4 // e ∈ E } → CompactSU 2) := Pi.borelSpace
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem abs_polymerActivityZ4_le {β : ℝ} (hβ : 0 ≤ β) (S : Finset PlaqZ4) :
    |polymerActivityZ4 β S| ≤ (Real.exp (2 * β) - 1) ^ S.card := by
  have hint := integrable_of_continuous_finsetLinks (E := plaqSetEdgesZ4 S)
    (continuous_finsetProd S fun p hp => (continuous_plaqPerturb β).comp (continuous_plaqHolZ4_extend (Finset.subset_biUnion_of_mem plaqEdgesZ4 hp)))
  calc |polymerActivityZ4 β S|
      = ‖∫ u, (∏ p ∈ S, plaqPerturb β (plaqHolZ4 (extendByOne u) p)) ∂(Measure.pi fun _ => su2HaarMeasure)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u, ‖∏ p ∈ S, plaqPerturb β (plaqHolZ4 (extendByOne u) p)‖ ∂(Measure.pi fun _ => su2HaarMeasure) := norm_integral_le_integral_norm _
    _ ≤ ∫ _u, (Real.exp (2 * β) - 1) ^ S.card ∂(Measure.pi fun _ => su2HaarMeasure) :=
        integral_mono hint.norm (integrable_const _) fun u => by
          rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_const]
          exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => abs_plaqPerturb_le_exp_two_mul_sub_one hβ _
    _ = (Real.exp (2 * β) - 1) ^ S.card := by simp

private def piCongrMeasEquiv {α β : Type*} (φ : α ≃ β) : (α → CompactSU 2) ≃ᵐ (β → CompactSU 2) where
  toFun u b := u (φ.symm b); invFun v a := v (φ a)
  left_inv u := funext fun a => by simp
  right_inv v := funext fun b => by simp
  measurable_toFun := measurable_pi_lambda _ fun b => measurable_pi_apply (φ.symm b)
  measurable_invFun := measurable_pi_lambda _ fun a => measurable_pi_apply (φ a)

private lemma measurePreserving_piCongr {α β : Type*} [Fintype α] [Fintype β] (φ : α ≃ β) :
    MeasurePreserving (piCongrMeasEquiv φ).symm (Measure.pi fun _ : β => su2HaarMeasure) (Measure.pi fun _ : α => su2HaarMeasure) := by
  refine ⟨(piCongrMeasEquiv φ).symm.measurable, ?_⟩; symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (piCongrMeasEquiv φ).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (piCongrMeasEquiv φ).symm ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun b => s (φ.symm b)) := by
    ext v; simp only [Set.mem_preimage, Set.mem_univ_pi, piCongrMeasEquiv]
    exact ⟨fun h b => by simpa using h (φ.symm b), fun h a => by simpa using h (φ a)⟩
  rw [hpre, Measure.pi_pi]
  exact (Fintype.prod_equiv φ (fun a => su2HaarMeasure (s a)) (fun b => su2HaarMeasure (s (φ.symm b))) fun a => by simp).symm

/-- Bridge from `Config4D L` to the ambient finite-support product Haar integral over `E ⊆ range(embedLinkZ4 lo)`. -/
lemma integral_config4D_extendBox_eq_finsetLinkZ4 {L : Fin 4 → ℕ} (lo : SiteZ4) (E : Finset LinkZ4)
    (hE : ∀ e ∈ E, ∃ e4 : Link4D L, embedLinkZ4 lo e4 = e)
    (F : (LinkZ4 → CompactSU 2) → ℝ) (hDep : ∀ U V : LinkZ4 → CompactSU 2, (∀ e ∈ E, U e = V e) → F U = F V) :
    ∫ U, F (extendBox lo U) ∂(μConfig4D L) =
      ∫ u : { e : LinkZ4 // e ∈ E } → CompactSU 2, F (extendByOne u) ∂(Measure.pi fun _ => su2HaarMeasure) := by
  classical
  let p : Link4D L → Prop := fun l => embedLinkZ4 lo l ∈ E
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => CompactSU 2) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => su2HaarMeasure) p
  let φ : { l : Link4D L // p l } ≃ { e : LinkZ4 // e ∈ E } :=
    { toFun := fun l => ⟨embedLinkZ4 lo l.1, l.2⟩
      invFun := fun x => ⟨Classical.choose (hE x.1 x.2), by change embedLinkZ4 lo (Classical.choose (hE x.1 x.2)) ∈ E; rw [Classical.choose_spec (hE x.1 x.2)]; exact x.2⟩
      left_inv := fun ⟨l, hl⟩ => Subtype.ext ((embedLinkZ4 lo).injective (Classical.choose_spec (hE (embedLinkZ4 lo l) hl)))
      right_inv := fun ⟨x, hx⟩ => Subtype.ext (Classical.choose_spec (hE x hx)) }
  let f₁ : ({ l : Link4D L // p l } → CompactSU 2) → ℝ := fun u => F (extendByOne (piCongrMeasEquiv φ u))
  have hf_eq : ∀ U : Config4D L, F (extendBox lo U) = f₁ (eSplit U).1 := fun U =>
    hDep _ _ fun e he => by
      rcases hE e he with ⟨l, rfl⟩
      rw [extendBox_embedLinkZ4, extendByOne, dif_pos he]
      change U l = (eSplit U).1 (φ.symm ⟨embedLinkZ4 lo l, he⟩)
      have hφ : φ.symm ⟨embedLinkZ4 lo l, he⟩ = ⟨l, he⟩ := φ.symm_apply_apply ⟨l, he⟩
      rw [hφ]; rfl
  have h1 : ∫ U, F (extendBox lo U) ∂(μConfig4D L) =
      ∫ z, f₁ z.1 * (fun _ => (1 : ℝ)) z.2 ∂((Measure.pi fun _ : { i : Link4D L // p i } => su2HaarMeasure).prod
        (Measure.pi fun _ : { i : Link4D L // ¬ p i } => su2HaarMeasure)) := by
    rw [← hmp.integral_comp' (g := fun z => f₁ z.1 * (fun _ => (1 : ℝ)) z.2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [hf_eq U, mul_one])
  rw [h1, integral_prod_mul f₁ (fun _ => (1 : ℝ)), integral_const]; simp only [probReal_univ, one_smul, mul_one]
  have hmp2 := measurePreserving_piCongr φ
  rw [← hmp2.integral_comp' (g := f₁)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => by simp [f₁, piCongrMeasEquiv])

lemma polymerActivity4D_eq_polymerActivityZ4 {L : Fin 4 → ℕ} (lo : SiteZ4) (β : ℝ) (S : Finset (Plaq4D L)) :
    polymerActivity4D β S = polymerActivityZ4 β (S.map (embedPlaqZ4 lo)) := by
  have hEqU : ∀ U : Config4D L, (∏ p ∈ S, plaqPerturb β (plaqHol4D U p)) =
      ∏ p ∈ S.map (embedPlaqZ4 lo), plaqPerturb β (plaqHolZ4 (extendBox lo U) p) := fun U => by
    rw [Finset.prod_map]; exact Finset.prod_congr rfl fun p _ => congrArg (plaqPerturb β) (plaqHolZ4_extendBox lo U p).symm
  unfold polymerActivity4D polymerActivityZ4; simp_rw [hEqU]
  refine integral_config4D_extendBox_eq_finsetLinkZ4 lo (plaqSetEdgesZ4 (S.map (embedPlaqZ4 lo))) ?_
    (fun U => ∏ p ∈ S.map (embedPlaqZ4 lo), plaqPerturb β (plaqHolZ4 U p)) ?_
  · intro e he; rcases Finset.mem_biUnion.mp he with ⟨_, hp, hep⟩
    rcases Finset.mem_map.mp hp with ⟨p, _, rfl⟩; rw [embedPlaqZ4_edges, Finset.mem_map] at hep
    rcases hep with ⟨e4, _, rfl⟩; exact ⟨e4, rfl⟩
  · intro U V hUV; refine Finset.prod_congr rfl fun p hp => congrArg (plaqPerturb β) ?_
    have hm : (p.1.1.1, p.2) ∈ plaqEdgesZ4 p ∧ (p.1.1.2, stepZ4 p.2 p.1.1.1) ∈ plaqEdgesZ4 p ∧
        (p.1.1.1, stepZ4 p.2 p.1.1.2) ∈ plaqEdgesZ4 p ∧ (p.1.1.2, p.2) ∈ plaqEdgesZ4 p := by simp [plaqEdgesZ4]
    have hE : ∀ e ∈ plaqEdgesZ4 p, U e = V e := fun e he => hUV e (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)
    simp only [plaqHolZ4, hE _ hm.1, hE _ hm.2.1, hE _ hm.2.2.1, hE _ hm.2.2.2]

/-- Single-plaquette polymer activity vanishes identically by dangling-link Haar integration. -/
lemma polymerActivityZ4_singleton (β : ℝ) (p : PlaqZ4) : polymerActivityZ4 β {p} = 0 := by
  let L : Fin 4 → ℕ := fun _ => 1
  have hpMem : p ∈ boxPlaqsZ4 p.2 L := mem_boxPlaqsZ4_iff.mpr ⟨fun _ => le_rfl,
    fun _ => by simp [L], by simp [L], by simp [L]⟩
  rcases Finset.mem_map.mp hpMem with ⟨p4, _, hpEq⟩
  have hMap : ({p4} : Finset (Plaq4D L)).map (embedPlaqZ4 p.2) = {p} := by simp [hpEq]
  rw [← hMap, ← polymerActivity4D_eq_polymerActivityZ4 p.2 β {p4}, polymerActivity4D]
  exact integral_prod_plaqPerturb_eq_zero_of_dangling β {p4} (Finset.mem_singleton_self p4)
    (by rw [plaq4DEdges_eq_four]; simp : plaqEdge1 p4 ∈ plaq4DEdges p4) (fun q hq _ => Finset.mem_singleton.mp hq)

/-! ### 3. Two-Weight Kotecký–Preiss Decay & Exact Partition Function Identity -/

/-- Kotecký–Preiss weights `a(γ) = |γ|` and `b(γ) = 2 |γ|` (decay margin `δ = 1` per plaquette). -/
def aSU2 (γ : PolymerSU2Z4) : ℝ := (γ.plaqs.card : ℝ)
def bSU2 (γ : PolymerSU2Z4) : ℝ := 2 * (γ.plaqs.card : ℝ)

def plaqTouchingPolymersSU2 (Λ : Finset PolymerSU2Z4) (p₀ : PlaqZ4) : Finset PolymerSU2Z4 :=
  Λ.filter (fun γ => ∃ q ∈ γ.plaqs, sharesLinkZ4 p₀ q)

lemma card_plaqTouchingPolymersSU2_of_card_le (U : Finset PlaqZ4) (p₀ : PlaqZ4) (m : ℕ) :
    ((plaqTouchingPolymersSU2 (polymersSU2In U) p₀).filter (fun γ => γ.plaqs.card = m)).card ≤ 42 * (2 ^ 20) ^ m := by
  classical
  let R := insert p₀ (plaqNeighborsZ4 p₀)
  have hRcard : R.card ≤ 21 := (Finset.card_insert_le p₀ _).trans (by have := card_plaqNeighborsZ4_le_twenty p₀; omega)
  have hMaps : ∀ γ ∈ (plaqTouchingPolymersSU2 (polymersSU2In U) p₀).filter (fun γ => γ.plaqs.card = m),
      γ.plaqs ∈ R.biUnion (fun p => frontierClustersZ4 U {p} m) := fun γ hγ => by
    rcases Finset.mem_filter.mp hγ with ⟨hT, hCard⟩; rcases Finset.mem_filter.mp hT with ⟨hIn, q, hqγ, hSh⟩
    have hqR : q ∈ R := if hqp : q = p₀ then hqp ▸ Finset.mem_insert_self _ _ else Finset.mem_insert_of_mem (mem_plaqNeighborsZ4_iff.mpr ⟨hqp, hSh⟩)
    exact Finset.mem_biUnion.mpr ⟨q, hqR, mem_frontierClustersZ4_iff.mpr ⟨mem_polymersSU2In_iff.mp hIn, hCard, fun r hr => ⟨q, hqγ, Finset.mem_singleton_self q, γ.connected q hqγ r hr⟩⟩⟩
  calc ((plaqTouchingPolymersSU2 (polymersSU2In U) p₀).filter (fun γ => γ.plaqs.card = m)).card
      ≤ (R.biUnion (fun p => frontierClustersZ4 U {p} m)).card := Finset.card_le_card_of_injOn PolymerSU2Z4.plaqs hMaps (fun _ _ _ _ h => PolymerSU2Z4.ext h)
    _ ≤ ∑ p ∈ R, (frontierClustersZ4 U {p} m).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ R, 2 * (2 ^ 20) ^ m := Finset.sum_le_sum fun p _ => by simpa using card_frontierClustersZ4_le U m {p}
    _ ≤ 21 * (2 * (2 ^ 20) ^ m) := by simp only [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hRcard
    _ = 42 * (2 ^ 20) ^ m := by ring

theorem sum_plaqTouchingPolymersSU2_le (U : Finset PlaqZ4) (p₀ : PlaqZ4) {β : ℝ} (hβ : 0 ≤ β)
    (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) :
    ∑ γ ∈ plaqTouchingPolymersSU2 (polymersSU2In U) p₀, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ + bSU2 γ) ≤
      84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) := by
  classical
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  set q : ℝ := (2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1); have hq0 : 0 ≤ q := by positivity
  have hTerm : ∀ γ : PolymerSU2Z4, ‖polymerActivitySU2Z4C β γ‖ * Real.exp (aSU2 γ + bSU2 γ) ≤ (Real.exp 3 * (Real.exp (2 * β) - 1)) ^ γ.plaqs.card := fun γ => by
    rw [polymerActivitySU2Z4C, Complex.norm_real, Real.norm_eq_abs, aSU2, bSU2,
      show (γ.plaqs.card : ℝ) + 2 * (γ.plaqs.card : ℝ) = (γ.plaqs.card : ℝ) * 3 by ring, Real.exp_nat_mul, mul_comm (Real.exp 3), mul_pow]
    exact mul_le_mul_of_nonneg_right (abs_polymerActivityZ4_le hβ γ.plaqs) (pow_nonneg (Real.exp_nonneg 3) _)
  have hGroup : ∑ γ ∈ plaqTouchingPolymersSU2 (polymersSU2In U) p₀, (Real.exp 3 * (Real.exp (2 * β) - 1)) ^ γ.plaqs.card =
      ∑ m ∈ Finset.Icc 1 U.card, (((plaqTouchingPolymersSU2 (polymersSU2In U) p₀).filter (fun γ => γ.plaqs.card = m)).card : ℝ) *
        (Real.exp 3 * (Real.exp (2 * β) - 1)) ^ m := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : PolymerSU2Z4 => γ.plaqs.card) (t := Finset.Icc 1 U.card)]
    · exact Finset.sum_congr rfl fun m _ => by rw [Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2], Finset.sum_const, nsmul_eq_mul]
    · intro γ hγ; exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr γ.nonempty, Finset.card_le_card (mem_polymersSU2In_iff.mp (Finset.mem_filter.mp hγ).1)⟩
  calc _ ≤ ∑ γ ∈ plaqTouchingPolymersSU2 (polymersSU2In U) p₀, (Real.exp 3 * (Real.exp (2 * β) - 1)) ^ γ.plaqs.card := Finset.sum_le_sum fun γ _ => hTerm γ
    _ = ∑ m ∈ Finset.Icc 1 U.card, (((plaqTouchingPolymersSU2 (polymersSU2In U) p₀).filter (fun γ => γ.plaqs.card = m)).card : ℝ) *
          (Real.exp 3 * (Real.exp (2 * β) - 1)) ^ m := hGroup
    _ ≤ ∑ m ∈ Finset.Icc 1 U.card, 42 * q ^ m := Finset.sum_le_sum fun m _ => by
        have hC : (((plaqTouchingPolymersSU2 (polymersSU2In U) p₀).filter (fun γ => γ.plaqs.card = m)).card : ℝ) ≤ 42 * ((2 : ℝ) ^ 20) ^ m := by
          exact_mod_cast card_plaqTouchingPolymersSU2_of_card_le U p₀ m
        exact (mul_le_mul_of_nonneg_right hC (pow_nonneg (by positivity) m)).trans_eq (by rw [mul_assoc, ← mul_pow]; simp only [q, mul_assoc])
    _ = 42 * ∑ m ∈ Finset.Icc 1 U.card, q ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ 42 * (q ^ 1 / (1 - q)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le hq0 (by linarith) 1 U.card) (by norm_num)
    _ ≤ 84 * q := by rw [pow_one, mul_div_assoc', div_le_iff₀ (by linarith : 0 < 1 - q)]; nlinarith

/-- **Volume-Uniform Two-Weight Kotecký–Preiss Decay Condition** for coupled 4D `SU(2)` on any finite `U ⊆ PlaqZ4`. -/
theorem koteckyPreissDecayCond_su2_z4 (U : Finset PlaqZ4) {β : ℝ} (hβ : 0 ≤ β)
    (hSmall3 : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) :
    KoteckyPreissDecayCond incompatSU2Z4 (polymerActivitySU2Z4C β) aSU2 bSU2 (polymersSU2In U) := by
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => by unfold bSU2; positivity, fun γ _ => ?_⟩
  have hSub : closedNbhd incompatSU2Z4 (polymersSU2In U) γ ⊆ γ.plaqs.biUnion (fun p₀ => plaqTouchingPolymersSU2 (polymersSU2In U) p₀) := fun γ' hγ' => by
    rcases Finset.mem_filter.mp hγ' with ⟨hBox, p₀, hp₀, q, hq, hSh⟩
    exact Finset.mem_biUnion.mpr ⟨p₀, hp₀, Finset.mem_filter.mpr ⟨hBox, q, hq, hSh⟩⟩
  calc ∑ γ' ∈ closedNbhd incompatSU2Z4 (polymersSU2In U) γ, ‖polymerActivitySU2Z4C β γ'‖ * Real.exp (aSU2 γ' + bSU2 γ')
      ≤ ∑ γ' ∈ γ.plaqs.biUnion (fun p₀ => plaqTouchingPolymersSU2 (polymersSU2In U) p₀), ‖polymerActivitySU2Z4C β γ'‖ * Real.exp (aSU2 γ' + bSU2 γ') :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p₀ ∈ γ.plaqs, ∑ γ' ∈ plaqTouchingPolymersSU2 (polymersSU2In U) p₀, ‖polymerActivitySU2Z4C β γ'‖ * Real.exp (aSU2 γ' + bSU2 γ') :=
        SU2D4Coupled.sum_biUnion_le_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ _p₀ ∈ γ.plaqs, (1 : ℝ) := Finset.sum_le_sum fun p₀ _ => (sum_plaqTouchingPolymersSU2_le U p₀ hβ hSmall3).trans hSmall3
    _ = aSU2 γ := by simp [aSU2]

lemma integral_prod_plaqPerturb_z4 {L : Fin 4 → ℕ} (lo : SiteZ4) (β : ℝ) {Γ : Finset PolymerSU2Z4}
    (hSub : Γ ⊆ boxPolymersSU2 lo L) (hComp : IsCompatible incompatSU2Z4 Γ) :
    ∫ U, (∏ p ∈ Γ.biUnion PolymerSU2Z4.plaqs, plaqPerturb β (plaqHolZ4 (extendBox lo U) p)) ∂(μConfig4D L) =
      ∏ γ ∈ Γ, polymerActivityZ4 β γ.plaqs := by
  classical
  have hDisjP : (Γ : Set PolymerSU2Z4).PairwiseDisjoint PolymerSU2Z4.plaqs := fun γ₁ h₁ γ₂ h₂ hne =>
    Finset.disjoint_left.mpr fun p hp1 hp2 => hComp γ₁ h₁ γ₂ h₂ hne ⟨p, hp1, p, hp2, sharesLinkZ4_refl p⟩
  let pull : Finset PlaqZ4 → Finset (Plaq4D L) := fun S => Finset.univ.filter (fun p => embedPlaqZ4 lo p ∈ S)
  have hPullMap : ∀ {S : Finset PlaqZ4}, S ⊆ boxPlaqsZ4 lo L → (pull S).map (embedPlaqZ4 lo) = S := fun {S} hS => by
    ext q; simp only [pull, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, hp, hEq⟩ => hEq ▸ hp, fun hq => by rcases Finset.mem_map.mp (hS hq) with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩
  have hDisjE : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → Disjoint (plaqSetEdges (pull γ₁.plaqs)) (plaqSetEdges (pull γ₂.plaqs)) := fun γ₁ h₁ γ₂ h₂ hne =>
    Finset.disjoint_left.mpr fun e he1 he2 => by
      rcases Finset.mem_biUnion.mp he1 with ⟨p, hp, hep⟩; rcases Finset.mem_biUnion.mp he2 with ⟨q, hq, heq⟩
      exact hComp γ₁ h₁ γ₂ h₂ hne ⟨embedPlaqZ4 lo p, (Finset.mem_filter.mp hp).2, embedPlaqZ4 lo q, (Finset.mem_filter.mp hq).2,
        (plaqSharesEdge4D_iff_sharesLinkZ4 lo).mp ⟨e, hep, heq⟩⟩
  simp_rw [Finset.prod_biUnion hDisjP]
  rw [integral_prod_of_pairwise_disjoint_linkDeps Γ (fun γ => plaqSetEdges (pull γ.plaqs))
    (fun γ U => ∏ p ∈ γ.plaqs, plaqPerturb β (plaqHolZ4 (extendBox lo U) p))
    (fun γ hγ U V hUV => by
      rw [← hPullMap (mem_boxPolymersSU2_iff.mp (hSub hγ)), Finset.prod_map, Finset.prod_map]
      exact Finset.prod_congr rfl fun p hp => by
        rw [plaqHolZ4_extendBox, plaqHolZ4_extendBox]
        exact congrArg (plaqPerturb β) (plaqHol4D_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))) hDisjE]
  refine Finset.prod_congr rfl fun γ hγ => ?_
  have hM := hPullMap (mem_boxPolymersSU2_iff.mp (hSub hγ))
  have hEq : (∫ U, (∏ p ∈ γ.plaqs, plaqPerturb β (plaqHolZ4 (extendBox lo U) p)) ∂(μConfig4D L)) = polymerActivity4D β (pull γ.plaqs) := by
    unfold polymerActivity4D
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; conv_lhs => rw [← hM]
    rw [Finset.prod_map]; exact Finset.prod_congr rfl fun p _ => congrArg (plaqPerturb β) (plaqHolZ4_extendBox lo U p)
  exact hEq.trans ((polymerActivity4D_eq_polymerActivityZ4 lo β (pull γ.plaqs)).trans (congrArg _ hM))

lemma componentsZ4_bij (U : Finset PlaqZ4) :
    ∃ (toΓ : Finset PlaqZ4 → Finset PolymerSU2Z4),
      (∀ S ∈ U.powerset, toΓ S ∈ (polymersSU2In U).powerset.filter (IsCompatible incompatSU2Z4)) ∧
      (∀ S ∈ U.powerset, (toΓ S).biUnion PolymerSU2Z4.plaqs = S) ∧
      (∀ Γ ∈ (polymersSU2In U).powerset.filter (IsCompatible incompatSU2Z4), toΓ (Γ.biUnion PolymerSU2Z4.plaqs) = Γ) := by
  classical
  let comp (S : Finset PlaqZ4) (p : PlaqZ4) : Finset PlaqZ4 := S.filter (fun q => Relation.ReflTransGen (adjInZ4 S) p q)
  have hCompConn : ∀ (S : Finset PlaqZ4) (p : PlaqZ4), IsLinkConnectedZ4 (comp S p) := fun S p a ha b hb => by
    have hLift : ∀ {x y}, x ∈ comp S p → Relation.ReflTransGen (adjInZ4 S) x y → Relation.ReflTransGen (adjInZ4 (comp S p)) x y := by
      intro x y hx hxy; induction hxy with
      | refl => exact .refl
      | @tail u v huv hstep ih =>
        exact ih.tail ⟨Finset.mem_filter.mpr ⟨hstep.1, (Finset.mem_filter.mp hx).2.trans huv⟩,
          Finset.mem_filter.mpr ⟨hstep.2.1, (Finset.mem_filter.mp hx).2.trans (huv.tail hstep)⟩, hstep.2.2⟩
    exact hLift ha ((reach_symm (Finset.mem_filter.mp ha).2).trans (Finset.mem_filter.mp hb).2)
  let mkP (S : Finset PlaqZ4) (x : { p : PlaqZ4 // p ∈ S }) : PolymerSU2Z4 :=
    ⟨comp S x.1, ⟨x.1, Finset.mem_filter.mpr ⟨x.2, .refl⟩⟩, hCompConn S x.1⟩
  let toΓ (S : Finset PlaqZ4) : Finset PolymerSU2Z4 := S.attach.image (mkP S)
  refine ⟨toΓ, fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => ?_, fun γ₁ h₁ γ₂ h₂ hne hInc => ?_⟩,
    fun S _ => ?_, fun Γ hΓ => ?_⟩
  · rcases Finset.mem_image.mp hγ with ⟨⟨p, _⟩, _, rfl⟩
    exact mem_polymersSU2In_iff.mpr ((Finset.filter_subset _ S).trans (Finset.mem_powerset.mp hS))
  · rcases Finset.mem_image.mp h₁ with ⟨⟨p₁, _⟩, _, rfl⟩; rcases Finset.mem_image.mp h₂ with ⟨⟨p₂, _⟩, _, rfl⟩
    rcases hInc with ⟨a, ha, b, hb, hs⟩
    have hp12 : Relation.ReflTransGen (adjInZ4 S) p₁ p₂ :=
      ((Finset.mem_filter.mp ha).2.tail ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1, hs⟩).trans (reach_symm (Finset.mem_filter.mp hb).2)
    exact hne (PolymerSU2Z4.ext (by ext q; simp only [mkP, comp, Finset.mem_filter]; exact ⟨fun ⟨hq, h⟩ => ⟨hq, (reach_symm hp12).trans h⟩, fun ⟨hq, h⟩ => ⟨hq, hp12.trans h⟩⟩))
  · ext q; simp only [toΓ, mkP, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨_, ⟨p, _, rfl⟩, hq⟩ => (Finset.mem_filter.mp hq).1, fun hq => ⟨_, ⟨q, hq, rfl⟩, Finset.mem_filter.mpr ⟨hq, .refl⟩⟩⟩
  · rcases Finset.mem_filter.mp hΓ with ⟨hSub, hComp⟩; rw [Finset.mem_powerset] at hSub; set S := Γ.biUnion PolymerSU2Z4.plaqs
    have hStep : ∀ {γ}, γ ∈ Γ → ∀ {a b}, a ∈ γ.plaqs → Relation.ReflTransGen (adjInZ4 S) a b → b ∈ γ.plaqs := fun {γ} hγ {a b} ha hab => by
      induction hab with
      | refl => exact ha
      | @tail x y _ hxy ih =>
        rcases Finset.mem_biUnion.mp hxy.2.1 with ⟨γ', hγ', hyγ'⟩
        by_cases hEq : γ = γ'; (exact hEq ▸ hyγ'); exact absurd ⟨x, ih, y, hyγ', hxy.2.2⟩ (hComp γ hγ γ' hγ' hEq)
    have hCEq : ∀ {γ}, γ ∈ Γ → ∀ p ∈ γ.plaqs, comp S p = γ.plaqs := fun {γ} hγ p hp => by
      ext q; simp only [comp, Finset.mem_filter]; refine ⟨fun ⟨_, h⟩ => hStep hγ hp h, fun hq => ⟨Finset.mem_biUnion.mpr ⟨γ, hγ, hq⟩, ?_⟩⟩
      have hL : ∀ {b}, Relation.ReflTransGen (adjInZ4 γ.plaqs) p b → Relation.ReflTransGen (adjInZ4 S) p b := by
        intro b hP; induction hP with | refl => exact .refl | @tail x y _ hxy ih => exact ih.tail ⟨Finset.mem_biUnion.mpr ⟨γ, hγ, hxy.1⟩, Finset.mem_biUnion.mpr ⟨γ, hγ, hxy.2.1⟩, hxy.2.2⟩
      exact hL (γ.connected p hp q hq)
    ext γ; simp only [toΓ, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]; constructor
    · rintro ⟨p, hpS, rfl⟩; rcases Finset.mem_biUnion.mp hpS with ⟨γ', hγ', hpγ'⟩
      have hEq : mkP S ⟨p, hpS⟩ = γ' := PolymerSU2Z4.ext (hCEq hγ' p hpγ')
      exact hEq ▸ hγ'
    · intro hγ; obtain ⟨p, hp⟩ := γ.nonempty
      have hpS : p ∈ S := Finset.mem_biUnion.mpr ⟨γ, hγ, hp⟩
      exact ⟨p, hpS, PolymerSU2Z4.ext (hCEq hγ p hp)⟩

theorem partitionFn4D_eq_polymerZ_z4 (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ) :
    (SU2D4Coupled.partitionFn4D L β : ℂ) = ((plaqCharCoeff 0 β : ℝ) : ℂ) ^ (boxPlaqsZ4 lo L).card *
      polymerZ incompatSU2Z4 (polymerActivitySU2Z4C β) (boxPolymersSU2 lo L) := by
  classical
  obtain ⟨toΓ, hMem, hLeft, hRight⟩ := componentsZ4_bij (boxPlaqsZ4 lo L)
  have hBoltz : ∀ U : Config4D L, boltzmann4D β U = (plaqCharCoeff 0 β) ^ (boxPlaqsZ4 lo L).card *
      ∑ S ∈ (boxPlaqsZ4 lo L).powerset, ∏ p ∈ S, plaqPerturb β (plaqHolZ4 (extendBox lo U) p) := fun U => by
    rw [boltzmann4D_eq_charCoeff_mul_sum, card_boxPlaqsZ4]; congr 1
    refine Finset.sum_bij (fun S _ => S.map (embedPlaqZ4 lo)) (fun _ _ => Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ _)))
      (fun _ _ _ _ h => Finset.map_injective (embedPlaqZ4 lo) h)
      (fun SZ hSZ => ⟨Finset.univ.filter (fun p => embedPlaqZ4 lo p ∈ SZ), Finset.mem_powerset.mpr (Finset.subset_univ _), by
        ext q; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨p, hp, hEq⟩ => hEq ▸ hp, fun hq => by rcases Finset.mem_map.mp (Finset.mem_powerset.mp hSZ hq) with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩⟩)
      (fun S _ => by rw [Finset.prod_map]; exact Finset.prod_congr rfl fun p _ => congrArg (plaqPerturb β) (plaqHolZ4_extendBox lo U p).symm)
  have hReal : SU2D4Coupled.partitionFn4D L β = (plaqCharCoeff 0 β) ^ (boxPlaqsZ4 lo L).card *
      ∑ Γ ∈ (boxPolymersSU2 lo L).powerset.filter (IsCompatible incompatSU2Z4), ∏ γ ∈ Γ, polymerActivityZ4 β γ.plaqs := by
    rw [SU2D4Coupled.partitionFn4D]; simp_rw [hBoltz]
    rw [integral_const_mul, integral_finsetSum (boxPlaqsZ4 lo L).powerset
      (f := fun S U => ∏ p ∈ S, plaqPerturb β (plaqHolZ4 (extendBox lo U) p)) fun S _ =>
        integrable_of_continuous_config4D (continuous_finsetProd S fun p _ => (continuous_plaqPerturb β).comp (continuous_plaqHolZ4_extendBox lo p))]
    refine congrArg (_ * ·) ?_
    refine Finset.sum_nbij' toΓ (fun Γ => Γ.biUnion PolymerSU2Z4.plaqs)
      (fun S hS => by simpa [boxPolymersSU2, Finset.mem_filter] using hMem S hS)
      (fun Γ hΓ => Finset.mem_powerset.mpr (Finset.biUnion_subset.mpr fun γ hγ => mem_boxPolymersSU2_iff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1 hγ)))
      hLeft (fun Γ hΓ => hRight Γ (by simpa [boxPolymersSU2, Finset.mem_filter] using hΓ)) fun S hS => ?_
    have hM := hMem S hS; rw [Finset.mem_filter, Finset.mem_powerset] at hM
    have hEq := integral_prod_plaqPerturb_z4 lo β hM.1 hM.2
    rwa [hLeft S hS] at hEq
  rw [hReal, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum, polymerZ]
  exact congrArg (_ * ·) (Finset.sum_congr (by ext Γ; simp only [Finset.mem_filter]) fun Γ _ => by rw [Complex.ofReal_prod]; rfl)

end
end EverythingIsALie.LatticeGauge.SU2D4Bulk
